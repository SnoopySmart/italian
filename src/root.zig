const std = @import("std");

const rotl = std.math.rotl;
const rotr = std.math.rotr;
const asBytes = std.mem.asBytes;
const bytesAsSlice = std.mem.bytesAsSlice;
const assert = std.debug.assert;

pub fn Italian(rounds: comptime_int, state_size: comptime_int, key_size: comptime_int, Nonce_: type) type {
    comptime {
        assert(@popCount(@as(usize, state_size)) == 1 and state_size & 1 == 0); // asserts state_size is a power of 2
        assert(@popCount(@as(usize, key_size)) == 1 and key_size & 1 == 0); // asserts key_size is a power of 2
        assert(key_size >= 64); // minimum key size (128 recommended)
        assert(key_size <= 512); // maximum key size
        assert(state_size >= 128); // minimum state size (1024 recommended)
        assert(state_size <= 4096); // maximum state size
        assert(@sizeOf(Nonce_) >= 8); // minimum nonce size
        assert(@sizeOf(Nonce_) <= 32); // maximum nonce size
        assert(rounds > 0); // 0 rounds is useless
        assert(rounds <= 50); // this many rounds is unnecessary
    }
    return struct {
        state: [state_size]u8 align(32),
        key: [key_size]u8 align(32),
        counter: u64,
        pos: u14,

        const smod: comptime_int = state_size - 1;
        const kmod: comptime_int = key_size - 1;

        pub const Nonce = Nonce_;

        /// Initializes a new cipher.
        pub fn init(nonce: Nonce) @This() {
            var it: @This() = .{
                .state = undefined,
                .key = undefined,
                .counter = 0,
                .pos = 0
            };

            std.options.cryptoRandomSeed(asBytes(&it.key));

            it.resetState(nonce);
            it.refresh();
            return it;
        }

        /// Generates a hopefully cryptographically secure random byte stream.
        pub fn core(self: *@This()) void {
            const s: *[4][state_size / (@sizeOf(u256) * 4)]u256 = @ptrCast(@alignCast(&self.state));
            const Vec = @Vector(8, u32);
            const mod = s[0].len - 1;
            var off: usize = 0;
            inline for (0..rounds) |j| {
                inline for (0..s[0].len) |i| {
                    var a: Vec = @bitCast(s[0][(i + j) & mod]);
                    a = @shuffle(u32, a, undefined, Vec{1, 3, 5, 7, 0, 2, 4, 6});

                    var b: Vec = @bitCast(s[1][(i + 2) & mod]);
                    b = @shuffle(u32, b, undefined, Vec{2, 4, 6, 1, 7, 3, 5, 0});

                    var c: Vec = @bitCast(s[2][(i + 4) & mod]);
                    c = @shuffle(u32, c, undefined, Vec{4, 3, 5, 7, 0, 2, 1, 6});

                    var d: Vec = @bitCast(s[3][(i + 8) & mod]);
                    d = @shuffle(u32, d, undefined, Vec{6, 3, 5, 7, 0, 2, 4, 1});

                    var e: Vec = @bitCast(s[off & 3][off & 3]);        e = @shuffle(u32, e, undefined, Vec{1, 5, 3, 7, 0, 2, 4, 6});
                    var f: Vec = @bitCast(s[off & 3][(off -% 1) & 3]); f = @shuffle(u32, f, undefined, Vec{2, 3, 5, 0, 7, 1, 4, 6});
                    var g: Vec = @bitCast(s[off & 3][(off -% 2) & 3]); g = @shuffle(u32, g, undefined, Vec{4, 5, 3, 7, 0, 2, 1, 6});
                    var h: Vec = @bitCast(s[off & 3][(off -% 3) & 3]); h = @shuffle(u32, h, undefined, Vec{6, 3, 5, 0, 7, 2, 4, 1});

                    a +%= b ^ e;
                    a ^= c;
                    a = rotl(Vec, a, 17);

                    b +%= c ^ f;
                    b ^= d;
                    b = rotl(Vec, b, 18);

                    c +%= d ^ g;
                    c ^= a;
                    c = rotl(Vec, c, 19);

                    d +%= a ^ h;
                    d ^= b;
                    d = rotl(Vec, d, 21);

                    s[0][(i + off) & mod] = @bitCast(@shuffle(u32, b, undefined, Vec{2, 5, 1, 4, 7, 0, 3, 6}));
                    s[1][(i + off) & mod] = @bitCast(@shuffle(u32, c, undefined, Vec{5, 2, 6, 1, 0, 7, 4, 3}));
                    s[2][(i + off) & mod] = @bitCast(@shuffle(u32, d, undefined, Vec{1, 2, 5, 0, 7, 3, 4, 6}));
                    s[3][(i + off) & mod] = @bitCast(@shuffle(u32, a, undefined, Vec{1, 5, 0, 7, 3, 2, 4, 6}));
                }
                off += 1;
            }
        }

        /// Resets the internal counter and state in order to create a reproducible state (mainly for encryption).
        /// Using this without reason pointlessly discards entropy, and wastes cpu time.
        pub fn resetState(self: *@This(), nonce: Nonce) void {
            @memcpy(&self.state, initial_state[0..self.state.len]);
            for (0..@sizeOf(Nonce)) |i| {
                self.state[i] ^= asBytes(&nonce)[i];
            }
            for (state_size - key_size..state_size, self.key) |i, k| {
                self.state[i] ^= k;
            }
            self.counter = 0;
            self.pos = 0;
        }

        /// Generates a new key.
        pub fn newKey(self: *@This()) void {
            self.core();
            @memcpy(&self.key, self.state[0..key_size]);
            self.core();
            for (0..key_size) |i| {
                self.key[i] ^= self.state[i];
            }
            self.resetState(self.randomType(Nonce));
            self.refresh();
        }

        /// Regenerates the random byte stream.
        /// This needs to be done every time `pos` >= `state.len`.
        pub inline fn refresh(self: *@This()) void {
            self.counter += 1;
            bytesAsSlice(u64, &self.state)[5] +%= self.counter;
            self.core();
            self.pos = 0;
        }

        /// Tries to get the next random byte from the random byte stream, and returns null if there are none left.
        /// If there are none left, more can be generated with `refresh`.
        pub inline fn next(self: *@This()) ?u8 {
            if (self.pos >= state_size) {
                return null;
            }

            const byte = self.state[self.pos & smod];
            self.pos += 1;
            return byte;
        }

        /// Fills a buffer with random bytes.
        pub fn bytes(self: *@This(), buf: []u8) void {
            var leftover = buf.len;
            while (leftover > 0) {
                if (self.pos >= state_size) {
                    self.refresh();
                }
                const n = @min(state_size - self.pos, leftover);
                @memcpy(buf[buf.len - leftover..(buf.len - leftover) + n], self.state[self.pos..self.pos + n]);
                self.pos += n;
                leftover -= n;
            }
        }
    };
}

/// Abstraction layer for Italian.
/// Used to simplify encryption, decryption, and RNG.
pub fn Cipher(comptime It: type) type {
    return struct {
        internal: *It,
        ciphertext: []align(32) u8,
        plaintext: []align(32) u8,
        pos: usize,

        /// Resets the cipher to its initial state in for reproducible encryption and decryption.
        pub inline fn reset(self: *@This(), nonce: It.Nonce) void {
            self.internal.resetState(nonce);
            self.internal.refresh();
            self.pos = 0;
        }

        /// Initializes a new cipher from an Italian instance.
        pub inline fn init(italian: *It, nonce: It.Nonce, ciphertext: []align(32) u8, plaintext: []align(32) u8) @This() {
            assert(ciphertext.len == plaintext.len);
            var c: @This() = .{
                .internal = italian,
                .ciphertext = ciphertext,
                .plaintext = plaintext,
                .pos = 0
            };
            c.reset(nonce);

            return c;
        }

        /// Initializes a new cipher from an Italian instance.
        pub inline fn rand(self: *@This(), buf: []u8) void {
            self.internal.bytes(buf);
        }

        /// Returns a new instance of the specified type initialized with
        /// random bytes, or null if there are none left.
        /// This is just for syntax convenience.
        pub inline fn randType(self: *@This(), T: type) T {
            var x: T = undefined;
            self.rand(asBytes(&x));
            return x;
        }

        /// Encrypts the next byte in the 
        pub inline fn encryptNext(self: *@This()) ?u8 {
            if (self.pos >= self.ciphertext.len) {
                return null;
            }
            if (self.internal.next()) |n| {
                self.ciphertext[self.pos] = self.plaintext[self.pos] ^ n;
            }
            else {
                self.internal.refresh();
                self.plaintext[self.pos] = self.plaintext[self.pos] ^ self.internal.next().?;
            }
            self.pos += 1;
            return self.ciphertext[self.pos - 1];
        }

        pub inline fn decryptNext(self: *@This()) ?u8 {
            if (self.pos >= self.plaintext.len) {
                return null;
            }
            if (self.internal.next()) |n| {
                self.plaintext[self.pos] = self.ciphertext[self.pos] ^ n;
            }
            else {
                self.internal.refresh();
                self.plaintext[self.pos] = self.ciphertext[self.pos] ^ self.internal.next().?;
            }
            self.pos += 1;
            return self.plaintext[self.pos - 1];
        }

        pub fn encrypt(self: *@This(), n_: usize) []u8 {
            var n = n_;
            if (n == 0) {
                n = self.ciphertext.len;
            }
            const start = self.pos;
            for (0..n) |_| {
                self.ciphertext[self.pos] = self.plaintext[self.pos] ^ self.randType(u8);
                self.pos += 1;
            }
            return self.ciphertext[start..self.pos];
        }

        pub fn decrypt(self: *@This(), n_: usize) usize {
            var n = n_;
            if (n == 0) {
                n = self.ciphertext.len;
            }
            const start = self.pos;
            for (0..n) |_| {
                self.plaintext[self.pos] = self.ciphertext[self.pos] ^ self.randType(u8);
                self.pos += 1;
            }
            return self.plaintext[start..self.pos];
        }
    };
}


pub const Italian512k64   = Italian(24, 512,  64,  u128);
pub const Italian1024k128 = Italian(26, 1024, 128, u128);
pub const Italian2048k128 = Italian(30, 2048, 128, u128);
pub const Default = Italian512k64;

test "decryption" {
    var ciphertext: [@sizeOf(@TypeOf(test_string))]u8 = undefined;
    @memcpy(&ciphertext, asBytes(&test_string));

    var it: Default = .init(@intCast(std.time.nanoTimestamp()));
    const nonce: u128 = @intCast(std.time.nanoTimestamp());
    var c: Cipher(Default) = .init(&it, nonce, &ciphertext, &ciphertext);
    _ = c.encrypt();
    c.reset(nonce);
    _ = c.decrypt();
    
    try std.testing.expectEqualSlices(u8, asBytes(&test_string), &ciphertext);
}

pub const initial_state: []const u8 align(64) =
    \\Paul, a servant of Jesus Christ, called to be an apostle, separated unto the gospel of God,
    \\(Which he had promised afore by his prophets in the holy scriptures,)
    \\Concerning his Son Jesus Christ our Lord, which was made of the seed of David according to the flesh;
    \\And declared to be the Son of God with power, according to the spirit of holiness, by the resurrection from the dead:
    \\By whom we have received grace and apostleship, for obedience to the faith among all nations, for his name:
    \\Among whom are ye also the called of Jesus Christ:
    \\To all that be in Rome, beloved of God, called to be saints: Grace to you and peace from God our Father, and the Lord Jesus Christ.
    \\First, I thank my God through Jesus Christ for you all, that your faith is spoken of throughout the whole world.
    \\For God is my witness, whom I serve with my spirit in the gospel of his Son, that without ceasing I make mention of you always in my prayers;
    \\Making request, if by any means now at length I might have a prosperous journey by the will of God to come unto you.
    \\For I long to see you, that I may impart unto you some spiritual gift, to the end ye may be established;
    \\That is, that I may be comforted together with you by the mutual faith both of you and me.
    \\Now I would not have you ignorant, brethren, that oftentimes I purposed to come unto you, (but was let hitherto,) that I might have some fruit among you also, even as among other Gentiles.
    \\I am debtor both to the Greeks, and to the Barbarians; both to the wise, and to the unwise.
    \\So, as much as in me is, I am ready to preach the gospel to you that are at Rome also.
    \\For I am not ashamed of the gospel of Christ: for it is the power of God unto salvation to every one that believeth; to the Jew first, and also to the Greek.
    \\For therein is the righteousness of God revealed from faith to faith: as it is written, The just shall live by faith.
    \\For the wrath of God is revealed from heaven against all ungodliness and unrighteousness of men, who hold the truth in unrighteousness;
    \\Because that which may be known of God is manifest in them; for God hath shewed it unto them.
    \\For the invisible things of him from the creation of the world are clearly seen, being understood by the things that are made, even his eternal power and Godhead; so that they are without excuse:
    \\Because that, when they knew God, they glorified him not as God, neither were thankful; but became vain in their imaginations, and their foolish heart was darkened.
    \\Professing themselves to be wise, they became fools,
    \\And changed the glory of the uncorruptible God into an image made like to corruptible man, and to birds, and fourfooted beasts, and creeping things.
    \\Wherefore God also gave them up to uncleanness through the lusts of their own hearts, to dishonour their own bodies between themselves:
    \\Who changed the truth of God into a lie, and worshipped and served the creature more than the Creator, who is blessed for ever. Amen.
    \\For this cause God gave them up unto vile affections: for even their women did change the natural use into that which is against nature:
    \\And likewise also the men, leaving the natural use of the woman, burned in their lust one toward another; men with men working that which is unseemly, and receiving in themselves that recompence of their error which was meet.
    \\And even as they did not like to retain God in their knowledge, God gave them over to a reprobate mind, to do those things which are not convenient;
    \\Being filled with all unrighteousness, fornication, wickedness, covetousness, maliciousness; full of envy, murder, debate, deceit, malignity; whisperers,
    \\Backbiters, haters of God, despiteful, proud, boasters, inventors of evil things, disobedient to parents,
    \\Without understanding, covenantbreakers, without natural affection, implacable, unmerciful:
    \\Who knowing the judgment of God, that they which commit such things are worthy of death, not only do the same, but have pleasure in them that do them.
    \\Therefore thou art inexcusable, O man, whosoever thou art that judgest: for wherein thou judgest another, thou condemnest thyself; for thou that judgest doest the same things.
    \\But we are sure that the judgment of God is according to truth against them which commit such things.
    \\And thinkest thou this, O man, that judgest them which do such things, and doest the same, that thou shalt escape the judgment of God?
    \\Or despisest thou the riches of his goodness and forbearance and longsuffering; not knowing that the goodness of God leadeth thee to repentance?
    \\But after thy hardness and impenitent heart treasurest up unto thyself wrath against the day of wrath and revelation of the righteous judgment of God;
    \\Who will render to every man according to his deeds:
    \\To them who by patient continuance in well doing seek for glory and honour and immortality, eternal life:
    \\But unto them that are contentious, and do not obey the truth, but obey unrighteousness, indignation and wrath,
    \\Tribulation and anguish, upon every soul of man that doeth evil, of the Jew first, and also of the Gentile;
    \\But glory, honour, and peace, to every man that worketh good, to the Jew first, and also to the Gentile:
    \\For there is no respect of persons with God.
    \\For as many as have sinned without law shall also perish without law: and as many as have sinned in the law shall be judged by the law;
    \\(For not the hearers of the law are just before God, but the doers of the law shall be justified.
    \\For when the Gentiles, which have not the law, do by nature the things contained in the law, these, having not the law, are a law unto themselves:
    \\Which shew the work of the law written in their hearts, their conscience also bearing witness, and their thoughts the mean while accusing or else excusing one another;)
    \\In the day when God shall judge the secrets of men by Jesus Christ according to my gospel.
    ;

pub const test_string =
    \\There was a table set out under a tree in front of the house, and the
    \\March Hare and the Hatter were having tea at it; a Dormouse was sitting
    \\between them, fast asleep.
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ abcdefghijklmnopqrstuvwxyz 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 abcdefghijklmnopqrstuvwxyz )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( abcdefghijklmnopqrstuvwxyz the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all abcdefghijklmnopqrstuvwxyz 
    \\ abcdefghijklmnopqrstuvwxyz 0123456789 ABCDEFGHIJKLMNOPQRSTUVWXYZ )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ abcdefghijklmnopqrstuvwxyz 0123456789 )!@#$%^&*( ABCDEFGHIJKLMNOPQRSTUVWXYZ the quick brown fox isnt so quick after all
    \\ abcdefghijklmnopqrstuvwxyz 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all ABCDEFGHIJKLMNOPQRSTUVWXYZ 
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ )!@#$%^&*( 0123456789 the quick brown fox isnt so quick after all
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ )!@#$%^&*( the quick brown fox isnt so quick after all 0123456789 
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 the quick brown fox isnt so quick after all )!@#$%^&*( 
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all
    \\
    \\The table was a large one, but the three were all crowded together at
    \\one corner of it. "No room! No room!" they cried out when they saw Alice
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ abcdefghijklmnopqrstuvwxyz 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 abcdefghijklmnopqrstuvwxyz )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( abcdefghijklmnopqrstuvwxyz the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all abcdefghijklmnopqrstuvwxyz 
    \\ abcdefghijklmnopqrstuvwxyz 0123456789 ABCDEFGHIJKLMNOPQRSTUVWXYZ )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ abcdefghijklmnopqrstuvwxyz 0123456789 )!@#$%^&*( ABCDEFGHIJKLMNOPQRSTUVWXYZ the quick brown fox isnt so quick after all
    \\ abcdefghijklmnopqrstuvwxyz 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all ABCDEFGHIJKLMNOPQRSTUVWXYZ 
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ )!@#$%^&*( 0123456789 the quick brown fox isnt so quick after all
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ )!@#$%^&*( the quick brown fox isnt so quick after all 0123456789 
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 the quick brown fox isnt so quick after all )!@#$%^&*( 
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all
    \\coming. "There's plenty of room!" said Alice indignantly, and she sat
    \\down in a large arm-chair at one end of the table.
    \\
    \\The Hatter opened his eyes very wide on hearing this, but all he said
    \\was "Why is a raven like a writing-desk?"
    \\
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ abcdefghijklmnopqrstuvwxyz 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 abcdefghijklmnopqrstuvwxyz )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( abcdefghijklmnopqrstuvwxyz the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all abcdefghijklmnopqrstuvwxyz 
    \\ abcdefghijklmnopqrstuvwxyz 0123456789 ABCDEFGHIJKLMNOPQRSTUVWXYZ )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ abcdefghijklmnopqrstuvwxyz 0123456789 )!@#$%^&*( ABCDEFGHIJKLMNOPQRSTUVWXYZ the quick brown fox isnt so quick after all
    \\ abcdefghijklmnopqrstuvwxyz 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all ABCDEFGHIJKLMNOPQRSTUVWXYZ 
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ )!@#$%^&*( 0123456789 the quick brown fox isnt so quick after all
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ )!@#$%^&*( the quick brown fox isnt so quick after all 0123456789 
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 the quick brown fox isnt so quick after all )!@#$%^&*( 
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all
    \\"I'm glad they've begun asking riddles--I believe I can guess that," she
    \\added aloud.
    \\
    \\"Do you mean that you think you can find out the answer to it?" said the
    \\March Hare.
    \\
    \\"Exactly so," said Alice.
    \\
    \\"Then you should say what you mean," the March Hare went on.
    \\
    \\"I do," Alice hastily replied; "at least--at least I mean what I
    \\say--that's the same thing, you know."
    \\
    \\"You might just as well say," added the Dormouse, which seemed to be
    \\talking in its sleep, "that 'I breathe when I sleep' is the same thing
    \\as 'I sleep when I breathe!'"
    \\
    \\"It is the same thing with you," said the Hatter, and he poured a
    \\little hot tea upon its nose. The Dormouse shook its head impatiently
    \\and said, without opening its eyes, "Of course, of course; just what I
    \\was going to remark myself."
    \\
    \\"Have you guessed the riddle yet?" the Hatter said, turning to Alice
    \\again.
    \\
    \\"No, I give it up," Alice replied. "What's the answer?"
    \\
    \\"I haven't the slightest idea," said the Hatter.
    \\
    \\"Nor I," said the March Hare.
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ abcdefghijklmnopqrstuvwxyz 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 abcdefghijklmnopqrstuvwxyz )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( abcdefghijklmnopqrstuvwxyz the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all abcdefghijklmnopqrstuvwxyz 
    \\ abcdefghijklmnopqrstuvwxyz 0123456789 ABCDEFGHIJKLMNOPQRSTUVWXYZ )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ abcdefghijklmnopqrstuvwxyz 0123456789 )!@#$%^&*( ABCDEFGHIJKLMNOPQRSTUVWXYZ the quick brown fox isnt so quick after all
    \\ abcdefghijklmnopqrstuvwxyz 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all ABCDEFGHIJKLMNOPQRSTUVWXYZ 
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ )!@#$%^&*( 0123456789 the quick brown fox isnt so quick after all
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ )!@#$%^&*( the quick brown fox isnt so quick after all 0123456789 
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 the quick brown fox isnt so quick after all )!@#$%^&*( 
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all
    \\
    \\Alice gave a weary sigh. "I think you might do something better with the
    \\time," she said, "than wasting it in asking riddles that have no
    \\answers."
    \\
    \\"Take some more tea," the March Hare said to Alice, very earnestly.
    \\
    \\"I've had nothing yet," Alice replied in an offended tone, "so I can't
    \\take more."
    \\
    \\"You mean you can't take less," said the Hatter; "it's very easy to
    \\take more than nothing."
    \\
    \\At this, Alice got up and walked off. The Dormouse fell asleep instantly
    \\and neither of the others took the least notice of her going, though she
    \\looked back once or twice; the last time she saw them, they were
    \\trying to put the Dormouse into the tea-pot.
    \\
    \\"At any rate, I'll never go there again!" said Alice, as she picked
    \\her way through the wood. "It's the stupidest tea-party I ever was at in
    \\all my life!" Just as she said this, she noticed that one of the trees
    \\had a door leading right into it. "That's very curious!" she thought. "I
    \\think I may as well go in at once." And in she went.
    \\
    \\Once more she found herself in the long hall and close to the little
    \\glass table. Taking the little golden key, she unlocked the door that
    \\led into the garden. Then she set to work nibbling at the mushroom (she
    \\had kept a piece of it in her pocket) till she was about a foot high;
    \\then she walked down the little passage; and then--she found herself
    \\at last in the beautiful garden, among the bright flower-beds and the
    \\cool fountains.
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ abcdefghijklmnopqrstuvwxyz 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 abcdefghijklmnopqrstuvwxyz )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( abcdefghijklmnopqrstuvwxyz the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all abcdefghijklmnopqrstuvwxyz 
    \\ abcdefghijklmnopqrstuvwxyz 0123456789 ABCDEFGHIJKLMNOPQRSTUVWXYZ )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ abcdefghijklmnopqrstuvwxyz 0123456789 )!@#$%^&*( ABCDEFGHIJKLMNOPQRSTUVWXYZ the quick brown fox isnt so quick after all
    \\ abcdefghijklmnopqrstuvwxyz 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all ABCDEFGHIJKLMNOPQRSTUVWXYZ 
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ )!@#$%^&*( 0123456789 the quick brown fox isnt so quick after all
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ )!@#$%^&*( the quick brown fox isnt so quick after all 0123456789 
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 the quick brown fox isnt so quick after all )!@#$%^&*( 
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ abcdefghijklmnopqrstuvwxyz 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 abcdefghijklmnopqrstuvwxyz )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( abcdefghijklmnopqrstuvwxyz the quick brown fox isnt so quick after all
    \\ ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all abcdefghijklmnopqrstuvwxyz 
    \\ abcdefghijklmnopqrstuvwxyz 0123456789 ABCDEFGHIJKLMNOPQRSTUVWXYZ )!@#$%^&*( the quick brown fox isnt so quick after all
    \\ abcdefghijklmnopqrstuvwxyz 0123456789 )!@#$%^&*( ABCDEFGHIJKLMNOPQRSTUVWXYZ the quick brown fox isnt so quick after all
    \\ abcdefghijklmnopqrstuvwxyz 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all ABCDEFGHIJKLMNOPQRSTUVWXYZ 
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ )!@#$%^&*( 0123456789 the quick brown fox isnt so quick after all
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ )!@#$%^&*( the quick brown fox isnt so quick after all 0123456789 
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 the quick brown fox isnt so quick after all )!@#$%^&*( 
    \\ abcdefghijklmnopqrstuvwxyz ABCDEFGHIJKLMNOPQRSTUVWXYZ 0123456789 )!@#$%^&*( the quick brown fox isnt so quick after all
    .*;
