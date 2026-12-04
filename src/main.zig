const std = @import("std");
const it = @import("italian");

pub fn main() !void {
    var writer_buf: [16384]u8 = undefined;
    var stdout = std.fs.File.stdout().writer(&writer_buf);
    const writer = &stdout.interface;

    var italian: it.Default = .init(@intCast(std.time.nanoTimestamp()));
    var ciphertext: [@sizeOf(@TypeOf(it.test_string))]u8 align(32) = undefined;
    @memcpy(&ciphertext, std.mem.asBytes(&it.test_string));
    var c: it.Cipher(it.Default) = .init(&italian, 12345, &ciphertext, &ciphertext);

    while (true) {
        try writer.writeAll(&c.randType([16384]u8));
    }
}

