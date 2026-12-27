#!/usr/bin/env python3
"""hexpack.py: exact packer for text checkpoints that hold long hexadecimal or decimal numbers (gmpmap and
engine.py checkpoints, JSON or not).  Every run of 64 or more characters from 0-9a-f is stored as raw bytes
(half the size); everything else is copied.  Standard library only.

    python3 hexpack.py pack   IN OUT
    python3 hexpack.py unpack IN OUT      byte-identical to the original (checked by a stored sha256)
    python3 hexpack.py test   IN          pack + unpack in memory, compare, print the sizes

Layout: b"HXP1", then records (kind byte, 8-byte little-endian length, data): kind 0 = literal bytes,
kind 1 = hex run of that many characters (data = its bytes; an odd run keeps its last character as text),
then b"\\xff" and the sha256 of the original file.
"""
import hashlib, re, struct, sys

RUN = re.compile(rb"[0-9a-f]{64,}")


def pack(data):
    out = [b"HXP1"]
    pos = 0
    for m in RUN.finditer(data):
        a, b = m.span()
        if a > pos:
            out += [b"\x00", struct.pack("<Q", a - pos), data[pos:a]]
        even = b - ((b - a) & 1)
        out += [b"\x01", struct.pack("<Q", b - a), bytes.fromhex(data[a:even].decode("ascii")), data[even:b]]
        pos = b
    if pos < len(data):
        out += [b"\x00", struct.pack("<Q", len(data) - pos), data[pos:]]
    out += [b"\xff", hashlib.sha256(data).digest()]
    return b"".join(out)


def unpack(p):
    if p[:4] != b"HXP1":
        raise ValueError("not a hexpack file")
    out, pos = [], 4
    while True:
        kind = p[pos]
        pos += 1
        if kind == 0xFF:
            break
        (n,) = struct.unpack_from("<Q", p, pos)
        pos += 8
        if kind == 0:
            out.append(p[pos:pos + n])
            pos += n
        elif kind == 1:
            k = n // 2
            out.append(p[pos:pos + k].hex().encode("ascii"))
            pos += k
            if n & 1:
                out.append(p[pos:pos + 1])
                pos += 1
        else:
            raise ValueError("damaged hexpack file")
    data = b"".join(out)
    if p[pos:pos + 32] != hashlib.sha256(data).digest() or pos + 32 != len(p):
        raise ValueError("damaged hexpack file (hash mismatch)")
    return data


def main():
    if len(sys.argv) < 3 or sys.argv[1] not in ("pack", "unpack", "test"):
        sys.exit(__doc__)
    with open(sys.argv[2], "rb") as f:
        data = f.read()
    if sys.argv[1] == "test":
        p = pack(data)
        ok = unpack(p) == data
        print("%s: %d -> %d bytes (%.3f), %s" % (sys.argv[2], len(data), len(p), len(p) / max(1, len(data)),
                                                  "round trip exact" if ok else "ROUND TRIP FAILED"))
        sys.exit(0 if ok else 1)
    try:
        res = pack(data) if sys.argv[1] == "pack" else unpack(data)
    except (ValueError, IndexError, struct.error) as e:
        sys.exit("hexpack: %s: %s" % (sys.argv[2], e))
    with open(sys.argv[3], "wb") as f:
        f.write(res)


if __name__ == "__main__":
    main()
