"""ckpack (tools/ckpack): the checkpoint packers are exact.  bvpack: synthetic Pascal-list checkpoints of every
shape (half-empty zone, compressible and random frozen word, lengths off the word boundary, empty vectors),
files that are not checkpoints, damaged packed files, and packed files moved between a BMI2 and a plain build.
hexpack: random mixes of text and hex runs, and damaged packed files."""
import os
import random
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CK = os.path.join(ROOT, "tools", "ckpack")
sys.path.insert(0, CK)
import hexpack  # noqa: E402

fails = []


def check(name, cond, detail=""):
    print("%s %s %s" % ("ok  " if cond else "FAIL", name, "" if cond else detail))
    if not cond:
        fails.append(name)


def vec(nbits, kind, rng):
    """One saved bit vector: 8-byte length, then the words; bits past the end are zero."""
    nw = (nbits + 63) // 64
    if kind == "half":          # even positions zero up to a cut, then anything
        cut = (nw * 9 // 10) * 64
        x = rng.getrandbits(nbits) if nbits else 0
        odd = int.from_bytes(b"\xaa" * (cut // 8), "little") if cut else 0
        x = (x & ~((1 << cut) - 1)) | (x & odd)
    elif kind == "sparse":      # compressible: about a tenth of the letters are 1
        x = rng.getrandbits(nbits) & rng.getrandbits(nbits) & rng.getrandbits(nbits) if nbits else 0
    else:
        x = rng.getrandbits(nbits) if nbits else 0
    return struct.pack("<Q", nbits) + x.to_bytes(nw * 8, "little")


def checkpoint(rng, w, o, s):
    return bytes(rng.getrandbits(8) for _ in range(88)) + vec(*w, rng) + vec(*o, rng) + vec(*s, rng)


def run(exe, *args):
    return subprocess.run([exe] + list(args), capture_output=True, text=True)


def main():
    rng = random.Random(23)
    # ---- hexpack
    ok = True
    for _ in range(400):
        parts = []
        for _ in range(rng.randrange(0, 10)):
            k = rng.randrange(5)
            parts.append([os.urandom(rng.randrange(0, 6)), b"%x" % rng.getrandbits(rng.randrange(1, 900)),
                          b'{"n": ', b"ABCDEF0123", b"0" * rng.randrange(0, 150)][k])
        data = b"".join(parts)
        ok = ok and hexpack.unpack(hexpack.pack(data)) == data
    check("hexpack: 400 random mixes round trip", ok)
    big = b'{"slug": "m", "n": %d, "state": [["t", "z"], ["i", "%x"]]}' % (rng.getrandbits(9000), rng.getrandbits(4000001))
    p = hexpack.pack(big)
    check("hexpack: a checkpoint-like file halves", hexpack.unpack(p) == big and len(p) < 0.51 * len(big), "%d -> %d" % (len(big), len(p)))
    bad = p[:1000] + bytes([p[1000] ^ 1]) + p[1001:]
    try:
        hexpack.unpack(bad)
        check("hexpack: a flipped bit is caught", False)
    except ValueError:
        check("hexpack: a flipped bit is caught", True)
    # ---- bvpack
    if not shutil.which("g++"):
        print("SKIP bvpack: no C++ compiler")
        return 1 if fails else 0
    d = tempfile.mkdtemp(prefix="test_ckpack_")
    try:
        exes = []
        for tag, flags in (("plain", []), ("native", ["-march=native"])):
            exe = os.path.join(d, "bvpack_" + tag)
            r = subprocess.run(["g++", "-O2", "-fopenmp"] + flags + ["-o", exe, os.path.join(CK, "bvpack.cpp")], capture_output=True, text=True)
            if r.returncode == 0:
                exes.append(exe)
            elif not flags:
                print(r.stderr[-2000:])
                check("bvpack builds", False)
                return 1
        M = 1 << 20
        cases = {
            "zone half empty, sparse s over two segments": checkpoint(rng, (5 * M + 17, "half"), (0, "rand"), (40 * M + 5, "sparse")),
            "crossing: half-empty O, random near part": checkpoint(rng, (70001, "rand"), (3 * M, "half"), (9 * M + 63, "sparse")),
            "everything random (nothing to gain)": checkpoint(rng, (M + 1, "rand"), (64, "rand"), (2 * M, "rand")),
            "all three vectors empty": checkpoint(rng, (0, "rand"), (0, "rand"), (0, "rand")),
            "tiny vectors": checkpoint(rng, (1, "rand"), (63, "rand"), (65, "sparse")),
            "exact word multiples": checkpoint(rng, (128 * 1024, "half"), (64, "rand"), (1 << 25, "sparse")),
        }
        junk = {
            "not a checkpoint (trailing bytes)": cases["tiny vectors"] + b"x",
            "not a checkpoint (bits past the end)": checkpoint(rng, (1, "rand"), (0, "rand"), (0, "rand"))[:96] + b"\xff" * 8 + struct.pack("<QQ", 0, 0),
            "empty file": b"",
            "short file": b"abc",
        }
        sizes = {}
        for name, data in list(cases.items()) + list(junk.items()):
            src = os.path.join(d, "in.bin")
            with open(src, "wb") as f:
                f.write(data)
            ok = True
            for i, exe in enumerate(exes):
                pk, back = os.path.join(d, "pk%d" % i), os.path.join(d, "back")
                r1 = run(exe, "pack", src, pk)
                r2 = run(exes[-1 - i], "unpack", pk, back)       # unpack with the other build
                ok = ok and r1.returncode == 0 and r2.returncode == 0 and open(back, "rb").read() == data
                head = open(pk, "rb").read(4)
                ok = ok and head == (b"PBV1" if name in cases else b"PBV0")
                sizes[name] = os.path.getsize(pk)
            if len(exes) == 2:
                ok = ok and open(os.path.join(d, "pk0"), "rb").read() == open(os.path.join(d, "pk1"), "rb").read()
            check("bvpack: " + name, ok, "%d -> %d" % (len(data), sizes.get(name, -1)))
        n0 = len(cases["zone half empty, sparse s over two segments"])
        check("bvpack: the structured checkpoint shrinks below 60%", sizes["zone half empty, sparse s over two segments"] < 0.6 * n0,
              "%d -> %d" % (n0, sizes["zone half empty, sparse s over two segments"]))
        check("bvpack: random data grows by under 1%", sizes["everything random (nothing to gain)"] < 1.01 * len(cases["everything random (nothing to gain)"]))
        # a stable far end of s gives the same packed bytes (which the long-run tool's block store keeps once)
        s_old, s_new = vec(40 * M, "sparse", random.Random(5)), None
        x = int.from_bytes(s_old[8:], "little")
        x2 = x | (random.Random(6).getrandbits(M) << (40 * M))
        s_new = struct.pack("<Q", 41 * M) + x2.to_bytes((41 * M + 63) // 64 * 8, "little")
        hdr = bytes(88)
        pks = []
        for i, sv in enumerate((s_old, s_new)):
            src, pk = os.path.join(d, "s%d" % i), os.path.join(d, "spk%d" % i)
            with open(src, "wb") as f:
                f.write(hdr + vec(M + i * 999, "half", random.Random(7 + i)) + vec(0, "rand", rng) + sv)
            run(exes[0], "pack", src, pk)
            pks.append(open(pk, "rb").read())
        # the first segment of s (2^25 letters) is coded on its own, so its bytes must reappear unchanged
        piece = pks[0][200:200 + 2 * M]
        check("bvpack: growing s at the near end keeps the packed bytes of its far end", len(piece) == 2 * M and piece in pks[1])
        # damage
        src, pk, back = os.path.join(d, "in.bin"), os.path.join(d, "pk"), os.path.join(d, "back")
        with open(src, "wb") as f:
            f.write(cases["crossing: half-empty O, random near part"])
        run(exes[0], "pack", src, pk)
        p = bytearray(open(pk, "rb").read())
        caught = 0
        for pos in (5, 200, len(p) // 3, len(p) // 2, len(p) - 20, len(p) - 1):
            q = bytearray(p)
            q[pos] ^= 4
            with open(pk, "wb") as f:
                f.write(q)
            caught += run(exes[0], "unpack", pk, back).returncode != 0
        with open(pk, "wb") as f:
            f.write(p[: len(p) // 2])
        caught += run(exes[0], "unpack", pk, back).returncode != 0
        check("bvpack: damaged packed files are refused (6 flipped bits, 1 truncation)", caught == 7, str(caught))
    finally:
        shutil.rmtree(d, ignore_errors=True)
    print("\n%d FAILED: %s" % (len(fails), fails) if fails else "\nall ckpack tests passed")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
