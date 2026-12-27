"""The trip to the right end of 1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD (lean/EndTrip.lean), checked by simulation,
and the clean zone measured on the tape of the archived 10^13-step run.

    python3 py/endtrip.py check [NMAX]        A> (101)^n T  ->  B> x 01 (101)^(n+1) T in 6n+151 steps, n = 0..NMAX
    python3 py/endtrip.py ckpt STATE.BIN      zone and soup front on a chunkrun checkpoint (tools: chunkrun.c header)

The checkpoint of the 10^13 run is in /mnt/project-files/jobs/_archive/
1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD-chunkrun-1e13.tar.gz (gen/00000019-f39432d8/state.bin, step 9,581,581,569,308).
"""
import re
import struct
import sys

TABLE = {('A', 0): (1, 1, 'B'), ('A', 1): (0, 1, 'C'), ('B', 0): (1, -1, 'C'), ('B', 1): (0, 1, 'B'),
         ('C', 0): (1, 1, 'E'), ('C', 1): (1, -1, 'D'), ('D', 0): (0, -1, 'B'), ('D', 1): (0, -1, 'F'),
         ('E', 1): (0, 1, 'A'), ('F', 0): (1, -1, 'B'), ('F', 1): (1, -1, 'D')}
T = "01101010101101"


def trip(n):
    """Run from A on the first cell of (101)^n T (blank beyond) until the head leaves to the left."""
    tape = [int(c) for c in "101" * n + T] + [0] * 64
    h, s, k = 0, 'A', 0
    while h >= 0:
        r = tape[h]
        if (s, r) not in TABLE:
            return None
        w, d, s = TABLE[(s, r)]
        tape[h] = w
        h += d
        k += 1
    return s, k, ''.join(map(str, tape)).rstrip('0')


def check(nmax):
    for n in range(nmax + 1):
        r = trip(n)
        want = ('B', 6 * n + 151, "01" + "101" * (n + 1) + T)
        if r != want:
            print("MISMATCH", n, r)
            return 1
    print(f"trip rule holds for n = 0..{nmax}")
    return 0


def ckpt(path):
    b = open(path, 'rb').read()
    steps, _, ci, lo, hi, s, _ = struct.unpack('<QQqqqii', b[:48])
    cells = []
    for j in range(hi - lo + 1):
        c = b[104 + 2 * j] | (b[105 + 2 * j] << 8)
        cells.extend((c >> p) & 1 for p in range(16))
    tape = ''.join(map(str, cells))
    first, last = tape.index('1'), tape.rindex('1')
    origin = (4194304 - lo) * 16
    right = last - origin
    m = re.search(r'((?:110)+)(101101010101101)$', tape[first:last + 1])
    if not m:
        print("right end not in the after-trip form 0 (110)^k 101101010101101")
        return 1
    k = len(m.group(1)) // 3
    zone = k - 1      # 0 (110)^k 101101010101101 = 01 (101)^(k-1) T: k-1 copies of 101 before T
    print(f"steps {steps} head state {'ABCDEF'[s]} rightmost 1 at {right} cells right of the start")
    print(f"zone (101)^{zone} T: {3 * zone} cells = {3 * zone / right:.4f} of the right side; "
          f"soup front at {1 - (3 * zone + 16) / right:.4f}")
    return 0


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'check':
        sys.exit(check(int(sys.argv[2]) if len(sys.argv) > 2 else 40))
    if len(sys.argv) > 2 and sys.argv[1] == 'ckpt':
        sys.exit(ckpt(sys.argv[2]))
    print(__doc__)
