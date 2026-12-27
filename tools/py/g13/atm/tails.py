"""Which tails behind a crossed block of 4 go wrong in one round: round starts [a, 4, tail] with a odd, every tail of
two blocks from 3 to V2 and of three blocks from 3 to V3, one round each with atm.cpp (through onemap.py).  Prints,
per first block and result, the tails whose round leaves the rules, halts, or ends with a later block below 3.

usage: tails.py <0|1> <V2> <V3> [a ...]     (default first blocks 3 5 9)"""
import collections
import subprocess
import sys

MI, V2, V3 = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
FIRST = [int(x) for x in sys.argv[4:]] or [3, 5, 9]
sys.argv = [sys.argv[0], MI, '0', '0']
import onemap                               # noqa: E402
from multiprocessing import Pool            # noqa: E402

if __name__ == "__main__":
    subprocess.run(["g++", "-O2", "-o", onemap.EXE, onemap.os.path.join(onemap.HERE, "atm.cpp")], check=True)
    starts = [[a, 4, x, y] for a in FIRST for x in range(3, V2 + 1) for y in range(3, V2 + 1)]
    starts += [[a, 4, x, y, z] for a in FIRST for x in range(3, V3 + 1) for y in range(3, V3 + 1)
               for z in range(3, V3 + 1)]
    bad = collections.defaultdict(list); n = collections.Counter()
    with Pool(4) as p:
        for B0, res, B in p.imap_unordered(onemap.one, starts, chunksize=200):
            n[res.split(':')[0]] += 1
            if res not in ('ok', 'capped'):
                bad[(B0[0], res)].append((B0[2:], B))
    print('machine', MI, 'starts', len(starts), dict(n))
    for k in sorted(bad):
        v = sorted(bad[k])
        print(k, len(v), 'tails', [t for t, _ in v], 'largest total', max(sum(t) for t, _ in v), 'next round start', v[0][1])
