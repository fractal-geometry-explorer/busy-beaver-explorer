"""Census of walls in the blank-tape run of 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---, against the Lean lemmas.

usage: python3 py/wall_census.py anchors.txt      (anchors.txt from c/wall_anchors.c)

Every start of pass R2 of a zone behind a wall (`HZ W n m B`: counter n, first block m, second block B) is one line of
anchors.txt. A wall is identified by where its frozen tape ends (wall position - 2n, fixed over its life). For each
wall: its anchors should follow the zone cycle (n, m, B) -> (n-1, m-1, B+2) (`zone_cycle`); other steps are listed
as irregular. Its last anchor says how it died:
  counter runs out (n = 0): covered for m >= 2 and B >= 10 (`death`, `death_p`, `death_t`, `death_c*` in
  lean/Death.lean, Death3.lean, Death4.lean);
  first block runs out (m = 0): covered for B >= 3, any n (`death_first*`, `death_f*`);
anything else is reported. A single anchor with n = 0 is the pass right after a death, not a wall.
"""
import collections
import sys


def main(path):
    seqs = collections.OrderedDict()
    for line in open(path):
        f = line.split()
        if f[0] == 'HALT':
            print('HALT', f[1])
            continue
        s, wp, n, m, B = map(int, f[:5])
        seqs.setdefault(wp - 2 * n, []).append((s, n, m, B))
    last_step = max(v[-1][0] for v in seqs.values())
    cnt, ex = collections.Counter(), collections.defaultdict(list)
    irr, irrex = collections.Counter(), collections.defaultdict(list)
    for k, v in seqs.items():
        if len(v) == 1 and v[0][1] == 0:
            cnt['single anchor after a death'] += 1
            continue
        for a, b in zip(v, v[1:]):
            d = (b[1] - a[1], b[2] - a[2])
            if (d[0], d[1], b[3] - a[3]) != (-1, -1, 2):
                irr[d] += 1
                irrex[d].append((a[1:], b[1:], b[0] - a[0]))
        s, n, m, B = v[-1]
        if n == 0 and m >= 2 and B >= 10:
            c = 'counter runs out (covered)'
        elif n == 0:
            c = 'counter runs out, m < 2 or B < 10 (NOT covered)'
        elif m == 0 and B >= 3:
            c = 'first block runs out (covered)'
        elif m == 0:
            c = 'first block runs out, B < 3 (NOT covered)'
        else:
            c = 'no death seen (alive or frozen at the end of the run)'
        cnt[c] += 1
        ex[c].append((s, n, m, B))
    print(len(seqs), 'wall positions; run to step', last_step)
    for c, x in sorted(cnt.items()):
        print(f'  {c}: {x}', ex[c][:6] if 'NOT' in c else '')
    print('irregular anchor steps (dn, dm): count, examples ((n,m,B) -> (n,m,B), steps between)')
    for d, x in irr.most_common():
        print(f'  {d}: {x}', irrex[d][:3])


if __name__ == '__main__':
    main(sys.argv[1])
