"""Rows with one to four inert strings K or I5: how the head comes back over the last of them after a collapse.

usage: python3 py/strings.py [ROWS] [SEED]    (default 60 rows; plain runs of regular/strings.c, four at a time)
For each exit to the right it prints how often state D (ordinary return) and E (new sweep) come with an even and an odd
displacement of the left edge.  lean/Parity.lean proves that the parity decides; this is a check of the reading.
"""
import collections, os, random, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from collapse import cells, STRINGS, REAL
SEPS = ['a^7', 'a^4 u 1^4', 'a 1^6 a^4', 'a 1^6 a u 1^4']


def row(rng):
    hi = rng.choice([20, 60, 300, 900]); r = REAL + ' u'
    for j in range(rng.randint(1, 4)):
        for _ in range(rng.randint(1, 3)):
            r += f' {rng.choice(SEPS)} u^{rng.randint(3, hi)}'
        r += ' ' + STRINGS[rng.choice(['K', 'I5'])] + ' u'
        r += f' {rng.choice(SEPS) if j else SEPS[3]} u^{rng.randint(3, hi)}' if rng.random() < .6 else f'^{rng.randint(3, hi)}'
    return cells(r)


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    rows = [row(rng) for _ in range(n)]
    with tempfile.TemporaryDirectory() as d:
        subprocess.run(['gcc', '-O2', '-w', '-o', d + '/strings', HERE + '/../regular/strings.c'], check=True)
        ps = []
        for k in range(4):
            with open(f'{d}/{k}', 'w') as f: f.write('\n'.join(rows[k::4]) + '\n')
            ps.append(subprocess.Popen([d + '/strings', '300000000', '4000'], stdin=open(f'{d}/{k}'), stdout=subprocess.PIPE, text=True))
        out = ''.join(p.communicate()[0] for p in ps)
    count = collections.Counter((s, 'odd' if int(e) % 2 else 'even') for s, e in re.findall(r'([A-F]):(\d+)/', out))
    print(f'{n} rows:', ', '.join(f'{s} with {p} displacement {c}' for (s, p), c in sorted(count.items())),
          '; halts', out.count('HALT'), '; not finished', out.count('long('))


main()
