"""Monte Carlo closure of the language of neighbouring units.  usage: python3 pairclosure.py snap.txt rounds
(needs ./runtok and ./runsnap)

S starts as the set of triples (unit, gap class, next unit) seen at the real run's left-end visits, with the
first gap (mod 4) and the last gap (exact) as triples with START and END.  A gap class is the exact length up to
30 cells and the residue mod 4 above.  Each round draws 3,000 unit lists whose triples all lie in S, runs each for
12 left-end visits, and adds every new triple.  Any language given by a set of allowed triples that contains the
real run and is closed under the machine contains every tape drawn here, so a halting sample shows that no such
language proves the machine runs forever."""
import random, subprocess, collections, sys, os
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
from units import parse
GM = 30
def gc(g): return g if g <= GM else ('L', g % 4)
def triples(U, G):
    t = [('START', G[0] % 4, U[0])] if U else []
    for i in range(len(U) - 1): t.append((U[i], gc(G[i + 1]), U[i + 1]))
    if U: t.append((U[-1], G[-1], 'END'))
    return t
def tok(U, G):
    f = [str(G[0])]
    for i, (k, j, sat) in enumerate(U):
        f.append('I3')
        if k: f.append(str(k))
        f.append('O%d' % j)
        if sat: f += [str(sat), 'O4']
        if G[i + 1]: f.append(str(G[i + 1]))
    return ' '.join(f)
def sample(by, rng):
    while True:
        g, u = rng.choice(by['START']); U = [u]; G = [g + 4 * rng.randint(10, 40)]
        for _ in range(40):
            g, b = rng.choice(by[U[-1]])
            G.append(g if not isinstance(g, tuple) else GM + 2 + ((g[1] - (GM + 2)) % 4) + 4 * rng.randint(0, 30))
            if b == 'END': return U, G
            U.append(b)
S = set()
for line in open(sys.argv[1]):
    f = line.split()
    if int(f[0]) < 1e6: continue
    r = parse(f[1:])
    if r: S |= set(triples(*r))
print("triples in the real run:", len(S), " largest k:", max(t[0][0] for t in S if t[0] != 'START'))
rng = random.Random(11)
# tapes made of real triples only
by = collections.defaultdict(list)
for a, g, b in S: by[a].append((g, b))
items = [sample(by, rng) for _ in range(60000)]
out = subprocess.run([os.path.join(here, 'runtok'), '3e5'], input='\n'.join(tok(*x) for x in items) + '\n', capture_output=True, text=True).stdout
print("tapes made of real triples only: %d of 60000 halt in 3e5 steps" % out.count('HALT'))
for rnd in range(int(sys.argv[2])):
    by = collections.defaultdict(list)
    for a, g, b in S: by[a].append((g, b))
    items = [sample(by, rng) for _ in range(3000)]
    out = subprocess.run([os.path.join(here, 'runsnap'), '3e6', '12'], input='\n'.join(tok(*x) for x in items) + '\n', capture_output=True, text=True).stdout.split('\n')
    new = set(); halts = []; odd = set(); cur = None
    for l in out:
        if l.startswith('ID'): cur = int(l.split()[1]); continue
        if l.startswith('HALT'): halts.append(cur); continue
        if not l: continue
        r = parse(l.split())
        if r is None: odd.add(cur); continue
        new |= set(triples(*r)) - S
    kmax = max([t[0][0] for t in S | new if t[0] != 'START'])
    print("round %d: %d triples, %d new, largest k %d, samples that halt %d, samples that leave the unit grammar %d" % (rnd, len(S), len(new), kmax, len(halts), len(odd)))
    if halts: print("   halting tape:", tok(*items[halts[0]]))
    S |= new
    if not new and not halts: print("closed"); break
