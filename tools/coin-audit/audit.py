"""Coin-machine residue audit (leads 7 Dec, item 4).

For each machine whose halting odds row says "the next decision is a residue far away", ask: is the residue produced
by a fixed-branch affine iteration (then it is computable by modular exponentiation, without the huge number), or by
an iteration whose branch changes from step to step according to fresh digits (a "chaotic parity" sequence, which no
bounded-modulus computation predicts)?

Test (exact, for every residue): take the machine's core map f, proved in Lean in the machine's folder, with its
branch function. For t = 1..T, list the branch words of length t over all residues x mod Q^t and check
  (a) the word depends only on x mod Q^t (checked against x + Q^t * r for random large r), and
  (b) every one of the |B|^t possible words occurs, each equally often.
(b) means every branch word is possible and the t-th branch is decided by the t-th digit of the start in base Q,
so a decision t steps away depends on the start mod Q^t and nothing smaller. A fixed-branch iteration would give
one word; the audit found none of those.

usage: python3 tools/coin-audit/audit.py [T]        (default T = 12; ~1 min)
       python3 tools/coin-audit/audit.py leaves N   the event map of 1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC:
                                                    which of its cases fire along the first N events of the real orbit
"""
import collections, os, random, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..', '..')


# ---- core maps: x -> (branch, x') on the big variable, valid for x >= LO ----------------------------------------

def m_antihydra(c_odd, c_even):
    """a -> (3a + c_odd)/2 (a odd), 3a/2 + c_even (a even)."""
    return lambda a: (a % 2, (3 * a + c_odd) // 2 if a % 2 else 3 * a // 2 + c_even)


def m_seq(state):
    """1RB0LD_1RC1RA g of lean/Macro.lean: (K, j) -> (j + 3(K//2) + 1, 0) | (j + 3(K//2) + 3, 1); state = (K, j)."""
    K, j = state
    return (K % 2, (j + 3 * (K // 2) + 1, 0) if K % 2 == 0 else (j + 3 * (K // 2) + 3, 1))


def m_stack(n):
    """1RB0RD_0RC1RE: n = 3k+3+r -> 8k + 19, 29, 35 (stack m >= 2), lean/Map.lean `next`."""
    k, r = (n - 3) // 3, (n - 3) % 3
    return r, 8 * k + (19, 29, 35)[r]


def m_digit(x):
    """1RB1LC_1RC0RF: f(10a + d) = 31a + K[d/2], K = 15, 27, 47, 35, 36 (lean/Resets.lean phase map, long tail)."""
    a, d = divmod(x, 10)
    return d // 2, 31 * a + (15, 27, 47, 35, 36)[d // 2]


MACHINES = [
    # name, map, Q (modulus per step), branches, how far the next decision is, where the map is
    ('1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA', m_antihydra(7, 7), 2, 2,
     'about 2^1478 rounds', 'a -> (3a+7)/2 | 3a/2+7, lean/Map.lean'),
    ('1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE', m_antihydra(11, 6), 2, 2,
     'about 2^399,946 phases', 'a -> (3a+11)/2 | 3a/2+6, lean/Map.lean'),
    ('1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE', 'seq', 2, 2,
     'term of index A4, a 39,991-digit number', 'g of lean/Macro.lean'),
    ('1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA', m_stack, 3, 3,
     'about 5*10^2901 phases', 'n -> 8k+19 | 8k+29 | 8k+35, lean/Map.lean'),
    ('1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA', lambda x: (x % 2, 3 * x // 2 + 7), 2, 2,
     'the (c-1)/2-th iterate, c > 10^101', 'x -> floor(3x/2)+7, lean/Step.lean'),
    ('1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC', lambda y: (y % 2, (3 * y + 1) // 2), 2, 2,
     'about 10^24,684,623 macro steps', 'y -> ceil(3y/2), lean/DMMap.lean'),
    ('1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE', lambda y: (y % 2, (3 * y + 1) // 2), 2, 2,
     'about 10^1138 macro steps', 'y -> ceil(3y/2), lean/DMMap.lean'),
    ('1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA', m_digit, 10, 5,
     'about 2*10^770 steps of f', 'f(10a+d) = 31a+K[d/2], lean/Resets.lean'),
]


def word(f, x, t):
    w = []
    for _ in range(t):
        b, x = f(x)
        w.append(b)
    return tuple(w)


def test(f, Q, B, T, seq=False):
    rnd = random.Random(1)
    rows = []
    for t in range(1, T + 1):
        M = Q ** t
        if M > 2 * 10 ** 6:
            break
        off = 10 * M  # stay inside every formula's domain
        cnt = collections.Counter()
        consistent = True
        for x in range(M):
            X = off + x
            if seq:
                w = word(m_seq, (X, 0), t)
                w2 = word(m_seq, (X + M * rnd.randrange(1, 10 ** 30), 0), t)
            else:
                w = word(f, X, t)
                w2 = word(f, X + M * rnd.randrange(1, 10 ** 30), t)
            consistent &= (w == w2)
            cnt[w] += 1
        full = len(cnt) == B ** t and len(set(cnt.values())) == 1
        rows.append((t, consistent, len(cnt), B ** t, full))
    return rows


def leaves(N):
    sys.path.insert(0, os.path.join(ROOT, 'holdouts', '1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC', 'py', 'halt_iff'))
    import orbit
    src = open(orbit.LEAN).read()
    body = src[src.index("def next"):src.index("def Rel")].split("\n")[1:]
    ex = lambda e: e.replace(" / ", " // ")
    py, first, base, leaf = ["def nxt(k, a):"], True, 0, 0
    for l in body:
        if not l.strip():
            continue
        ind, t = len(l) - len(l.lstrip()), l.strip()
        m = re.match(r"\| \.k(\d+) (.*) =>", t)
        if m:
            names = m.group(2).split()
            py.append(f"    {'if' if first else 'elif'} k == {m.group(1)}:")
            py.append(f"        {', '.join(names)}{',' if len(names) == 1 else ''} = a")
            first, base = False, ind
            continue
        pi = " " * (8 + ind - base - 2)
        if t.startswith("if "):
            py.append(pi + "if " + ex(re.sub(r"(?<![<>=!])=(?!=)", "==", t[3:-5])) + ":")
        elif t == "else":
            py.append(pi + "else:")
        elif t == "none":
            py.append(pi + f"return ({leaf}, None)"); leaf += 1
        else:
            m = re.match(r"some \(\.k(\d+) (.*)\)$", t)
            py.append(pi + f"return ({leaf}, ({m.group(1)}, ({', '.join(ex(x) for x in orbit._args(m.group(2)))},)))")
            leaf += 1
    env = {}
    exec("\n".join(py), env)
    s, seq = orbit.S0, []
    for _ in range(N):
        lf, s = env["nxt"](*s)
        seq.append(lf)
        if s is None:
            break
    tail = seq[100:]
    per = next((P for P in range(1, 200) if all(tail[i] == tail[i + P] for i in range(len(tail) - P))), None)
    print(f'{leaf} cases in the Lean map; {len(set(seq))} of them fire in the first {len(seq)} events; '
          f'after event 100: {len(set(tail))} cases, ' + (f'periodic with period {per}' if per else 'no period < 200'))
    print('most frequent after event 100:', collections.Counter(tail).most_common(8))


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'leaves':
        leaves(int(sys.argv[2]) if len(sys.argv) > 2 else 3000)
        sys.exit(0)
    T = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    bad = 0
    for name, f, Q, B, far, where in MACHINES:
        rows = test(f, Q, B, T, seq=(f == 'seq'))
        ok = all(r[1] and r[4] for r in rows)
        bad += not ok
        print(f'{name}  {where}')
        print(f'  branch words up to length {rows[-1][0]} (all residues mod {Q}^t): '
              + ('depend only on x mod Q^t, and every one of the B^t words occurs equally often' if ok else
                 'NOT a full shift: ' + str([r for r in rows if not (r[1] and r[4])][:3])))
        print(f'  next decision: {far} away -> chaotic branch, residue not computable by modular powering')
    print('fixed-branch maps found: 0' if not bad else f'{bad} maps are not full shifts: look at them')
