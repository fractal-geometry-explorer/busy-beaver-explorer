"""The one defect in the doubler zone of 1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD, and its exact rules (27 December 2026).

Tokens: D = 1010 (doubler) and the digits a = 100, c = 010, b = 110. A pure row of tokens is a gear chain: the call
reads it token by token (010 as the absorber 0 and then 110, which is the digit's own step). The only other thing in a
round word is one defect of one or two cells: H = 10 (a half doubler), Z = 0 or O = 1. With k calls arriving at a
defect, the defect and the next token turn into gear tokens and a new defect (or none) with an exact number of calls
passed on. The rest of the word is untouched by the rule. Table, for any k >= 1:

    H D -> D H     2k              Z D -> c+k H   p(c,k)          O D -> b+k H   p(b,k)
    H a -> D Z     2k              Z a -> c+k Z   p(c,k)          O a -> b+k Z   p(b,k)
    H c -> a+k H   p(a,k)          Z c -> D       2(k-1)          O c -> D       2k

where x+k is the digit x moved k phases on (a -> c -> b -> a) and p(x,k) the calls it passes in those k steps. All but
Z c -> D are re-readings of the same cells (H c = a H as strings), so only the gear rules are used. Z c -> D is where the
absorber takes one call. Runs of b are the ports: H, Z or O followed by b^m and then X in {a, c, D} gives gear tokens
and then the defect Z (X = a), H (X = D) or none (X = c), with one exact count, for every m tried (1..7) and every
k >= 2 (k = 1 on Z only flips it to O). So a defect never halts the machine: it moves right through the doubler zone and
either disappears at a c or reaches the counter, where blank cells absorb it.

Usage: python3 defect.py   (checks the table for k = 1..69 and the b-run rule for m = 1..7, k = 2..40, on random rows)
"""
import random, sys
from rounds import calls

DIG = ['100', '010', '110']; G = ['1010'] + DIG

def p(x, k):
    return sum([1, 0, 1][(x + i) % 3] for i in range(k))

def mv(x, k):
    return DIG[(x + k) % 3]

TABLE = {
    ('10', '1010'): lambda k: ('1010', '10', 2 * k),
    ('10', '100'):  lambda k: ('1010', '0', 2 * k),
    ('10', '010'):  lambda k: (mv(0, k), '10', p(0, k)),
    ('0', '1010'):  lambda k: (mv(1, k), '10', p(1, k)),
    ('0', '100'):   lambda k: (mv(1, k), '0', p(1, k)),
    ('0', '010'):   lambda k: ('1010', '', 2 * (k - 1)),
    ('1', '1010'):  lambda k: (mv(2, k), '10', p(2, k)),
    ('1', '100'):   lambda k: (mv(2, k), '0', p(2, k)),
    ('1', '010'):   lambda k: ('1010', '', 2 * k),
}

def gears(s):
    ok = [True] + [False] * len(s)
    for i in range(len(s)):
        if ok[i]:
            for t in G:
                if s.startswith(t, i): ok[i + len(t)] = True
    return ok[len(s)]

def row(r):
    return ''.join(r.choice(G) for _ in range(r.randint(0, 5))) + ''.join(r.choice(DIG) for _ in range(30)) + '1'

def check_table(r, trials=8):
    bad = 0
    for (d, t), f in TABLE.items():
        for _ in range(trials):
            R = row(r)
            for k in range(1, 70):
                t2, d2, j = f(k)
                if calls(d + t + R, k).rstrip('0') != (t2 + calls(d2 + R, j)).rstrip('0'): bad += 1
    return bad

def fit_run(d, m, X, R, k):
    v = calls(d + '110' * m + X + R, k).rstrip('0')
    for d2 in ['', '0', '10']:
        L = len(d) + 3 * m + len(X) - len(d2)
        if gears(v[:L]):
            for j in range(4 * k + 4):
                if (v[:L] + calls(d2 + R, j)).rstrip('0') == v: return d2
    return None

def check_runs(r, n=1500):
    want = {'100': '0', '1010': '10', '010': ''}; bad = 0
    for _ in range(n):
        d = r.choice(['10', '0', '1']); m = r.randint(1, 7); X = r.choice(list(want)); k = r.randint(2, 40)
        if fit_run(d, m, X, row(r), k) != want[X]: bad += 1
    return bad, n

if __name__ == '__main__':
    r = random.Random(1)
    print('table: %d mismatches (9 rules x 8 rows x k = 1..69)' % check_table(r))
    print('b runs: %d of %d cases off the rule' % check_runs(r))
