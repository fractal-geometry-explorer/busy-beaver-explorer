"""The pass rules of 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA, checked against the run.

Read the tape at every moment the head, in state B, stands on the blank cell just right of the tape, in two-cell
symbols P = 01, Q = 11 aligned to the right end, grouped as P^p Q^q (written p.q).  Runs of W = 2.2 are written
W<n> and every two neighbouring groups that are not W get an explicit W0 between them.  The digits are
a = 2.5, b = 2.1, c = 3.4, d = 4.3, the wall w = 2.3, the end 1.0 or 3.0.

One pass (one such moment to the next) is a carry that starts at the end and runs left:
  * the end alternates 1.0 -> 3.0 -> 1.0;
  * a digit steps a -> b -> c -> d -> a; the carry goes on after d -> a and a -> b and stops after b -> c, c -> d;
  * walls 2.3 let the carry through unchanged;
  * fuse: a b followed by W0 2.3 becomes the single group 3.5 (the carry stops);
  * unfuse: 3.5 becomes 2.3 W0 b and the carry goes on (the wall has moved one digit to the left);
  * a run between X and Y loses one copy when X steps b -> c, and gains one when Y steps a -> b or Y is the end
    going 3.0 -> 1.0 (so a run to the left of a wall is a countdown timer; when it is 0, the next b -> c is a fuse).
Everything else is reported as an exception: the start of the run, and the carries that reach the left part
(groups 2.4, 3.3, 3.6, 3.7, 2.6, 2.7 and the left end 1.3 / 1.4).

usage: gcc -O2 -o /tmp/tmrun tools/c/tmrun.c
       python3 holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py/pass_rules.py [STEPS]   (default 3e8)
"""
import re
import subprocess
import sys

M = '1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA'
STEP = {'a': 'b', 'b': 'c', 'c': 'd', 'd': 'a'}
NAME = {(2, 5): 'a', (2, 1): 'b', (3, 4): 'c', (4, 3): 'd'}


def tokens(line):
    cells = []
    for tok in line.split()[1:]:
        m = re.fullmatch(r'(?:([A-F])>)?([01])(?:\^(\d+))?', tok)
        if m.group(1):
            break
        cells.append(m.group(2) * int(m.group(3) or 1))
    cells = ''.join(cells).lstrip('0')
    if len(cells) % 2:
        cells = '0' + cells
    syms = [cells[i:i + 2] for i in range(0, len(cells), 2)]
    groups, i = [], 0
    while i < len(syms):
        p = q = 0
        while i < len(syms) and syms[i] == '01':
            p += 1; i += 1
        while i < len(syms) and syms[i] == '11':
            q += 1; i += 1
        if p == q == 0:
            groups.append(syms[i]); i += 1
        else:
            groups.append((p, q))
    out = []
    for g in groups:
        if g == (2, 2):
            if out and out[-1][0] == 'W':
                out[-1] = 'W%d' % (int(out[-1][1:]) + 1)
            else:
                out.append('W1')
            continue
        t = NAME.get(g, g if isinstance(g, str) else '%d.%d' % g)
        if out and out[-1][0] != 'W':
            out.append('W0')
        out.append(t)
    return out


def predict(x):
    end = x[-1]
    if end not in ('1.0', '3.0'):
        return None
    toks = list(x[:-1]); new = list(toks); act = {}
    i, carry = len(toks) - 1, True
    while i >= 0 and carry:
        t = toks[i]
        if t[0] == 'W' or t == '2.3':
            i -= 1; continue
        if t == 'b' and i + 2 < len(toks) and toks[i + 1] == 'W0' and toks[i + 2] == '2.3':
            new[i] = '3.5'; new[i + 1] = new[i + 2] = None; carry = False; break
        if t in STEP:
            new[i] = STEP[t]; act[i] = t + '>' + STEP[t]; carry = t in 'da'; i -= 1; continue
        if t == '3.5':
            new[i] = '2.3 W0 b'; i -= 1; continue
        return None
    if carry:
        return None
    out = []
    for i, t in enumerate(toks):
        if new[i] is None:
            continue
        if t[0] == 'W':
            n = int(t[1:]) - (act.get(i - 1) == 'b>c') + (act.get(i + 1) == 'a>b' or (i + 1 == len(toks) and end == '3.0'))
            if n < 0:
                return None
            out.append('W%d' % n)
        else:
            out += new[i].split()
    return out + ['3.0' if end == '1.0' else '1.0']


def main():
    steps = int(float(sys.argv[1])) if len(sys.argv) > 1 else 3 * 10 ** 8
    p = subprocess.Popen(['/tmp/tmrun', M, str(steps), 'at', 'B', 'R', '1000000000'], stdout=subprocess.PIPE, text=True)
    prev, ok, exc = None, 0, []
    for line in p.stdout:
        if not line[:1].isdigit():
            continue
        cur = (int(line.split()[0]), tokens(line))
        if prev:
            if predict(prev[1]) == cur[1]:
                ok += 1
            else:
                exc.append((prev, cur))
        prev = cur
    print('passes following the rules:', ok, ' exceptions:', len(exc))
    for (s0, x), (s1, y) in exc:
        i = 0
        while i < min(len(x), len(y)) and x[i] == y[i]:
            i += 1
        print(' step %d: ...%s  ->  ...%s' % (s0, ' '.join(x[max(0, i - 2):i + 10]), ' '.join(y[max(0, i - 2):i + 10])))


if __name__ == '__main__':
    main()
