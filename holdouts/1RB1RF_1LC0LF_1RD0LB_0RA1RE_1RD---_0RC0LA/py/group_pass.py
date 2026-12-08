"""The group pass of 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA (the Python twin of `pass` in lean/Pass.lean),
checked against the run.

Read the tape at every B-right moment (state B on the blank cell right of the tape) in groups p.q = (01)^p (11)^q,
the last group being the end e.0 = (01)^e.  One pass:
  * the carry runs left over every group with p >= 1, q >= 2, q mod 3 != 1;
  * it stops at the first group p.q with p >= 2, q mod 3 = 1, or at the blank left of the tape;
  * passed groups are restored as 2.(p+1) 2.1^(q/3-1) (q = 0 mod 3) or 2.p 2.1^(q/3) (q = 2 mod 3);
  * a stop at p.(3k+1), k >= 1, leaves (p+1).3 2.1^(k-1); a stop at p.1 (or at the blank, as p = 0) merges with
    the first restored group 2.x on its right into (p+1).(x+2);
  * the end 1.0 becomes 3.0, an end e.0 with e >= 2 becomes 2.(e-1) 1.0 (or merges, as above).
The pass is undefined (an *overflow*) when the carry reaches a leftmost group 1.q with q = 1 mod 3.

usage: gcc -O2 -o /tmp/tmrun tools/c/tmrun.c
       python3 group_pass.py [STEPS] [MACHINE STATE]   (default 3e8; the sister: 1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC D)
"""
import re
import subprocess
import sys

M = '1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA'


def cells_of(line):
    cells = []
    for tok in line.split()[1:]:
        mm = re.fullmatch(r'(?:([A-F])>)?([01])(?:\^(\d+))?', tok)
        if mm.group(1):
            break
        cells.append(mm.group(2) * int(mm.group(3) or 1))
    return ''.join(cells)


def groups(cells):
    """Groups p.q of a cell word, reading order, aligned to its right end; None if it is not a group word."""
    cells = cells.lstrip('0')
    if len(cells) % 2:
        cells = '0' + cells
    syms = [cells[i:i + 2] for i in range(0, len(cells), 2)]
    out, i = [], 0
    while i < len(syms):
        p = q = 0
        while i < len(syms) and syms[i] == '01':
            p += 1; i += 1
        while i < len(syms) and syms[i] == '11':
            q += 1; i += 1
        if p == q == 0:
            return None
        out.append((p, q))
    return out


def restored(p, q):
    if q % 3 == 0:
        return [(2, p + 1)] + [(2, 1)] * (q // 3 - 1)
    return [(2, p)] + [(2, 1)] * (q // 3)


def pass_model(gs):
    """gs: groups in reading order, the last one the end.  Returns (new groups, kind) or (None, reason)."""
    end, body = gs[-1], gs[:-1]
    if end == (1, 0):
        newend = [(3, 0)]
    elif end[1] == 0 and end[0] >= 2:
        newend = [(2, end[0] - 1), (1, 0)]
    else:
        return None, 'end %s' % (end,)
    out, i = [], len(body) - 1
    while True:
        if i < 0:
            P = 0  # the blank left of the tape turns like a group 0.1
            break
        P, Q = body[i]
        if P >= 1 and Q >= 2 and Q % 3 != 1:
            out = restored(P, Q) + out
            i -= 1
            continue
        if P >= 2 and Q % 3 == 1 and Q >= 4:
            return body[:i] + [(P + 1, 3)] + [(2, 1)] * ((Q - 4) // 3) + out + newend, 'C-turn'
        if P >= 2 and Q == 1:
            break
        return None, ('overflow' if P == 1 and Q % 3 == 1 and i == 0 else 'stuck at %d.%d' % (P, Q))
    if out:
        x = out[0]
        return body[:max(i, 0)] + [(P + 1, x[1] + 2)] + out[1:] + newend, 'E-turn'
    x = newend[0]
    return body[:max(i, 0)] + [(P + 1, 2 if x == (3, 0) else x[1] + 2)] + [(1, 0)], 'E-turn at the end'


def fmt(gs):
    r, n = [], 0
    for g in gs:
        if g == (2, 2):
            n += 1
            continue
        if n:
            r.append('W%d' % n)
            n = 0
        r.append('%d.%d' % g)
    if n:
        r.append('W%d' % n)
    return ' '.join(r)


def main():
    steps = sys.argv[1] if len(sys.argv) > 1 else '300000000'
    mach, st = (sys.argv[2], sys.argv[3]) if len(sys.argv) > 3 else (M, 'B')
    p = subprocess.Popen(['/tmp/tmrun', mach, str(int(float(steps))), 'at', st, 'R', '1000000000'],
                         stdout=subprocess.PIPE, text=True)
    prev, ok, bad, kinds = None, 0, [], {}
    for line in p.stdout:
        if not line[:1].isdigit():
            continue
        n, g = int(line.split()[0]), groups(cells_of(line))
        if prev is not None and prev[1] is not None:
            pred, why = pass_model(prev[1])
            if pred == g:
                ok += 1
                kinds[why] = kinds.get(why, 0) + 1
            else:
                bad.append((prev[0], n, why))
        prev = (n, g)
    print('passes following the group pass:', ok, kinds, ' others:', len(bad))
    for s0, s1, why in bad:
        print('  step %d -> %d: %s' % (s0, s1, why))


if __name__ == '__main__':
    main()
