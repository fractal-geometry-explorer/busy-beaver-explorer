#!/usr/bin/env python3
"""Single steps of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC at the far (left) end of its block list.

usage: far_end_steps.py STEPS [TOKENS]

Runs the machine STEPS steps from blank tape, cell by cell, and records every moment of the shape

    left | 1 1 D> 0 1 (001)^g1 1 (001)^g2  0 (001)^e1  0 (001)^e2 ...  0 1 (001)^m

that is not within 100 steps of the previous one and has at most 400 cells on the left.  Consecutive records with
m going down by one are compared.  The left side is written in tokens: e = a run of `1011`, g = a run of `1110`,
c = a run of `110` (runs of at least two), other cells literally.  Records whose left side has more than TOKENS
tokens (default 4) are left out: what remains is the far end, where no ordinary block is left.  For each kind of
change (tokens before, tokens after) it prints the count and three examples: run lengths, g1 g2, and the entries
that differ at the head of the list.

It then checks two laws on every record they apply to:
  run step    left `e^k 1`, then `e^(k-1) 10011011`, then `e^(k-1) 1`: after the two steps g1' = 2, g2' = g1,
              and one entry g2 + 1 is new at the head of the list;
  bare step   left `1011` before and after: g1' = 0, g2' = g1, and one entry g2 + 1 is new.
"""
import collections
import re
import sys

T = {'A': [(1, 1, 'B'), None], 'B': [(0, 1, 'C'), (0, -1, 'F')], 'C': [(1, -1, 'D'), (0, 1, 'E')],
     'D': [(1, 1, 'C'), (0, -1, 'B')], 'E': [(1, 1, 'D'), (1, 1, 'A')], 'F': [(1, -1, 'B'), (0, -1, 'C')]}
SHAPE = re.compile(r'01((?:001)*)1((?:001)*)((?:0(?:001)+)*)01((?:001)*)$')


def records(n):
    size = 400000
    tape = bytearray(size)
    pos = size // 2
    st = 'A'
    lo = hi = pos
    out = []
    last = -1000
    for step in range(n):
        b = tape[pos]
        if st == 'D' and b == 0 and tape[pos + 1] == 1 and tape[pos - 1] == 1 and tape[pos - 2] == 1 \
                and pos - lo <= 400:
            m = SHAPE.match(''.join(map(str, tape[pos:hi + 1])))
            if m:
                if step - last > 100:
                    ents = [len(x) // 3 for x in re.findall(r'0((?:001)+)', m.group(3))]
                    out.append((step, ''.join(map(str, tape[lo:pos])), len(m.group(1)) // 3, len(m.group(2)) // 3,
                                ents, len(m.group(4)) // 3))
                last = step
        tr = T[st][b]
        if tr is None:
            print('HALT at step', step)
            break
        tape[pos] = tr[0]
        pos += tr[1]
        st = tr[2]
        lo = min(lo, pos)
        hi = max(hi, pos)
    return out


def toks(t):
    out = []
    i = 0
    while i < len(t):
        for name, w in (('e', '1011'), ('g', '1110'), ('c', '110')):
            m = re.match('(?:%s)+' % w, t[i:])
            if m and len(m.group(0)) // len(w) >= 2:
                out.append((name, len(m.group(0)) // len(w)))
                i += m.end()
                break
        else:
            if out and out[-1][1] is None:
                out[-1] = (out[-1][0] + t[i], None)
            else:
                out.append((t[i], None))
            i += 1
    return out


def head_diff(ea, eb):
    c = 0
    while c < len(ea) and c < len(eb) and ea[-1 - c] == eb[-1 - c]:
        c += 1
    return ea[:len(ea) - c], eb[:len(eb) - c]


def main():
    n = int(sys.argv[1])
    limit = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    rec = records(n)
    kinds = collections.defaultdict(list)
    run_ok = run_all = bare_ok = bare_all = 0
    for i, (a, b) in enumerate(zip(rec, rec[1:])):
        if b[5] != a[5] - 1:
            continue
        ta, tb = toks(a[1]), toks(b[1])
        sa, sb = [x for x, k in ta], [x for x, k in tb]
        if sa == ['1011'] and sb == ['1011']:
            new = head_diff(a[4], b[4])
            bare_all += 1
            bare_ok += (b[2], b[3]) == (0, a[2]) and new == ([], [a[3] + 1])
        if sa == ['e', '1'] and sb == ['e', '10011011'] and i + 2 < len(rec):
            c = rec[i + 2]
            tc = toks(c[1])
            if c[5] == b[5] - 1 and [x for x, k in tc] == ['e', '1']:
                new = head_diff(a[4], c[4])
                run_all += 1
                run_ok += tc[0][1] == ta[0][1] - 1 and (c[2], c[3]) == (2, a[2]) and new == ([], [a[3] + 1])
        if len(ta) > limit:
            continue
        ha, hb = head_diff(a[4], b[4])
        kinds[(' '.join(sa), ' '.join(sb))].append(([k for x, k in ta if k is not None], a[2], a[3], ha,
                                                    [k for x, k in tb if k is not None], b[2], b[3], hb, a[0]))
    print('records', len(rec), ' kinds of change at the far end', len(kinds), ' in', sum(map(len, kinds.values())),
          'steps')
    for (sa, sb), v in sorted(kinds.items(), key=lambda kv: -len(kv[1])):
        print('%5d  [%s] => [%s]' % (len(v), sa, sb))
        for x in v[:3]:
            print('          runs', x[0], ' g', x[1], x[2], ' head', x[3], ' ->  runs', x[4], ' g', x[5], x[6], ' head',
                  x[7], ' at step', x[8])
    print('run step law holds in', run_ok, 'of', run_all, ' bare step law holds in', bare_ok, 'of', bare_all)


if __name__ == '__main__':
    main()
