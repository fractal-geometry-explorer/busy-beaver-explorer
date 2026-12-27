"""Tapes on which the block falls four and five rounds in a row, and the search that found them.

  python3 falls.py check            the two tapes, run on the machine itself (1 s)
  python3 falls.py left             the left end: what comes back from `111` (instant)
  python3 falls.py answers          the closed list of answers (below)
  python3 falls.py targets LOSS N   targets for fallsearch.cpp: automaton, then N abstract falls of LOSS words

Answers.  Cut the tape between two pairs left of the head.  The part left of the cut is only ever entered in state D or
B, and always answers by sending the head back in state E or B.  So all that matters of it is its list of answers.  One
more pair in front of the cut is a small transducer (`cell`): its calls to the left and its answers to the right.
`answers` finds a set of answer histories (the last 4 visits with their answers) that is closed under adding a pair, for
tapes of every length, and in which no halt occurs.  `targets` refines that automaton by 6 pairs, follows the block over
several rounds against every answer it allows, and prints the lists of visits and answers on which the block falls by
LOSS words.  fallsearch.cpp then looks for a real tape with one of these lists, one pair at a time from the right."""
import sys, os, re, heapq, time
import itertools
sys.setrecursionlimit(10000)
TM = "1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC".split('_')
FALL4 = '000000100011000100010001100010001000110000010100000010100011001'
FALL5 = ('0000101001010001000000100010010100010101010000001010000100001000101000110000110000001000100010101000010000011000'
         '010100010000010001001010010001010100101000011000000000001000111000100101')
D, B = 0, 1

def blocks(region, k, rounds):
    """Run the machine from `region (0011)^k E> blank`; the number of block words at each round end, and how it ended."""
    cells = [c for ch in region + '0011' * k for c in ((0, 1) if ch == '0' else (1, 1))]
    end = len(cells); tape = bytearray(cells + [0] * (4 * rounds + 40)); pos, s, n = end, 4, 0
    word = bytes([0, 1, 0, 1, 1, 1, 1, 1])
    def count():
        j, p = 0, end
        while p >= 8 and tape[p - 8:p] == word: p -= 8; j += 1
        return j
    out = [count()]
    while len(out) <= rounds:
        a = TM[s][3 * tape[pos]:3 * tape[pos] + 3]
        if a == '---': return out, 'halts after %d steps' % n
        tape[pos] = int(a[0]); pos += 1 if a[1] == 'R' else -1; s = 'ABCDEF'.index(a[2]); n += 1
        if pos < 0: return out, 'reaches the left end of the region'
        if s == 4 and pos == end + 4: end = pos; out.append(count())
    return out, '%d steps' % n

def left_end(w, x):
    """The head enters the pairs `w` (blank to their left) from the right in state x; how it comes back."""
    t = [c for ch in w for c in ((0, 1) if ch == '0' else (1, 1))]; p, s, n = len(t) - 1, 'ABCDEF'.index(x), 0
    while p < len(t):
        if p < 0: t = [0, 0] + t; p += 2
        a = TM[s][3 * t[p]:3 * t[p] + 3]; t[p] = int(a[0]); p += 1 if a[1] == 'R' else -1; s = 'ABCDEF'.index(a[2]); n += 1
    name = {(0, 1): '0', (1, 1): '1', (1, 0): 'a', (0, 0): 'b'}
    return 'ABCDEF'[s], ''.join(name[t[i], t[i + 1]] for i in range(0, len(t), 2)).lstrip('b'), n

def cell(calls, q, c, x):
    """One pair c with the left side in q, visited in state x: all (answer, q', c').  calls(q, y) gives (answer, q')."""
    if c == 0: yield x, q, 1; return
    def zero(q):
        for r, p in calls(q, D): yield (0, p, 1) if r == 0 else ('halt', p, 1)
    def bb(q):
        for r, p in calls(q, D):
            if r == 0: yield 1, p, 1
            else: yield from zero(p)
    def a(q, y):
        for r, p in calls(q, y):
            if r == 0: yield 0, p, 0
            else: yield from bb(p)
    if x == D:
        for r, p in calls(q, D):
            if r == 0: yield from a(p, B)
            else: yield from zero(p)
    else: yield from a(q, D)

def histories(m):
    """The least set of histories (last m - 1 letters, letter = 2 * visit + answer) closed under adding a pair."""
    nxt = {}
    def step(h, l): return (h + (l,))[-(m - 1):]
    def calls(q, y): return [(r, step(q, 2 * y + r)) for r in (0, 1) if 2 * y + r in nxt.get(q, ())]
    while True:
        seen = {((), 0, ()), ((), 1, ())}; st = list(seen); add = set()
        while st:
            q, c, h = st.pop()
            for x in (D, B):
                for r, p, d in cell(calls, q, c, x):
                    if r == 'halt': return None
                    if 2 * x + r not in nxt.get(h, ()): add.add((h, 2 * x + r))
                    s = (p, d, step(h, 2 * x + r))
                    if s not in seen: seen.add(s); st.append(s)
        if not add: break
        for h, l in add: nxt.setdefault(h, set()).add(l)
    idx, order, tab = {(): 0}, [()], []
    for h in order:
        row = [-1] * 4
        for l in sorted(nxt.get(h, ())):
            g = step(h, l)
            if g not in idx: idx[g] = len(order); order.append(g)
            row[l] = idx[g]
        tab.append(row)
    return len(nxt), minimal(tab)

def minimal(tab):
    cl, k = [0] * len(tab), 1
    while True:
        sig = {}; cl = [sig.setdefault((cl[i],) + tuple(cl[j] if j >= 0 else -1 for j in tab[i]), len(sig)) for i in range(len(tab))]
        if len(sig) == k: break
        k = len(sig)
    rep = {}
    for i, c in enumerate(cl): rep.setdefault(c, i)
    num, order, out = {cl[0]: 0}, [cl[0]], []
    for c in order:
        row = []
        for t in tab[rep[c]]:
            if t < 0: row.append(-1); continue
            if cl[t] not in num: num[cl[t]] = len(order); order.append(cl[t])
            row.append(num[cl[t]])
        out.append(tuple(row))
    return out

def refine(T):
    """The answers of one more pair (either digit) in front of a left side that answers as T."""
    def calls(q, y): return [(r, T[q][2 * y + r]) for r in (0, 1) if T[q][2 * y + r] >= 0]
    s0 = frozenset({(0, 0), (0, 1)}); idx, order, tab = {s0: 0}, [s0], []
    for S in order:
        row = [-1] * 4
        for x in (D, B):
            o = (set(), set())
            for q, c in S:
                for r, p, d in cell(calls, q, c, x): o[r].add((p, d))
            for r in (0, 1):
                if o[r]:
                    f = frozenset(o[r])
                    if f not in idx: idx[f] = len(order); order.append(f)
                    row[2 * x + r] = idx[f]
        tab.append(row)
    return minimal(tab)

def rounds(T, q, u, most):
    """One round from `(left side in state q) u | block`: all (q', u', change of the block, letters), at most `most` letters."""
    st = [(q, u, (), 0, 'D', ())]
    while st:
        q, L, W, j, s, tr = st.pop()
        if len(tr) > most: continue
        if s in ('D', 'BL'):
            x = D if s == 'D' else B
            if not L:
                for r in (0, 1):
                    if T[q][2 * x + r] >= 0: st.append((T[q][2 * x + r], (), W, j, 'EB'[r], tr + (2 * x + r,)))
            elif L[-1] == 1: st.append((q, L[:-1], W + ((1,) if x == D else (2,)), j, 'D', tr))
            else: st.append((q, L[:-1] + (1,), W, j, 'EB'[x], tr))
            continue
        if not W:
            if s == 'B' and len(L) >= 3 and L[-3:] == (0, 0, 1):      # the way back through the whole block
                v, t = L[:-3] + (1,), 0
                while v[-4:] == (0, 0, 1, 1): v, t = v[:-4], t + 1
                yield q, v, t + 1 - j, tr; continue
            if s == 'B' and L == (0, 0, 1)[3 - len(L):]: continue     # would need pairs of the unknown part
            W, j = (3, 2, 2, 1), j + 1
        y, R = W[-1], W[:-1]
        if s == 'E':
            if y == 1: st.append((q, L, R + (2,), j, 'BL', tr))
            else: st.append((q, L + ((0,) if y == 2 else (1,)), R, j, 'B' if y == 3 else 'E', tr))
        elif y: st.append((q, L, R + ((3,) if y == 2 else (0,)), j, 'D', tr))

def targets(loss, count, seconds=100):
    T = histories(5)[1]
    for _ in range(6): T = refine(T)
    print(len(T))
    for r in T: print(*r)
    heap, got, t0 = [(0, 0, 0, (), ())], 0, time.time()
    while heap and got < count and time.time() - t0 < seconds:
        _, nl, q, u, tr = heapq.heappop(heap)
        if -nl >= loss: got += 1; print(''.join(map(str, tr))); continue
        for q2, v, dk, t in rounds(T, q, u, 60):
            if -nl - dk > 0: heapq.heappush(heap, (len(tr + t) + 14 * (nl + dk), nl + dk, q2, v, tr + t))

if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'check'
    if cmd == 'check':
        for w in (FALL4, FALL5):
            for k in (20, 4, 3): print(len(w), 'pairs, block', k, *blocks(w, k, 9))
        print('111 +', len(FALL5), 'pairs, block 4', *blocks('111' + FALL5, 4, 9))
    elif cmd == 'left':
        for w in ('1111', '111', '1110'):
            for x in 'DB': print(w, '<' + x, '->', '%s %s> (%d steps)' % (lambda r: (r[1], r[0], r[2]))(left_end(w, x)))
    elif cmd == 'answers':
        for m in range(2, 9):
            r = histories(m); print('last', m - 1, 'visits:', 'a halt is allowed' if r is None else 'closed, no halt, %d histories, %d states' % (r[0], len(r[1])))
    else: targets(int(sys.argv[2]), int(sys.argv[3]))
