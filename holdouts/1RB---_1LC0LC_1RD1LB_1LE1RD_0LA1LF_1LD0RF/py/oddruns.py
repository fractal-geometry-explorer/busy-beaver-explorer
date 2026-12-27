"""Odd runs: two automata with exits for 1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF; writes lean/OddRuns.lean.

usage: python3 py/oddruns.py [STEPS]      (default 200000000; about 30 seconds)

Two deterministic automata (read from the far blank end toward the head) for the odd-run invariant of
1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF, and a check of the closed set with exits, as TM/DfaPairExit.lean computes it.

A half tape is abstracted by its K runs nearest the head (lengths below T exact, longer ones by parity) and a tail:
  left:  odd runs, then blank                                   tail ('O', s) / ('B',)
  right: odd runs of 1s separated by single 0s, then the last block 1^10, then blank   tail ('O', s) / ('E',) / ('B',)
A run that cannot go into the tail (an even run, or a gap of two or more 0s on the right) sends the automaton to BAD.
"""
import sys
from collections import deque
K, T, EN = 3, 6, 10

def inc(c):
    if c == 'o': return 'e'
    if c == 'e': return 'o'
    c += 1
    return c if c < T else ('o' if c % 2 else 'e')

def odd(c): return c == 'o' or (c != 'e' and c % 2 == 1)

def absorb(tok, tail, right):
    """the tail after putting run `tok` in front of it, or None"""
    sy, c = tok
    if right and sy == 0:
        ok = c == 1
    else:
        ok = odd(c)
    if not ok: return None
    first = {'B': 0, 'E': 1}.get(tail[0], tail[1] if tail[0] == 'O' else None)
    if sy == first: return None
    return ('O', sy)

def push(q, b, right):
    if q == 'BAD': return 'BAD'
    if right and q[0] == 'READ':
        j = q[1]
        if j < EN and b == 1:
            return ('READ', j + 1) if j + 1 < EN else ((), ('E',))
        if j == 0 and b == 0: return q
        # leave E: the tape is b, 1^j, blank
        st = ((), ('B',))
        for x in [1] * j + [b]:
            st = push(st, x, right)
        return st
    toks, tail = q
    toks = list(toks)
    if toks and toks[0][0] == b:
        toks[0] = (b, inc(toks[0][1]))
    elif not toks and tail == ('B',) and b == 0:
        return q
    elif not toks and tail == ('E',) and b == 1:
        toks = [(1, inc(EN if EN < T else ('o' if EN % 2 else 'e')))]; tail = ('B',)
    else:
        toks.insert(0, (b, 1))
    while len(toks) > K:
        t2 = absorb(toks[-1], tail, right)
        if t2 is None: return 'BAD'
        toks.pop(); tail = t2
    return (tuple(toks), tail)

def build(right):
    q0 = ('READ', 0) if right else ((), ('B',))
    idx = {q0: 0}; states = [q0]; tab = []
    i = 0
    while i < len(states):
        q = states[i]; row = []
        for b in (0, 1):
            n = push(q, b, right)
            if n not in idx: idx[n] = len(states); states.append(n)
            row.append(idx[n])
        tab.append(row); i += 1
    return states, idx, tab

def cls(tab, cells_near_first):
    q = 0
    for b in reversed(cells_near_first): q = tab[q][b]
    return q

MT = {}
M = '1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF'
for s, w in enumerate(M.split('_')):
    for b in (0, 1):
        t = w[3*b:3*b+3]
        MT[s, b] = None if t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)

def run_to(n):
    N = 1 << 17; t = bytearray(N); p = N // 2; s = 0
    lo = hi = p
    for _ in range(n):
        w, d, s2 = MT[s, t[p]]; t[p] = w; p += d; s = s2
        lo = min(lo, p); hi = max(hi, p)
    left = list(t[lo - 2:p][::-1]); right = list(t[p + 1:hi + 2])
    return s, t[p], left, right

def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 200000000
    SL, IL, TL = build(False); SR, IR, TR = build(True)
    print('left states', len(SL), 'right states', len(SR))
    exitR = [q != 'BAD' and (q[0] == 'READ' or q[1] == ('E',)) for q in SR]
    PL = [[] for _ in SL]; PR = [[] for _ in SR]
    for q, row in enumerate(TL):
        for b in (0, 1): PL[row[b]].append((q, b))
    for q, row in enumerate(TR):
        for b in (0, 1): PR[row[b]].append((q, b))
    s, h, left, right = run_to(n)
    start = (s, h, cls(TL, left), cls(TR, right))
    print('start', 'ABCDEF'[s], h, SL[start[2]], SR[start[3]])
    seen = {start}; todo = [start]; nexit = 0; bad = []
    while todo:
        c = todo.pop(); s, h, ql, qr = c
        if exitR[qr]: nexit += 1; continue
        t = MT[s, h]
        if t is None: bad.append(('HALT', c)); continue
        w, d, s2 = t
        if d == 1:
            nl = TL[ql][w]; succ = [(s2, b, nl, q2) for (q2, b) in PR[qr]]
        else:
            nr = TR[qr][w]; succ = [(s2, b, q2, nr) for (q2, b) in PL[ql]]
        for x in succ:
            if SL[x[2]] == 'BAD' or SR[x[3]] == 'BAD': bad.append(('BAD', c, x)); continue
            if x not in seen: seen.add(x); todo.append(x)
    print('set', len(seen), 'exits', nexit, 'failures', len(bad))
    for f in bad[:5]: print(f)
    assert not bad
    write_lean(n, TL, TR, exitR)


def blocks_tables(TR, exitR):
    """first cell of each right state (2: not known) and a bound on its blocks of 1s (255: none; exits only)"""
    n = len(TR); first = [None] * n; first[0] = 0
    for q in range(n):
        for b in (0, 1):
            r = TR[q][b]
            if r == 0: continue
            first[r] = b if first[r] in (None, b) else 2
    first = [2 if f is None else f for f in first]
    nb = [None] * n; nb[0] = 0
    changed = True
    while changed:
        changed = False
        for q in range(n):
            if nb[q] is None: continue
            for b in (0, 1):
                r = TR[q][b]
                if not exitR[r] and r != 0: continue
                v = nb[q] + (1 if b == 1 and first[q] != 1 else 0)
                if nb[r] is None or v > nb[r]: nb[r] = v; changed = True
    nb = [255 if v is None or (not exitR[q] and q != 0) else v for q, v in enumerate(nb)]
    return first, nb


def write_lean(N, TL, TR, exitR):
    import os
    first, nb = blocks_tables(TR, exitR)
    TLs = ' '.join('%d %d' % tuple(r) for r in TL); TRs = ' '.join('%d %d' % tuple(r) for r in TR)
    EXs = ''.join('1' if e else '0' for e in exitR); FIRST = ''.join(map(str, first)); NB = ' '.join(map(str, nb))
    NL, NR = len(TL), len(TR)
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../lean/OddRuns.lean')
    with open(out, 'w') as f:
        f.write(TEMPLATE.format(**locals()))
    print('wrote', out)


TEMPLATE = 'import Machine\nimport TM.DfaPairExit\n\n/-!\n# Odd runs: two automata with exits\n\nEach half tape is read from its blank far end toward the head and abstracted by its three runs nearest the head (lengths\nbelow 6 exact, longer ones by parity) and what lies beyond them:\n\n* left half tape ({NL} states): odd runs of 0s and 1s, then blank;\n* right half tape ({NR} states): odd blocks of 1s separated by single 0s, then the last block `1^10`, then blank.\n\nA run that cannot be put beyond the three (an even run anywhere, or a gap of two or more 0s on the right) sends an automaton\nto a dead state, which the set never reaches.  The exits are the right states whose half tape is the last block itself or\nat most three runs in front of it: the head is near the right end.  Lean computes the set from the configuration after\n`2 * 10^8` steps and checks it (`TM/DfaPairExit.lean`).  Written by `py/oddruns.py`; the theorem is in `OddRunsProof.lean`.\n-/\n\nnamespace H130302\n\nopen TM TM.DfaPair\n\ndef num : St → Nat\n  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5\n\ndef stOf : Nat → St\n  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F\n\ndef leftAuto : Dfa := Dfa.ofString "{TLs}"\n\ndef rightAuto : Dfa := Dfa.ofString "{TRs}"\n\n/-- The exit states of the right automaton (`1` at their index). -/\ndef exitString : String := "{EXs}"\n\ndef exitTab : Array Bool := exitString.toList.toArray.map (· == \'1\')\n\ndef exit (_ : St) (_ : Bool) (_ : Nat) (qr : Nat) : Bool := exitTab.getD qr false\n\n/-! ## Blocks right of the head at an exit -/\n\n/-- For each right state, the first cell (nearest the head) of its half tapes: `0`, `1`, or `2` for "not known". -/\ndef firstString : String := "{FIRST}"\n\ndef firstTab : Array Nat := firstString.toList.toArray.map (fun c => c.toNat - 48)\n\ndef first (q : Nat) : Nat := firstTab.getD q 2\n\n/-- For each right state, a bound on the number of blocks of 1s in its half tapes; `255` for "no bound". -/\ndef nbString : String := "{NB}"\n\ndef nbTab : Array Nat := (nbString.splitOn " ").toArray.map String.toNat!\n\ndef nb (q : Nat) : Nat := nbTab.getD q 255\n\n/-- One edge of the right automaton agrees with the tables, and an exit has at most two blocks. -/\ndef stepOk (q : Nat) (b : Bool) : Bool :=\n  let r := rightAuto.next q b\n  (first r == 2 || first r == b.toNat) &&\n    (!decide (nb r < 255) ||\n      (decide (nb q < 255) && first q != 2 && decide (nb q + (if b && first q != 1 then 1 else 0) ≤ nb r))) &&\n    (!exitTab.getD q false || decide (nb q ≤ 2))\n\ndef blocksOk : Bool :=\n  first 0 == 0 && nb 0 == 0 && allBelow (fun q => stepOk q false && stepOk q true) rightAuto.n\n\ndef oddTable : ByteArray := tableX trans leftAuto rightAuto [.A, .B, .C, .D, .E, .F] num stOf exit .A {N}\n\ndef oddCert : Bool := runX trans leftAuto rightAuto [.A, .B, .C, .D, .E, .F] num exit .A {N} (fun _ => true) oddTable\n\nend H130302\n'


if __name__ == '__main__':
    main()
