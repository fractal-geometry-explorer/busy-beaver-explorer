"""Counter epochs of 1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF: two automata with exits; writes lean/Epochs.lean.

usage: python3 py/epochs.py [STEPS]      (default 200000000; about a minute)

Like py/oddruns.py, with two changes that make the set fit every counter epoch, not only the first one:
  left:  a run of Z = 16 or more 0s is a blank stretch, and what lies beyond it does not matter (the automaton
         goes back to its blank state); runs of 0s below 16 are counted exactly;
  right: the last block may be any even length of 4 or more (it grows by 6 at each top-level overflow: 4, 10, 16).
Exits: on the right, the head near the last block (as before); on the left, a run of 15 0s among the three runs
nearest the head, or a left half tape that is not of the form (the head has come to a blank stretch).
Also written: a small automaton for the round-start shape of the right half tape (odd blocks with single 0s, then
an even last block of 4 or more) and the product of it with the right automaton, so that Lean can check that
every round start of that shape is in the set.
"""

import sys
from collections import deque
K, T, EN = 3, 6, 10
Z = 16   # a run of Z or more 0s on the left is a blank stretch: what lies beyond it does not matter

def inc(c, zero=False):
    if zero:
        return c + 1        # exact; the caller collapses at Z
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
    if q == 'BAD': q = ('BAD', 0)
    if not right and q[0] == 'BAD':
        if b == 1: return ('BAD', 0)
        return ((), ('B',)) if q[1] + 1 >= Z else ('BAD', q[1] + 1)
    if right and q[0] == 'BAD': return q
    if right and q[0] == 'READ':
        j = q[1]
        if b == 1:
            return ('READ', j + 1 if j < 5 else (4 if j == 5 else 5))   # 4 = even >= 4, 5 = odd >= 5
        if j == 0: return q
        if j == 4: return push(((), ('E',)), 0, right)
        # not an even last block of 4 or more: the tape is b, 1^j, blank
        st = ((), ('B',))
        for x in [1] * j + [b]:
            st = push(st, x, right)
        return st
    toks, tail = q
    toks = list(toks)
    if not right and b == 0 and toks and toks[0][0] == 0 and toks[0][1] + 1 >= Z:
        return ((), ('B',))
    if toks and toks[0][0] == b:
        toks[0] = (b, inc(toks[0][1], zero=(not right and b == 0)))
    elif not toks and tail == ('B',) and b == 0:
        return q
    elif not toks and tail == ('E',) and b == 1:
        return 'BAD'      # would join the last block: not of the form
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
    exitR = [q != 'BAD' and q[0] != 'BAD' and (q[0] == 'READ' or q[1] == ('E',)) for q in SR]
    W = 15
    exitL = [q == 'BAD' or q[0] == 'BAD' or any(t[0] == 0 and t[1] >= W for t in q[0]) for q in SL]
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
        if exitR[qr] or exitL[ql]: nexit += 1; continue
        t = MT[s, h]
        if t is None: bad.append(('HALT', c)); continue
        w, d, s2 = t
        if d == 1:
            nl = TL[ql][w]; succ = [(s2, b, nl, q2) for (q2, b) in PR[qr]]
        else:
            nr = TR[qr][w]; succ = [(s2, b, q2, nr) for (q2, b) in PL[ql]]
        for x in succ:
            if SR[x[3]] == 'BAD': bad.append(('BAD', c, x)); continue
            if (SL[x[2]] == 'BAD' or SL[x[2]][0] == 'BAD') and d == 1: bad.append(('BADL', c, x)); continue
            if x not in seen: seen.add(x); todo.append(x)
    print('set', len(seen), 'exits', nexit, 'failures', len(bad))
    for f in bad[:5]: print(f)
    assert not bad
    write_lean(n, TL, TR, exitL, exitR)


# the round-start shape of a right half tape, read from the far end: 0 blank, 1-3 ones of the last block, 4 even >= 4,
# 5 odd >= 5, 6 a single 0 after a valid part, 7 odd ones of a block (accepting), 8 even ones of a block, 9 dead
SHAPE = [(0, 1), (9, 2), (9, 3), (9, 4), (6, 5), (9, 4), (9, 7), (6, 8), (9, 7), (9, 9)]


def blocks_tables(TR, exitR):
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


def product(TR):
    P = {(0, 0)}; todo = [(0, 0)]
    while todo:
        a, b = todo.pop()
        for x in (0, 1):
            m = (TR[a][x], SHAPE[b][x])
            if m not in P: P.add(m); todo.append(m)
    return sorted(P)


def write_lean(N, TL, TR, exitL, exitR):
    import os
    first, nb = blocks_tables(TR, exitR)
    P = product(TR)
    f = dict(
        N=N, NL=len(TL), NR=len(TR), NP=len(P),
        TLs=' '.join('%d %d' % tuple(r) for r in TL), TRs=' '.join('%d %d' % tuple(r) for r in TR),
        EXL=''.join('1' if e else '0' for e in exitL), EXR=''.join('1' if e else '0' for e in exitR),
        FIRST=''.join(map(str, first)), NB=' '.join(map(str, nb)),
        SH=' '.join('%d %d' % r for r in SHAPE), PS=' '.join('%d %d' % p for p in P))
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../lean/Epochs.lean')
    with open(out, 'w') as fh:
        fh.write(TEMPLATE.format(**f))
    print('wrote', out)


TEMPLATE = 'import Machine\nimport TM.DfaPairExit\n\n/-!\n# Counter epochs: two automata with exits\n\nThe automata of `OddRuns.lean`, made to fit every counter epoch.  Each half tape is read from its far end toward the\nhead and abstracted by its three runs nearest the head (1s: lengths below 6 exact, longer by parity; 0s on the left:\nexact below 16) and what lies beyond them:\n\n* left half tape ({NL} states): odd runs, then blank, where a run of 16 or more 0s counts as blank (a blank\n  stretch: what lies beyond it does not matter);\n* right half tape ({NR} states): odd blocks of 1s separated by single 0s, then a last block of an even length of 4 or\n  more, then blank.\n\nExits: the head near the last block (the right state records it), or a run of 15 0s among the three runs nearest the\nhead on the left, or a left half tape not of the form (the head has come to a blank stretch).  Lean computes the\nset from the configuration after `{N}` steps and checks it (`TM/DfaPairExit.lean`); the `also` test checks that\nevery round start of the shape described by `shapeAuto` is in the set or an exit.  Written by `py/epochs.py`; the\ntheorems are in `EpochsProof.lean`.\n-/\n\nnamespace H130302.Epochs\n\nopen TM TM.DfaPair\n\ndef num : St → Nat\n  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5\n\ndef stOf : Nat → St\n  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F\n\ndef leftAuto : Dfa := Dfa.ofString "{TLs}"\n\ndef rightAuto : Dfa := Dfa.ofString "{TRs}"\n\ndef exitLString : String := "{EXL}"\n\ndef exitRString : String := "{EXR}"\n\ndef exitLTab : Array Bool := exitLString.toList.toArray.map (· == \'1\')\n\ndef exitRTab : Array Bool := exitRString.toList.toArray.map (· == \'1\')\n\ndef exit (_ : St) (_ : Bool) (ql qr : Nat) : Bool := exitLTab.getD ql false || exitRTab.getD qr false\n\n/-! ## Blocks right of the head at a right exit (as in `OddRuns.lean`) -/\n\ndef firstString : String := "{FIRST}"\n\ndef firstTab : Array Nat := firstString.toList.toArray.map (fun c => c.toNat - 48)\n\ndef first (q : Nat) : Nat := firstTab.getD q 2\n\ndef nbString : String := "{NB}"\n\ndef nbTab : Array Nat := (nbString.splitOn " ").toArray.map String.toNat!\n\ndef nb (q : Nat) : Nat := nbTab.getD q 255\n\ndef stepOk (q : Nat) (b : Bool) : Bool :=\n  let r := rightAuto.next q b\n  (first r == 2 || first r == b.toNat) &&\n    (!decide (nb r < 255) ||\n      (decide (nb q < 255) && first q != 2 && decide (nb q + (if b && first q != 1 then 1 else 0) ≤ nb r))) &&\n    (!exitRTab.getD q false || decide (nb q ≤ 2))\n\ndef blocksOk : Bool :=\n  first 0 == 0 && nb 0 == 0 && allBelow (fun q => stepOk q false && stepOk q true) rightAuto.n\n\n/-! ## Round starts -/\n\n/-- The round-start shape of a right half tape, read from the far end: 0 blank; 1, 2, 3 ones of the last block; 4 an\neven number of 4 or more; 5 an odd number of 5 or more; 6 a single 0 after a valid part; 7 an odd number of 1s of a\nblock (the accepting state); 8 an even number; 9 dead. -/\ndef shapeAuto : Dfa := Dfa.ofString "{SH}"\n\ndef pairString : String := "{PS}"\n\n/-- The {NP} pairs of states of `rightAuto` and `shapeAuto` reached by the same half tape. -/\ndef pairs : List (Nat × Nat) :=\n  let xs := (pairString.splitOn " ").map String.toNat!\n  (List.range (xs.length / 2)).map fun i => (xs.getD (2 * i) 0, xs.getD (2 * i + 1) 0)\n\n/-- The pairs are closed under both automata (so every half tape lands in them). -/\ndef pairsOk : Bool :=\n  pairs.contains (0, 0) && pairs.all fun p =>\n    [false, true].all fun b => pairs.contains (rightAuto.next p.1 b, shapeAuto.next p.2 b)\n\n/-- Every round start of the shape (state B on a 0, the left automaton in its blank state) is in the set, or its right half tape is a right exit. -/\ndef starts (mem : St → Bool → Nat → Nat → Bool) : Bool :=\n  pairs.all fun p => p.2 != 7 || mem .B false 0 p.1 || exitRTab.getD p.1 false\n\n/-- From every state, 20 0s bring the left automaton to its blank state. -/\ndef zerosOk : Bool :=\n  leftAuto.next 0 false == 0 && allBelow (fun q => (Nat.repeat (fun x => leftAuto.next x false) 20 q) == 0) leftAuto.n\n\ndef epochTable : ByteArray := tableX trans leftAuto rightAuto [.A, .B, .C, .D, .E, .F] num stOf exit .A {N}\n\ndef epochCert : Bool :=\n  runX trans leftAuto rightAuto [.A, .B, .C, .D, .E, .F] num exit .A {N} starts epochTable\n\nend H130302.Epochs\n'


if __name__ == '__main__':
    main()
