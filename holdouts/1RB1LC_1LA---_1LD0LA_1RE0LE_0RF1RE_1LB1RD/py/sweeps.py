"""The run of 1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD as a sequence of sweeps (rules proved in ../lean/Sweeps.lean).

usage: python3 sweeps.py check [EVENTS]      compare the sweep simulator with the machine, turn by turn (default 3000)
       python3 sweeps.py walk N               the walk of the first N phase ends, as excursions into the left tape

Every move of the machine belongs to one of two sweeps.  Positions are cells, s[i] the cell at i.

  Left sweep, state C at cell i, moving left (the tape is read right to left, in chunks):
    s[i] = 1                 (s[i-1], s[i]) := (1, not s[i-1]); i -= 2       b 1  -> 1 ~b       (c_11, c_01)
    s[i-3..i] = 1 0 1 0      := 1 1 1 1; i -= 4                                1010 -> 1111       (c_1010)
    s[i-3..i] = 0 0 1 0      halt                                                                  (c_halt)
    s[i-2..i] = 1 1 0        := 1 0 1; right sweep from i-1         turn 'a'                      (c_110)
    s[i-1..i] = 0 0          := 1 1;   right sweep from i           turn 'b' (left end of tape)   (c_00)
  Right sweep, state E at cell i, moving right:
    s[i] = 1                 i += 1                                                                (e_1)
    s[i..j] = 0 1^k 0, k odd := 0 (10)^((k-1)/2) 1 1; i = j + 1                                    (e_odd)
    k even, k >= 2           := 0 (10)^((k-2)/2) 1 1 1; left sweep from j-3   turn 'e'             (e_even)
    k = 0                    := 1 1 at i, i+1; left sweep from i-2           turn 'e0' (right end)  (e_00)

A left sweep keeps the parity of its position (its chunks have even length).  It stops at the first word 1^k 0
with k >= 2 whose 0 has that parity (a "stopper"); the other words are crossed.  The only way to halt is the pattern
0 0 1 C>0, which needs two zeros side by side left of the head: the tape never has them except at its two ends
(no rule writes them), so the machine can halt only when a left sweep reaches the left end of the tape with the
leftmost word 1 0 and the wrong parity.  The left end is (111110)^n, which the parity that would halt cannot even
enter (its first word is a stopper for it).
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tsim import TRun, parse  # noqa: E402

M = "1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD"
T = parse(M)


class Tape:
    def __init__(self, n=1 << 16):
        self.t = bytearray(n)
        self.off = n // 2

    def __getitem__(self, i):
        return self.t[i + self.off]

    def __setitem__(self, i, v):
        self.t[i + self.off] = v


def sweep(t, mode, i, on_turn=None, max_turns=None):
    """Run the sweep rules from state `mode` ('C' or 'E') at cell i.  Calls on_turn(kind, mode, i) after each turn;
    stops when it returns True or after max_turns turns.  Returns ('HALT', i) or ('STOP', mode, i)."""
    turns = 0
    while True:
        if mode == 'C':
            if t[i] == 1:
                b = t[i - 1]
                t[i - 1] = 1
                t[i] = 1 - b
                i -= 2
                continue
            if t[i - 1] == 1 and t[i - 2] == 0:
                if t[i - 3] == 1:
                    t[i - 3] = t[i - 2] = t[i - 1] = t[i] = 1
                    i -= 4
                    continue
                return ('HALT', i)
            if t[i - 1] == 1:
                t[i - 1] = 0
                t[i] = 1
                mode, i, kind = 'E', i - 1, 'a'
            else:
                t[i - 1] = 1
                t[i] = 1
                mode, kind = 'E', 'b'
        else:
            if t[i] == 1:
                i += 1
                continue
            j = i + 1
            while t[j] == 1:
                j += 1
            k = j - i - 1
            if k % 2:
                for x in range(i + 1, j + 1):
                    t[x] = 1 if (x - i - 1) % 2 == 0 or x >= j - 1 else 0
                i = j + 1
                continue
            if k == 0:
                assert t[i - 1] == 1   # a right sweep always has a 1 just behind it (see Good in Sweeps.lean)
                t[i] = 1
                t[i + 1] = 1
                mode, i, kind = 'C', i - 2, 'e0'
            else:
                for x in range(i + 1, j + 1):
                    t[x] = 1 if (x - i - 1) % 2 == 0 or x >= j - 2 else 0
                mode, i, kind = 'C', j - 3, 'e'
        turns += 1
        if on_turn and on_turn(kind, mode, i):
            return ('STOP', mode, i)
        if max_turns is not None and turns >= max_turns:
            return ('STOP', mode, i)


def check(n_turns):
    """Run the machine and the sweep rules side by side from blank tape; every turn of the sweep simulator must be a
    configuration of the machine (same state, head and tape)."""
    tm = Tape(1 << 18)
    p, q = 0, 0
    while q not in (2, 4):          # A0 -> 1RB, B0 -> 1LA, A1 -> 1LC: state C after 3 steps
        tm[p], mv, q = T[q][tm[p]]
        p += mv
    mac = Tape(1 << 18)
    mac.t[:] = tm.t
    turns = []
    sweep(mac, 'C', p, on_turn=lambda kind, mode, i: turns.append((mode, i, bytes(mac.t))) and False,
          max_turns=n_turns)
    k = steps = 0
    while k < len(turns):
        mode, i, snap = turns[k]
        tr = T[q][tm[p]]
        if tr is None:
            raise AssertionError("machine halted")
        tm[p], mv, q = tr
        p += mv
        steps += 1
        if p == i and q == (2 if mode == 'C' else 4) and bytes(tm.t) == snap:
            k += 1
    print(f"{len(turns)} turns of the sweep rules = {steps} machine steps, all matched")


PAT = re.compile(r'^(.*)10(1{7,})0((?:10)+)11111$')


def phase_starts(n):
    """The tape left of the block at the first n phase starts with even Q (as phase_ends.py)."""
    r = TRun(M)
    hi = 0
    found = 0
    while found < n:
        r.step()
        p = r.pos if r.d == 1 else r.pos - 1
        if p <= hi:
            continue
        hi = p
        L = r.L
        if (len(L) >= 5 and L[-1] == [(1,), 5] and L[-2][0] == (1, 0) and L[-3] == [(0,), 1] and L[-4][0] == (1,)
                and L[-4][1] >= 7 and L[-5][0] == (1, 0)):
            P, Q = L[-4][1], L[-2][1]
            if Q % 2:
                continue
            found += 1
            yield found, P, Q, ''.join(''.join(map(str, w)) * c for w, c in L[:-4])
            k = (P - 5) // 2
            L[-4][1] = P - 2 * k
            L[-2][1] = Q + 2 * k
            hi += 2 * k
            r.pos += 2 * k


def walk(left, Q):
    """One phase end, from  left 1^5 0 (10)^Q 1^5 E> 0^inf  (the end of the rounds) to the next phase start
    left' 10 1^P' 0 (10)^Q' 1^5 E> 0^inf with Q' even.  Returns (P', turns, left'); positions are relative to the end
    of `left` (negative: inside the left tape)."""
    tape = left + '11111' + '0' + '10' * Q + '11111'
    t = Tape(1 << max(16, (4 * len(tape)).bit_length() + 1))
    base = len(left)
    for i, c in enumerate(tape):
        t[i - base] = int(c)
    state = {'lo': -base, 'res': None}
    turns = []

    def on_turn(kind, mode, i):
        turns.append((kind, i))
        state['lo'] = min(state['lo'], i - 1)
        if kind == 'e0':
            s = ''.join(str(t[x]) for x in range(state['lo'] - 2, i + 2)).lstrip('0')
            m = PAT.match(s)
            if m and (len(m.group(3)) // 2) % 2 == 0:
                state['res'] = (len(m.group(2)), m.group(1))
                return True
        return False

    r = sweep(t, 'E', len(tape) - base, on_turn)
    if r[0] == 'HALT':
        return ('HALT', turns, None)
    turns.pop()
    return (state['res'][0], turns, state['res'][1])


def describe(turns):
    """Compress a phase end's turns: the four fixed round trips that use up the word 1^5 0 next to the block, then the
    excursions into the left tape (each: the depth of the left sweep's stop, 'edge' if it reached the left end)."""
    exc = []
    for kind, i in turns:
        if kind == 'a' and i < 0:
            exc.append(str(-i))
        elif kind == 'b':
            exc.append('edge')
    return exc


def main():
    if sys.argv[1] == 'check':
        check(int(sys.argv[2]) if len(sys.argv) > 2 else 3000)
        return
    n = int(sys.argv[2])
    for ph, P, Q, left in phase_starts(n):
        res, turns, _ = walk(left, Q + P - 5)
        exc = describe(turns)
        kind = 'long' if 'edge' in exc else 'short'
        print(f"phase {ph}: P = {P} -> P' = {res}, {kind} end, {len(turns)} turns, left sweeps stopped at depth "
              f"{' '.join(exc) if exc else '-'}", flush=True)


if __name__ == '__main__':
    main()
