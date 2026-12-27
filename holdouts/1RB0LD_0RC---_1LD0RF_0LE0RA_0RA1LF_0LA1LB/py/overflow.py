#!/usr/bin/env python3
"""From one overflow of the stack counter to the next, with exact step counts.

The odometer law (lean/D1Variants.lean, namespace D1_0RA; py/d1variants.py) reads the tape as a stack of tokens
0 = 0010, 1 = 1010, 2 = 110 right of the head and a stream of bits left of it:

  R (state A on the stream):  0 -> L, the 0 becomes 1 (6 steps)      11 -> 00 (2)        100 -> push 2 (9)
                              1010 -> push 0 (4)      10110 -> push 1, a 0 stays (16)     10111 -> halt
  L (state C on the stack):   top 0 -> top 1, R (4)   top 1 -> pop, put 0010, R (2)       top 2 -> pop, put 010, L (7)
                              empty stack -> put 10, R (8): an OVERFLOW

A 0 on the stream is a call: add one to the stack read as a counter.  Digit 0 becomes 1; digit 1 becomes 0 and passes
one call down; digit 2 stays and passes three calls down.  A call that does not reach the bottom leaves the stack's
shape alone and the stream as it was with the 0 turned into 1, so it is done here by arithmetic on the digits
(`try_call`) in one go, with its exact cost in machine steps.  Only a call that reaches the bottom is run rule by rule.

Reading the stream with the automaton DFA below (the R rules with every call returning at once) gives a sequence of
pushes and calls that no call changes, except an overflow, which puts `10` in front of what is left and so shifts
the reading.  A halt (1011 then 1) can therefore only appear in the reading after an overflow.  A call site is
DANGEROUS when an overflow at that call would shift the rest of the stream into a halt.

usage:  overflow.py check            the accelerated run against the rule-by-rule run and the machine itself
        overflow.py run N            a table of the first N overflows (step, stream length, call sites,
                                     dangerous ones, least stack capacity in bits when one is passed, bits of the
                                     stream consumed before the next overflow)
"""
import sys

M = '1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB'

def try_call(stack):
    """One call on the stack (top last).  Returns its cost in steps after the R 0 rule, or -1 (stack untouched)
    if the call would reach the bottom."""
    k, i, changes, cost = 1, len(stack) - 1, [], 0
    while k:
        if i < 0: return -1
        d = stack[i]
        if d == 2:                       # L2 7, R0 6, R11 2, R0 6, R100 9 for each call; three calls go down
            cost += 30 * k; k *= 3
        else:                            # on 0: L0 4;  on 1: L1 2, R0 6, R1010 4, one call goes down
            s = d + k; n1 = s >> 1
            cost += 4 * (k - n1) + 12 * n1; changes.append((i, s & 1)); k = n1
        i -= 1
    for i, d in changes: stack[i] = d
    return cost

def capacity(stack):
    """How many calls the stack takes before one reaches the bottom on its first way down (floor for digit 2)."""
    c = 0
    for d in stack: c = 2 * c + 1 if d == 0 else 2 * c if d == 1 else c // 3
    return c

def machine(accelerate=True):
    """Yields ('overflow', step, stream, None) at each L on the empty stack, ('read', step, stream, stack) at each
    R, and ('halt', step, ...).  stream: bits, nearest last."""
    stack, w, mode, step = [], [], 'R', 6          # the machine is in R, both empty, after 6 steps from blank tape
    g = lambda i: w[-1 - i] if i < len(w) else 0
    def pop(n):
        for _ in range(n):
            if w: w.pop()
    while True:
        if mode == 'R':
            yield 'read', step, w, stack
            if g(0) == 0:
                c = try_call(stack) if accelerate else -1
                pop(1); w.append(1); step += 6
                if c < 0: mode = 'L'
                else: step += c
            elif g(1) == 1: pop(2); w.extend([0, 0]); step += 2
            elif g(2) == 0: pop(3); stack.append(2); step += 9
            elif g(3) == 0: pop(4); stack.append(0); step += 4
            elif g(4) == 0: pop(5); w.append(0); stack.append(1); step += 16
            else:
                yield 'halt', step + 4, w, stack; return
        else:
            if not stack:
                yield 'overflow', step, w, None
                w.extend([0, 1]); mode = 'R'; step += 8
            elif stack[-1] == 0: stack[-1] = 1; mode = 'R'; step += 4
            elif stack[-1] == 1: stack.pop(); w.extend([0, 1, 0, 0]); mode = 'R'; step += 2
            else: stack.pop(); w.extend([0, 1, 0]); step += 7

# the R rules as an automaton on the stream: state = the part of an item read so far
DFA = {('', 0): ('1', 'C'), ('', 1): ('1', ''), ('1', 0): ('10', ''), ('1', 1): ('10', 'c'), ('10', 0): ('', '2'),
       ('10', 1): ('101', ''), ('101', 0): ('', '0'), ('101', 1): ('1011', ''), ('1011', 0): ('1', '1C'),
       ('1011', 1): ('H', 'H')}

def states(s, q, i0=0):
    out = [q]
    for b in s[i0:]:
        if q == 'H': break
        q = DFA[(q, b)][0]; out.append(q)
    return out

def dangerous(s):
    """s: the stream at an overflow, nearest first.  Returns (number of call sites, positions of the dangerous
    ones).  A site is a 0 read as a call with anything after it (the calls marked C); an overflow there continues
    the reading of the rest from state 101, or from 10 when a digit 2 was half done."""
    s = s + [0] * 12
    base = states(s, '10'); sites, bad = 0, set()
    for i, b in enumerate(s[:-12]):
        if b == 0 and base[i] in ('', '1011'):
            sites += 1
            for alt in ('101', '10'):
                for k, q in enumerate(states(s, alt, i + 1)):
                    if q == 'H': bad.add(i); break
                    if q == base[i + 1 + k]: break
    return sites, bad

def cells(nsteps_list):
    """the machine itself: (state, cells right of the head all blank, three cells left of the head) at each step"""
    T = {}
    for q, row in enumerate(M.split('_')):
        for s in (0, 1):
            t = row[3 * s:3 * s + 3]
            T[(q, s)] = None if t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    tape, pos, st, n, out = {}, 0, 0, 0, []
    for target in nsteps_list:
        while n < target:
            w, d, st2 = T[(st, tape.get(pos, 0))]; tape[pos] = w; pos += d; st = st2; n += 1
        out.append(('ABCDEF'[st], tape.get(pos, 0), not any(v for p, v in tape.items() if p > pos),
                    tuple(tape.get(pos - k, 0) for k in (3, 2, 1))))
    return out

def check():
    def first(accelerate, n=20):
        out = []
        for kind, st, w, _ in machine(accelerate):
            if kind == 'overflow':
                out.append((st, list(w)))
                if len(out) == n: return out
    slow, fast = first(False), first(True)
    assert slow == fast, 'accelerated and rule-by-rule runs differ'
    print('20 overflows: the accelerated run and the rule-by-rule run agree (steps and streams)')
    steps = [st for st, _ in fast]
    for st, c in zip(steps, cells(steps)):
        assert c == ('C', 1, True, (0, 1, 0)), (st, c)
    print('the machine itself is in state C on a 1 with blank tape to its right at each of those steps:', steps[-3:])

def run(n):
    print('# overflow  step  stream_bits  call_sites  dangerous  least_capacity_bits  bits_consumed')
    k, row = 0, None
    for kind, st, w, stack in machine(True):
        if kind == 'halt':
            print('HALT at step', st); return
        if kind == 'overflow':
            if row: print(*row, low0 - low)
            k += 1
            if k > n: return
            s = list(reversed(w)); sites, bad = dangerous(s)
            row = [k, st if st < 10 ** 15 else '~10^%.1f' % (st.bit_length() * 0.30103), len(s), sites, len(bad), '-']
            low0 = low = len(s)
        elif row and len(w) < low:
            low = len(w)
            if low0 - low in bad:
                c = capacity(stack).bit_length()
                row[5] = c if row[5] == '-' else min(row[5], c)

if __name__ == '__main__':
    if sys.argv[1:2] == ['check']: check()
    elif sys.argv[1:2] == ['run']: run(int(sys.argv[2]))
    else: sys.exit(__doc__)
