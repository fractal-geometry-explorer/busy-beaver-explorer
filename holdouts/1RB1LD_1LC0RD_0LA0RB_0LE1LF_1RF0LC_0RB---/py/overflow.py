#!/usr/bin/env python3
"""From one overflow of the stack counter to the next, with exact step counts (this machine's stream rules).

The stack rules are those of 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB (see its py/overflow.py and lean/Overflow.lean):
digit 0 = L0 (0010), 1 = L1 (1010), 2 = L2 (110); a call turns L0 into L1, turns L1 into L0 and passes one call
down, passes three calls down through L2, and overflows on the empty stack.  The stream rules here (lean/Tokens.lean,
state E on the stream): 0 call (6 steps), 100 push L2 (13), 110 -> 000 (12), 1010 push L0 (4), 1110 push L1 (6),
10110 push L1 then a 0 (16), 11110 -> 00100 (16), 10111 and 11111 halt.  On the stack (state B): L0 4, L1 2, L2 7,
empty 8 steps.

usage:  overflow.py check       the accelerated run against the rule-by-rule run and against the machine itself
        overflow.py run N       step, stream length and least capacity at the end of each of the first N overflows
"""
import sys

M = '1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---'

def try_call(stack):
    k, i, changes, cost = 1, len(stack) - 1, [], 0
    while k:
        if i < 0: return -1
        d = stack[i]
        if d == 2: cost += 44 * k; k *= 3        # L2 7, R0 6, R110 12, R0 6, R100 13
        else:
            s = d + k; n1 = s >> 1
            cost += 4 * (k - n1) + 12 * n1; changes.append((i, s & 1)); k = n1
        i -= 1
    for i, d in changes: stack[i] = d
    return cost

def machine(accelerate=True):
    stack, w, mode, step = [], [], 'R', 11
    g = lambda i: w[-1 - i] if i < len(w) else 0
    def pop(n):
        for _ in range(n):
            if w: w.pop()
    def push(bits): w.extend(reversed(bits))
    while True:
        if mode == 'R':
            yield 'read', step, w, stack
            b = [g(i) for i in range(5)]
            if b[0] == 0:
                c = try_call(stack) if accelerate else -1
                pop(1); push([1]); step += 6
                if c < 0: mode = 'L'
                else: step += c
            elif b[:3] == [1, 0, 0]: pop(3); stack.append(2); step += 13
            elif b[:3] == [1, 1, 0]: pop(3); push([0, 0, 0]); step += 12
            elif b[:4] == [1, 0, 1, 0]: pop(4); stack.append(0); step += 4
            elif b[:4] == [1, 1, 1, 0]: pop(4); stack.append(1); step += 6
            elif b == [1, 0, 1, 1, 0]: pop(5); push([0]); stack.append(1); step += 16
            elif b == [1, 1, 1, 1, 0]: pop(5); push([0, 0, 1, 0, 0]); step += 16
            else:
                yield 'halt', step, w, stack; return
        else:
            if not stack:
                yield 'overflow', step, w, None
                push([1, 0]); mode = 'R'; step += 8
            elif stack[-1] == 0: stack[-1] = 1; mode = 'R'; step += 4
            elif stack[-1] == 1: stack.pop(); push([0, 0, 1, 0]); mode = 'R'; step += 2
            else: stack.pop(); push([0, 1, 0]); step += 7

def first(accelerate, n):
    out = []
    for kind, st, w, _ in machine(accelerate):
        if kind == 'halt': out.append(('halt', st)); return out
        if kind == 'overflow':
            out.append((st, list(w)))
            if len(out) == n: return out

def cells(targets):
    T = {}
    for q, row in enumerate(M.split('_')):
        for s in (0, 1):
            t = row[3 * s:3 * s + 3]
            T[(q, s)] = None if t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    tape, pos, st, n, out = {}, 0, 0, 0, []
    for target in targets:
        while n < target:
            w, d, st2 = T[(st, tape.get(pos, 0))]; tape[pos] = w; pos += d; st = st2; n += 1
        out.append(('ABCDEF'[st], tape.get(pos, 0), not any(v for p, v in tape.items() if p > pos),
                    tuple(tape.get(pos - k, 0) for k in (3, 2, 1))))
    return out

def check(n=20):
    slow, fast = first(False, n), first(True, n)
    assert slow == fast, 'accelerated and rule-by-rule runs differ'
    steps = [s for s, _ in fast]
    for st, c in zip(steps, cells(steps)):
        assert c == ('B', 1, True, (0, 1, 0)), (st, c)
    print('%d overflows: accelerated run = rule-by-rule run, and the machine is in state B on a 1 with blank tape to its '
          'right at each (last step %d)' % (n, steps[-1]))

def run(n):
    print('# overflow  step  stream_bits')
    k = 0
    for kind, st, w, _ in machine(True):
        if kind == 'halt': print('HALT at step', st); return
        if kind == 'overflow':
            k += 1
            print(k, st if st < 10 ** 15 else '~10^%.1f' % (st.bit_length() * 0.30103), len(w), flush=True)
            if k >= n: return

if __name__ == '__main__':
    if sys.argv[1:2] == ['check']: check(int(sys.argv[2]) if len(sys.argv) > 2 else 20)
    elif sys.argv[1:2] == ['run']: run(int(sys.argv[2]))
    else: sys.exit(__doc__)
