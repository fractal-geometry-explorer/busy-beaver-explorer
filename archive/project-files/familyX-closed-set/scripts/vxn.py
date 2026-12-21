#!/usr/bin/env python3
"""Family X (1RB---_0LC0RB twins): exact accelerated simulator.

Mirrored tape: index 0 is the cell where the head starts a top-level visit; larger index = further from the right end
(further left on the machine's tape).  A visit V of a word S is the run from the head arriving at S[0] in the visit
state (F for 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE, E for its twin) until it first steps back off S[0]; it always
leaves in state B.  The run from blank tape is, from top visit 4 on,

    S_{k+1} = 0 . V(S_k)                       (round law; the right end of the tape is always 0111)

and V obeys seven window rules (each checked here by local simulation of the machine's table):

    R1 V(01 S)      = 00 S                     R5 V(00110 S)   = 01100 V(S)
    R2 V(000 S)     = 011 S                    R6 V(0011100 S) = 0110110 V(S)
    R3 V(0010 S)    = 0110 V(S)                R7 V(1101100 S) = 1100 V(110 V(S))
    R4 V(1100 S)    = 1100 V(V(S))

R3 with R1 makes `0010`/`0110` the digits 1/0 of a binary counter (lowest digit first) and R4 makes `1100` a
doubler: n visits of `1100 S` are 2n visits of S.  The simulator batches those, so a round costs time
proportional to the tape length, not to the number of machine steps.

usage: vx.py MACHINE ROUNDS [--check FILE] [--quiet]     (MACHINE: 1, 2 or the full name)
  --check FILE: compare with the top visits of a direct run, written by c/topdump.c (step and tape per line)
"""
import sys, time
sys.setrecursionlimit(100000)

M1 = '1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE'
M2 = '1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA'
VSTATE = {M1: 'F', M2: 'E'}
S4 = '0011100'            # S at top visit 4 (step 48 / 52), both machines
class Halt(Exception): pass
REC = lambda self, i, k=0, n=1: None

def table(m):
    T = {}
    for s, part in enumerate(m.split('_')):
        for r in range(2):
            x = part[3 * r:3 * r + 3]
            T[(s, r)] = None if x[2] == '-' else (int(x[0]), 1 if x[1] == 'L' else -1, ord(x[2]) - 65)  # mirrored
    return T

def local(T, vs, window, calls_at, call_result):
    """Run a visit on `window` with the rest opaque.  Arriving in the visit state at an offset in calls_at is a
    nested visit: it is not simulated, call_result(offset, tape) rewrites the tape, the head comes back one cell
    shallower in state B.  Returns (tape, steps, list of call offsets); raises if the head leaves the window."""
    t = list(window); p = 0; st = vs; steps = 0; calls = []
    while p >= 0:
        if st == vs and steps > 0 and p in calls_at:
            calls.append(p); call_result(p, t); p -= 1; st = 1; continue
        if p >= len(t): raise ValueError('leaves window')
        tr = T[(st, t[p])]
        if tr is None: raise Halt
        t[p] = tr[0]; p += tr[1]; st = tr[2]; steps += 1
    assert st == 1
    return t, steps, calls

def bits(s): return [int(c) for c in s]

class VX:
    def __init__(self, m):
        self.m = m; T = table(m); vs = ord(VSTATE[m]) - 65
        nop = lambda p, t: None
        def chk(w, w2, calls, call_result=nop):
            t, st, c = local(T, vs, bits(w), calls, call_result)
            assert ''.join(map(str, t)) == w2 and len(c) == len(calls), (w, t, c)
            return st
        self.c1 = chk('01', '00', [])
        self.c2 = chk('000', '011', [])
        self.c3 = chk('0010', '0110', [4])
        self.c4 = chk('1100', '1100', [4, 4])
        self.c5 = chk('00110', '01100', [5])
        self.c6 = chk('0011100', '0110110', [7])
        # R7: nested visits at 7 (on S) and then at 4 (on 110 V(S)).  Between them the head reads the first cell of
        # V(S) and leaves it as it was, so all four cases of (first cell of S, first cell of V(S)) are run.
        for s0 in (0, 1):
            for b in (0, 1):
                def r7(p, t):
                    if p == 7: t[7] = b
                    if p == 4:
                        assert t[4:8] == [1, 1, 0, b], t
                        t[4:8] = [9, 9, 9, 9]     # the second visit's result is not read again
                t, st, c = local(T, vs, [1, 1, 0, 1, 1, 0, 0, s0], [7, 4], r7)
                assert t[:4] == [1, 1, 0, 0] and c == [7, 4], (t, c)
        self.c7 = st
        # the right end between rounds: B one cell right of the visit cell, tape 0111 to its right, until the
        # visit state arrives one cell further right with 0111 again to its right.
        self.cend = self._end(T, vs)
        self.steps = 0; self.visits = 0; self.prof = None

    def _end(self, T, vs):
        # unmirrored: cells q+1..q+4 = 1,1,1,0 (right of q); head at q+1 in B.  Run until visit state at q+1.
        tape = {1: 1, 2: 1, 3: 1, 4: 0}; p = 1; st = 1; n = 0
        while not (st == vs and p == 1 and n > 0) or (p == 1 and st != vs):
            x = tape.get(p, 0)
            if p <= 0: raise ValueError('end gadget reads the visited part')
            tr = T[(st, x)]; tape[p] = tr[0]; p += -tr[1]; st = tr[2]; n += 1   # unmirror the move
            if st == vs and p == 1: break
        assert [tape.get(j, 0) for j in (2, 3, 4, 5)] == [1, 1, 1, 0], tape
        return n

    def g(self, i): return self.t[i] if i < len(self.t) else 0
    def put(self, i, w):
        if len(self.t) < i + len(w): self.t.extend([0] * (i + len(w) - len(self.t)))
        self.t[i:i + len(w)] = w
    def at(self, i, w):
        return all(self.g(i + k) == w[k] for k in range(len(w)))

    def V(self, i, n):
        """n visits at cell i."""
        last = None; chain = []
        while n > 0:
            REC(self, i, 0, n); chain.append(i)
            if self.prof is not None and i != last: self.prof[i] = self.prof.get(i, 0) + n; last = i
            g = self.g
            if g(i) == 1:
                if self.at(i, (1, 1, 0, 0)):                       # R4, doubler
                    self.steps += n * self.c4; self.visits += n; i += 4; n *= 2; continue
                if self.at(i, (1, 1, 0, 1, 1, 0, 0)):                   # R7
                    self.steps += self.c7; self.visits += 1
                    self.V(i + 7, 1)
                    self.put(i, (1, 1, 0, 0, 1, 1, 0)); self.V(i + 4, 1); n -= 1; continue
                raise Halt('window %s at %d' % (''.join(map(str, self.t[i:i + 12])), i))
            if g(i + 1) == 1:                                       # R1 (and the digit 0 = 0110)
                if self.at(i, (0, 1, 1, 0)) and n >= 2:              # digit 0 receiving n: batch R1,R3 pairs
                    k = n // 2; r = n % 2
                    self.steps += k * (self.c1 + self.c3) + r * self.c1; self.visits += n
                    self.put(i, (0, 0, 1, 0) if r else (0, 1, 1, 0)); i += 4; n = k; continue
                self.put(i, (0, 0)); self.steps += self.c1; self.visits += 1; n -= 1; continue
            if g(i + 2) == 0:                                       # R2
                self.put(i, (0, 1, 1)); self.steps += self.c2; self.visits += 1; n -= 1; continue
            if g(i + 3) == 0:                                       # R3 (0010): digit 1 receiving n
                k = (n + 1) // 2; r = n % 2
                self.steps += k * self.c3 + (n - k) * self.c1; self.visits += n
                self.put(i, (0, 1, 1, 0) if r else (0, 0, 1, 0)); i += 4; n = k; continue
            if self.at(i, (0, 0, 1, 1, 0)):                         # R5
                self.put(i, (0, 1, 1, 0, 0)); self.steps += self.c5; self.visits += 1; self.V(i + 5, 1); n -= 1; continue
            if self.at(i, (0, 0, 1, 1, 1, 0, 0)):                   # R6
                self.put(i, (0, 1, 1, 0, 1, 1, 0)); self.steps += self.c6; self.visits += 1; self.V(i + 7, 1); n -= 1; continue
            raise Halt('window %s at %d' % (''.join(map(str, self.t[i:i + 12])), i))
        for c in chain: REC(self, c, 1)

    def start(self, s=S4):
        self.t = bits(s); self.round_no = 4
    def round(self):
        self.V(0, 1); self.t.insert(0, 0); self.steps += self.cend; self.round_no += 1
        while self.t and self.t[-1] == 0: self.t.pop()
    def word(self): return ''.join(map(str, self.t))

if __name__ == '__main__':
    m = {'1': M1, '2': M2}.get(sys.argv[1], sys.argv[1]); R = int(sys.argv[2])
    x = VX(m); x.start()
    print('rule costs', x.c1, x.c2, x.c3, x.c4, x.c5, x.c6, x.c7, 'end', x.cend, file=sys.stderr)
    ref = None
    if '--check' in sys.argv:
        f = sys.argv[sys.argv.index('--check') + 1]
        ref = [l.split() for l in open(f)]
    t0 = time.time()
    for k in range(5, R + 1):
        x.round()
        line = '%d %d %d' % (k, x.steps, len(x.t))
        if ref is not None and k - 1 < len(ref):
            tm, w = ref[k - 1][0], ref[k - 1][1].split('|')[-1].rstrip('0')
            line += ' tape=%s' % (w == x.word())
            line += ' dstep=%d' % (int(tm) - x.steps)
        if '--quiet' not in sys.argv or k == R: print(line, '%.1fs' % (time.time() - t0), flush=True)
