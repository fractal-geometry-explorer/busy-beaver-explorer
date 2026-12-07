#!/usr/bin/env python3
"""Run-length simulator for 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA with busycoq count_maxQ jumps
(the jump code is jumpsim.py of the sibling folder), as a copyable object with a LAZY right side:
when the head reads the last explicit cell, `need()` is called to extend the tape (adversarial / random W).

Tape runs: L, R lists of [sym, count], nearest the head at the END. h = scanned symbol, s = state (0..5 = A..F).
"""
import copy

TM = '1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA'
T = {}
for q, row in enumerate(TM.split('_')):
    for b in range(2):
        x = row[3*b:3*b+3]
        T[(q, b)] = None if x[0] == '-' else (int(x[0]), 1 if x[1] == 'R' else -1, ord(x[2]) - 65)

AB = {(3, 2): -1, (2, 2): 0, (3, 3): 1, (2, 3): 2, (3, 4): 3}
RL = {v: k for k, v in AB.items()}
CL = {-1: 7, 0: 6, 1: 8, 2: 7, 3: 9}
NAME = {-1: 'm', 0: '0', 1: '1', 2: '2', 3: '3'}
TAIL = [[0, 6], [1, 9], [0, 1], [1, 7]]
SEED = [[0, 12], [1, 6]] + TAIL   # right side at a restart (head on a 0 just left of it, state C)


def push(st, sym, n):
    if n <= 0:
        return
    if st and st[-1][0] == sym:
        st[-1][1] += n
    else:
        st.append([sym, n])


def ok_scan(word):
    st = False
    for d in word:
        if d == 2:
            continue
        if d == 3:
            if st:
                st = False
            else:
                return False
        else:
            st = True
    return True


def wv(word):
    v = 0
    for d in word:
        v = 4 * v + d
    return v


class Halt(Exception):
    pass


class Sim:
    def __init__(self):
        self.L = []; self.R = []; self.h = 0; self.s = 0
        self.lazy = False      # if True, R's far end is undetermined: call need() when R runs out
        self.need = None       # callback(sim) -> extends sim.R at the far end (index 0) or sets lazy False
        self.macro = 0

    def copy(self):
        c = Sim()
        c.L = [x[:] for x in self.L]; c.R = [x[:] for x in self.R]
        c.h, c.s, c.lazy, c.need, c.macro = self.h, self.s, self.lazy, self.need, self.macro
        return c

    def ensure(self):
        """make sure R is nonempty or truly blank beyond"""
        while not self.R and self.lazy:
            self.need(self)

    def pop1(self, st):
        if st is self.R:
            self.ensure()
        if not st:
            return 0
        top = st[-1]
        sym = top[0]
        top[1] -= 1
        if top[1] == 0:
            st.pop()
        return sym

    def parse_rect(self):
        L = self.L
        i = len(L) - 1
        if i < 0 or L[i] != [1, 1]:
            return None
        i -= 1
        if i < 0 or L[i] != [0, 1]:
            return None
        i -= 1
        ones = []
        while True:
            if i < 0 or L[i][0] != 1:
                return None
            ones.append(L[i][1])
            i -= 1
            if i < 0 or L[i][0] != 0:
                return None
            if L[i][1] >= 2:
                break
            i -= 1
            if len(ones) > 40000:
                return None
        if len(ones) % 2 == 1:
            if ones[-1] != 3:
                return None
            tp = 'L'; body = ones[:-1]
        else:
            if (ones[-2], ones[-1]) != (2, 3):
                return None
            tp = 'D2'; body = ones[:-2]
        dig = []
        for j in range(0, len(body), 2):
            ab = (body[j], body[j + 1])
            if ab not in AB:
                return None
            dig.append(AB[ab])
        if not dig:
            return None
        return dig[1:][::-1], dig[0], tp, i

    def try_jump(self):
        p = self.parse_rect()
        if p is None:
            return False
        word, d0, tp, zi = p
        if d0 == -1 or self.h != 0:
            return False
        self.ensure()
        R = self.R
        if not R:
            z = None
        else:
            z = 1 + (R[-1][1] if R[-1][0] == 0 else 0)
            if len(R) == 1 and R[-1][0] == 0 and not self.lazy:
                z = None
        n = len(word)
        best = None
        for Lw in range(n, -1, -1):
            Q = word[:n - Lw]; ws = word[n - Lw:]
            if 3 in Q:
                continue
            lowc = 3 if d0 in (2, 3) else d0
            if not ok_scan(ws + [lowc]):
                continue
            k = (2 * 4 ** (Lw + 1) - 5) // 3 - wv(ws + [d0])
            if k <= 0:
                continue
            if z is not None and 2 * k > z:
                continue
            best = (Lw, Q, ws, k)
            break
        if best is None:
            return False
        Lw, Q, ws, k = best
        N = sum(CL[d] for d in ws + [d0]) + 2 * k - (7 * Lw + 8)
        L = self.L
        zl = L[zi][1] - 2
        del L[zi:]
        push(L, 0, zl); push(L, 1, N); push(L, 0, 2)
        if tp == 'L':
            push(L, 1, 3)
        else:
            push(L, 1, 3); push(L, 0, 1); push(L, 1, 2)
        for d in Q + [2] * Lw + [1]:
            a, b = RL[d]
            push(L, 0, 1); push(L, 1, b); push(L, 0, 1); push(L, 1, a)
        push(L, 0, 1); push(L, 1, 1)
        rem = 2 * k - 1
        if R:
            if R[-1][0] == 0:
                R[-1][1] -= rem
                if R[-1][1] == 0:
                    R.pop()
            else:
                assert rem == 0
        self.h = self.pop1(R)
        return True

    def step(self):
        """one macro step; returns 'jump' / 'step'; raises Halt"""
        self.macro += 1
        if self.s == 2 and self.h == 0 and self.try_jump():
            return 'jump'
        s, h = self.s, self.h
        t = T[(s, h)]
        if t is None:
            raise Halt()
        w, d, nq = t
        L, R = self.L, self.R
        if nq == s:
            if d == 1:
                self.ensure()
                src, dst = R, L
            else:
                src, dst = L, R
            cnt = 1
            if src and src[-1][0] == h:
                cnt += src[-1][1]; src.pop()
            elif not src and h == 0:
                raise RuntimeError('runaway')
            push(dst, w, cnt)
            self.h = self.pop1(src)
            return 'step'
        if d == 1:
            push(L, w, 1); self.h = self.pop1(R)
        else:
            push(R, w, 1); self.h = self.pop1(L)
        self.s = nq
        return 'step'

    def counter(self):
        p = self.parse_rect()
        if p is None:
            return None
        return p

    def at_rect(self):
        return self.s == 2 and self.h == 0 and self.parse_rect() is not None


def fmt(word, d0, tp):
    return ('TL' if tp == 'L' else 'T2') + ':' + ''.join(NAME[x] for x in word) + '|' + NAME[d0]


def first_restart():
    """run from blank to the first restart (n goes 2->3); returns the Sim"""
    S = Sim()
    lastn = None
    while True:
        S.step()
        if S.at_rect():
            n = len(S.parse_rect()[0]) + 1
            if lastn is not None and lastn < 3 and n == 3:
                return S
            lastn = n


def run_round(S, maxm=10**8, on_rect=None):
    """advance S from a restart to the next restart. returns ('restart', macros) or ('halt',..)/('timeout',..)"""
    lastn = 3
    m0 = S.macro
    while S.macro - m0 < maxm:
        try:
            S.step()
        except Halt:
            return ('halt', S.macro - m0)
        if S.s == 2 and S.h == 0:
            p = S.parse_rect()
            if p:
                if on_rect:
                    on_rect(S, p)
                n = len(p[0]) + 1
                if lastn is not None and lastn < 3 and n == 3:
                    return ('restart', S.macro - m0)
                lastn = n
    return ('timeout', S.macro - m0)


def parseW(Rt):
    """Rt top-first list of runs. returns (packets, why); packets = list of gap lists"""
    Rt = [list(x) for x in Rt]
    if Rt[:6] != SEED:
        return None, 'seed'
    i = 6; packs = []
    while i < len(Rt):
        gs = []
        while True:
            if i >= len(Rt):
                packs.append(gs + ['...'])
                return packs, 'open'
            if Rt[i][0] != 0:
                return None, ('gap expected', i)
            g = Rt[i][1]
            if g == 6 and Rt[i:i+4] == TAIL and gs:
                i += 4; break
            if g < 7:
                return None, ('small gap', g, i)
            gs.append(g); i += 1
            if i >= len(Rt):
                return None, ('ends in gap',)
            if Rt[i] != [1, 6]:
                return None, ('marker expected', Rt[i], i)
            i += 1
        packs.append(gs)
    return packs, 'ok'
