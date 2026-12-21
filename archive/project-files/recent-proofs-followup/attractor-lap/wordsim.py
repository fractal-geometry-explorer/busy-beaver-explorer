"""wordsim: an exact accelerated simulator on run-length coded words, with automatically found wall-crossing rules.

The tape is two stacks of items [word, count] (word = tuple of cells, left to right; a literal cell is a word of
length 1), the head is on the first cell of the right stack.  Two kinds of jumps:

  * rightward crossing:  WALL q> w^n   ->   w'^n WALL q>     (WALL = the c cells left of the head, c = 0..MAXC)
  * leftward crossing:   w^n q> WALL   ->   q> WALL w'^n     (WALL = the c >= 1 cells from the head on)

A rule is found by simulating the machine on the finite window WALL+w (resp. w+WALL) only: if the head comes to
the same relative position on the far side of the copy, in the same state, with the window rewritten to w'+WALL
(resp. WALL+w') and without leaving the window, then by induction on n the rule holds for every n (each copy is
crossed by the same computation).  Everything else is single machine steps.  Exact, step count included; tested
against a direct simulation (selftest).  Literal cells are re-compressed into runs of the given words.

usage as a module: Sim(machine, words).run(...); see laptool.py.
"""
import sys

sys.set_int_max_str_digits(0)


def parse(m):
    T = {}
    for qi, row in enumerate(m.split('_')):
        for b in (0, 1):
            t = row[3 * b:3 * b + 3]
            T[(qi, b)] = None if t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    return T


class Halt(Exception):
    pass


class Sim:
    def __init__(self, m, words, maxc=6, state=0, maxmult=4):
        self.maxmult = maxmult
        self.m = m
        self.T = parse(m)
        ws = set()
        for w in words:
            w = tuple(int(c) for c in w)
            for i in range(len(w)):
                ws.add(w[i:] + w[:i])
        self.words = sorted(ws, key=len, reverse=True)
        self.plens = sorted(set(len(w) for w in self.words), reverse=True)
        self.L = []   # bottom = far left; top = nearest the head
        self.R = []   # bottom = far right; top = the head's cell
        self.q = state
        self.steps = 0
        self.maxc = maxc
        self.memo = {}
        self.njumps = 0
        self.nplain = 0

    # ---------- stacks ----------
    def peek(self, stk, k, side):
        """the k cells nearest the head on that stack, in left-to-right order (padded with blanks)"""
        out = []
        i = len(stk) - 1
        while len(out) < k and i >= 0:
            w, c = stk[i]
            need = k - len(out)
            if side == 'R':
                # cells in order from the head outward = left to right
                rep = min(c, (need + len(w) - 1) // len(w))
                out.extend(list(w) * rep)
            else:
                rep = min(c, (need + len(w) - 1) // len(w))
                cells = list(w) * rep
                out.extend(reversed(cells))   # nearest first
            i -= 1
        out = out[:k]
        while len(out) < k:
            out.append(0)
        return out if side == 'R' else out[::-1]

    def pop_cell(self, stk, side):
        if not stk:
            return 0
        it = stk[-1]
        w, c = it
        if len(w) == 1:
            if c == 1:
                stk.pop()
            else:
                it[1] = c - 1
            return w[0]
        # split one copy
        if c == 1:
            stk.pop()
        elif c == 2:
            stk.pop()
            cells = w if side == 'L' else tuple(reversed(w))
            for x in cells:
                if stk and stk[-1][0] == (x,):
                    stk[-1][1] += 1
                else:
                    stk.append([(x,), 1])
        else:
            it[1] = c - 1
        if side == 'R':
            for x in reversed(w[1:]):
                stk.append([(x,), 1])
            return w[0]
        else:
            for x in w[:-1]:
                stk.append([(x,), 1])
            return w[-1]

    def push_cell(self, stk, x, side):
        if not stk and x == 0:
            return   # blank
        if stk and stk[-1][0] == (x,):
            stk[-1][1] += 1
        else:
            stk.append([(x,), 1])
        self.compress(stk, side)

    def push_run(self, stk, w, n, side):
        if n == 0:
            return
        for d in range(1, len(w)):
            if len(w) % d == 0 and w == w[:d] * (len(w) // d):
                n *= len(w) // d
                w = w[:d]
                break
        if n == 1:
            cells = w if side == 'L' else tuple(reversed(w))
            for x in cells:
                self.push_cell(stk, x, side)
            return
        if not stk and not any(w):
            return
        if stk and stk[-1][0] == w:
            stk[-1][1] += n
        else:
            stk.append([w, n])

    def compress(self, stk, side):
        # literal cells at the top: try to fold the top p literal cells into the run below them, or make a new run
        # of two copies
        for p in self.plens:
            if p == 1:
                continue
            # collect top literal cells (each literal item may have count>1, a run of one symbol)
            cells = []
            j = len(stk) - 1
            while j >= 0 and len(stk[j][0]) == 1 and len(cells) < 2 * p:
                cells.extend([stk[j][0][0]] * min(stk[j][1], 2 * p))
                j -= 1
            # cells are nearest first
            if len(cells) >= p:
                # need exactly the top p cells to be whole literal items: count items covering p cells
                u = cells[:p]
                uw = tuple(u) if side == 'R' else tuple(reversed(u))
                k, tot = len(stk) - 1, 0
                while tot < p:
                    tot += stk[k][1]
                    k -= 1
                if tot != p:
                    continue
                below = stk[k] if k >= 0 else None
                if below is not None and below[0] == uw and len(uw) == p:
                    del stk[k + 1:]
                    below[1] += 1
                    return
                if uw in self.words and len(cells) >= 2 * p:
                    u2 = cells[p:2 * p]
                    uw2 = tuple(u2) if side == 'R' else tuple(reversed(u2))
                    k2, tot2 = k, 0
                    while tot2 < p and k2 >= 0:
                        tot2 += stk[k2][1]
                        k2 -= 1
                    if tot2 == p and uw2 == uw:
                        del stk[k2 + 1:]
                        stk.append([uw, 2])
                        # maybe merge with the run below
                        if k2 >= 0 and stk[k2][0] == uw:
                            stk[k2][1] += 2
                            stk.pop()
                        return

    # ---------- rules ----------
    def window_rule(self, q, wl, wr, w, d):
        """d = +1:  WL q> WR w  ->  w' WL q> WR ;  d = -1:  w WL q> WR  ->  WL q> WR w'.
        Simulated on the window only; returns (w', steps) or None."""
        key = (q, wl, wr, w, d)
        if key in self.memo:
            return self.memo[key]
        T = self.T
        c1, c2, p = len(wl), len(wr), len(w)
        if d == 1:
            cells = list(wl) + list(wr) + list(w)
            pos, goal = c1, c1 + p
        else:
            cells = list(w) + list(wl) + list(wr)
            pos, goal = p + c1, c1
        st, k, res = q, 0, None
        while 0 <= pos < len(cells) and k < 20000:
            if k > 0 and pos == goal and st == q:
                if d == 1 and cells[p:] == list(wl) + list(wr):
                    res = (tuple(cells[:p]), k)
                elif d == -1 and cells[:c1 + c2] == list(wl) + list(wr):
                    res = (tuple(cells[c1 + c2:]), k)
                break
            t = T[(st, cells[pos])]
            if t is None:
                break
            cells[pos] = t[0]
            pos += t[1]
            st = t[2]
            k += 1
        self.memo[key] = res
        return res

    def lits(self, stk, maxn):
        """literal cells at the top of a stack (nearest first) and the index of the item below them"""
        j = len(stk) - 1
        cells = []
        while j >= 0 and len(stk[j][0]) == 1 and len(cells) < maxn:
            cells.extend([stk[j][0][0]] * min(stk[j][1], maxn))
            j -= 1
        return cells, j

    def plan_right(self, q, rc, w, pl):
        key = ('R', q, rc, w, pl)
        if key in self.memo:
            return self.memo[key]
        M, p, res = self.maxc, len(w), None
        for c2 in range(0, min(len(rc), M) + 1):
            u = rc[c2:]
            if len(u) >= p or (u and w[p - len(u):] != u):
                continue
            w2 = u + w[:p - len(u)]
            wr = rc[:c2]
            for mult in range(1, self.maxmult + 1):
                for c1 in range(0, M + 1 - c2):
                    wl = pl[len(pl) - c1:] if c1 else ()
                    r = self.window_rule(q, wl, wr, w2 * mult, 1)
                    if r:
                        res = (u, wr, wl, r[0], r[1], mult, w2)
                        break
                if res:
                    break
            if res:
                break
        self.memo[key] = res
        return res

    def plan_left(self, q, lc, w, pr):
        key = ('L', q, lc, w, pr)
        if key in self.memo:
            return self.memo[key]
        M, p, res = self.maxc, len(w), None
        for c1 in range(0, min(len(lc), M) + 1):
            u = tuple(reversed(lc[c1:]))
            if len(u) >= p or (u and w[:len(u)] != u):
                continue
            w2 = w[len(u):] + u
            wl = tuple(reversed(lc[:c1]))
            for mult in range(1, self.maxmult + 1):
                for c2 in range(1, M + 1 - c1):
                    wr = pr[:c2]
                    r = self.window_rule(q, wl, wr, w2 * mult, -1)
                    if r:
                        res = (u, wl, wr, r[0], r[1], mult, w2)
                        break
                if res:
                    break
            if res:
                break
        self.memo[key] = res
        return res

    def try_jump(self):
        q, R, L = self.q, self.R, self.L
        M = self.maxc
        rc, j = self.lits(R, M + 8)
        if j >= 0 and len(R[j][0]) > 1 and sum(R[i][1] for i in range(j + 1, len(R))) == len(rc):
            w, n = R[j]
            plan = self.plan_right(q, tuple(rc), w, tuple(self.peek(L, M, 'L')))
            if plan and n >= plan[5]:
                u, wr, wl, w3, k, mult, w2 = plan
                n, rem = divmod(n, mult)
                del R[j:]
                for x in reversed(u):
                    self.push_cell(R, x, 'R')
                self.push_run(R, w2, rem, 'R')
                for x in reversed(wr):
                    self.push_cell(R, x, 'R')
                for _ in range(len(wl)):
                    self.pop_cell(L, 'L')
                self.push_run(L, w3, n, 'L')
                for x in wl:
                    self.push_cell(L, x, 'L')
                self.steps += n * k
                self.njumps += 1
                return True
        lc, j = self.lits(L, M + 8)
        if j >= 0 and len(L[j][0]) > 1 and sum(L[i][1] for i in range(j + 1, len(L))) == len(lc):
            w, n = L[j]
            plan = self.plan_left(q, tuple(lc), w, tuple(self.peek(R, M, 'R')))
            if plan and n >= plan[5]:
                u, wl, wr, w3, k, mult, w2 = plan
                n, rem = divmod(n, mult)
                del L[j:]
                for x in u:
                    self.push_cell(L, x, 'L')
                self.push_run(L, w2, rem, 'L')
                for x in wl:
                    self.push_cell(L, x, 'L')
                for _ in range(len(wr)):
                    self.pop_cell(R, 'R')
                self.push_run(R, w3, n, 'R')
                for x in reversed(wr):
                    self.push_cell(R, x, 'R')
                self.steps += n * k
                self.njumps += 1
                return True
        return False

    def plain(self):
        x = self.pop_cell(self.R, 'R')
        t = self.T[(self.q, x)]
        if t is None:
            self.push_cell(self.R, x, 'R')
            self.steps += 1
            raise Halt()
        y, d, q2 = t
        if d == 1:
            self.push_cell(self.L, y, 'L')
        else:
            self.push_cell(self.R, y, 'R')
            z = self.pop_cell(self.L, 'L')
            self.push_cell(self.R, z, 'R')
        self.q = q2
        self.steps += 1
        self.nplain += 1

    def step(self):
        if not self.try_jump():
            self.plain()

    # ---------- views ----------
    def cells(self):
        out = []
        for w, c in self.L:
            out.extend(list(w) * c)
        h = len(out)
        for w, c in reversed(self.R):
            out.extend(list(w) * c)
        return out, h

    def show(self, maxlen=10 ** 9, unit=None):
        def f(it):
            w, c = it
            s = ''.join(map(str, w))
            return s if c == 1 else '%s^%d' % (s, c)
        left = ' '.join(f(i) for i in self.L)
        right = ' '.join(f(i) for i in reversed(self.R))
        s = left + ' ' + 'ABCDEFGH'[self.q] + '> ' + right
        return s if len(s) <= maxlen else s[:maxlen // 2] + ' ... ' + s[-maxlen // 2:]


def direct(m, nsteps):
    T = parse(m)
    tape, pos, q = {}, 0, 0
    for _ in range(nsteps):
        t = T[(q, tape.get(pos, 0))]
        if t is None:
            return None
        tape[pos] = t[0]
        pos += t[1]
        q = t[2]
    return tape, pos, q


def selftest(m, words, total=200000, chunk=997):
    """compare with a direct run at many step counts (the jumps make step counts uneven: compare when equal)"""
    T = parse(m)
    s = Sim(m, words)
    tape, pos, q, t = {}, 0, 0, 0
    checks = 0
    while s.steps < total:
        s.step()
        while t < s.steps:
            tr = T[(q, tape.get(pos, 0))]
            tape[pos] = tr[0]
            pos += tr[1]
            q = tr[2]
            t += 1
        cells, h = s.cells()
        # align: head index h corresponds to pos
        ok = s.q == q
        lo = pos - h
        for i, x in enumerate(cells):
            if tape.get(lo + i, 0) != x:
                ok = False
                break
        for p, v in tape.items():
            if v and not (lo <= p < lo + len(cells)):
                ok = False
        if not ok:
            raise AssertionError('mismatch at step %d' % s.steps)
        checks += 1
    return checks, s.njumps, s.nplain


if __name__ == '__main__':
    m = sys.argv[1]
    words = sys.argv[2].split(',')
    print(selftest(m, words, int(float(sys.argv[3])) if len(sys.argv) > 3 else 200000))
