"""sweeplist: a run-length accelerated simulator with lazy list sweeps (the first trick of busycoq PR 144, made
machine-independent).

The tape is run-length coded in k-cell blocks, as in `rleaccel.py`: each side is a stack of runs [block, count],
nearest the head last, and a run that the head crosses without changing state is crossed in one chain step.

On top of that a stack may hold a **list node**: N consecutive *units* with the same shape.  A unit is P runs
whose blocks are fixed by the node's template; each run's count is either a constant of the template or a column
value of the unit.  A node stores per unit only its column values, as raw numbers plus one offset per column that
is shared by every unit (the lazy drift of PR 144's `Pref`), together with the column sums and minimums.

When the head meets a node, the engine looks for a **unit rule** for (state, direction, template): a symbolic run
over one unit, with the column values as variables, that enters the unit on one side and leaves it on the other
side in the same state and direction, never reading anything outside the unit (nor the run it wrote first, which
might merge with its neighbour).  The proof gives, for each column, the minimum it needs and a constant change,
plus the step count c0 + sum_j a_j x_j.  Such a rule moves every unit of the node at once: the node goes to the
other stack with its template rewritten, its column offsets shifted and the step count
N c0 + sum_j a_j (S_j + N off_j) added, in time independent of N.  Units that break a minimum split the node
there; the engine then crosses the good part and steps into the bad unit run by run.

Nothing is guessed: a rule is used only after its symbolic proof and only on units that meet its minimums.  The
engine is checked against a direct cell-by-cell run (`tools/tests/test_sweeplist.py`).

Trust level: trusted computation (Python).

usage: python3 -m bbtools.sweeplist MACHINE [K] [SECONDS] [--stop STEPS] [--trace N]
"""
import sys
import time
from collections import deque

try:
    from .rleaccel import Macro, BackMacro, Lin
except ImportError:  # run as a script
    from rleaccel import Macro, BackMacro, Lin

INF = -1


class ProofFail(Exception):
    pass


class Node:
    """N units in tape order, stored by column.  tmpl: list of (block, kind, value) in tape order, kind 'c'
    (constant count `value`) or 'v' (count from column `value`).  cols[j]: deque of raw values, leftmost unit first;
    a true count is raw + off[j].  All columns have the same length N."""
    __slots__ = ("tmpl", "cols", "off", "V", "sums", "_mn")

    def __init__(self, tmpl, V, units=None, off=None, cols=None):
        self.tmpl = tmpl
        self.V = V
        if cols is None:
            cols = [deque(u[j] for u in units) for j in range(V)]
        self.cols = cols
        self.off = list(off) if off else [0] * V
        self.sums = [sum(c) for c in cols]
        self._mn = [None] * V

    def __len__(self):
        return len(self.cols[0])

    def sig(self):
        return tuple((b, k, v if k == "c" else None) for b, k, v in self.tmpl)

    def colmap(self):
        """node column of the i-th variable position (the proof's variable i)"""
        return [v for b, k, v in self.tmpl if k == "v"]

    def colmin(self, j):
        if self._mn[j] is None:
            self._mn[j] = min(self.cols[j])
        return self._mn[j] + self.off[j]

    def _take(self, j, left):
        x = self.cols[j].popleft() if left else self.cols[j].pop()
        self.sums[j] -= x
        if self._mn[j] is not None and x == self._mn[j]:
            self._mn[j] = None
        return x + self.off[j]

    def run_at(self, pos, left):
        """remove and return the run of template position pos from the leftmost (or rightmost) unit"""
        b, k, v = self.tmpl[pos]
        return [b, v if k == "c" else self._take(v, left)]

    def rotate(self, near_left):
        """take the nearest run off the node.  Returns (near run, far runs in tape order); the node keeps N - 1
        whole units of the rotated template."""
        P = len(self.tmpl)
        if near_left:
            near = self.run_at(0, True)
            far = [self.run_at(p, False) for p in range(1, P)]
            self.tmpl = self.tmpl[1:] + self.tmpl[:1]
            # the rotated template's last position is old position 0, whose column lost its leftmost value:
            # unit i of the new node = old (pos1..P-1 of unit i, pos0 of unit i+1); columns already line up.
        else:
            near = self.run_at(P - 1, False)
            far = [self.run_at(p, True) for p in range(P - 1)]
            self.tmpl = self.tmpl[-1:] + self.tmpl[:-1]
        return near, far

    def pop_unit(self, left):
        return [self.run_at(p, left) for p in range(len(self.tmpl))]

    def split(self, k, left):
        """detach k units from the left (or right) end into a new node; self keeps the rest"""
        cols = []
        for j in range(self.V):
            c = self.cols[j]
            part = deque()
            for _ in range(k):
                x = c.popleft() if left else c.pop()
                part.append(x)
            if not left:
                part.reverse()
            self.sums[j] -= sum(part)
            self._mn[j] = None
            cols.append(part)
        return Node(self.tmpl, self.V, off=self.off, cols=cols)

    def end_block(self, left):
        return self.tmpl[0][0] if left else self.tmpl[-1][0]


class Rule:
    __slots__ = ("mins", "delta", "out", "c0", "a", "touch")

    def __init__(self, mins, delta, out, c0, a):
        self.mins, self.delta, self.out, self.c0, self.a = mins, delta, out, c0, a


class SweepSim:
    def __init__(self, m, k=1, Pmax=8, M=3, gen=3, prove_steps=4000, nodes=True, back=0, units=True, rounds=True, W=10):
        self.m = m
        self.k = k
        self.back = back
        self.mm = BackMacro(m, k, back) if back else Macro(m, k)
        self.L = [[0, INF]]
        self.R = [[0, INF]]
        self.q = 0
        self.d = 1
        self.steps = 0
        self.nmacro = 0
        self.halted = None
        self.nonhalt = None
        self.Pmax, self.M, self.gen = Pmax, M, gen
        self.prove_steps = prove_steps
        self.nodes_on = nodes
        self.rules = {}
        self.nrules = self.nfail = self.ncross = self.nunits = self.npack = self.nmat = 0
        self.packfail = {}
        self.seen = {}
        self.units_on = units
        self.rounds_on = rounds
        self.W = W
        self.past = {}
        self.rrules = {}
        self.rfails = {}
        self.maxround = 20000
        self.nround = self.roundk = self.nrrules = 0
        self.nuapp = 0

    # ------------------------------------------------------------------ helpers
    @staticmethod
    def _near_is_left(stack_is_L):
        # in L the near end (top) is the rightmost unit; in R the leftmost
        return not stack_is_L

    def push_run(self, stack, b, c):
        """push a run onto a stack (top = nearest the head), merging with an equal plain neighbour"""
        top = stack[-1]
        if not isinstance(top, Node) and top[0] == b:
            if top[1] != INF:
                top[1] += c
        else:
            stack.append([b, c])

    def materialize(self, stack):
        """take the nearest run off the node on top of `stack` (rotating the node by one run)"""
        nd = stack.pop()
        is_L = stack is self.L
        self.nmat += 1
        if len(nd) < 3:
            units = [nd.pop_unit(True) for _ in range(len(nd))]
            runs = [r for u in units for r in u]
            seq = runs if is_L else runs[::-1]
            for b, c in seq:
                self.push_run(stack, b, c)
            return
        near, far = nd.rotate(not is_L)
        # far runs go below the node (they are farther from the head), far-first
        seq = far if is_L else far[::-1]
        for b, c in seq:
            self.push_run(stack, b, c)
        stack.append(nd)
        stack.append(near)

    def push_node(self, stack, nd):
        """put a node on top of a stack; an equal-template node already there absorbs it"""
        top = stack[-1]
        if isinstance(top, Node) and top.tmpl == nd.tmpl:
            self.merge_nodes(stack, nd)
        else:
            stack.append(nd)

    def merge_nodes(self, stack, nd):
        top = stack.pop()
        is_L = stack is self.L
        # top is farther from the head than nd; in L top is left of nd, in R right of it
        big, small = (top, nd) if len(top) >= len(nd) else (nd, top)
        big_left = (big is top) == is_L
        for j in range(big.V):
            sh = small.off[j] - big.off[j]
            conv = [x + sh for x in small.cols[j]]
            if big_left:
                big.cols[j].extend(conv)
            else:
                big.cols[j].extendleft(reversed(conv))
            big.sums[j] += sum(conv)
            big._mn[j] = None
        stack.append(big)

    # ------------------------------------------------------------------ basic macro step on a plain run
    def basic(self, stack, other):
        top = stack[-1]
        sym, cnt = top
        tr = self.mm.trans(self.q, sym, self.d)
        if tr[0] != "ok":
            if tr[0] == "halt":
                self.steps += tr[1]
                self.halted = tr
            else:
                self.nonhalt = "in-block loop"
            return
        _, ns, nq, nd, st = tr
        if nq == self.q and nd == self.d:
            if cnt == INF:
                self.nonhalt = "runs off to infinity"
                return
            stack.pop()
            self.steps += cnt * st
            self.push_run(other, ns, cnt)
            return
        if cnt != INF:
            if cnt == 1:
                stack.pop()
            else:
                top[1] = cnt - 1
        self.push_run(other if nd == self.d else stack, ns, 1)
        self.q = nq
        self.d = nd
        self.steps += st

    # ------------------------------------------------------------------ unit rules
    def prove(self, key):
        """key = (q, d, sig) with sig the template in tape order: (block, 'c', count) or (block, 'v', None)."""
        q0, d0, sig = key
        P = len(sig)
        mins = []
        tmpl_cnt = []
        V = 0
        for b, kd, v in sig:
            if kd == "c":
                tmpl_cnt.append(v)
            else:
                tmpl_cnt.append(Lin(0, {V: 1}))
                mins.append(1)
                V += 1
        SENT = ("S",)
        runs = [[b, c] for (b, _, _), c in zip(sig, tmpl_cnt)]
        if d0 == 1:
            A = [[SENT, 0]] + runs[::-1]   # ahead = R
            B = [[SENT, 0]]
        else:
            A = [[SENT, 0]] + runs          # ahead = L
            B = [[SENT, 0]]
        # the proof's own L/R
        Lp, Rp = (B, A) if d0 == 1 else (A, B)
        q, d = q0, d0
        steps = Lin(0)
        mm = self.mm
        touch_first = False

        def need_pos(e, extra):
            if isinstance(e, int):
                if e >= 1 + extra:
                    return
                raise ProofFail("small const")
            lo = e.c
            for v, a in e.a.items():
                if a < 0:
                    raise ProofFail("neg coef")
                lo += a * mins[v]
            if lo >= 1 + extra:
                return
            if len(e.a) == 1:
                (v, a), = e.a.items()
                if a == 1:
                    mins[v] = 1 + extra - e.c
                    return
            raise ProofFail("cannot bound")

        def push(stack, ns, cnt):
            o = stack[-1]
            if o[0] == ns:
                if isinstance(o[1], int) and isinstance(cnt, int):
                    o[1] += cnt
                elif isinstance(o[1], int):
                    o[1] = cnt.add(o[1])
                else:
                    o[1] = o[1].add(cnt)
            else:
                stack.append([ns, cnt])

        for _ in range(self.prove_steps):
            if d == d0 and len(A) == 1:
                if q == q0:
                    break
                raise ProofFail("other state at the far edge")
            stack, other = (Rp, Lp) if d == 1 else (Lp, Rp)
            if len(stack) == 1:
                raise ProofFail("read outside the unit")
            if stack is B and len(stack) == 2:
                touch_first = True
            top = stack[-1]
            sym, cnt = top
            tr = mm.trans(q, sym, d)
            if tr[0] != "ok":
                raise ProofFail("halt or loop in proof")
            _, ns, nq, nd, st = tr
            if nq == q and nd == d:
                stack.pop()
                steps = steps.add(cnt * st) if isinstance(cnt, int) else steps.add(cnt, st)
                push(other, ns, cnt)
                continue
            if isinstance(cnt, int):
                if cnt == 1:
                    stack.pop()
                else:
                    top[1] = cnt - 1
            else:
                need_pos(cnt, 1)
                top[1] = cnt.add(-1)
            push(other if nd == d else stack, ns, 1)
            q, d = nq, nd
            steps = steps.add(st)
        else:
            raise ProofFail("too long")
        outr = B[1:] if d0 == 1 else B[1:][::-1]
        out = []
        used = [0] * V
        delta = [0] * V
        for b, c in outr:
            if isinstance(c, int):
                out.append((b, "c", c))
                continue
            if len(c.a) == 0:
                out.append((b, "c", c.c))
                continue
            if len(c.a) != 1:
                raise ProofFail("mixed columns")
            (v, a), = c.a.items()
            if a != 1:
                raise ProofFail("coefficient")
            used[v] += 1
            delta[v] = c.c
            if mins[v] + c.c < 1:
                raise ProofFail("may vanish")
            out.append((b, "v", v))
        if any(u != 1 for u in used):
            raise ProofFail("column lost or doubled")
        if out[0][0] == out[-1][0]:
            raise ProofFail("units would merge")
        for (b1, _, _), (b2, _, _) in zip(out, out[1:]):
            if b1 == b2:
                raise ProofFail("runs merge inside the unit")
        if any(isinstance(x, Lin) and False for x in ()):
            pass
        r = Rule(mins, delta, out, steps.c, [steps.a.get(v, 0) for v in range(V)])
        r.touch = touch_first
        return r

    def get_rule(self, key):
        if key in self.rules:
            return self.rules[key]
        try:
            r = self.prove(key)
            self.nrules += 1
        except ProofFail:
            r = None
            self.nfail += 1
        self.rules[key] = r
        return r

    # ------------------------------------------------------------------ packing plain runs into a node
    def try_pack(self, stack):
        """look at the plain runs on top of `stack` (ahead of the head); if they repeat with period P for at least
        M units and a unit rule exists, pack the maximal stretch into a node (on top of the stack)."""
        is_L = stack is self.L
        n = len(stack)
        best = None
        for P in range(1, self.Pmax + 1):
            need = P * self.M
            if n - 1 < need:
                break
            ok = True
            for i in range(need):
                e = stack[-1 - i]
                if isinstance(e, Node) or e[1] == INF:
                    ok = False
                    break
                if i >= P and e[0] != stack[-1 - i + P][0]:
                    ok = False
                    break
            if not ok:
                continue
            # the observed units, nearest first, each as runs in tape order
            units = []
            for u in range(self.M):
                rs = [stack[-1 - u * P - i] for i in range(P)]
                if not is_L:
                    pass  # R: nearest first = leftmost first, already tape order
                else:
                    rs = rs[::-1]
                units.append(rs)
            sig = []
            for pos in range(P):
                cs = [u[pos][1] for u in units]
                if all(c == cs[0] for c in cs) and cs[0] < self.gen:
                    sig.append((units[0][pos][0], "c", cs[0]))
                else:
                    sig.append((units[0][pos][0], "v", None))
            if all(s[1] == "c" for s in sig):
                continue
            sig = tuple(sig)
            if sig[0][0] == sig[-1][0] and P > 1:
                continue
            key = (self.q, self.d, sig)
            if self.packfail.get(key, 0) > 2:
                continue
            r = self.get_rule(key)
            if r is None:
                self.packfail[key] = self.packfail.get(key, 0) + 1
                continue
            best = (P, sig)
            break
        if best is None:
            return False
        P, sig = best
        # collect the maximal stretch of units matching sig (blocks and constants)
        V = sum(1 for s in sig if s[1] == "v")
        units = []
        i = 0
        while True:
            if n - 1 - i - P < 0:
                break
            rs = [stack[-1 - i - t] for t in range(P)]
            if any(isinstance(e, Node) or e[1] == INF for e in rs):
                break
            if is_L:
                rs = rs[::-1]
            raw = []
            good = True
            for (b, kd, v), e in zip(sig, rs):
                if e[0] != b or (kd == "c" and e[1] != v):
                    good = False
                    break
                if kd == "v":
                    raw.append(e[1])
            if not good:
                break
            units.append(raw)
            i += P
        if len(units) < 2:
            return False
        # the run beyond the stretch must not merge with the node's far end (it differs, since runs alternate)
        del stack[len(stack) - i:]
        if is_L:
            units = units[::-1]          # tape order: L's nearest unit is the rightmost
        tmpl = [(b, kd, None) for b, kd, v in sig]
        col = 0
        tm = []
        for b, kd, v in sig:
            if kd == "c":
                tm.append((b, "c", v))
            else:
                tm.append((b, "v", col))
                col += 1
        nd = Node(tm, V, units=units)
        stack.append(nd)
        self.npack += 1
        return True

    # ------------------------------------------------------------------ crossing a node
    def cross(self, stack, other):
        nd = stack[-1]
        is_L = stack is self.L
        near_left = not is_L
        key = (self.q, self.d, nd.sig())
        r = self.get_rule(key)
        if r is None:
            self.materialize(stack)
            return
        cm = nd.colmap()
        if any(nd.colmin(cm[i]) < r.mins[i] for i in range(len(cm))):
            # find the first unit from the near end that breaks a minimum
            N = len(nd)
            k = 0
            while k < N:
                idx = k if near_left else N - 1 - k
                if any(nd.cols[cm[i]][idx] + nd.off[cm[i]] < r.mins[i] for i in range(len(cm))):
                    break
                k += 1
            if k == 0:
                self.materialize(stack)
                return
            stack.pop()
            part = nd.split(k, near_left)
            stack.append(nd)
            stack.append(part)
            nd = part
        stack.pop()
        N = len(nd)
        st = N * r.c0
        for i, j in enumerate(cm):
            if r.a[i]:
                st += r.a[i] * (nd.sums[j] + N * nd.off[j])
        self.steps += st
        for i, j in enumerate(cm):
            nd.off[j] += r.delta[i]
        nd.tmpl = [(b, kd, v if kd == "c" else cm[v]) for b, kd, v in r.out]
        self.ncross += 1
        self.nunits += N
        self.push_node(other, nd)


    # ------------------------------------------------------------------ round jumps (cycles over nodes)
    def wsig(self):
        """the local shape: state, direction and the W nearest elements of each side (a node by its template)"""
        W = self.W

        def sh(stack):
            out = []
            for e in stack[-W:]:
                if isinstance(e, Node):
                    out.append(("n", tuple(e.tmpl)))
                else:
                    out.append(e[0] if e[1] != INF else "inf")
            return tuple(out)
        return (self.q, self.d, sh(self.L), sh(self.R))

    def snapshot(self):
        def sn(stack):
            out = []
            for e in stack[-self.W:]:
                if isinstance(e, Node):
                    out.append(("n", e, len(e), [e.colmin(j) for j in range(e.V)],
                                [e.sums[j] + len(e) * e.off[j] for j in range(e.V)]))
                else:
                    out.append(("r", e[0], e[1]))
            return out
        return (sn(self.L), sn(self.R), len(self.L), len(self.R))

    def prove_round(self, old, cur, maxsteps):
        """symbolic replay of one round from the old window.  Returns a rule or raises ProofFail."""
        oL, oR, _, _ = old
        cL, cR, _, _ = cur
        nv = 0
        mins = []
        home = []          # per variable: (kind, side, index, column) kind 'r' run count, 'm' node min, 't' node sum, 'n' node length
        SENT = ["S", 0]

        def newvar(h, m=1):
            nonlocal nv
            mins.append(m)
            home.append(h)
            nv += 1
            return Lin(0, {nv - 1: 1})
        sides = []
        for si, (o, c) in enumerate(((oL, cL), (oR, cR))):
            st = [SENT]
            for i, (eo, ec) in enumerate(zip(o, c)):
                if eo[0] == "r":
                    b, cnt = eo[1], eo[2]
                    if cnt == INF:
                        st.append([b, INF])
                    elif cnt != ec[2] or cnt >= self.gen:
                        st.append([b, newvar(("r", si, i, None))])
                    else:
                        st.append([b, cnt])
                else:
                    nd = eo[1]
                    if eo[2] != ec[2]:
                        raise ProofFail("node length changed")
                    sym = {"tmpl": list(nd.tmpl), "N": newvar(("n", si, i, None)),
                           "mu": [newvar(("m", si, i, j)) for j in range(nd.V)],
                           "T": [newvar(("t", si, i, j), 0) for j in range(nd.V)], "V": nd.V, "home": (si, i)}
                    st.append(sym)
            sides.append(st)
        L, R = sides
        start = ([self._shape(e) for e in L], [self._shape(e) for e in R])
        snapL = [self._val(e) for e in L]
        snapR = [self._val(e) for e in R]
        q, d = self.q0, self.d0
        steps = Lin(0)
        mm = self.mm

        def need_pos(e, extra):
            if isinstance(e, int):
                if e == INF or e >= 1 + extra:
                    return
                raise ProofFail("small const")
            lo = e.c
            for v, a in e.a.items():
                if a < 0:
                    raise ProofFail("neg coef")
                lo += a * mins[v]
            if lo >= 1 + extra:
                return
            if len(e.a) == 1:
                (v, a), = e.a.items()
                if a == 1:
                    mins[v] = 1 + extra - e.c
                    return
            raise ProofFail("cannot bound")

        def add(x, y):
            if isinstance(x, int) and isinstance(y, int):
                return x + y
            if isinstance(x, int):
                return y.add(x)
            return x.add(y)

        def push(stack, ns, cnt):
            o = stack[-1]
            if isinstance(o, list) and o[0] == ns:
                if o[1] != INF:
                    o[1] = add(o[1], cnt)
            else:
                stack.append([ns, cnt])
        n = 0
        while True:
            if n > 0 and q == self.q0 and d == self.d0 and \
                    [self._shape(e) for e in L] == start[0] and [self._shape(e) for e in R] == start[1]:
                break
            n += 1
            if n > maxsteps:
                raise ProofFail("round too long")
            stack, other = (R, L) if d == 1 else (L, R)
            top = stack[-1]
            if top is SENT:
                raise ProofFail("left the window")
            if isinstance(top, dict):
                r = self.get_rule((q, d, tuple((b, k, v if k == "c" else None) for b, k, v in top["tmpl"])))
                if r is None:
                    raise ProofFail("node without rule")
                cm = [v for b, k, v in top["tmpl"] if k == "v"]
                for i, j in enumerate(cm):
                    need_pos(top["mu"][j], r.mins[i] - 1)
                steps = steps.add(top["N"], r.c0)
                for i, j in enumerate(cm):
                    if r.a[i]:
                        steps = steps.add(top["T"][j], r.a[i])
                    top["T"][j] = top["T"][j].add(top["N"], r.delta[i])
                    top["mu"][j] = top["mu"][j].add(r.delta[i])
                top["tmpl"] = [(b, kd, v if kd == "c" else cm[v]) for b, kd, v in r.out]
                stack.pop()
                other.append(top)
                continue
            sym, cnt = top
            tr = mm.trans(q, sym, d)
            if tr[0] != "ok":
                raise ProofFail("halt in round")
            _, ns, nq, nd_, st = tr
            if nq == q and nd_ == d:
                if cnt == INF:
                    raise ProofFail("inf")
                stack.pop()
                steps = steps.add(cnt * st) if isinstance(cnt, int) else steps.add(cnt, st)
                push(other, ns, cnt)
                continue
            if cnt != INF:
                if isinstance(cnt, int):
                    if cnt == 1:
                        stack.pop()
                    else:
                        top[1] = cnt - 1
                else:
                    need_pos(cnt, 1)
                    top[1] = cnt.add(-1)
            push(other if nd_ == d else stack, ns, 1)
            q, d = nq, nd_
            steps = steps.add(st)
        # compare with the start: every element the same, counts changed by constants
        deltas = [0] * nv
        for stk, snap in ((L, snapL), (R, snapR)):
            for e, s0 in zip(stk, snap):
                if e is SENT:
                    continue
                if isinstance(e, dict):
                    if e is not s0[0] or e["tmpl"] != s0[1]:
                        raise ProofFail("node moved or changed")
                    for j in range(e["V"]):
                        dm = e["mu"][j]
                        v0 = s0[2][j]
                        (vv, a), = v0.a.items()
                        if len(dm.a) != 1 or dm.a.get(vv) != 1:
                            raise ProofFail("node min not a shift")
                        deltas[vv] = dm.c
                    continue
                c, c0 = e[1], s0
                if isinstance(c0, int):
                    if c != c0:
                        raise ProofFail("const changed")
                    continue
                if isinstance(c, int) or len(c.a) != 1 or list(c.a.values())[0] != 1 or list(c.a)[0] != list(c0.a)[0]:
                    raise ProofFail("run not a shift")
                deltas[list(c0.a)[0]] = c.c
        # a node must not move during the round (checked above); its T changes by N * delta(mu)
        return {"mins": mins, "deltas": deltas, "home": home, "steps": steps, "nv": nv}

    @staticmethod
    def _shape(e):
        if isinstance(e, dict):
            return ("n", tuple(e["tmpl"]))
        if e[0] == "S":
            return "S"
        return e[0] if e[1] != INF else "inf"

    @staticmethod
    def _val(e):
        if isinstance(e, dict):
            return (e, list(e["tmpl"]), list(e["mu"]))
        if e[0] == "S":
            return None
        return e[1]

    def apply_round(self, rule):
        """apply k rounds at once to the current window (whose shape equals the rule's)"""
        W = self.W
        sides = (self.L[-W:], self.R[-W:])
        val = []
        for (kind, si, i, j) in rule["home"]:
            e = sides[si][i]
            if kind == "r":
                if isinstance(e, Node) or e[1] == INF:
                    return False
                val.append(e[1])
            else:
                if not isinstance(e, Node):
                    return False
                if kind == "n":
                    val.append(len(e))
                elif kind == "m":
                    val.append(e.colmin(j))
                else:
                    val.append(e.sums[j] + len(e) * e.off[j])
        mins, deltas = rule["mins"], rule["deltas"]
        for x, m in zip(val, mins):
            if x < m:
                return False
        # constants of the window must match: checked by the shape plus the constant runs
        for si, stk in enumerate(sides):
            for i, e in enumerate(stk):
                c = rule["consts"][si][i]
                if c is not None and (isinstance(e, Node) or e[1] != c):
                    return False
        k = None
        for v in range(rule["nv"]):
            dl = deltas[v]
            kind = rule["home"][v][0]
            if kind == "t":
                continue
            if dl < 0:
                kk = (val[v] - mins[v]) // (-dl) + 1
                if k is None or kk < k:
                    k = kk
        if k is None:
            self.nonhalt = "round repeats forever"
            return True
        if k < 2:
            return False
        # per-round change of every variable: runs and mins by delta, sums T by N * delta(mu of the same column)
        dv = [0] * rule["nv"]
        idx = {h: v for v, h in enumerate(rule["home"])}
        for v, (kind, si, i, j) in enumerate(rule["home"]):
            if kind in ("r", "m"):
                dv[v] = deltas[v]
            elif kind == "t":
                dv[v] = val[idx[("n", si, i, None)]] * deltas[idx[("m", si, i, j)]]
        st = rule["steps"]
        s0 = st.c + sum(a * val[v] for v, a in st.a.items())
        ds = sum(a * dv[v] for v, a in st.a.items())
        self.steps += k * s0 + ds * (k * (k - 1) // 2)
        for v, (kind, si, i, j) in enumerate(rule["home"]):
            e = sides[si][i]
            if kind == "r":
                e[1] += k * deltas[v]
            elif kind == "m":
                e.off[j] += k * deltas[v]
        self.nround += 1
        self.roundk += k
        return True

    def round_check(self):
        """called before each macro step: jump rounds when the window shape recurs"""
        sig = self.wsig()
        rl = self.rrules.get(sig)
        if rl:
            for r in rl:
                if self.apply_round(r):
                    self.past.clear()
                    return True
        old = self.past.get(sig)
        snap = self.snapshot()
        if old is not None:
            nl = self.nmacro - old[1]
            if nl == old[2] and self.rfails.get(sig, 0) < 3 and nl <= self.maxround:
                self.q0, self.d0 = self.q, self.d
                try:
                    r = self.prove_round(old[0], snap, 20 * nl + 1000)
                    r["consts"] = self._consts(old[0], r)
                    self.rrules.setdefault(sig, []).append(r)
                    self.nrrules += 1
                    if self.apply_round(r):
                        self.past.clear()
                        return True
                except ProofFail:
                    self.rfails[sig] = self.rfails.get(sig, 0) + 1
        self.past[sig] = (snap, self.nmacro, self.nmacro - old[1] if old is not None else 0)
        if len(self.past) > 50000:
            self.past.clear()
        return False

    def _consts(self, old, r):
        homes = set((si, i) for (kind, si, i, j) in r["home"] if kind == "r")
        out = []
        for si, side in enumerate(old[:2]):
            cs = []
            for i, e in enumerate(side):
                if e[0] == "r" and (si, i) not in homes:
                    cs.append(e[2])
                else:
                    cs.append(None)
            out.append(cs)
        return out

    # ------------------------------------------------------------------ main loop
    def step(self):
        self.nmacro += 1
        if self.rounds_on and self.round_check():
            return
        if self.d == 1:
            stack, other = self.R, self.L
        else:
            stack, other = self.L, self.R
        top = stack[-1]
        if isinstance(top, Node):
            self.cross(stack, other)
            return
        if self.nodes_on and len(stack) > self.M + 1 and self.try_pack(stack):
            return
        if self.units_on and self.try_unit(stack, other):
            return
        self.basic(stack, other)

    def try_unit(self, stack, other):
        """apply a proved unit rule to the next P plain runs (one unit, not a node)"""
        is_L = stack is self.L
        n = len(stack)
        seen = self.seen
        best = None
        for P in range(self.Pmax, 1, -1):
            if n - 1 < P:
                continue
            rs = stack[n - P:] if is_L else stack[n - P:][::-1]
            ok = True
            sig = []
            for e in rs:
                if isinstance(e, Node) or e[1] == INF:
                    ok = False
                    break
                sig.append((e[0], "c", e[1]) if e[1] < self.gen else (e[0], "v", None))
            if not ok:
                continue
            if all(x[1] == "c" for x in sig):
                continue
            key = (self.q, self.d, tuple(sig))
            r = self.rules.get(key, 0)
            if r == 0:
                c = seen.get(key, 0) + 1
                seen[key] = c
                if c < 3:
                    continue
                r = self.get_rule(key)
            if r is None:
                continue
            xs = [e[1] for e, x in zip(rs, sig) if x[1] == "v"]
            if any(x < m for x, m in zip(xs, r.mins)):
                continue
            if r.touch:
                bt = other[-1]
                bb = None if isinstance(bt, Node) else bt[0]
                if bb == r.out[0 if self.d == 1 else -1][0]:
                    continue
            best = (P, r, xs)
            break
        if best is None:
            return False
        P, r, xs = best
        del stack[n - P:]
        st = r.c0
        for a, x in zip(r.a, xs):
            st += a * x
        self.steps += st
        outs = [(b, v if kd == "c" else xs[v] + r.delta[v]) for b, kd, v in r.out]
        seq = outs if self.d == 1 else outs[::-1]
        for b, c in seq:
            self.push_run(other, b, c)
        self.nuapp += 1
        return True

    def run(self, max_macro=None, stop_steps=None, seconds=None, every=None):
        t0 = time.time()
        while self.halted is None and self.nonhalt is None:
            if max_macro is not None and self.nmacro >= max_macro:
                break
            if stop_steps is not None and self.steps >= stop_steps:
                break
            if seconds is not None and (self.nmacro & 1023) == 0 and time.time() - t0 > seconds:
                break
            self.step()
            if every is not None:
                every(self)

    # ------------------------------------------------------------------ views
    def runs(self):
        """the whole tape as plain runs: (L, R) with L far-first (leftmost first) and R near-first (leftmost first)"""
        def expand(stack, is_L):
            out = []
            for e in stack:
                if isinstance(e, Node):
                    seq = []
                    for i in range(len(e)):
                        for b, kd, v in e.tmpl:
                            seq.append((b, v if kd == "c" else e.cols[v][i] + e.off[v]))
                    if not is_L:
                        seq = seq[::-1]
                    out.extend(seq)
                else:
                    out.append((e[0], e[1]))
            return out
        Lr = expand(self.L, True)
        Rr = expand(self.R, False)[::-1]
        if self.back:   # put the carried blocks back on the tape, behind the head
            bl = self.mm.backs(self.q)          # nearest first
            if self.d == 1:
                Lr = Lr + [(b, 1) for b in bl[::-1]]
            else:
                Rr = [(b, 1) for b in bl] + Rr
        return Lr, Rr

    def cells(self):
        """(left cells, right cells) without the infinite blank runs; right cells start at the head"""
        k = self.k
        Lr, Rr = self.runs()

        def bits(b):
            return [(b >> (k - 1 - i)) & 1 for i in range(k)]
        lc = []
        for b, c in Lr:
            if c == INF:
                continue
            lc.extend(bits(b) * c)
        rc = []
        for b, c in Rr:
            if c == INF:
                continue
            rc.extend(bits(b) * c)
        return lc, rc

    def state(self):
        return self.mm.state(self.q) if self.back else self.q

    def describe(self, maxlen=400):
        k = self.k

        def w(b):
            return format(b, "0%db" % k)

        def show(stack, is_L):
            parts = []
            for e in stack[1:]:
                if isinstance(e, Node):
                    parts.append("[%d x %s]" % (len(e), " ".join(
                        "%s^%s" % (w(b), v if kd == "c" else "x%d" % v) for b, kd, v in e.tmpl)))
                else:
                    parts.append("%s^%d" % (w(e[0]), e[1]))
            return parts
        l = show(self.L, True)
        r = show(self.R, False)[::-1]
        s = " ".join(l) + " %s%s " % ("ABCDEFGH"[self.state()], ">" if self.d == 1 else "<") + " ".join(r[::-1][::-1])
        return s if len(s) <= maxlen else s[:maxlen] + " ..."


def main(argv):
    import math
    sys.set_int_max_str_digits(0)
    m = argv[0]
    ka = argv[1] if len(argv) > 1 and not argv[1].startswith("-") else "2"
    k, _, w = ka.partition("b")
    k = int(k)
    back = (int(w) if w else 1) if _ else 0
    secs = float(argv[2]) if len(argv) > 2 and not argv[2].startswith("-") else 60
    stop = None
    nodes = "--no-nodes" not in argv
    if "--stop" in argv:
        stop = int(float(argv[argv.index("--stop") + 1]))
    s = SweepSim(m, k, nodes=nodes, back=back)
    t0 = time.time()
    last = t0
    while s.halted is None and s.nonhalt is None and time.time() - t0 < secs:
        s.run(max_macro=s.nmacro + 200000, stop_steps=stop)
        if stop is not None and s.steps >= stop:
            break
        if time.time() - last > 10:
            last = time.time()
            print("  %.0fs macro %d log10steps %.2f rules %d/%d crossings %d units %d" % (
                time.time() - t0, s.nmacro, math.log10(max(s.steps, 1)), s.nrules, s.nfail, s.ncross, s.nunits), flush=True)
    print("K", k, "macro", s.nmacro, "steps", s.steps if s.steps < 10 ** 30 else "10^%.2f" % math.log10(s.steps),
          "rules %d failed %d packs %d crossings %d units %d materialized %d unit-rules %d rounds %d/%d (k total %d)" % (
              s.nrules, s.nfail, s.npack, s.ncross, s.nunits, s.nmat, s.nuapp, s.nrrules, s.nround, s.roundk),
          "%.0fs" % (time.time() - t0), "HALT" if s.halted else (s.nonhalt or "open"))
    if "--show" in argv:
        print(s.describe(2000))


if __name__ == "__main__":
    main(sys.argv[1:])
