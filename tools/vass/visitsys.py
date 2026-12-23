"""Visit rules as a counter system.

Reads the generated visit rules of a machine (`holdouts/<machine>/lean/VisitRules.lean`, written by
tools/ruledraft/autoprove.py), and turns them into a counter system: one mode per rule (the tape has the shape of
that rule's left side, the counters are its exponents), and for each mode the list of what happens after the rule
fires: the result has the shape of another rule (an edge with an affine counter update) or of none (an *exit*).
Optionally the exits are followed on the Turing machine itself and fitted to *draft exit rules*.

Nothing here is a proof. The rule statements are Lean theorems, and each one is re-checked here by direct
simulation on sample values; the chaining (which rule the result of a rule matches, for which exponents) is
computed on a grid of exponent values and assumed uniform above the grid's threshold; the draft exit rules are
fitted to simulated samples.
"""
import itertools
import os
import re
from fractions import Fraction

# ----------------------------------------------------------------------------------------------- machine


def parse_tm(name):
    """'1RB1LC_...' -> table[state][symbol] = (write, move, next) or None for the halting transition."""
    table = []
    for part in name.split("_"):
        row = []
        for i in (0, 3):
            t = part[i:i + 3]
            row.append(None if "-" in t else (int(t[0]), 1 if t[1] == "R" else -1, ord(t[2]) - 65))
        table.append(row)
    return table


class Conf:
    """A configuration. `left` and `right` are lists of cells with the cell nearest the head LAST; the head reads
    right[-1]. A side that ends in blank tape is kept without its far zeros; a side that ends in unknown context
    has `ctx` True (reading past its known cells stops the run)."""
    __slots__ = ("state", "left", "right", "lctx", "rctx")

    def __init__(self, state, left, right, lctx=False, rctx=False):
        self.state, self.left, self.right, self.lctx, self.rctx = state, left, right, lctx, rctx
        self.norm()

    def norm(self):
        if not self.lctx:
            l = self.left
            i = 0
            while i < len(l) and l[i] == 0:
                i += 1
            if i:
                del l[:i]
        if not self.rctx:
            r = self.right
            i = 0
            while i < len(r) and r[i] == 0:
                i += 1
            if i:
                del r[:i]

    def key(self):
        self.norm()
        return (self.state, tuple(self.left), tuple(self.right), self.lctx, self.rctx)

    def copy(self):
        return Conf(self.state, list(self.left), list(self.right), self.lctx, self.rctx)


def run(table, conf, max_steps, stop=None):
    """Runs `conf` in place. Returns (reason, steps): 'halt' (steps counts the halting transition), 'peek' (the
    head needs a cell of the unknown context), 'stop' (stop(conf) was true; checked before each step, not at step
    0) or 'limit'."""
    left, right = conf.left, conf.right
    state = conf.state
    n = 0
    while n < max_steps:
        if right:
            sym = right[-1]
        elif conf.rctx:
            conf.state = state
            return "peek", n
        else:
            sym = 0
            right.append(0)
        tr = table[state][sym]
        if tr is None:
            conf.state = state
            return "halt", n + 1
        w, mv, state = tr
        if mv == 1:
            right.pop()
            if w or left or conf.lctx:
                left.append(w)
        else:
            right[-1] = w
            if left:
                right.append(left.pop())
            elif conf.lctx:
                conf.state = state
                return "peek", n + 1
            else:
                if not conf.rctx and len(right) == 1 and w == 0:
                    right.pop()
                right.append(0)
        n += 1
        if stop is not None:
            conf.state = state
            if stop(conf):
                return "stop", n
    conf.state = state
    return "limit", n


# ----------------------------------------------------------------------------------------------- patterns

TOK = re.compile(r"\((?P<w>[01]+)\)\^(?:(?P<md>\d+)\*)?(?P<var>[A-Za-z_]\w*)(?:\+(?P<c>\d+))?$")
TOKC = re.compile(r"\((?P<w>[01]+)\)\^(?P<k>\d+)$")


class Pattern:
    """`0^inf B> 1 (011)^v1+2 (1)^v2+2 0^inf`. Each side is a list of tokens from the head outwards:
    ('lit', cells) or ('blk', word, md, var, c) for word^(md*var + c); words are stored as read outwards."""

    def __init__(self, text):
        self.text = text
        toks = text.split()
        hi = [i for i, t in enumerate(toks) if re.fullmatch(r"[A-F]>|<[A-F]", t)]
        if len(hi) != 1:
            raise ValueError("no head in " + text)
        h = hi[0]
        head = toks[h]
        ltoks, rtoks = toks[:h], toks[h + 1:]
        self.lctx = self.rctx = False
        if ltoks and ltoks[0] in ("0^inf", "L"):
            self.lctx = ltoks[0] == "L"
            ltoks = ltoks[1:]
        else:
            raise ValueError("left end missing in " + text)
        if rtoks and rtoks[-1] in ("0^inf", "R"):
            self.rctx = rtoks[-1] == "R"
            rtoks = rtoks[:-1]
        else:
            raise ValueError("right end missing in " + text)
        self.state = ord(head.strip("<>")) - 65
        self.left = [self._tok(t, True) for t in reversed(ltoks)]
        self.right = [self._tok(t, False) for t in rtoks]
        if head.startswith("<"):  # head on the cell to its left: move that cell to the right side
            cell = self._take_first(self.left)
            self.right.insert(0, ("lit", (cell,)))
        self.vars = []
        for t in self.left + self.right:
            if t[0] == "blk" and t[3] not in self.vars:
                self.vars.append(t[3])

    @staticmethod
    def _take_first(side):
        if not side or side[0][0] != "lit":
            raise ValueError("'<X' head needs a literal cell on its left")
        cells = side[0][1]
        if len(cells) == 1:
            side.pop(0)
        else:
            side[0] = ("lit", cells[1:])
        return cells[0]

    @staticmethod
    def _tok(t, rev):
        if t in ("0", "1"):
            return ("lit", (int(t),))
        m = TOKC.match(t)
        if m:
            w = [int(ch) for ch in m.group("w")] * int(m.group("k"))
            return ("lit", tuple(reversed(w)) if rev else tuple(w))
        m = TOK.match(t)
        if not m:
            raise ValueError("bad token " + t)
        w = tuple(int(ch) for ch in m.group("w"))
        if rev:
            w = tuple(reversed(w))
        return ("blk", w, int(m.group("md") or 1), m.group("var"), int(m.group("c") or 0))

    def _side(self, toks, env):
        out = []
        for t in toks:
            if t[0] == "lit":
                out.extend(t[1])
            else:
                out.extend(t[1] * (t[2] * env[t[3]] + t[4]))
        out.reverse()  # nearest the head last
        return out

    def instantiate(self, env, lpad=None, rpad=None):
        """The configuration for the exponent values `env`. A context side gets the cells `lpad`/`rpad` (given
        from the head outwards) and stays a context side."""
        left = self._side(self.left, env)
        right = self._side(self.right, env)
        if self.lctx and lpad:
            left = list(reversed(lpad)) + left
        if self.rctx and rpad:
            right = list(reversed(rpad)) + right
        return Conf(self.state, left, right, self.lctx, self.rctx)

    def match(self, conf):
        """All exponent assignments under which `conf` is an instance of this pattern. Returns (list of env,
        peek) where peek says that some attempt needed cells of an unknown context."""
        if conf.state != self.state:
            return [], False
        peek = [False]
        outs = []
        ls = list(reversed(conf.left))
        rs = list(reversed(conf.right))
        for env1 in _match_side(self.left, ls, conf.lctx, self.lctx, {}, peek):
            for env2 in _match_side(self.right, rs, conf.rctx, self.rctx, env1, peek):
                if env2 not in outs:
                    outs.append(env2)
        return outs, peek[0]

    def anchored(self):
        """A cheap necessary condition: which sides must be empty for a match ('L', 'R' or '')."""
        s = ""
        if not self.lctx and not self.left:
            s += "L"
        if not self.rctx and all(t[0] == "lit" and not any(t[1]) for t in self.right):
            s += "R"
        return s


def _match_side(toks, cells, cells_ctx, pat_ctx, env, peek):
    """cells: from the head outwards; beyond them blank (or unknown if cells_ctx)."""
    n = len(cells)

    def get(i):
        if i < n:
            return cells[i]
        return None if cells_ctx else 0

    def rec(ti, pos, env):
        if ti == len(toks):
            if pat_ctx:
                yield env
            elif cells_ctx:
                peek[0] = True  # the pattern says blank, the configuration says unknown
            elif pos >= n or not any(cells[pos:]):
                yield env
            return
        t = toks[ti]
        if t[0] == "lit":
            for j, c in enumerate(t[1]):
                g = get(pos + j)
                if g is None:
                    peek[0] = True
                    return
                if g != c:
                    return
            yield from rec(ti + 1, pos + len(t[1]), env)
            return
        _, w, md, var, c = t
        lw = len(w)
        k = 0
        p = pos
        fixed = env.get(var)
        limit = (n - pos) // lw + c + 2
        while True:
            if k >= c and (k - c) % md == 0:
                v = (k - c) // md
                if fixed is None:
                    e2 = dict(env)
                    e2[var] = v
                    yield from rec(ti + 1, p, e2)
                elif fixed == v:
                    yield from rec(ti + 1, p, env)
            if k > limit:
                return
            for j in range(lw):
                g = get(p + j)
                if g is None:
                    peek[0] = True
                    return
                if g != w[j]:
                    return
            k += 1
            p += lw

    yield from rec(0, 0, env)


# ----------------------------------------------------------------------------------------------- rules

DOC = re.compile(r"Visit rule: `([^`]*)` to `([^`]*)`(?: \(applies to (\d+) of the (\d+))?")
THM = re.compile(r"^theorem (\w+)")
STEPS = re.compile(r"^\s*steps \((.*?)\)\s*⟨")


class Rule:
    def __init__(self, name, start, end, steps, count=0):
        self.name, self.count = name, count
        self.lhs, self.rhs = Pattern(start), Pattern(end)
        self.vars = list(self.lhs.vars)
        for v in self.rhs.vars:
            if v not in self.vars:
                raise ValueError("%s: %s only on the right side" % (name, v))
        self.steps_src = steps
        self.full = not (self.lhs.lctx or self.lhs.rctx)

    def steps(self, env):
        return eval(self.steps_src, {"__builtins__": {}}, dict(env))


def read_rules(path):
    """The generated visit rules of a VisitRules.lean file (theorems with a 'Visit rule:' docstring)."""
    rules = []
    lines = open(path, encoding="utf-8").read().split("\n")
    i = 0
    while i < len(lines):
        m = DOC.search(lines[i])
        if m and i + 2 < len(lines):
            t = THM.match(lines[i + 1])
            s = STEPS.match(lines[i + 2])
            if t and s:
                rules.append(Rule(t.group(1), m.group(1), m.group(2), s.group(1), int(m.group(3) or 0)))
        i += 1
    return rules


def check_rule(table, rule, samples=((0,), (1,), (2,), (3,), (5,))):
    """Simulates the rule on sample exponent values (the same value for every variable, plus mixed ones).
    Returns the number of instances checked; raises on a mismatch."""
    envs = []
    n = len(rule.vars)
    for (s,) in samples:
        envs.append({v: s for v in rule.vars})
    for i in range(n):
        envs.append({v: (4 if j == i else 1) for j, v in enumerate(rule.vars)})
    done = 0
    for env in envs:
        for lpad, rpad in (((1, 0, 1, 1), (0, 1, 1, 0)), ((0, 0, 1), (1, 1, 0, 1))):
            a = rule.lhs.instantiate(env, lpad, rpad)
            b = rule.rhs.instantiate(env, lpad, rpad)
            reason, n_ = run(table, a, rule.steps(env))
            if reason != "limit" or a.key() != b.key():
                raise AssertionError("%s fails at %s: %s after %d steps" % (rule.name, env, reason, n_))
            done += 1
            if rule.full:
                break
    return done


# ----------------------------------------------------------------------------------------------- affine fits


def fit_affine(xs, ys):
    """xs: list of tuples (inputs), ys: list of numbers. Returns (coeffs, const) with exact rationals such that
    y = coeffs.x + const on every sample, or None. Inputs that do not vary get coefficient 0."""
    if not xs:
        return None
    n = len(xs[0])
    vary = [i for i in range(n) if len({x[i] for x in xs}) > 1]
    rows = [[Fraction(x[i]) for i in vary] + [Fraction(1), Fraction(y)] for x, y in zip(xs, ys)]
    m = len(vary) + 1
    piv = []
    r = 0
    for c in range(m):
        p = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        pv = rows[r][c]
        rows[r] = [a / pv for a in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
    for i in range(r, len(rows)):
        if rows[i][m] != 0:
            return None
    sol = [Fraction(0)] * m
    for i, c in enumerate(piv):
        sol[c] = rows[i][m]
    coeffs = [Fraction(0)] * n
    for j, i in enumerate(vary):
        coeffs[i] = sol[j]
    return coeffs, sol[m - 1]


INF = float("inf")


class Edge:
    """From mode `src`, for counters in the box `lo <= v <= hi` (and v[i] % m == r for each (i, m, r) in `res`):
    go to `dst` (a mode index, 'GAP', 'PEEK', 'HALT' or 'LIMIT') with new counters A.v + b."""

    def __init__(self, src, lo, hi, dst, A=None, b=None, level="chain", res=(), info=None):
        self.src, self.lo, self.hi, self.dst = src, list(lo), list(hi), dst
        self.A, self.b, self.level, self.res, self.info = A, b, level, tuple(res), info or {}

    def holds(self, v):
        return all(l <= x <= h for l, x, h in zip(self.lo, v, self.hi)) and \
            all(v[i] % m == r for i, m, r in self.res)

    def apply(self, v):
        out = []
        for row, c in zip(self.A, self.b):
            y = sum(a * x for a, x in zip(row, v)) + c
            if y.denominator != 1 or y < 0:
                raise ValueError("edge gives a non-natural counter")
            out.append(int(y))
        return out

    def guard_text(self, names):
        parts = []
        for n, l, h in zip(names, self.lo, self.hi):
            if l == h:
                parts.append("%s = %d" % (n, l))
            elif h == INF:
                if l > 0:
                    parts.append("%s >= %d" % (n, l))
            else:
                parts.append("%d <= %s <= %d" % (l, n, h))
        for i, m, r in self.res:
            parts.append("%s mod %d = %d" % (names[i], m, r))
        return ", ".join(parts) or "always"

    def update_text(self, names, dnames):
        if self.A is None:
            return ""
        outs = []
        for dn, row, c in zip(dnames, self.A, self.b):
            terms = []
            for n, a in zip(names, row):
                if a == 1:
                    terms.append(n)
                elif a != 0:
                    terms.append("%s*%s" % (a, n))
            if c != 0 or not terms:
                terms.append(str(c))
            outs.append("%s := %s" % (dn, " + ".join(terms).replace("+ -", "- ")))
        return ", ".join(outs)


def _boxes(cells, T):
    """Greedy decomposition of a set of grid cells (tuples with entries 0..T, T meaning '>= T') into boxes.
    `cells` maps cell -> label; a box only joins cells of one label. Yields (lo, hi, label, cells)."""
    left = dict(cells)
    while left:
        start = min(left)
        label = left[start]
        lo, hi = list(start), list(start)
        for i in range(len(start)):
            while hi[i] < T:
                hi[i] += 1
                if not all(left.get(c) == label for c in itertools.product(*[range(a, b + 1) for a, b in zip(lo, hi)])):
                    hi[i] -= 1
                    break
        members = list(itertools.product(*[range(a, b + 1) for a, b in zip(lo, hi)]))
        for c in members:
            del left[c]
        yield lo, [INF if h == T else h for h in hi], label, members


class System:
    """The counter system of a machine's visit rules."""

    def __init__(self, machine, rules, grid_budget=60000):
        self.machine = machine
        self.table = parse_tm(machine)
        # full-tape rules first: a configuration with blank ends is matched against them before context rules
        self.rules = sorted(rules, key=lambda r: (not r.full,))
        self.edges = []
        self.notes = []
        self.T = None
        self.grid_budget = grid_budget
        self.init = None

    # -- matching a configuration against the rules' left sides
    def match(self, conf):
        peek = False
        for i, r in enumerate(self.rules):
            envs, p = r.lhs.match(conf)
            peek = peek or p
            if envs:
                if len(envs) > 1:
                    self.notes.append("ambiguous match of %s" % r.name)
                return i, [envs[0][v] for v in r.vars]
        return ("PEEK" if peek else "GAP"), None

    def _threshold(self):
        t = 1
        for r in self.rules:
            for p in (r.lhs, r.rhs):
                for side in (p.left, p.right):
                    for tok in side:
                        if tok[0] == "blk":
                            t = max(t, -(-tok[4] // tok[2]) + 1)
                        else:
                            t = max(t, 1)
        return t + 1

    def build(self):
        """The chain edges: what the right side of each rule matches."""
        self.edges = []
        T0 = self._threshold()
        for si, r in enumerate(self.rules):
            n = len(r.vars)
            T = T0
            while n and (T + 3) ** n > self.grid_budget and T > 2:
                T -= 1
            if n and (T + 3) ** n > 20 * self.grid_budget:
                self.notes.append("%s: %d counters, too many for the grid; its results are an open exit" % (r.name, n))
                self.edges.append(Edge(si, [0] * n, [INF] * n, "GAP", info={"why": "too many counters for the grid"}))
                continue
            if T < T0:
                self.notes.append("%s: grid threshold lowered from %d to %d (%d counters)" % (r.name, T0, T, n))
            G = T + 2
            outcome = {}
            for v in itertools.product(range(G + 1), repeat=n):
                conf = r.rhs.instantiate(dict(zip(r.vars, v)))
                outcome[v] = self.match(conf)
            cells = {}
            for v, (dst, _) in outcome.items():
                cell = tuple(min(x, T) for x in v)
                if cells.setdefault(cell, dst) != dst:
                    cells[cell] = "MIXED"
            for lo, hi, dst, members in _boxes(cells, T):
                if dst == "MIXED":
                    self.notes.append("%s: outcome not uniform above the threshold in box %s..%s" % (r.name, lo, hi))
                    self.edges.append(Edge(si, lo, hi, "GAP", info={"why": "not uniform"}))
                    continue
                if not isinstance(dst, int):
                    self.edges.append(Edge(si, lo, hi, dst))
                    continue
                pts = [v for v in outcome if all(l <= x <= h for l, x, h in zip(lo, v, hi))]
                m = len(self.rules[dst].vars)
                A, b = [], []
                ok = True
                for j in range(m):
                    f = fit_affine(pts, [outcome[v][1][j] for v in pts])
                    if f is None:
                        ok = False
                        break
                    A.append(f[0])
                    b.append(f[1])
                if ok:
                    self.edges.append(Edge(si, lo, hi, dst, A, b))
                else:  # split the box into its cells
                    for cell in members:
                        clo = list(cell)
                        chi = [INF if x == T else x for x in cell]
                        pts = [v for v in outcome if tuple(min(x, T) for x in v) == cell]
                        A, b = [], []
                        for j in range(m):
                            f = fit_affine(pts, [outcome[v][1][j] for v in pts])
                            if f is None:
                                A = None
                                break
                            A.append(f[0])
                            b.append(f[1])
                        if A is None:
                            self.notes.append("%s: no affine update in cell %s" % (r.name, cell))
                            self.edges.append(Edge(si, clo, chi, "GAP", info={"why": "no affine update"}))
                        else:
                            self.edges.append(Edge(si, clo, chi, dst, A, b))
        self.T = T0
        return self

    # -- the configuration an exit stands for, and following it on the machine
    def after(self, si, v):
        r = self.rules[si]
        return r.rhs.instantiate(dict(zip(r.vars, v)))

    def follow(self, conf, max_steps):
        """Runs the machine from `conf` to the first configuration that matches a rule's left side.
        Returns (dst, counters, steps) with dst a mode index, 'HALT', 'PEEK' or 'LIMIT'."""
        anchors = {}
        for i, r in enumerate(self.rules):
            anchors.setdefault(r.lhs.state, []).append(r.lhs.anchored())
        found = []

        def stop(c):
            a = anchors.get(c.state)
            if a is None:
                return False
            for s in a:
                if ("L" in s and c.left) or ("R" in s and any(c.right)):
                    continue
                break
            else:
                return False
            dst, v = self.match(c.copy())
            if isinstance(dst, int):
                found.append((dst, v))
                return True
            return False

        reason, n = run(self.table, conf, max_steps, stop)
        if reason == "stop":
            return found[0][0], found[0][1], n
        return {"halt": "HALT", "peek": "PEEK", "limit": "LIMIT"}[reason], None, n

    def close(self, max_steps=300_000, seconds=120.0):
        """Replaces each GAP edge by draft exit edges fitted to simulated samples: the machine is run from the exit
        configuration to the first configuration that matches a rule (PEEK if the run needs a cell of a rule's
        unknown context). A cell with no free
        counter is one configuration and its edge is exact (level 'run'); an edge over a free counter is fitted to
        at least (free counters + 3) samples per class in which every free counter takes at least three values
        (level 'observed'). `seconds` bounds the total time; exits
        not reached by then stay GAP with why = 'not tried'."""
        import time
        deadline = time.time() + seconds
        new = []
        for e in self.edges:
            if e.dst != "GAP" or e.info.get("why"):
                new.append(e)
            elif time.time() > deadline:
                new.append(Edge(e.src, e.lo, e.hi, "GAP", info={"why": "not tried"}))
            else:
                new.extend(self._close_box(e, max_steps, deadline))
        self.edges = new
        return self

    def _close_box(self, e, max_steps, deadline):
        import time
        n = len(e.lo)
        free = [i for i in range(n) if e.hi[i] == INF]
        fin = [i for i in range(n) if e.hi[i] != INF]
        span = {1: 40, 2: 8}.get(len(free), 4)
        out = []
        for fv in itertools.product(*[range(e.lo[i], int(e.hi[i]) + 1) for i in fin]):
            lo, hi = list(e.lo), list(e.hi)
            for i, x in zip(fin, fv):
                lo[i] = hi[i] = x
            if time.time() > deadline:
                out.append(Edge(e.src, lo, hi, "GAP", info={"why": "not tried"}))
                continue
            pts = list(itertools.product(*[range(lo[i], lo[i] + (span if i in free else 1)) for i in range(n)]))
            if len(pts) > 300:
                import random
                pts = random.Random(1).sample(pts, 300)
            sub = {}
            for v in pts:
                if time.time() > deadline:
                    break
                sub[v] = self.follow(self.after(e.src, v), max_steps)
            if len(sub) < len(pts):
                out.append(Edge(e.src, lo, hi, "GAP", info={"why": "not tried"}))
                continue
            out.extend(self._fit_cell(e.src, lo, hi, sub, free))
        return _merge(out)

    def _fit_cell(self, src, lo, hi, sub, free):
        need = len(free) + 3

        def attempt(points, res, lo_=lo, hi_=hi):
            if not points:
                return None
            exact = all(l == h for l, h in zip(lo_, hi_))
            if not exact:
                # a fit over a free counter needs that counter to take at least three values in the samples
                if len(points) < need or any(len({v[i] for v in points}) < 3
                                             for i in range(len(lo_)) if lo_[i] != hi_[i]):
                    return None
            dsts = {sub[v][0] for v in points}
            if len(dsts) != 1:
                return None
            dst = dsts.pop()
            info = {"samples": len(points), "max_steps_seen": max(sub[v][2] for v in points)}
            level = "run" if exact else "observed"
            if dst == "LIMIT":
                return None
            if not isinstance(dst, int):
                return Edge(src, lo_, hi_, dst, level=level, res=res, info=info)
            A, b = [], []
            for j in range(len(self.rules[dst].vars)):
                f = fit_affine(points, [sub[v][1][j] for v in points])
                if f is None:
                    return None
                A.append(f[0])
                b.append(f[1])
            return Edge(src, lo_, hi_, dst, A, b, level=level, res=res, info=info)

        def gap(points, res, lo_=lo, hi_=hi):
            return Edge(src, lo_, hi_, "GAP", level="observed", res=res,
                        info={"why": "unfit", "samples": len(points),
                              "seen": sorted({str(sub[v][0]) for v in points})})

        pts = sorted(sub)
        e = attempt(pts, ())
        if e is not None:
            return [e]
        best = None  # (score, -modulus, -peel, edges)
        for i in free:
            for peel in range(0, 4):
                lo2 = list(lo)
                lo2[i] = lo[i] + peel
                rest = [v for v in pts if v[i] >= lo2[i]]
                head = []
                for x in range(lo[i], lo2[i]):
                    lo1, hi1 = list(lo), list(hi)
                    lo1[i] = hi1[i] = x
                    sel = [v for v in pts if v[i] == x]
                    head.append(attempt(sel, (), lo1, hi1) or gap(sel, (), lo1, hi1))
                for m in (1, 2, 3, 4, 6, 8):
                    edges, good = [], 0
                    for r in range(m):
                        sel = [v for v in rest if v[i] % m == r]
                        res = ((i, m, r),) if m > 1 else ()
                        ed = attempt(sel, res, lo2, hi)
                        if ed is None:
                            edges.append(gap(sel, res, lo2, hi))
                        else:
                            edges.append(ed)
                            good += 1
                    if good:
                        cand = (Fraction(good, m), -m, -peel, head + edges)
                        if best is None or cand[:3] > best[:3]:
                            best = cand
                    if good == m:
                        break
        if best is None:
            return [gap(pts, ())]
        return best[3]

    # -- the start: the first configuration from blank tape that matches a rule
    def find_init(self, max_steps=50_000_000):
        conf = Conf(0, [], [])
        dst, v, n = self.follow(conf, max_steps)
        if isinstance(dst, int):
            self.init = {"mode": dst, "v": v, "steps": n}
        else:
            self.init = {"mode": dst, "v": None, "steps": n}
        return self.init

    # -- running the counter system
    def edge_at(self, mode, v):
        for e in self.edges:
            if e.src == mode and e.holds(v):
                return e
        return None

    def names(self, mode):
        return self.rules[mode].vars

    def to_json(self):
        def num(x):
            return None if x == INF else x
        return {
            "machine": self.machine,
            "threshold": self.T,
            "modes": [{"rule": r.name, "shape": r.lhs.text, "after": r.rhs.text, "counters": r.vars,
                       "steps": r.steps_src, "full_tape": r.full, "observed": r.count} for r in self.rules],
            "edges": [{"from": e.src, "lo": e.lo, "hi": [num(h) for h in e.hi],
                       "res": [list(x) for x in e.res], "to": e.dst,
                       "A": None if e.A is None else [[str(a) for a in row] for row in e.A],
                       "b": None if e.b is None else [str(c) for c in e.b],
                       "level": e.level, "info": e.info} for e in self.edges],
            "init": self.init, "notes": sorted(set(self.notes)),
        }


def specialize(system, confs, max_per_rule=3, min_share=0.05):
    """Context rules made whole-tape rules. For each rule with an unknown context, the configurations `confs`
    (whole tapes from the real run) that match it are looked at; if the cells they have in place of the context are
    the same word in a share of at least `min_share` of the matches (up to `max_per_rule` words per rule), the rule
    with that word written out is added. Such a rule is an instance of the Lean theorem. Returns the number of
    rules added; system.spec_info maps each context rule to (matches, distinct context words, rules added)."""
    info = {}
    added = []
    for r in system.rules:
        if r.full:
            continue
        words = {}
        total = 0
        for c in confs:
            envs, _ = r.lhs.match(c)
            if not envs:
                continue
            total += 1
            inst = r.lhs.instantiate(envs[0])
            c2 = c.copy()
            lrest = tuple(c2.left[:len(c2.left) - len(inst.left)]) if r.lhs.lctx else ()
            rrest = tuple(c2.right[:len(c2.right) - len(inst.right)]) if r.lhs.rctx else ()
            words[(lrest, rrest)] = words.get((lrest, rrest), 0) + 1
        n_added = 0
        for (lrest, rrest), k in sorted(words.items(), key=lambda kv: -kv[1])[:max_per_rule]:
            if k < min_share * total or len(lrest) + len(rrest) > 400:
                continue
            n_added += 1

            def whole(text):
                toks = text.split()
                if toks[0] == "L":
                    toks[0:1] = ["0^inf"] + [str(x) for x in lrest]
                if toks[-1] == "R":
                    toks[-1:] = [str(x) for x in reversed(rrest)] + ["0^inf"]
                return " ".join(toks)
            added.append(Rule("%s_ctx%d" % (r.name, n_added), whole(r.lhs.text), whole(r.rhs.text),
                              r.steps_src, k))
        info[r.name] = (total, len(words), n_added)
    system.rules = added + system.rules
    system.spec_info = info
    return len(added)


def _merge(edges):
    """Joins draft edges that differ in one finite coordinate by consecutive values and agree otherwise."""
    changed = True
    edges = list(edges)
    while changed:
        changed = False
        for i in range(len(edges)):
            for j in range(len(edges)):
                if i == j:
                    continue
                a, b = edges[i], edges[j]
                if a.dst != b.dst or a.res != b.res or a.A != b.A or a.b != b.b or a.dst == "GAP":
                    continue
                diff = [k for k in range(len(a.lo)) if (a.lo[k], a.hi[k]) != (b.lo[k], b.hi[k])]
                if len(diff) == 1 and a.hi[diff[0]] + 1 == b.lo[diff[0]]:
                    k = diff[0]
                    info = dict(a.info)
                    info["samples"] = a.info.get("samples", 0) + b.info.get("samples", 0)
                    info["max_steps_seen"] = max(a.info.get("max_steps_seen", 0), b.info.get("max_steps_seen", 0))
                    hi = list(a.hi)
                    hi[k] = b.hi[k]
                    edges[i] = Edge(a.src, a.lo, hi, a.dst, a.A, a.b, a.level, a.res, info)
                    del edges[j]
                    changed = True
                    break
            if changed:
                break
    return edges


def load(machine, root=None):
    root = root or os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "holdouts")
    path = os.path.join(root, machine, "lean", "VisitRules.lean")
    return System(machine, read_rules(path))
