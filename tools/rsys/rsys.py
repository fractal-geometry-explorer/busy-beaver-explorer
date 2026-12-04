#!/usr/bin/env python3
"""rsys: one runner for reduced systems written in the shared JSON format (see SPEC.md next to this file).

usage:
  rsys.py check FILE...                       schema and expression check
  rsys.py run FILE [-n N] [--trace K] [--no-accel] [--every E]
  rsys.py validate FILE [-n N] [--budget B]   compare with the Turing machine through the tape encoding
  rsys.py cycles FILE [-n N] [--out DIR]      N1 screen: translated cycles, proved for all k by linear arithmetic
  rsys.py absint FILE [-T 12] [-m 12] [-k 2] [--max-states S] [--out DIR]
                                              N3 / N2-lite screen: sound abstract reachability of halt doors
  rsys.py canon FILE                          canonical form (JSON) and its hash, for equivalence screening

Library use: `from rsys import load, System`; `System.step(cfg)` returns (rule, new_cfg) with new_cfg None at a
halt; a configuration is `Cfg(mode, counters_tuple, stacks_tuple)` with stacks as tuples, top first.
"""
import argparse
import ast
import hashlib
import itertools
import json
import math
import os
import re
import sys
from collections import namedtuple

FORMAT = "rsys/0.1"
RESERVED_TO = ("HALT", "GAP")


class ModelError(Exception):
    """The reduced system itself is inconsistent (negative counter, division by zero, overlapping rules...)."""


class Gap(Exception):
    """No rule matches: the model does not cover this configuration."""


class Unknown(Exception):
    """A symbolic or abstract evaluation cannot decide a question."""


Cfg = namedtuple("Cfg", "mode counters stacks")


# ------------------------------------------------------------------ expressions

def _prep(src):
    s = str(src).strip()
    s = s.replace("&&", " and ").replace("||", " or ")
    s = re.sub(r"!(?!=)", " not ", s)
    return s


ALLOWED_FUNCS = {"min", "max", "abs", "len", "bit", "log2", "v2", "nsub"}
_ALLOWED_NODES = (ast.Expression, ast.BinOp, ast.UnaryOp, ast.BoolOp, ast.Compare, ast.Call, ast.Name, ast.Load,
                  ast.Constant, ast.IfExp, ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod, ast.Pow, ast.USub,
                  ast.UAdd, ast.Not, ast.And, ast.Or, ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE, ast.List,
                  ast.Tuple, ast.In, ast.NotIn)


def parse_expr(src, where=""):
    try:
        tree = ast.parse(_prep(src), mode="eval")
    except SyntaxError as e:
        raise ModelError(f"{where}: cannot parse expression {src!r}: {e}")
    for node in ast.walk(tree):
        if not isinstance(node, _ALLOWED_NODES):
            raise ModelError(f"{where}: {type(node).__name__} not allowed in {src!r}")
        if isinstance(node, ast.Constant) and not isinstance(node.value, int):
            raise ModelError(f"{where}: only integer constants allowed in {src!r}")
        if isinstance(node, ast.Call):
            if not isinstance(node.func, ast.Name) or node.func.id not in ALLOWED_FUNCS or node.keywords:
                raise ModelError(f"{where}: function not allowed in {src!r}")
        if isinstance(node, ast.Compare):
            for op, r in zip(node.ops, node.comparators):
                if isinstance(op, (ast.In, ast.NotIn)) and not isinstance(r, (ast.Tuple, ast.List)):
                    raise ModelError(f"{where}: 'in' needs a literal tuple in {src!r}")
    return tree


def names_in(tree):
    out = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Name):
            out.add(node.id)
    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            out.discard(node.func.id)
    return out


def _log2(x):
    if x <= 0:
        raise ModelError("log2 of a non-positive number")
    return x.bit_length() - 1


def _v2(x):
    if x <= 0:
        raise ModelError("v2 of a non-positive number")
    return (x & -x).bit_length() - 1


def _nsub(a, b):
    return a - b if a > b else 0


_FUNCS = {"min": min, "max": max, "abs": abs, "len": len, "bit": lambda x, i: (x >> i) & 1, "log2": _log2,
          "v2": _v2, "nsub": _nsub, "__builtins__": {}}


class Expr:
    """An expression: compiled to Python for concrete runs, kept as an AST for symbolic and abstract runs."""
    __slots__ = ("src", "tree", "code", "names")

    def __init__(self, src, where=""):
        self.src = str(src)
        self.tree = parse_expr(src, where)
        self.names = names_in(self.tree)
        self.code = compile(self.tree, f"<rsys {where}>", "eval")

    def __call__(self, env):
        try:
            return eval(self.code, _FUNCS, env)
        except ZeroDivisionError:
            raise ModelError(f"division by zero in {self.src!r}")

    def __repr__(self):
        return f"Expr({self.src!r})"


# generic AST interpreter, used with symbolic (Poly) and abstract (AbsSet) values --------------------------------

def interp(node, env, dom):
    """Evaluate `node` with the value domain `dom` (an object with the operations below)."""
    t = type(node)
    if t is ast.Expression:
        return interp(node.body, env, dom)
    if t is ast.Constant:
        return dom.const(int(node.value))
    if t is ast.Name:
        if node.id not in env:
            raise ModelError(f"unknown name {node.id}")
        return env[node.id]
    if t is ast.BinOp:
        a, b = interp(node.left, env, dom), interp(node.right, env, dom)
        op = type(node.op)
        return dom.binop(op, a, b)
    if t is ast.UnaryOp:
        a = interp(node.operand, env, dom)
        if isinstance(node.op, ast.Not):
            return dom.not_(a)
        if isinstance(node.op, ast.USub):
            return dom.binop(ast.Sub, dom.const(0), a)
        return a
    if t is ast.BoolOp:
        vals = [interp(v, env, dom) for v in node.values]
        r = vals[0]
        for v in vals[1:]:
            r = dom.and_(r, v) if isinstance(node.op, ast.And) else dom.or_(r, v)
        return r
    if t is ast.Compare:
        left = interp(node.left, env, dom)
        res = None
        for op, right in zip(node.ops, node.comparators):
            if isinstance(op, (ast.In, ast.NotIn)):
                c = None
                for e in right.elts:
                    ce = dom.cmp(ast.Eq, left, interp(e, env, dom))
                    c = ce if c is None else dom.or_(c, ce)
                if isinstance(op, ast.NotIn):
                    c = dom.not_(c)
                res = c if res is None else dom.and_(res, c)
                continue
            r = interp(right, env, dom)
            c = dom.cmp(type(op), left, r)
            res = c if res is None else dom.and_(res, c)
            left = r
        return res
    if t is ast.IfExp:
        c = interp(node.test, env, dom)
        return dom.ifexp(c, lambda: interp(node.body, env, dom), lambda: interp(node.orelse, env, dom))
    if t is ast.Call:
        f = node.func.id
        if f == "len":
            return dom.length(env[node.args[0].id])
        args = [interp(a, env, dom) for a in node.args]
        return dom.call(f, args)
    if t in (ast.List, ast.Tuple):
        return tuple(interp(e, env, dom) for e in node.elts)
    raise ModelError(f"cannot interpret {ast.dump(node)}")


# ------------------------------------------------------------------ the system

class Rule:
    def __init__(self, d, sysm, idx):
        self.d = d
        self.idx = idx
        self.name = d.get("name") or f"r{idx}"
        w = f"rule {self.name}"
        self.mode = d["mode"]
        self.to = d["to"]
        self.pop = {}
        for s, lst in (d.get("pop") or {}).items():
            if s not in sysm.stack_names:
                raise ModelError(f"{w}: unknown stack {s}")
            pats = []
            for p in lst:
                pats.append(self._pat(p, sysm.stacks[s], w))
            self.pop[s] = pats
        self.guard = Expr(d["guard"], w + " guard") if d.get("guard") not in (None, "", True) else None
        self.let = [(k, Expr(v, f"{w} let {k}")) for k, v in (d.get("let") or {}).items()]
        self.set = {}
        for k, v in (d.get("set") or {}).items():
            if k not in sysm.counter_index:
                raise ModelError(f"{w}: set of unknown counter {k}")
            self.set[k] = Expr(v, f"{w} set {k}")
        self.push = {}
        for s, lst in (d.get("push") or {}).items():
            if s not in sysm.stack_names:
                raise ModelError(f"{w}: unknown stack {s}")
            self.push[s] = [Expr(v, f"{w} push {s}") for v in lst]
        self.steps = Expr(d["steps"], w + " steps") if d.get("steps") not in (None, "") else None
        self.transduce = dict(d.get("transduce") or {})
        for s, tname in self.transduce.items():
            if s not in sysm.stack_names or tname not in sysm.transducers:
                raise ModelError(f"{w}: bad transduce {s}: {tname}")
        self.repeat = d.get("repeat")
        if self.repeat:
            r = self.repeat
            self.rep_times = Expr(r["times"], w + " repeat times")
            self.rep_set = {k: Expr(v, f"{w} repeat set {k}") for k, v in (r.get("set") or {}).items()}
            self.rep_push = {s: [Expr(v, f"{w} repeat push") for v in lst] for s, lst in (r.get("push") or {}).items()}
            self.rep_steps = Expr(r["steps"], w + " repeat steps") if r.get("steps") else None
        self.accel_ok = d.get("accel", True)
        if self.mode not in sysm.modes:
            raise ModelError(f"{w}: unknown mode {self.mode}")
        if self.to not in sysm.modes and self.to not in RESERVED_TO:
            raise ModelError(f"{w}: unknown target {self.to}")

    @staticmethod
    def _pat(p, st, w):
        if isinstance(p, bool):
            raise ModelError(f"{w}: bad pop pattern {p!r}")
        if isinstance(p, int):
            return ("lit", p)
        if isinstance(p, list):
            if not st["fields"]:
                raise ModelError(f"{w}: tuple pattern on a scalar stack")
            return ("tup", [("lit", q) if isinstance(q, int) else ("name", q) for q in p])
        if isinstance(p, str):
            if re.fullmatch(r"-?\d+", p.strip()):
                return ("lit", int(p))
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", p.strip()):
                raise ModelError(f"{w}: bad pop name {p!r}")
            return ("name", p.strip())
        raise ModelError(f"{w}: bad pop pattern {p!r}")


class System:
    def __init__(self, d, path=None):
        self.d = d
        self.path = path
        fmt = d.get("format", "")
        if not str(fmt).startswith("rsys/0."):
            raise ModelError(f"unknown format {fmt!r}")
        self.name = d.get("name") or (os.path.basename(path) if path else "?")
        self.machine = d.get("machine")
        self.counters = list(d.get("counters") or [])
        self.counter_index = {c: i for i, c in enumerate(self.counters)}
        self.stacks = {}
        for s, spec in (d.get("stacks") or {}).items():
            spec = spec or {}
            df = spec.get("default", None)
            fields = spec.get("fields")
            if isinstance(df, list):
                df = tuple(df)
            self.stacks[s] = {"default": df, "fields": fields}
        self.stack_names = list(self.stacks)
        self.stack_index = {s: i for i, s in enumerate(self.stack_names)}
        both = set(self.counters) & set(self.stack_names)
        if both:
            raise ModelError(f"names used for both counters and stacks: {both}")
        self.modes = list(d["modes"])
        for m in self.modes:
            if m in RESERVED_TO:
                raise ModelError(f"mode name {m} is reserved")
        self.mode_counters = d.get("mode_counters")
        self.order = d.get("order", "first")
        self.transducers = d.get("transducers") or {}
        self._tx = {}
        for tname, t in self.transducers.items():
            rules = {}
            for r in t["rules"]:
                rules.setdefault(r["state"], []).append(
                    (Expr(r["guard"], f"transducer {tname}") if r.get("guard") else None,
                     [Expr(e, f"transducer {tname} out") for e in r.get("out", [])], r["to"]))
            end = {q: [Expr(e, f"transducer {tname} end") for e in lst] for q, lst in (t.get("end") or {}).items()}
            self._tx[tname] = (t["start"], t.get("dir", "top_to_bottom"), rules, end)
        self.rules = [Rule(r, self, i) for i, r in enumerate(d["rules"])]
        self.by_mode = {m: [r for r in self.rules if r.mode == m] for m in self.modes}
        self.min_steps = d.get("min_steps", 1)
        self.tape = d.get("tape")
        self.level = (d.get("source") or {}).get("level", "heuristic")

    # ------------------------------------------------------------ configurations
    def init_cfg(self):
        i = self.d["init"]
        cs = tuple(int((i.get("counters") or {}).get(c, 0)) for c in self.counters)
        ss = []
        for s in self.stack_names:
            lst = (i.get("stacks") or {}).get(s, [])
            ss.append(tuple(tuple(e) if isinstance(e, list) else int(e) for e in lst))
        return self.normal(Cfg(i["mode"], cs, tuple(ss)))

    def normal(self, cfg):
        ss = list(cfg.stacks)
        changed = False
        for i, s in enumerate(self.stack_names):
            df = self.stacks[s]["default"]
            if df is not None and ss[i] and ss[i][-1] == df:
                st = list(ss[i])
                while st and st[-1] == df:
                    st.pop()
                ss[i] = tuple(st)
                changed = True
        cs = cfg.counters
        if self.mode_counters and cfg.mode in self.mode_counters:
            live = set(self.mode_counters[cfg.mode])
            c2 = tuple(v if self.counters[j] in live else 0 for j, v in enumerate(cs))
            if c2 != cs:
                cs, changed = c2, True
        if changed:
            return Cfg(cfg.mode, cs, tuple(ss))
        return cfg

    def fmt(self, cfg, maxlen=200):
        parts = [cfg.mode]
        parts += [f"{c}={_short(v)}" for c, v in zip(self.counters, cfg.counters)]
        for s, st in zip(self.stack_names, cfg.stacks):
            parts.append(f"{s}=[{', '.join(_short(e) for e in st[:12])}{', ...' if len(st) > 12 else ''}]"
                         + (f"({len(st)})" if len(st) > 12 else ""))
        out = " ".join(parts)
        return out if len(out) <= maxlen else out[:maxlen] + "..."

    # ------------------------------------------------------------ one step
    def _match(self, rule, cfg):
        """Bindings env and the popped stacks if `rule` matches `cfg`, else None."""
        env = dict(zip(self.counters, cfg.counters))
        stacks = list(cfg.stacks)
        for s, pats in rule.pop.items():
            i = self.stack_index[s]
            st = stacks[i]
            df = self.stacks[s]["default"]
            n = len(pats)
            if len(st) < n and df is None:
                return None
            top = list(st[:n]) + [df] * max(0, n - len(st))
            for p, v in zip(pats, top):
                if p[0] == "lit":
                    if v != p[1]:
                        return None
                elif p[0] == "name":
                    env[p[1]] = v
                else:
                    for q, x in zip(p[1], v):
                        if q[0] == "lit":
                            if x != q[1]:
                                return None
                        else:
                            env[q[1]] = x
            stacks[i] = st[n:]
        for s, i in self.stack_index.items():
            env[s] = stacks[i]
        if rule.guard is not None and not rule.guard(env):
            return None
        return env, stacks

    def _apply(self, rule, cfg, env, stacks, times=None):
        for k, e in rule.let:
            env[k] = e(env)
        if times is not None:
            env["n"] = times
            sets, pushes = rule.rep_set, rule.rep_push
            stepsx = rule.rep_steps
        else:
            sets, pushes, stepsx = rule.set, rule.push, rule.steps
        cs = list(cfg.counters)
        for k, e in sets.items():
            v = e(env)
            if v < 0:
                raise ModelError(f"rule {rule.name}: counter {k} = {v} < 0 at {self.fmt(cfg)}")
            cs[self.counter_index[k]] = v
        for s, es in pushes.items():
            i = self.stack_index[s]
            vals = []
            for e in es:
                v = e(env)
                if isinstance(v, (tuple, list)):
                    v = tuple(v)
                    if any(x < 0 for x in v):
                        raise ModelError(f"rule {rule.name}: negative element {v}")
                elif v < 0:
                    raise ModelError(f"rule {rule.name}: negative element {v} pushed on {s}")
                vals.append(v)
            stacks[i] = tuple(vals) + tuple(stacks[i])
        for s, tname in rule.transduce.items():
            i = self.stack_index[s]
            stacks[i] = self.run_transducer(tname, stacks[i], dict(zip(self.counters, cs)))
        steps = stepsx(env) if stepsx is not None else None
        new = None if rule.to in RESERVED_TO else self.normal(Cfg(rule.to, tuple(cs), tuple(stacks)))
        return new, steps

    def run_transducer(self, tname, st, cenv):
        start, dr, rules, end = self._tx[tname]
        q = start
        seq = list(st) if dr == "top_to_bottom" else list(reversed(st))
        out = []
        for e in seq:
            env = dict(cenv)
            env["e"] = e
            if isinstance(e, tuple):
                env.update({f"e{j}": x for j, x in enumerate(e)})
            for g, outs, to in rules.get(q, []):
                if g is None or g(env):
                    out.append([o(env) for o in outs])
                    q = to
                    break
            else:
                raise Gap(f"transducer {tname}: no rule in state {q} for element {e}")
        if q not in end:
            raise Gap(f"transducer {tname}: no end output in state {q}")
        tail = [o(dict(cenv)) for o in end[q]]
        if dr == "top_to_bottom":
            flat = [x for chunk in out for x in chunk] + tail
        else:   # outputs were produced bottom first; each chunk is written top first
            flat = list(tail)
            for chunk in out:
                flat = list(chunk) + flat
        return tuple(tuple(x) if isinstance(x, (list, tuple)) else x for x in flat)

    def matching(self, cfg):
        out = []
        for r in self.by_mode.get(cfg.mode, ()):
            m = self._match(r, cfg)
            if m is not None:
                out.append((r, m))
                if self.order == "first":
                    break
        return out

    def step(self, cfg, use_repeat=True):
        """(rule, new_cfg or None, steps or None, times). Raises Gap when no rule matches."""
        ms = self.matching(cfg)
        if not ms:
            raise Gap(f"no rule for {self.fmt(cfg)}")
        if self.order == "unique" and len(ms) > 1:
            raise ModelError(f"rules {[r.name for r, _ in ms]} all match {self.fmt(cfg)}")
        r, (env, stacks) = ms[0]
        if use_repeat and r.repeat:
            n = r.rep_times(dict(env))
            if n >= 1:
                new, st = self._apply(r, cfg, env, stacks, times=n)
                return r, new, st, n
        new, st = self._apply(r, cfg, env, stacks)
        return r, new, st, 1


def _short(v):
    if isinstance(v, tuple):
        return "(" + ",".join(_short(x) for x in v) + ")"
    if isinstance(v, int) and abs(v) >= 10 ** 15:
        return f"~2^{v.bit_length()}"
    return str(v)


def load(path):
    with open(path) as f:
        d = json.load(f)
    return System(d, path)


# ------------------------------------------------------------------ symbolic polynomials in k (N1 and accel)

class Poly:
    """Integer polynomial in one variable k (dict degree -> coefficient)."""
    __slots__ = ("c",)

    def __init__(self, c=None):
        if isinstance(c, int):
            c = {0: c}
        self.c = {d: a for d, a in (c or {}).items() if a}

    @property
    def deg(self):
        return max(self.c) if self.c else 0

    def const(self):
        return self.c.get(0, 0) if self.deg == 0 else None

    def __eq__(self, o):
        o = o if isinstance(o, Poly) else Poly(o)
        return self.c == o.c

    def __hash__(self):
        return hash(tuple(sorted(self.c.items())))

    def __add__(self, o):
        o = o if isinstance(o, Poly) else Poly(o)
        c = dict(self.c)
        for d, a in o.c.items():
            c[d] = c.get(d, 0) + a
        return Poly(c)

    def __neg__(self):
        return Poly({d: -a for d, a in self.c.items()})

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Poly) else Poly(o)))

    def __mul__(self, o):
        o = o if isinstance(o, Poly) else Poly(o)
        c = {}
        for d1, a1 in self.c.items():
            for d2, a2 in o.c.items():
                c[d1 + d2] = c.get(d1 + d2, 0) + a1 * a2
        return Poly(c)

    def at(self, k):
        return sum(a * k ** d for d, a in self.c.items())

    def __repr__(self):
        if not self.c:
            return "0"
        return " + ".join(f"{a}" if d == 0 else f"{a}*k" + (f"^{d}" if d > 1 else "") for d, a in sorted(self.c.items()))


INF = float("inf")


class KSet:
    """A set of k >= 0 that is a finite union of intervals; we only need intervals [lo, hi] (hi may be INF)."""
    __slots__ = ("iv",)

    def __init__(self, iv):
        out = []
        for lo, hi in sorted(iv):
            lo = max(lo, 0)
            if hi < lo:
                continue
            if out and lo <= out[-1][1] + 1:
                out[-1] = (out[-1][0], max(out[-1][1], hi))
            else:
                out.append((lo, hi))
        self.iv = out

    ALL = None

    def is_all(self):
        return len(self.iv) == 1 and self.iv[0] == (0, INF)

    def is_empty(self):
        return not self.iv

    def __and__(self, o):
        res = []
        for a, b in self.iv:
            for c, d in o.iv:
                lo, hi = max(a, c), min(b, d)
                if lo <= hi:
                    res.append((lo, hi))
        return KSet(res)

    def __or__(self, o):
        return KSet(self.iv + o.iv)

    def complement(self):
        res, cur = [], 0
        for a, b in self.iv:
            if a > cur:
                res.append((cur, a - 1))
            cur = b + 1
        if cur != INF:
            res.append((cur, INF))
        return KSet(res)

    def __repr__(self):
        return "KSet(" + ",".join(f"[{a},{b}]" for a, b in self.iv) + ")"


def _ceil_div(a, b):
    return -((-a) // b)


class PolyDom:
    """Value domain for `interp`: integer polynomials in k; booleans are KSets (where the condition holds, k >= 0)."""

    def const(self, v):
        return Poly(v)

    def binop(self, op, a, b):
        if isinstance(a, tuple) or isinstance(b, tuple):
            raise Unknown("tuple arithmetic")
        if op is ast.Add:
            return a + b
        if op is ast.Sub:
            return a - b
        if op is ast.Mult:
            return a * b
        if op in (ast.FloorDiv, ast.Mod):
            d = b.const()
            if d is None or d <= 0:
                raise Unknown("division by a non-constant")
            if any(x % d for deg, x in a.c.items() if deg > 0):
                raise Unknown("division of a k-dependent value with a remainder that depends on k")
            c0 = a.c.get(0, 0)
            if op is ast.Mod:
                return Poly(c0 % d)
            c = {deg: x // d for deg, x in a.c.items() if deg > 0}
            c[0] = c0 // d
            return Poly(c)
        if op is ast.Pow:
            e = b.const()
            if e is None or e < 0:
                raise Unknown("non-constant exponent")
            if a.const() is not None:
                return Poly(a.const() ** e)
            r = Poly(1)
            for _ in range(e):
                r = r * a
            return r
        raise Unknown(f"op {op}")

    def cmp(self, op, a, b):
        # condition on k >= 0 for  (a - b) op 0
        p = a - b
        if p.deg == 0:
            v = p.c.get(0, 0)
            ok = {ast.Eq: v == 0, ast.NotEq: v != 0, ast.Lt: v < 0, ast.LtE: v <= 0, ast.Gt: v > 0,
                  ast.GtE: v >= 0}[op]
            return KSet([(0, INF)]) if ok else KSet([])
        if p.deg > 1:
            raise Unknown("comparison of a non-linear value")
        c0, c1 = p.c.get(0, 0), p.c.get(1, 0)
        # c0 + c1 k  (op) 0
        if op is ast.Eq:
            if c0 % c1 == 0 and -c0 // c1 >= 0:
                k = -c0 // c1
                return KSet([(k, k)])
            return KSet([])
        if op is ast.NotEq:
            return self.cmp(ast.Eq, a, b).complement()
        if op is ast.Lt:
            return self._ge(-c0 - 1, -c1)
        if op is ast.LtE:
            return self._ge(-c0, -c1)
        if op is ast.Gt:
            return self._ge(c0 - 1, c1)
        return self._ge(c0, c1)

    @staticmethod
    def _ge(c0, c1):
        # c0 + c1 k >= 0
        if c1 > 0:
            return KSet([(max(0, _ceil_div(-c0, c1)), INF)])
        # c1 < 0: k <= c0 / -c1
        if c0 < 0:
            return KSet([])
        return KSet([(0, c0 // (-c1))])

    def _tb(self, a):
        return self.cmp(ast.NotEq, a, Poly(0)) if isinstance(a, Poly) else a

    def and_(self, a, b):
        return self._tb(a) & self._tb(b)

    def or_(self, a, b):
        return self._tb(a) | self._tb(b)

    def not_(self, a):
        return self._tb(a).complement()

    def ifexp(self, c, tf, ff):
        c = self._tb(c)
        if c.is_all():
            return tf()
        if c.is_empty():
            return ff()
        raise Unknown("condition depends on k")

    def length(self, st):
        return Poly(len(st))

    def call(self, f, args):
        if all(a.const() is not None for a in args if isinstance(a, Poly)):
            return Poly(_FUNCS[f](*[a.const() for a in args]))
        if f in ("min", "max"):
            best = args[0]
            for x in args[1:]:
                le = self.cmp(ast.LtE, best, x)
                if le.is_all():
                    best = best if f == "min" else x
                elif le.is_empty():
                    best = x if f == "min" else best
                else:
                    raise Unknown(f"{f} depends on k")
            return best
        if f == "nsub":
            a, b = args
            ge = self.cmp(ast.GtE, a, b)
            if ge.is_all():
                return a - b
            if ge.is_empty():
                return Poly(0)
            raise Unknown("nsub depends on k")
        raise Unknown(f"function {f} of a k-dependent value")


def sym_step(sysm, rule, cfg, dom=PolyDom(), use_repeat=False):
    """Run one rule on a configuration whose numbers are Polys in k.  Returns (ok_set, new_cfg, steps_poly):
    ok_set = the k where the rule *matches* (a KSet).  Raises Unknown if something depends on k in a way we cannot
    follow."""
    env = dict(zip(sysm.counters, cfg.counters))
    stacks = list(cfg.stacks)
    ok = KSet([(0, INF)])
    for s, pats in rule.pop.items():
        i = sysm.stack_index[s]
        st = stacks[i]
        df = sysm.stacks[s]["default"]
        n = len(pats)
        if len(st) < n and df is None:
            return KSet([]), None, None
        dfp = (tuple(Poly(x) for x in df) if isinstance(df, tuple) else Poly(df)) if df is not None else None
        top = list(st[:n]) + [dfp] * max(0, n - len(st))
        for p, v in zip(pats, top):
            if p[0] == "lit":
                ok = ok & dom.cmp(ast.Eq, v, Poly(p[1]))
            elif p[0] == "name":
                env[p[1]] = v
            else:
                for q, x in zip(p[1], v):
                    if q[0] == "lit":
                        ok = ok & dom.cmp(ast.Eq, x, Poly(q[1]))
                    else:
                        env[q[1]] = x
        stacks[i] = st[n:]
    for s, i in sysm.stack_index.items():
        env[s] = stacks[i]
    if rule.guard is not None:
        ok = ok & interp(rule.guard.tree, env, dom)
    if ok.is_empty():
        return ok, None, None
    for k, e in rule.let:
        env[k] = interp(e.tree, env, dom)
    sets, pushes, stepsx = rule.set, rule.push, rule.steps
    if rule.repeat and use_repeat:
        n = interp(rule.rep_times.tree, env, dom)
        ge = dom.cmp(ast.GtE, n, Poly(1))
        if ge.is_all():
            env["n"] = n
            sets, pushes, stepsx = rule.rep_set, rule.rep_push, rule.rep_steps
        elif not ge.is_empty():
            raise Unknown("repeat count is >= 1 for some k only")
    cs = list(cfg.counters)
    for k, e in sets.items():
        cs[sysm.counter_index[k]] = interp(e.tree, env, dom)
    for s, es in pushes.items():
        i = sysm.stack_index[s]
        stacks[i] = tuple(interp(e.tree, env, dom) for e in es) + tuple(stacks[i])
    if rule.transduce:
        raise Unknown("transducer in a symbolic run")
    steps = interp(stepsx.tree, env, dom) if stepsx is not None else None
    if rule.to in RESERVED_TO:
        return ok, None, steps
    # trim default bottoms (only if decidable)
    for s, i in sysm.stack_index.items():
        df = sysm.stacks[s]["default"]
        if df is None or isinstance(df, tuple):
            continue
        st = list(stacks[i])
        while st:
            eq = dom.cmp(ast.Eq, st[-1], Poly(df))
            if eq.is_all():
                st.pop()
            elif eq.is_empty():
                break
            else:
                raise Unknown("bottom element equals the default for some k only")
        stacks[i] = tuple(st)
    if sysm.mode_counters and rule.to in sysm.mode_counters:
        live = set(sysm.mode_counters[rule.to])
        cs = [v if sysm.counters[j] in live else Poly(0) for j, v in enumerate(cs)]
    return ok, Cfg(rule.to, tuple(cs), tuple(stacks)), steps


def sym_fires(sysm, rule, cfg, use_repeat=False):
    """The set of k where `rule` is the rule that fires (first-match: earlier rules of the mode must not match)."""
    ok, new, steps = sym_step(sysm, rule, cfg, use_repeat=use_repeat)
    if sysm.order == "first":
        for r in sysm.by_mode[cfg.mode]:
            if r is rule:
                break
            ok2, _, _ = sym_step(sysm, r, cfg)
            ok = ok & ok2.complement()
    return ok, new, steps


def _lift(cfg, delta):
    """cfg + k*delta as a configuration of Polys."""
    def lv(a, d):
        if isinstance(a, tuple):
            return tuple(lv(x, y) for x, y in zip(a, d))
        return Poly({0: a, 1: d})
    cs = tuple(lv(a, d) for a, d in zip(cfg.counters, delta.counters))
    ss = tuple(tuple(lv(a, d) for a, d in zip(st, dst)) for st, dst in zip(cfg.stacks, delta.stacks))
    return Cfg(cfg.mode, cs, ss)


def _sub(c1, c0):
    """c1 - c0 componentwise if shapes agree, else None."""
    if c1.mode != c0.mode or len(c1.stacks) != len(c0.stacks):
        return None
    if any(len(a) != len(b) for a, b in zip(c1.stacks, c0.stacks)):
        return None

    def sv(a, b):
        if isinstance(a, tuple):
            if not isinstance(b, tuple) or len(a) != len(b):
                raise ValueError
            return tuple(sv(x, y) for x, y in zip(a, b))
        return a - b
    try:
        return Cfg(c1.mode, tuple(a - b for a, b in zip(c1.counters, c0.counters)),
                   tuple(tuple(sv(a, b) for a, b in zip(s1, s0)) for s1, s0 in zip(c1.stacks, c0.stacks)))
    except ValueError:
        return None


def prove_translation(sysm, start, rules_seq, delta):
    """Check symbolically that from start + k*delta the rule sequence fires (first-match) for every k >= 0 and ends
    at start + (k+1)*delta.  Returns (True, info) or (False, reason)."""
    cfg = _lift(start, delta)
    steps_total = Poly(0)
    for j, rule in enumerate(rules_seq):
        try:
            ok, new, steps = sym_fires(sysm, rule, cfg, use_repeat=True)
        except Unknown as e:
            return False, f"step {j} ({rule.name}): {e}"
        if not ok.is_all():
            return False, f"step {j} ({rule.name}) fires only for k in {ok}"
        if new is None:
            return False, f"step {j} ({rule.name}) is a halt or gap door"
        if steps is not None:
            steps_total = steps_total + steps
        cfg = new
    target = _lift(start, delta)
    shifted = Cfg(target.mode, tuple(c + _dpoly(d) for c, d in zip(target.counters, delta.counters)),
                  tuple(tuple(_padd(x, d) for x, d in zip(st, dst)) for st, dst in zip(target.stacks, delta.stacks)))
    if cfg.mode != shifted.mode or cfg.counters != shifted.counters or cfg.stacks != shifted.stacks:
        return False, f"end {cfg} differs from start + (k+1) delta {shifted}"
    return True, {"steps_per_period": repr(steps_total)}


def _dpoly(d):
    return Poly(d)


def _padd(x, d):
    if isinstance(x, tuple):
        return tuple(_padd(a, b) for a, b in zip(x, d))
    return x + Poly(d)


# ------------------------------------------------------------------ runner with translation-loop acceleration

class Runner:
    def __init__(self, sysm, accel=True, use_repeat=True):
        self.s = sysm
        self.accel = accel
        self.use_repeat = use_repeat
        self.cfg = sysm.init_cfg()
        self.nrules = 0             # rules applied (an accelerated block counts its iterations)
        self.nmacro = 0             # runner steps
        self.steps = sysm.d.get("init_steps", 0) or 0   # machine steps (sum of known `steps`)
        self.steps_exact = True
        self.counts = {}
        self.result = None
        self._accel_cache = {}

    def _try_accel(self, rule, cfg):
        """If `rule` (which fires on cfg) is a translation self-loop, return (K, new_cfg, steps) for K >= 2."""
        if not self.accel or not rule.accel_ok or rule.to != rule.mode or rule.transduce or rule.repeat:
            return None
        key = rule.idx
        if self._accel_cache.get(key) is False:
            return None
        # stacks must come back unchanged: pops re-pushed by name in the same order
        for s in set(rule.pop) | set(rule.push):
            pats = rule.pop.get(s, [])
            pu = rule.push.get(s, [])
            if len(pats) != len(pu) or any(p[0] != "name" or e.src.strip() != p[1] for p, e in zip(pats, pu)):
                self._accel_cache[key] = False
                return None
        # concrete delta
        try:
            _, new, _, _ = self.s.step(cfg, use_repeat=False)
        except (Gap, ModelError):
            return None
        if new is None or new.stacks != cfg.stacks:
            return None
        delta = Cfg(cfg.mode, tuple(a - b for a, b in zip(new.counters, cfg.counters)),
                    tuple(tuple(0 if not isinstance(x, tuple) else tuple(0 for _ in x) for x in st) for st in cfg.stacks))
        if all(d == 0 for d in delta.counters):
            return None
        lc = _lift(cfg, delta)
        try:
            ok, nxt, steps = sym_fires(self.s, rule, lc)
        except Unknown:
            return None
        if nxt is None:
            return None
        tgt = [c + Poly(d) for c, d in zip(lc.counters, delta.counters)]
        if list(nxt.counters) != tgt or nxt.stacks != lc.stacks:
            return None
        if not ok.iv or ok.iv[0][0] != 0:
            return None
        hi = ok.iv[0][1]
        # counters must stay >= 0 for every k in range: they are linear, so check the end
        K = hi + 1 if hi != INF else None
        for c, d in zip(cfg.counters, delta.counters):
            if d < 0:
                lim = c // (-d)        # c + d*K >= 0  <=> K <= c / -d
                K = lim if K is None else min(K, lim)
        if K is None or K < 2:
            return None
        K = int(K)
        newc = tuple(c + K * d for c, d in zip(cfg.counters, delta.counters))
        st = None
        if steps is not None:
            if steps.deg <= 3:
                st = sum(a * _power_sum(d, K) for d, a in steps.c.items())
        return K, self.s.normal(Cfg(cfg.mode, newc, cfg.stacks)), st

    def step(self):
        s = self.s
        cfg = self.cfg
        ms = s.matching(cfg)
        if not ms:
            self.result = ("gap", None)
            return False
        if s.order == "unique" and len(ms) > 1:
            raise ModelError(f"rules {[r.name for r, _ in ms]} all match {s.fmt(cfg)}")
        rule = ms[0][0]
        acc = self._try_accel(rule, cfg)
        if acc is not None:
            K, new, st = acc
            times = K
        else:
            rule, new, st, times = s.step(cfg, use_repeat=self.use_repeat)
        self.nmacro += 1
        self.nrules += times
        self.counts[rule.name] = self.counts.get(rule.name, 0) + times
        if st is None:
            self.steps_exact = False
            self.steps += s.min_steps * times
        else:
            self.steps += st
        if new is None:
            self.result = ("halt" if rule.to == "HALT" else "gap", rule.name)
            self.cfg = None
            return False
        self.cfg = new
        return True


def _power_sum(d, K):
    """sum_{k=0}^{K-1} k^d for d <= 3."""
    n = K - 1
    if n < 0:
        return 0
    if d == 0:
        return K
    if d == 1:
        return n * (n + 1) // 2
    if d == 2:
        return n * (n + 1) * (2 * n + 1) // 6
    if d == 3:
        return (n * (n + 1) // 2) ** 2
    raise ValueError


# ------------------------------------------------------------------ tape encoding and validation against the machine

_TOK = re.compile(r"\s*(\(([01 ]+)\)\^(\w+|\([^()]*(?:\([^()]*\)[^()]*)*\))|([01])\^(inf|\w+|\([^()]*(?:\([^()]*\)[^()]*)*\))|"
                  r"([A-J])>|<([A-J])|([01]))")


def _word(text, env, where):
    """Expand a cell word like '1^(a+1) 0 (10)^n' to a list of cells.  Returns (cells, headmarks) where headmarks is
    a list of (index, state, side)."""
    cells, heads = [], []
    pos = 0
    text = text.strip()
    while pos < len(text):
        m = _TOK.match(text, pos)
        if not m or m.end() == pos:
            raise ModelError(f"{where}: cannot read tape word at {text[pos:]!r}")
        pos = m.end()
        if m.group(2) is not None:
            n = _expv(m.group(3), env, where)
            w = [int(c) for c in m.group(2).replace(" ", "")]
            cells += w * n
        elif m.group(4) is not None:
            if m.group(5) == "inf":
                cells.append(("inf", int(m.group(4))))
            else:
                cells += [int(m.group(4))] * _expv(m.group(5), env, where)
        elif m.group(6) is not None:
            heads.append((len(cells), m.group(6), ">"))
        elif m.group(7) is not None:
            heads.append((len(cells), m.group(7), "<"))
        else:
            cells.append(int(m.group(8)))
    return cells, heads


def _expv(src, env, where):
    v = Expr(src.strip("()") if src.startswith("(") else src, where)(env)
    if v < 0:
        raise ModelError(f"{where}: negative exponent {v}")
    return v


def encode(sysm, cfg):
    """The machine configuration (cells, head_index, state_letter) of a reduced configuration, blank ends trimmed
    to what the encoding writes (cells is a list; positions outside are 0)."""
    if not sysm.tape or cfg.mode not in sysm.tape:
        raise ModelError(f"no tape encoding for mode {cfg.mode}")
    env = dict(zip(sysm.counters, cfg.counters))
    segs = sysm.tape[cfg.mode]
    # where is the head segment?
    head_seg = None
    for j, sg in enumerate(segs):
        if isinstance(sg, str) and re.search(r"[A-J]>|<[A-J]", sg):
            head_seg = j
    cells, head = [], None
    for j, sg in enumerate(segs):
        if isinstance(sg, str):
            w, hs = _word(sg, env, f"tape {cfg.mode}")
            for idx, st, side in hs:
                head = (len(cells) + idx, st, side)
            cells += [c for c in w if not isinstance(c, tuple)]
        else:
            s = sg["stack"]
            st = cfg.stacks[sysm.stack_index[s]]
            top = sg.get("top") or ("right" if (head_seg is not None and j < head_seg) else "left")
            elems = list(reversed(st)) if top == "right" else list(st)
            fields = sysm.stacks[s]["fields"]
            sep = sg.get("sep")
            for t, e in enumerate(elems):
                env2 = dict(env)
                if isinstance(e, tuple):
                    env2.update(dict(zip(fields, e)))
                else:
                    env2["e"] = e
                if sep and t:
                    cells += _word(sep, env2, "sep")[0]
                cells += [c for c in _word(sg["elem"], env2, f"tape {cfg.mode} {s}")[0] if not isinstance(c, tuple)]
    if head is None:
        raise ModelError(f"tape {cfg.mode}: no head")
    idx, st, side = head
    if side == "<":
        idx -= 1
    if idx < 0:
        cells = [0] * (-idx) + cells
        idx = 0
    while idx >= len(cells):
        cells.append(0)
    return cells, idx, st


def _canon_tape(cells, head):
    lo = 0
    while lo < head and cells[lo] == 0:
        lo += 1
    hi = len(cells)
    while hi > head + 1 and cells[hi - 1] == 0:
        hi -= 1
    return tuple(cells[lo:hi]), head - lo


def validate(sysm, nrules=1000, budget=10 ** 7, verbose=False):
    """Run T and the machine side by side.  Returns a dict report."""
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.join(here, "..", "py"))
    from bbtools.machine import Machine, Run, Tape, STATES
    M = Machine.parse(sysm.machine)
    cfg = sysm.init_cfg()
    cells, h, st = encode(sysm, cfg)
    rep = {"rules": 0, "machine_steps": 0, "ok": True, "samples": {}}
    init_steps = sysm.d.get("init_steps")
    if init_steps is not None:
        run = Run(M)
        run.run(init_steps)
        hd = run.head
        lo, hi = min(run.tape.lo, hd), max(run.tape.hi, hd)
        got = _canon_tape(run.tape.word(lo, hi), hd - lo)
        if run.halted or run.state != STATES.index(st) or got != _canon_tape(cells, h):
            rep.update(ok=False, end=f"blank tape after init_steps={init_steps} is {run.config_str()}, "
                                     f"not the encoding of init")
            return rep
        rep["init_checked"] = f"blank tape reaches init after {init_steps} steps"
    else:
        tape = Tape(max(1024, 4 * len(cells)))
        for i, c in enumerate(cells):
            tape.set(i - h, c)
        tape.lo, tape.hi = -h, len(cells) - h - 1
        run = Run(M, STATES.index(st), tape, 0)
    for n in range(nrules):
        try:
            rule, new, steps, times = sysm.step(cfg, use_repeat=False)
        except Gap as e:
            rep["end"] = f"gap: {e}"
            break
        if new is None:
            if rule.to == "HALT":
                target = steps if steps is not None else budget
                start = run.steps
                while run.steps - start < target and not run.halted:
                    run.step()
                if not run.halted or (steps is not None and run.steps - start != steps):
                    rep.update(ok=False, end=f"rule {rule.name} is a halt door but the machine did not halt as stated")
                else:
                    rep["end"] = f"halt (rule {rule.name}) confirmed by the machine at step {run.steps}"
            else:
                rep["end"] = f"gap door {rule.name}"
            break
        want = encode(sysm, new)
        wc, wh = _canon_tape(want[0], want[1])
        wstate = STATES.index(want[2])
        start = run.steps
        found = False
        if steps is not None:
            for _ in range(steps):
                if not run.step():
                    break
            hd = run.head
            lo, hi = min(run.tape.lo, hd), max(run.tape.hi, hd)
            got = _canon_tape(run.tape.word(lo, hi), hd - lo)
            found = (not run.halted) and run.state == wstate and got == (wc, wh)
        else:
            while run.steps - start < budget and not run.halted:
                run.step()
                if run.state == wstate:
                    hd = run.head
                    lo, hi = min(run.tape.lo, hd), max(run.tape.hi, hd)
                    if _canon_tape(run.tape.word(lo, hi), hd - lo) == (wc, wh):
                        found = True
                        break
        smp = rep["samples"].setdefault(rule.name, [])
        if found and len(smp) < 60:
            env = dict(zip(sysm.counters, cfg.counters))
            for sname, stk in zip(sysm.stack_names, cfg.stacks):
                for j, x in enumerate(stk[:2]):
                    if isinstance(x, int):
                        env[f"{sname}[{j}]"] = x
                env[f"len({sname})"] = len(stk)
            smp.append({"env": env, "steps": run.steps - start})
        if not found:
            hd = run.head
            rep.update(ok=False, failed_rule=rule.name, at_rule_index=n, cfg=sysm.fmt(cfg), expected=sysm.fmt(new),
                       machine=run.config_str())
            break
        cfg = new
        rep["rules"] = n + 1
        rep["machine_steps"] = run.steps
    rep["steps_fit"] = {r: fit_steps(sm) for r, sm in rep["samples"].items()}
    for r, sm in rep["samples"].items():
        rep["samples"][r] = [f"{x['env']} -> {x['steps']}" for x in sm[:6]]
    return rep


def fit_steps(samples):
    """Smallest-degree polynomial (affine, then quadratic) in the sampled variables that fits every sample exactly,
    as an expression string; None if there is none or too few samples."""
    from fractions import Fraction
    if not samples:
        return None
    names = sorted({k for x in samples for k in x["env"]})
    names = [v for v in names if len({x["env"].get(v) for x in samples}) > 1]
    for deg in (1, 2):
        monos = [()] + [(v,) for v in names]
        if deg == 2:
            monos += [(v, w) for i, v in enumerate(names) for w in names[i:]]
        if len(samples) < len(monos) + 2:
            continue
        rows = [[Fraction(math.prod(x["env"][v] for v in mo)) for mo in monos] + [Fraction(x["steps"])]
                for x in samples]
        # Gaussian elimination for a least-norm exact solution (pivot columns only)
        A = [r[:] for r in rows]
        ncol = len(monos)
        piv, r0 = [], 0
        for c in range(ncol):
            pr = next((i for i in range(r0, len(A)) if A[i][c] != 0), None)
            if pr is None:
                continue
            A[r0], A[pr] = A[pr], A[r0]
            inv = A[r0][c]
            A[r0] = [x / inv for x in A[r0]]
            for i in range(len(A)):
                if i != r0 and A[i][c] != 0:
                    f = A[i][c]
                    A[i] = [x - f * y for x, y in zip(A[i], A[r0])]
            piv.append(c)
            r0 += 1
        if any(all(x == 0 for x in row[:-1]) and row[-1] != 0 for row in A):
            continue
        coef = [Fraction(0)] * ncol
        for i, c in enumerate(piv):
            coef[c] = A[i][-1]
        terms = []
        for cf, mo in zip(coef, monos):
            if cf == 0:
                continue
            t = str(cf) if cf.denominator == 1 else f"({cf.numerator}/{cf.denominator})"
            terms.append(t if not mo else f"{t}*{'*'.join(mo)}")
        return " + ".join(terms) if terms else "0"
    return None


# ------------------------------------------------------------------ N1: translated cycles

def find_cycles(sysm, nmax=200000, lookback=64, verbose=False):
    """Run T (no acceleration, no repeat) and look for C_j -> C_i with the same shape, where the rule sequence
    between them proves C(k) -> C(k + delta) for all k.  Returns a list of results (first proven one ends the run)."""
    cfg = sysm.init_cfg()
    hist = []             # (cfg, rule) along the orbit
    by_shape = {}
    tried = set()
    for i in range(nmax):
        shape = (cfg.mode, tuple(len(s) for s in cfg.stacks))
        lst = by_shape.setdefault(shape, [])
        for j in reversed(lst[-lookback:]):
            delta = _sub(cfg, hist[j][0])
            if delta is None:
                continue
            seq = tuple(h[1].idx for h in hist[j:i])
            key = (seq, delta)
            if key in tried:
                continue
            tried.add(key)
            ok, info = prove_translation(sysm, hist[j][0], [sysm.rules[x] for x in seq], delta)
            if ok:
                return {"kind": "translated_cycle", "proved": True, "start_index": j, "period": i - j,
                        "start": cfg_json(sysm, hist[j][0]), "delta": cfg_json(sysm, delta),
                        "period_rules": [sysm.rules[x].name for x in seq], **info,
                        "statement": "for every k >= 0, T takes start + k*delta to start + (k+1)*delta through the "
                                     "listed rules (first-match semantics checked), so the orbit never halts"}
        lst.append(i)
        try:
            rule, new, _, _ = sysm.step(cfg, use_repeat=True)
        except Gap:
            return {"kind": "gap", "at": i, "cfg": sysm.fmt(cfg)}
        hist.append((cfg, rule))
        if new is None:
            return {"kind": rule.to.lower(), "at": i + 1, "rule": rule.name}
        cfg = new
    return {"kind": "none", "rules_run": nmax}


def cfg_json(sysm, cfg):
    def j(v):
        return list(v) if isinstance(v, tuple) else v
    return {"mode": cfg.mode, "counters": dict(zip(sysm.counters, cfg.counters)),
            "stacks": {s: [j(e) for e in st] for s, st in zip(sysm.stack_names, cfg.stacks)}}


# ------------------------------------------------------------------ N3 / N2-lite: abstract reachability

class AbsDom:
    """Abstract naturals: an exact value v < T, or ('B', r) = some value >= T with value mod m == r.
    Values of `interp` are frozensets of those (or of booleans)."""

    def __init__(self, T, m):
        self.T, self.m = T, m
        self.ALLB = frozenset(("B", r) for r in range(m))
        self.TOP = frozenset(range(T)) | self.ALLB

    def alpha(self, v):
        if isinstance(v, tuple):
            return tuple(self.alpha(x) for x in v)
        return v if v < self.T else ("B", v % self.m)

    def const(self, v):
        return frozenset([self.alpha(v)]) if v >= 0 else frozenset([("N", v)])

    # concretisations used for arithmetic: a few representatives that cover all residues and the size class
    def _norm_int(self, v):
        """Abstract an exact integer that may be negative (intermediate) or large."""
        if v < 0:
            return ("N", v)
        return self.alpha(v)

    def binop(self, op, A, B):
        out = set()
        for a in A:
            for b in B:
                out |= self._bin1(op, a, b)
                if len(out) >= len(self.TOP):
                    pass
        return frozenset(out)

    def _bin1(self, op, a, b):
        T, m = self.T, self.m
        ab, bb = isinstance(a, tuple), isinstance(b, tuple)
        if a == "NEG" or b == "NEG":
            return {"NEG"}
        # unpack
        if ab and a[0] == "N":
            a, ab = a[1], False
        if bb and b[0] == "N":
            b, bb = b[1], False
        if not ab and not bb:
            if op is ast.Add:
                return {self._norm_int(a + b)}
            if op is ast.Sub:
                return {self._norm_int(a - b)}
            if op is ast.Mult:
                return {self._norm_int(a * b)}
            if op is ast.FloorDiv:
                if b == 0:
                    raise ModelError("division by zero")
                return {self._norm_int(a // b)}
            if op is ast.Mod:
                if b == 0:
                    raise ModelError("division by zero")
                return {self._norm_int(a % b)}
            if op is ast.Pow:
                if b < 0:
                    raise Unknown("negative exponent")
                if b > 4096 or (abs(a) > 1 and b * max(1, abs(a)).bit_length() > 4096):
                    return set(self.TOP) if a >= 0 else {"NEG"} | set(self.TOP)
                return {self._norm_int(a ** b)}
        # at least one big: represent a big ('B', r) by the residue class r mod m, value >= T
        if op in (ast.Add, ast.Mult):
            if ab and bb:
                r = (a[1] + b[1]) % m if op is ast.Add else (a[1] * b[1]) % m
                return {("B", r)}
            big, x = (a, b) if ab else (b, a)
            if op is ast.Add:
                if x >= 0:
                    return {("B", (big[1] + x) % m)}
                return self._big_minus(big[1], -x)
            # Mult
            if x == 0:
                return {0}
            if x > 0:
                return {("B", (big[1] * x) % m)}
            return {"NEG"}
        if op is ast.Sub:
            if ab and not bb:
                if b >= 0:
                    return self._big_minus(a[1], b)
                return {("B", (a[1] - b) % m)}
            if not ab and bb:   # small - big: negative or ... a < T <= b so a - b < 0 unless a >= b
                return {"NEG"}
            # big - big: anything (including negative), residue known
            r = (a[1] - b[1]) % m
            out = {"NEG", ("B", r)}
            out |= {v for v in range(T) if v % m == r}
            return out
        if op in (ast.FloorDiv, ast.Mod):
            if bb:
                if op is ast.Mod:
                    if ab:
                        return set(self.TOP)
                    return {a} if a >= 0 else {"NEG"}
                if ab:
                    return set(self.TOP)
                return {0} if a >= 0 else {"NEG"}
            d = b
            if d <= 0:
                raise Unknown("division by a non-positive number")
            r = a[1]
            if op is ast.Mod:
                if m % d == 0:
                    return {self._norm_int(r % d)}
                return {self._norm_int(v) for v in range(d)}
            # big // d
            out = set()
            if m % d == 0:
                # value = T' with residue r mod m;  value // d has residue known mod m/d
                md = m // d
                q0 = (r - r % d) // d  # (value - value % d)/d mod m/d
                for s in range(m):
                    if s % md == q0 % md:
                        out.add(("B", s))
                lo = T // d
                for v in range(lo, T):
                    if v % md == q0 % md:
                        out.add(v)
            else:
                out |= set(self.ALLB) | set(range(T // d, T))
            return out
        if op is ast.Pow:
            if bb or ab:
                return set(self.TOP)
        raise Unknown(f"op {op}")

    def _big_minus(self, r, c):
        """{x - c : x >= T, x = r mod m}."""
        m, T = self.m, self.T
        rr = (r - c) % m
        out = {("B", rr)}
        for v in range(max(0, T - c), T):
            if v % m == rr:
                out.add(v)
        if T - c < 0:
            out.add("NEG")
        return out

    def cmp(self, op, A, B):
        out = set()
        for a in A:
            for b in B:
                out |= self._cmp1(op, a, b)
                if len(out) == 2:
                    return frozenset(out)
        return frozenset(out)

    def _cmp1(self, op, a, b):
        T = self.T
        if isinstance(a, tuple) and a[0] == "N":
            a = a[1]
        if isinstance(b, tuple) and b[0] == "N":
            b = b[1]
        if a == "NEG" or b == "NEG":
            return {True, False}
        ab, bb = isinstance(a, tuple), isinstance(b, tuple)
        f = {ast.Eq: lambda x, y: x == y, ast.NotEq: lambda x, y: x != y, ast.Lt: lambda x, y: x < y,
             ast.LtE: lambda x, y: x <= y, ast.Gt: lambda x, y: x > y, ast.GtE: lambda x, y: x >= y}[op]
        if not ab and not bb:
            return {f(a, b)}
        if ab and bb:
            if op is ast.Eq and a[1] != b[1]:
                return {False}
            if op is ast.NotEq and a[1] != b[1]:
                return {True}
            return {True, False}
        # one big (>= T), one exact x
        if ab:
            x = b
            if x < T:   # big > x
                return {f(T + 1 + x, x)}  # any value > x works the same
            return {True, False}
        x = a
        if x < T:
            return {f(x, T + 1 + x)}
        return {True, False}

    @staticmethod
    def _tb(A):
        out = set()
        for x in A:
            if isinstance(x, bool):
                out.add(x)
            elif x == "NEG" or (isinstance(x, tuple) and x[0] == "N"):
                out.add(True)
            elif isinstance(x, tuple):
                out.add(True)
            else:
                out.add(x != 0)
        return frozenset(out)

    def and_(self, A, B):
        A, B = self._tb(A), self._tb(B)
        out = set()
        if False in A or False in B:
            out.add(False)
        if True in A and True in B:
            out.add(True)
        return frozenset(out)

    def or_(self, A, B):
        A, B = self._tb(A), self._tb(B)
        out = set()
        if True in A or True in B:
            out.add(True)
        if False in A and False in B:
            out.add(False)
        return frozenset(out)

    def not_(self, A):
        return frozenset(not x for x in self._tb(A))

    def ifexp(self, c, tf, ff):
        c = self._tb(c)
        out = frozenset()
        if True in c:
            out |= tf()
        if False in c:
            out |= ff()
        return out

    def length(self, st):
        top, below = st
        n = len(top)
        if not below:
            return frozenset([self.alpha(n)])
        return frozenset(self.alpha(v) for v in range(n, self.T)) | self.ALLB | frozenset([self.alpha(n)])

    def call(self, f, args):
        if f in ("min", "max"):
            out = set()
            for combo in itertools.product(*args):
                best = combo[0]
                for x in combo[1:]:
                    c = self._cmp1(ast.LtE, best, x)
                    if len(c) == 2:
                        out.add(best)
                        out.add(x)
                        best = None
                        break
                    le = True in c
                    best = (best if le else x) if f == "min" else (x if le else best)
                if best is not None:
                    out.add(best)
            return frozenset(out)
        if f == "nsub":
            res = self.binop(ast.Sub, args[0], args[1])
            out = set(x for x in res if x != "NEG" and not (isinstance(x, tuple) and x[0] == "N"))
            if len(out) != len(res):
                out.add(0)
            return frozenset(out)
        if f == "abs":
            out = set()
            for x in args[0]:
                if x == "NEG":
                    out |= set(self.TOP)
                elif isinstance(x, tuple) and x[0] == "N":
                    out.add(self.alpha(-x[1]))
                else:
                    out.add(x)
            return frozenset(out)
        if f == "bit":
            return frozenset([0, 1])
        if all(all(isinstance(x, int) for x in a) for a in args):
            return frozenset(self._norm_int(_FUNCS[f](*c)) for c in itertools.product(*args))
        return self.TOP


class AbsState(namedtuple("AbsState", "mode counters stacks")):
    """counters: tuple of abstract values; stacks: tuple of (top tuple, below frozenset)."""


def absint(sysm, T=12, m=12, k=2, max_states=500000, verbose=False):
    """Explore every abstract state reachable from init.  Returns a report dict with 'halt_reachable', 'gaps' and the
    state set (when closed and halt-free, a certificate)."""
    D = AbsDom(T, m)

    def good(v):
        return v != "NEG" and not (isinstance(v, tuple) and v[0] == "N")

    def a_stack(st):
        st = tuple(D.alpha(x) for x in st)
        if len(st) <= k:
            return (st, frozenset())
        return (st[:k], frozenset(st[k:]))

    c0 = sysm.init_cfg()
    s0 = AbsState(c0.mode, tuple(D.alpha(v) for v in c0.counters), tuple(a_stack(s) for s in c0.stacks))
    seen = {s0}
    work = [s0]
    halts, gaps, errors = [], [], []
    edges = 0

    def pops(stack_i, n, st):
        """All ways to pop n elements: list of (elements tuple, rest stack)."""
        s = sysm.stack_names[stack_i]
        df = sysm.stacks[s]["default"]
        dfa = D.alpha(df) if df is not None else None
        res = []

        def rec(top, below, got):
            if len(got) == n:
                res.append((tuple(got), (top, below)))
                return
            if top:
                rec(top[1:], below, got + [top[0]])
                return
            # top empty: either the stack is empty (default / fail) or an element of below
            if df is not None:
                rec((), below, got + [dfa])
            for x in below:
                rec((), below, got + [x])
        rec(st[0], st[1], [])
        return res

    def push(st, vals):
        top = tuple(vals) + st[0]
        below = st[1]
        if len(top) > k:
            below = below | frozenset(top[k:])
            top = top[:k]
        return (top, below)

    def expand_env(env):
        """env maps names to frozensets; yield dicts of single values (exact branching on every bound name)."""
        keys = list(env)
        for combo in itertools.product(*[sorted(env[x], key=repr) for x in keys]):
            yield dict(zip(keys, combo))

    def guard_vals(rule, env_sets):
        if rule.guard is None:
            return frozenset([True])
        return D._tb(interp(rule.guard.tree, env_sets, D))

    def successors(a):
        out = []
        rules = sysm.by_mode.get(a.mode, ())
        # branch over pop choices per rule; first-match: a rule is blocked only if an earlier rule surely fires
        surely = False
        for rule in rules:
            if surely:
                break
            branches = [({}, list(a.stacks))]
            for s, pats in rule.pop.items():
                i = sysm.stack_index[s]
                nb = []
                for env, stks in branches:
                    for elems, rest in pops(i, len(pats), stks[i]):
                        env2 = dict(env)
                        okb = True
                        for p, v in zip(pats, elems):
                            if p[0] == "lit":
                                if v != D.alpha(p[1]):
                                    okb = False
                            elif p[0] == "name":
                                env2[p[1]] = v
                            else:
                                for q, x in zip(p[1], v):
                                    if q[0] == "lit":
                                        if x != D.alpha(q[1]):
                                            okb = False
                                    else:
                                        env2[q[1]] = x
                        if okb:
                            st2 = list(stks)
                            st2[i] = rest
                            nb.append((env2, st2))
                branches = nb
            all_sure = bool(branches) and all(not sysm.stacks[s]["default"] is None or True for s in rule.pop)
            # does the pop always succeed? only if no branch was filtered: approximate by recomputing count
            rule_sure = True
            any_fire = False
            for env, stks in branches:
                cenv = dict(zip(sysm.counters, a.counters))
                cenv.update(env)
                full = {kk: frozenset([v]) for kk, v in cenv.items()}
                for s, i in sysm.stack_index.items():
                    full[s] = stks[i]
                try:
                    g = guard_vals(rule, full)
                except (Unknown, ModelError) as e:
                    g = frozenset([True, False])
                if False in g:
                    rule_sure = False
                if True not in g:
                    continue
                any_fire = True
                # apply: lets, sets, pushes, each yields sets; branch over all combinations
                try:
                    for res in apply_abs(rule, full, stks, a):
                        out.append((rule, res))
                except (Unknown, ModelError) as e:
                    errors.append((rule.name, str(e)))
            # the pop itself may fail on some concretisations (literal mismatch, empty without default)
            if not branches or not _pop_sure(rule, a):
                rule_sure = False
            if any_fire and rule_sure and sysm.order == "first":
                surely = True
        if not surely:
            out.append((None, None))     # possibly no rule: a gap
        return out

    def _pop_sure(rule, a):
        for s, pats in rule.pop.items():
            i = sysm.stack_index[s]
            top, below = a.stacks[i]
            df = sysm.stacks[s]["default"]
            if any(p[0] != "name" for p in pats):
                return False
            if len(pats) > len(top) and df is None:
                return False
        return True

    def apply_abs(rule, env, stks, a):
        envs = [env]
        for kname, e in rule.let:
            ne = []
            for en in envs:
                vals = interp(e.tree, en, D)
                for v in vals:
                    e2 = dict(en)
                    e2[kname] = frozenset([v])
                    ne.append(e2)
            envs = ne
        results = []
        for en in envs:
            # counters
            choices = []
            for j, c in enumerate(sysm.counters):
                if c in rule.set:
                    vals = interp(rule.set[c].tree, en, D)
                    if any(not good(v) for v in vals):
                        errors.append((rule.name, f"counter {c} may become negative"))
                    vals = [v for v in vals if good(v)]
                else:
                    vals = [a.counters[j]]
                choices.append(vals)
            pchoices = []
            pnames = list(rule.push)
            for s in pnames:
                per = []
                for e in rule.push[s]:
                    vals = interp(e.tree, en, D)
                    if vals and isinstance(next(iter(vals)), tuple) and not isinstance(next(iter(vals))[0], str):
                        # tuple elements: product of component sets
                        per.append(list(itertools.product(*next(iter(vals)))) if len(vals) == 1 else
                                   [t for v in vals for t in itertools.product(*v)])
                    else:
                        per.append([v for v in vals if good(v)])
                pchoices.append(per)
            flat_p = [x for per in pchoices for x in per]
            for cs in itertools.product(*choices):
                for pv in itertools.product(*flat_p):
                    st2 = list(stks)
                    idx = 0
                    for s, per in zip(pnames, pchoices):
                        i = sysm.stack_index[s]
                        vals = pv[idx: idx + len(per)]
                        idx += len(per)
                        st2[i] = push(st2[i], vals)
                    if rule.transduce:
                        for s, tname in rule.transduce.items():
                            i = sysm.stack_index[s]
                            for t in abs_transduce(tname, st2[i], dict(zip(sysm.counters, cs))):
                                st3 = list(st2)
                                st3[i] = t
                                results.append((rule.to, cs, tuple(st3)))
                    else:
                        results.append((rule.to, cs, tuple(st2)))
        return results

    def abs_transduce(tname, st, cenv):
        start, dr, rules, end = sysm._tx[tname]
        top, below = st
        cenv_s = {kk: frozenset([v]) for kk, v in cenv.items()}

        def moves(q, e):
            env = dict(cenv_s)
            env["e"] = frozenset([e])
            if isinstance(e, tuple):
                for j, x in enumerate(e):
                    env[f"e{j}"] = frozenset([x])
            res = []
            for g, outs, to in rules.get(q, []):
                gv = D._tb(interp(g.tree, env, D)) if g is not None else frozenset([True])
                if True in gv:
                    for combo in itertools.product(*[sorted(interp(o.tree, env, D), key=repr) for o in outs]):
                        res.append((tuple(x for x in combo), to))
                if False not in gv:
                    break
            return res

        if dr != "top_to_bottom":
            raise Unknown("abstract transducer: only top_to_bottom is implemented")
        # explicit part
        paths = [(start, ())]
        for e in top:
            np_ = []
            for q, outp in paths:
                for o, q2 in moves(q, e):
                    np_.append((q2, outp + o))
            paths = np_
        results = []
        for q, outp in paths:
            if not below:
                for o in end.get(q, [None]):
                    pass
                if q in end:
                    tail = [sorted(interp(x.tree, cenv_s, D), key=repr) for x in end[q]]
                    for combo in itertools.product(*tail):
                        results.append(_mk_stack(outp + tuple(combo), frozenset()))
                continue
            # closure over below*
            states, emitted = {q}, set()
            changed = True
            while changed:
                changed = False
                for q1 in list(states):
                    for e in below:
                        for o, q2 in moves(q1, e):
                            for x in o:
                                if x not in emitted:
                                    emitted.add(x)
                                    changed = True
                            if q2 not in states:
                                states.add(q2)
                                changed = True
            for q1 in states:
                if q1 in end:
                    for x in end[q1]:
                        emitted |= set(interp(x.tree, cenv_s, D))
            results.append(_mk_stack(outp, frozenset(emitted)))
        return results

    def _mk_stack(elems, below):
        if len(elems) > k:
            return (tuple(elems[:k]), below | frozenset(elems[k:]))
        return (tuple(elems), below)

    while work:
        a = work.pop()
        for rule, res in successors(a):
            if rule is None:
                gaps.append(a)
                continue
            to, cs, stks = res
            edges += 1
            if to == "HALT":
                halts.append((rule.name, a))
                continue
            if to == "GAP":
                gaps.append(a)
                continue
            if sysm.mode_counters and to in sysm.mode_counters:
                live = set(sysm.mode_counters[to])
                cs = tuple(v if sysm.counters[j] in live else 0 for j, v in enumerate(cs))
            b = AbsState(to, tuple(cs), stks)
            if b not in seen:
                seen.add(b)
                work.append(b)
                if len(seen) > max_states:
                    return {"closed": False, "reason": f"more than {max_states} abstract states", "states": len(seen),
                            "halt_reachable": bool(halts), "params": {"T": T, "m": m, "k": k}}
    proves = (not halts) and not gaps and not errors
    return {"closed": True, "proves_no_halt": proves, "states": len(seen), "edges": edges,
            "halt_reachable": bool(halts),
            "halt_doors": sorted({h[0] for h in halts}), "halt_examples": [str(h[1]) for h in halts[:3]],
            "possible_gaps": len(gaps), "gap_examples": [str(g) for g in gaps[:3]],
            "errors": sorted(set(errors))[:10], "params": {"T": T, "m": m, "k": k}, "set": seen,
            "meaning": "proves_no_halt: the abstract states reachable from init are closed under T, contain no enabled "
                       "halt door, no possible gap and no evaluation error, so the concrete orbit never halts (as far as "
                       "T is sound for the machine)"}


# ------------------------------------------------------------------ canonical form

def canon(sysm):
    """A canonical JSON form for equivalence screening: modes renamed in order of first reach from init (BFS over the
    rule graph), rule names dropped, expressions normalised by whitespace.  Counters and stacks keep their order
    (permutations are left to the equivalence screen)."""
    order, seen = [], set()
    q = [sysm.init_cfg().mode]
    while q:
        m = q.pop(0)
        if m in seen:
            continue
        seen.add(m)
        order.append(m)
        for r in sysm.by_mode[m]:
            if r.to not in RESERVED_TO and r.to not in seen:
                q.append(r.to)
    for m in sysm.modes:
        if m not in seen:
            order.append(m)
    ren = {m: f"M{i}" for i, m in enumerate(order)}
    ren.update({t: t for t in RESERVED_TO})

    def ns(e):
        return ast.unparse(e.tree) if e is not None else None
    rules = []
    for m in order:
        for r in sysm.by_mode[m]:
            rules.append({"mode": ren[m], "pop": {s: [p[1] if p[0] != "tup" else [q[1] for q in p[1]] for p in ps]
                                                  for s, ps in r.pop.items()},
                          "guard": ns(r.guard), "let": [[k, ns(e)] for k, e in r.let],
                          "set": {k: ns(e) for k, e in sorted(r.set.items())},
                          "push": {s: [ns(e) for e in es] for s, es in r.push.items()}, "to": ren[r.to]})
    c = {"counters": sysm.counters, "stacks": {s: sysm.stacks[s] for s in sysm.stack_names},
         "init": cfg_json(sysm, sysm.normal(sysm.init_cfg()._replace(mode=ren[sysm.init_cfg().mode]))),
         "rules": rules}
    text = json.dumps(c, sort_keys=True, default=list)
    return c, hashlib.sha256(text.encode()).hexdigest()[:16]


# ------------------------------------------------------------------ check

def check(sysm):
    out = []
    for m in sysm.modes:
        if not sysm.by_mode[m]:
            out.append(f"mode {m} has no rules")
    doors = [r.name for r in sysm.rules if r.to == "HALT"]
    out.append(f"{len(sysm.rules)} rules, {len(sysm.modes)} modes, {len(sysm.counters)} counters, "
               f"{len(sysm.stack_names)} stacks; halt doors: {', '.join(doors) or 'none'}")
    lean = sum(1 for r in sysm.rules if r.d.get("lean"))
    out.append(f"{lean} of {len(sysm.rules)} rules name a Lean theorem; source level: {sysm.level}")
    known = set(sysm.counters) | set(sysm.stack_names)
    for r in sysm.rules:
        bound = set(known)
        for s, pats in r.pop.items():
            for p in pats:
                if p[0] == "name":
                    bound.add(p[1])
                elif p[0] == "tup":
                    bound |= {q[1] for q in p[1] if q[0] == "name"}
        exprs = ([r.guard] if r.guard else [])
        for e in exprs:
            miss = e.names - bound
            if miss:
                out.append(f"rule {r.name}: guard uses unknown names {sorted(miss)}")
        for k, e in r.let:
            miss = e.names - bound
            if miss:
                out.append(f"rule {r.name}: let {k} uses unknown names {sorted(miss)}")
            bound.add(k)
        for e in list(r.set.values()) + [x for es in r.push.values() for x in es] + ([r.steps] if r.steps else []):
            miss = e.names - bound
            if miss:
                out.append(f"rule {r.name}: {e.src!r} uses unknown names {sorted(miss)}")
    if sysm.tape:
        miss = [m for m in sysm.modes if m not in sysm.tape]
        if miss:
            out.append(f"tape encoding missing for modes {miss}")
    try:
        sysm.init_cfg()
    except Exception as e:  # noqa: BLE001
        out.append(f"bad init: {e}")
    return out


# ------------------------------------------------------------------ CLI

def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("check")
    p.add_argument("files", nargs="+")
    p = sub.add_parser("run")
    p.add_argument("file")
    p.add_argument("-n", type=float, default=1e6, help="runner steps")
    p.add_argument("--trace", type=int, default=0)
    p.add_argument("--every", type=float, default=0)
    p.add_argument("--no-accel", action="store_true")
    p.add_argument("--no-repeat", action="store_true")
    p = sub.add_parser("validate")
    p.add_argument("file")
    p.add_argument("-n", type=int, default=1000)
    p.add_argument("--budget", type=int, default=10 ** 7)
    p = sub.add_parser("cycles")
    p.add_argument("file")
    p.add_argument("-n", type=int, default=200000)
    p.add_argument("--lookback", type=int, default=64)
    p.add_argument("--out")
    p = sub.add_parser("absint")
    p.add_argument("file")
    p.add_argument("-T", type=int, default=12)
    p.add_argument("-m", type=int, default=12)
    p.add_argument("-k", type=int, default=2)
    p.add_argument("--max-states", type=int, default=500000)
    p.add_argument("--out")
    p = sub.add_parser("canon")
    p.add_argument("file")
    a = ap.parse_args(argv)

    if a.cmd == "check":
        bad = 0
        for f in a.files:
            try:
                s = load(f)
                msgs = check(s)
                print(f"{f}: ok")
                for m_ in msgs:
                    print("  " + m_)
            except (ModelError, KeyError, json.JSONDecodeError) as e:
                bad += 1
                print(f"{f}: ERROR {e}")
        return 1 if bad else 0
    s = load(a.file)
    if a.cmd == "run":
        r = Runner(s, accel=not a.no_accel, use_repeat=not a.no_repeat)
        n = int(a.n)
        every = int(a.every) if a.every else 0
        for i in range(n):
            if a.trace and i < a.trace:
                print(f"{i:>6} {s.fmt(r.cfg)}")
            if every and i % every == 0 and i:
                print(f"... {i} runner steps, {r.nrules} rules, steps {'=' if r.steps_exact else '>='} "
                      f"{_short(r.steps)}: {s.fmt(r.cfg)}", flush=True)
            if not r.step():
                break
        res = r.result or ("running", None)
        print(json.dumps({"system": s.name, "machine": s.machine, "result": res[0], "rule": res[1],
                          "runner_steps": r.nmacro, "rules_applied": r.nrules,
                          "machine_steps": str(r.steps) if r.steps < 10 ** 30 else f"~10^{len(str(r.steps)) - 1}",
                          "steps_exact": r.steps_exact, "last": s.fmt(r.cfg) if r.cfg else None,
                          "rule_counts": r.counts}, indent=1))
        return 0
    if a.cmd == "validate":
        rep = validate(s, a.n, a.budget)
        print(json.dumps(rep, indent=1))
        return 0 if rep["ok"] else 1
    if a.cmd == "cycles":
        res = find_cycles(s, a.n, a.lookback)
        print(json.dumps(res, indent=1, default=str))
        if a.out:
            os.makedirs(a.out, exist_ok=True)
            with open(os.path.join(a.out, f"{s.name}.cycles.json"), "w") as f:
                json.dump(res, f, indent=1, default=str)
        return 0
    if a.cmd == "absint":
        rep = absint(s, a.T, a.m, a.k, a.max_states)
        st = rep.pop("set", None)
        print(json.dumps(rep, indent=1, default=str))
        if a.out and st is not None and rep.get("proves_no_halt"):
            os.makedirs(a.out, exist_ok=True)
            with open(os.path.join(a.out, f"{s.name}.absint.json"), "w") as f:
                json.dump({**rep, "system": s.name, "states": sorted(map(repr, st))}, f)
        return 0
    if a.cmd == "canon":
        c, h = canon(s)
        print(json.dumps({"hash": h, "canon": c}, indent=1, default=list))
        return 0


if __name__ == "__main__":
    sys.exit(main())
