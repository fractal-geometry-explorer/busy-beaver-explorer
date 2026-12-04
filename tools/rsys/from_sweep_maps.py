#!/usr/bin/env python3
"""Convert the Lean-proved map modules of tools/sweep/maps/ to rsys JSON, and check each conversion against the
module's own `step` (the two orbits must agree state for state).

usage: python3 tools/rsys/from_sweep_maps.py OUTDIR [--check N] [SLUG...]

A module converts when its `step(s)` is made of: unpacking of the state tuple (`tag = s[0]`, `v0, v1 = s[1:]`,
`p, a = s`), `if` tests, assignments of integer expressions, `return (tuple), label`, `return None, label` (a halt)
and `raise Stuck(...)` (outside the proved domain: a GAP rule).  Every path through the function becomes one rule,
in source order, so first-match order is the order of the Python tests.  Other modules (string-valued fields,
helper functions) are reported as not converted.
"""
import ast
import copy
import importlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
MAPS = os.path.join(HERE, "..", "sweep")
sys.path.insert(0, MAPS)
sys.path.insert(0, HERE)
import rsys  # noqa: E402


class NotConvertible(Exception):
    pass


FUNCS = {"min": "min", "max": "max", "abs": "abs", "_nsub": "nsub"}


class Subst(ast.NodeTransformer):
    ARG, TAGGED = "s", True

    def __init__(self, env):
        self.env = env

    def visit_Subscript(self, node):
        if (isinstance(node.value, ast.Name) and node.value.id == Subst.ARG and isinstance(node.slice, ast.Constant)
                and isinstance(node.slice.value, int)):
            i = node.slice.value - (1 if Subst.TAGGED else 0)
            if i < 0:
                raise NotConvertible("tag used as a value")
            return ast.Name(f"c{i}", ast.Load())
        raise NotConvertible(f"subscript {ast.unparse(node)}")

    def visit_Name(self, node):
        if node.id in self.env:
            return copy.deepcopy(self.env[node.id])
        return node

    def visit_Call(self, node):
        self.generic_visit(node)
        if not isinstance(node.func, ast.Name) or node.func.id not in FUNCS:
            raise NotConvertible(f"call {ast.unparse(node)}")
        node.func = ast.Name(FUNCS[node.func.id], ast.Load())
        return node


def _expr(node, env):
    n = Subst(env).visit(copy.deepcopy(node))
    src = ast.unparse(n)
    rsys.parse_expr(src)        # raises ModelError if outside the expression language
    return src


def convert(mod, slug):
    src = open(mod.__file__).read()
    tree = ast.parse(src)
    fn = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "step"]
    if not fn:
        raise NotConvertible("no step()")
    fn = fn[0]
    arg = fn.args.args[0].arg
    start = mod.START
    tagged = isinstance(start[0], str)
    Subst.ARG, Subst.TAGGED = arg, tagged
    rules = []
    arity = {}          # tag -> number of values
    tags = set()

    def walk(stmts, env, conds, tag):
        """Symbolic execution; returns True if every path through stmts terminates."""
        for st in stmts:
            if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant):
                continue
            if isinstance(st, ast.Assign):
                if len(st.targets) != 1:
                    raise NotConvertible("multiple assignment")
                t = st.targets[0]
                v = st.value
                # tag = s[0]
                if isinstance(t, ast.Name) and isinstance(v, ast.Subscript) and ast.unparse(v) == f"{arg}[0]" and tagged:
                    env[t.id] = ("TAG",)
                    continue
                if isinstance(t, ast.Tuple):
                    names = [e.id for e in t.elts]
                    vs = ast.unparse(v)
                    if vs == arg:
                        off = 1 if tagged else 0
                        if tagged:
                            names = names[1:]
                    elif vs == f"{arg}[1:]":
                        off = 1
                    else:
                        raise NotConvertible(f"unpack {vs}")
                    for i, nm in enumerate(names):
                        env[nm] = ast.Name(f"c{i}", ast.Load())
                    if tag is not None:
                        arity[tag] = max(arity.get(tag, 0), len(names))
                    continue
                if isinstance(t, ast.Name):
                    env[t.id] = ast.parse(_expr(v, env), mode="eval").body
                    continue
                raise NotConvertible(f"assignment {ast.unparse(st)}")
            if isinstance(st, ast.If):
                test = st.test
                # tag dispatch
                if (isinstance(test, ast.Compare) and ((isinstance(test.left, ast.Name) and env.get(test.left.id) == ("TAG",))
                                                       or (tagged and ast.unparse(test.left) == f"{arg}[0]"))
                        and isinstance(test.ops[0], ast.Eq) and isinstance(test.comparators[0], ast.Constant)):
                    tg = test.comparators[0].value
                    tags.add(tg)
                    walk(st.body, dict(env), list(conds), tg)
                    if st.orelse:
                        raise NotConvertible("else on a tag test")
                    continue
                c = _expr(test, env)
                term = walk(st.body, dict(env), conds + [c], tag)
                if st.orelse:
                    t2 = walk(st.orelse, dict(env), conds + [f"not ({c})"], tag)
                    if term and t2:
                        return True
                    raise NotConvertible("if/else that falls through")
                if not term and _assigns(st.body):
                    raise NotConvertible("assignments in a branch that falls through")
                continue
            if isinstance(st, ast.Return):
                v = st.value
                if not isinstance(v, ast.Tuple) or len(v.elts) != 2:
                    raise NotConvertible("return shape")
                res, lab = v.elts
                label = lab.value if isinstance(lab, ast.Constant) else ast.unparse(lab)
                mode = tag if tagged else "S"
                guard = " and ".join(f"({c})" for c in conds) or None
                if isinstance(res, ast.Constant) and res.value is None:
                    rules.append({"name": f"{mode}: {label}", "mode": mode, "guard": guard, "to": "HALT"})
                    return True
                if not isinstance(res, ast.Tuple):
                    raise NotConvertible("return value is not a tuple")
                elts = res.elts
                if tagged:
                    if not isinstance(elts[0], ast.Constant):
                        raise NotConvertible("computed tag")
                    to = elts[0].value
                    tags.add(to)
                    elts = elts[1:]
                    arity[to] = max(arity.get(to, 0), len(elts))
                else:
                    to = "S"
                sets = {f"c{i}": _expr(e, env) for i, e in enumerate(elts)}
                rules.append({"name": f"{mode}: {label}", "mode": mode, "guard": guard, "set": sets, "to": to,
                              "_arity": len(elts)})
                return True
            if isinstance(st, ast.Raise):
                if tagged and tag is None:
                    return True         # after every tag block: no rule, a gap anyway
                mode = tag if tagged else "S"
                guard = " and ".join(f"({c})" for c in conds) or None
                rules.append({"name": f"{mode}: outside the Lean domain", "mode": mode, "guard": guard, "to": "GAP"})
                return True
            raise NotConvertible(f"statement {type(st).__name__}")
        return False

    walk(fn.body, {}, [], None)
    modes = sorted(tags) if tagged else ["S"]
    vals = start[1:] if tagged else start
    if any(not isinstance(x, int) for x in vals):
        raise NotConvertible("non-integer start")
    n = max([len(vals)] + list(arity.values()))
    counters = [f"c{i}" for i in range(n)]
    # every rule sets all live counters of its target; dead counters are zeroed by mode_counters
    mode_counters = {m: counters[:arity.get(m, len(vals) if (not tagged or m == start[0]) else 0)] for m in modes}
    if tagged:
        mode_counters[start[0]] = counters[:max(len(vals), arity.get(start[0], 0))]
    for r in rules:
        r.pop("_arity", None)
        if r["guard"] is None:
            del r["guard"]
    names = getattr(mod, "VARS", None)
    d = {
        "format": rsys.FORMAT,
        "name": f"{mod.MACHINE}-leanmap",
        "machine": mod.MACHINE,
        "description": (mod.__doc__ or "").strip().split("\n\n")[0],
        "source": {"kind": "lean", "ref": mod.LEAN, "level": "kernel",
                   "converted_from": f"tools/sweep/maps/{slug}.py (checked state for state against its step())"},
        "counters": counters,
        "modes": modes,
        "mode_counters": mode_counters,
        "init": {"mode": start[0] if tagged else "S", "counters": {f"c{i}": v for i, v in enumerate(vals)}},
        "order": "first",
        "rules": rules,
        "notes": f"Counters c0.. are the positions of the Lean state ({names}). Map kind: {getattr(mod, 'KIND', '?')}. "
                 f"Halt: {getattr(mod, 'HALT', '?')}. Earlier bound: {getattr(mod, 'BOUND', '?')}.",
    }
    return d


def _assigns(stmts):
    return any(isinstance(s, ast.Assign) for s in ast.walk(ast.Module(body=stmts, type_ignores=[])))


def check_against(mod, sysm, n):
    """Run both for n steps; return None if they agree, else a message."""
    from maps._common import Stuck
    s = mod.START
    tagged = isinstance(s[0], str)
    cfg = sysm.init_cfg()

    def same(s, cfg):
        if tagged:
            vals = list(s[1:])
            if cfg.mode != s[0]:
                return False
        else:
            vals = list(s)
        cs = list(cfg.counters)
        return cs[:len(vals)] == vals and all(x == 0 for x in cs[len(vals):])
    for i in range(n):
        if not same(s, cfg):
            return f"step {i}: module {s} vs rsys {sysm.fmt(cfg)}"
        try:
            s2, lab = mod.step(s)
        except Stuck:
            s2, lab = "STUCK", None
        try:
            rule, new, _, _ = sysm.step(cfg, use_repeat=False)
            kind = "HALT" if (new is None and rule.to == "HALT") else ("STUCK" if new is None else None)
        except rsys.Gap:
            kind, new = "STUCK", None
        if s2 is None or s2 == "STUCK":
            want = "HALT" if s2 is None else "STUCK"
            if kind != want:
                return f"step {i}: module {want} vs rsys {kind}"
            return None
        if new is None:
            return f"step {i}: rsys stops ({kind}), module continues to {s2}"
        s, cfg = s2, new
    return None


def main():
    args = sys.argv[1:]
    out = args.pop(0)
    nchk = 20000
    if "--check" in args:
        i = args.index("--check")
        nchk = int(args[i + 1])
        del args[i:i + 2]
    slugs = args or sorted(f[:-3] for f in os.listdir(os.path.join(MAPS, "maps")) if f.startswith("m_") and f.endswith(".py"))
    os.makedirs(out, exist_ok=True)
    ok, bad = [], []
    for slug in slugs:
        try:
            mod = importlib.import_module(f"maps.{slug}")
            d = convert(mod, slug)
            sysm = rsys.System(d)
            msg = check_against(mod, sysm, nchk)
            if msg:
                raise NotConvertible("check failed: " + msg)
            path = os.path.join(out, f"{mod.MACHINE}.rsys.json")
            with open(path, "w") as f:
                json.dump(d, f, indent=1)
            ok.append(slug)
            print(f"OK   {mod.MACHINE}: {len(d['rules'])} rules, {len(d['modes'])} modes")
        except (NotConvertible, rsys.ModelError, SyntaxError) as e:
            bad.append((slug, str(e)))
            print(f"SKIP {slug}: {str(e)[:150]}")
    print(f"{len(ok)} converted, {len(bad)} skipped")


if __name__ == "__main__":
    main()
