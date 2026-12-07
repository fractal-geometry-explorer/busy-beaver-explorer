"""absint2: closed-set search for rsys systems with stacks and no counters, with a 2-factor stack abstraction.

A stack is abstracted as (top, F, E): the top k elements exactly (as AbsDom values), F the set of values that can sit
directly below them, E whether the part below may be empty; plus one global set GP[i] of pairs (x, y) per stack:
y may sit directly below x anywhere below the top window. This is a sound over-approximation (every concrete stack
reached is represented), refined over rsys.absint's "top + set of values below". GP only grows; the exploration is
repeated until a pass adds no pair. If the final set is closed with no halt door, no gap and no error, the orbit of
init never halts (relative to the system's soundness)."""
import itertools, sys
sys.path.insert(0, __import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "..", "..", "rsys"))
from rsys import AbsDom, interp, Unknown, ModelError


class AbsDom2(AbsDom):
    def length(self, st):
        top, F, E = st
        n = len(top)
        if not F:
            return frozenset([self.alpha(n)])
        more = frozenset(self.alpha(v) for v in range(n + 1, self.T)) | self.ALLB
        return more | (frozenset([self.alpha(n)]) if E else frozenset())


def absint2(sysm, T=8, m=4, k=2, max_states=300000, rounds=100):
    assert not sysm.counters
    D = AbsDom2(T, m)
    ns = len(sysm.stack_names)
    c0 = sysm.init_cfg()
    GP = [set() for _ in range(ns)]

    def a_stack(i, st):
        st = tuple(D.alpha(x) for x in st)
        if len(st) <= k:
            return (st, frozenset(), True)
        rest = st[k:]
        GP[i].update(zip(rest, rest[1:]))
        return (st[:k], frozenset([rest[0]]), False)

    s0 = (c0.mode, tuple(a_stack(i, s) for i, s in enumerate(c0.stacks)))
    for rnd in range(rounds):
        before = [len(g) for g in GP]
        res = explore(sysm, D, k, s0, GP, max_states)
        res['rounds'] = rnd + 1
        if not res['closed'] or [len(g) for g in GP] == before:
            res['pairs'] = [sorted(g, key=repr) for g in GP]
            return res
    return {'closed': False, 'reason': 'pairs still growing'}


def explore(sysm, D, k, s0, GP, max_states):
    def pops(i, n, st):
        res = []
        df = sysm.stacks[sysm.stack_names[i]]["default"]
        def rec(top, F, E, got):
            if len(got) == n:
                res.append((tuple(got), (top, F, E))); return
            if top:
                rec(top[1:], F, E, got + [top[0]]); return
            if E and df is not None:
                rec((), F, E, got + [D.alpha(df)])
            for x in F:
                rec((), frozenset(y for (z, y) in GP[i] if z == x), True, got + [x])
        rec(*st, [])
        return res

    def pop_sure(rule, a):
        for s, pats in rule.pop.items():
            top, F, E = a[1][sysm.stack_index[s]]
            if any(p[0] != "name" for p in pats):
                return False
            if len(pats) > len(top) and (E or sysm.stacks[s]["default"] is None and not F):
                if sysm.stacks[s]["default"] is None:
                    return False
        return True

    def push(i, st, vals):
        top, F, E = st
        top = tuple(vals) + top
        if len(top) > k:
            for z in reversed(top[k:]):
                for f in F:
                    GP[i].add((z, f))
                F, E = frozenset([z]), False
            top = top[:k]
        return (top, F, E)

    depth = {}
    for mode, rules in sysm.by_mode.items():
        for i, s in enumerate(sysm.stack_names):
            depth[(mode, i)] = max([len(r.pop.get(s, ())) for r in rules] + [0])

    def views(i, st, d):
        """concretise the first d elements: list of (prefix, ended, (rest_top, F, E))"""
        out = []
        df = sysm.stacks[sysm.stack_names[i]]["default"]
        def rec(top, F, E, pre):
            if len(pre) == d:
                out.append((tuple(pre), False, (top, F, E))); return
            if top:
                rec(top[1:], F, E, pre + [top[0]]); return
            if E:
                if df is None: out.append((tuple(pre), True, ((), frozenset(), True)))
                else: rec((), F, E, pre + [D.alpha(df)])
            for x in F:
                rec((), frozenset(y for (z, y) in GP[i] if z == x), True, pre + [x])
        rec(*st, [])
        return out

    def norm(i, top, F, E):
        return push(i, (top, F, E), ())

    seen = {s0}; work = [s0]; halts = []; gaps = []; errors = []
    while work:
        a = work.pop()
        mode, stacks = a
        rules = sysm.by_mode.get(mode, ())
        per_stack = [views(i, stacks[i], depth.get((mode, i), 0)) for i in range(len(stacks))]
        for combo in itertools.product(*per_stack):
            surely = False
            for rule in rules:
                if surely: break
                env = {}; ok = True; stks = []
                for i, s in enumerate(sysm.stack_names):
                    pre, ended, (rt, F, E) = combo[i]
                    pats = rule.pop.get(s, ())
                    if len(pats) > len(pre):
                        ok = False; break
                    for p, v in zip(pats, pre):
                        if p[0] == "lit":
                            if v != D.alpha(p[1]): ok = False
                        elif p[0] == "name": env[p[1]] = v
                        else: raise Unknown("tuple patterns not supported")
                    if not ok: break
                    if ended and len(pre) > len(pats):
                        pass
                    rest_top = tuple(pre[len(pats):]) + rt
                    stks.append((rest_top, F, E) if not ended else (rest_top, frozenset(), True))
                if not ok: continue
                full = {kk: frozenset([v]) for kk, v in env.items()}
                for s, i in sysm.stack_index.items():
                    full[s] = stks[i]
                try:
                    g = D._tb(interp(rule.guard.tree, full, D)) if rule.guard is not None else frozenset([True])
                except (Unknown, ModelError):
                    g = frozenset([True, False])
                if True not in g: continue
                if False not in g: surely = True
                envs = [full]
                for kname, e in rule.let:
                    envs = [dict(en, **{kname: frozenset([v])}) for en in envs for v in interp(e.tree, en, D)]
                for en in envs:
                    per = []
                    for s in rule.push:
                        for e in rule.push[s]:
                            per.append([v for v in interp(e.tree, en, D) if v != "NEG"])
                    for pv in itertools.product(*per):
                        st2 = [norm(i, *stks[i]) for i in range(len(stks))]; idx = 0
                        for s in rule.push:
                            i = sysm.stack_index[s]; n = len(rule.push[s])
                            st2[i] = push(i, st2[i], pv[idx: idx + n]); idx += n
                        if rule.to == "HALT":
                            halts.append((rule.name, a)); continue
                        if rule.to == "GAP":
                            gaps.append(a); continue
                        b = (rule.to, tuple(st2))
                        if b not in seen:
                            seen.add(b); work.append(b)
                            if len(seen) > max_states:
                                return {'closed': False, 'reason': 'more than %d states' % max_states, 'states': len(seen),
                                        'halt_reachable': bool(halts)}
            if not surely:
                gaps.append((a, combo))
    return {'closed': True, 'proves_no_halt': not halts and not gaps and not errors, 'states': len(seen),
            'halt_reachable': bool(halts), 'halt_doors': sorted({h[0] for h in halts}),
            'halt_examples': [repr(h[1]) for h in halts[:3]], 'possible_gaps': len(gaps),
            'gap_examples': [repr(g) for g in gaps[:3]], 'set': seen}
