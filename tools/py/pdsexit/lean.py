"""Write a Lean certificate (against `tools/lean/TM/PdsExit.lean`) from a post* result of `pds.py`.

The post* automaton is made epsilon-free, restricted to what the control states reach, and states with the same
edges up to the partition are merged (the certificate of 103424 went from 2,644 states to 109).  The result is checked
here exactly as Lean will check it (`py_check`), then written as one file `<ns>.lean`:

* `certA`, `certCtl`: the automaton (adjacency lists) and the control triples `(state of A, machine state, K cells)`;
* `chk<i>`: the closure check in chunks of `chunk` triples, each `decide +kernel`; `cert_check` joins them;
* `start<j>`: each start word against its list of K-cell values (`startsOK`), `decide +kernel`;
* `exits_of_start<j>` (and `not_halt_of_start<j>` when no halt is reachable): the statements about `MR.lrun`.
"""
import os
import textwrap
from collections import defaultdict

import pds


def build(rel):
    """Epsilon-free merged certificate: (edges [(state, bit, state)], bot [state], ctl [(state, q, d)], d as the
    string nearest-last of pds)."""
    eps = defaultdict(set)
    tr = defaultdict(set)
    for (p, g, q) in rel:
        if g is None:
            eps[p].add(q)
        else:
            tr[p].add((g, q))
    memo = {}

    def ecl(x):
        if x in memo:
            return memo[x]
        S = {x}
        fr = [x]
        while fr:
            y = fr.pop()
            for z in eps.get(y, ()):
                if z not in S:
                    S.add(z)
                    fr.append(z)
        memo[x] = S
        return S

    def edges(x):
        return {(g, z) for y in ecl(x) for (g, z) in tr.get(y, ()) if g != 'W'}

    def bot(x):
        return any(g == 'W' for y in ecl(x) for (g, z) in tr.get(y, ()))

    controls = sorted({p for (p, g, q) in rel if p[0] == 'c'}, key=str)
    seen = set(controls)
    fr = list(controls)
    while fr:
        x = fr.pop()
        for (g, z) in edges(x):
            if z not in seen:
                seen.add(z)
                fr.append(z)
    states = sorted(seen, key=str)
    E = {x: frozenset(edges(x)) for x in states}
    Bt = {x: bot(x) for x in states}
    cls = {x: (Bt[x],) for x in states}
    while True:
        sig = {x: (Bt[x], frozenset((g, cls[z]) for (g, z) in E[x])) for x in states}
        ids = {}
        new = {x: ids.setdefault(sig[x], len(ids)) for x in states}
        if len(set(new.values())) == len(set(cls.values())):
            cls = new
            break
        cls = new
    # renumber so that numbers are dense
    order = {}
    for x in states:
        order.setdefault(cls[x], len(order))
    edges_q = sorted({(order[cls[x]], g == '1', order[cls[z]]) for x in states for (g, z) in E[x]})
    bots = sorted({order[cls[x]] for x in states if Bt[x]})
    ctl = sorted({(order[cls[p]], p[2], p[1]) for p in controls})
    return edges_q, bots, ctl, len(order)


def code(d):
    """pds keeps the nearest cell last; Lean's `near` has the nearest cell as bit 0."""
    return sum(1 << i for i, c in enumerate(reversed(d)) if c == '1')


def py_check(m, k, edges, bots, ctl, exits, allow_halt):
    """The Lean `check`, in Python, on the same data."""
    out = defaultdict(list)
    for a, b, z in edges:
        out[a].append((b, z))
    bot = set(bots)
    ctlset = defaultdict(list)
    for p, q, d in ctl:
        ctlset[(q, code(d))].append(p)
    outset = {a: set(v) for a, v in out.items()}

    def sub(x, y):
        return set(out.get(x, ())) <= outset.get(y, set()) and (x not in bot or y in bot)

    bad = []
    P = 1 << k
    for p, q, ds in ctl:
        d = code(ds)
        for (a, x) in out.get(p, ()):
            r = m.rules.get((q, '1' if a else '0'))
            if r is None:
                if not allow_halt:
                    bad.append(('halt', p, q, ds))
                continue
            w, mv, s = r
            w = 1 if w == '1' else 0
            if mv == 'L':
                if x in bot and s not in exits:
                    bad.append(('exit', p, q, ds, s))
                if not any(sub(x, p2) for p2 in ctlset.get((s, (2 * d + w) % P), [])):
                    bad.append(('L', p, q, ds))
            else:
                for b in (0, 1):
                    ok = any(e1 == (d % 2 == 1) and (bool(w), x) in outset.get(y, set())
                             for p2 in ctlset.get((s, d // 2 + (P // 2) * b), [])
                             for (e1, y) in out.get(p2, ()))
                    if not ok:
                        bad.append(('R', p, q, ds, b))
    return bad


def accepts(out, bot, p, word):
    S = {p}
    for a in word:
        S = {z for y in S for (b, z) in out.get(y, ()) if b == a}
    return bool(S & bot)


def write(outdir, ns, machine_ns, m, k, rel, starts, exits, allow_halt, chunk=50, info=None, imp='Machine'):
    edges, bots, ctl, nst = build(rel)
    bad = py_check(m, k, edges, bots, ctl, exits, allow_halt)
    if bad:
        raise RuntimeError(f'certificate check failed: {bad[:5]}')
    out = defaultdict(list)
    for a, b, z in edges:
        out[a].append((b, z))
    B = lambda b: 'true' if b else 'false'  # noqa: E731
    adj = [sorted(out.get(i, [])) for i in range(nst)]
    adjs = ',\n    '.join('[' + ', '.join(f'({B(b)}, {z})' for b, z in e) + ']' for e in adj)
    ctls = ', '.join(f'({p}, .{q}, {code(d)})' for p, q, d in ctl)
    ctls = '\n    '.join(textwrap.wrap(ctls, 112))
    exl = '[' + ', '.join('.' + q for q in sorted(exits)) + ']'
    delta = 'trans' if not m.mirrored else '(PdsExit.mirror trans)'
    hb = B(allow_halt)
    n = len(ctl)
    nch = (n + chunk - 1) // chunk
    chunks = []
    for i in range(nch):
        lo = i * chunk
        part = f'((certCtl.drop {lo}).take {chunk})' if i < nch - 1 else f'(certCtl.drop {lo})'
        chunks.append(f'set_option maxRecDepth 100000 in\ntheorem chk{i} : {part}.all C = true := by decide +kernel\n')
    tails = []
    last = (nch - 1) * chunk
    tails.append(f'theorem tail{nch - 1} : (certCtl.drop {last}).all C = true := chk{nch - 1}\n')
    for i in range(nch - 2, -1, -1):
        lo = i * chunk
        tails.append(f'theorem tail{i} : (certCtl.drop {lo}).all C = true :=\n'
                     f'  all_chunks C {chunk} _ chk{i} (by simpa [List.drop_drop] using tail{i + 1})\n')
    st_thms = []
    for j, (q0, ds, edges_s) in enumerate(starts):
        words = pds.nfa_words(edges_s)
        dcodes = sorted(code(d) for d in ds)
        full = dcodes == list(range(1 << k))
        dl = f'(List.range {1 << k})' if full else 'ds' + str(j)
        for i, w in enumerate(words):
            wl = '[' + ', '.join(B(c == '1') for c in w) + ']'
            tag = f'{j}_{i}'
            dsdef = ''
            if not full and i == 0:
                dsdef = (f'/-- The values of `near {k} r` for the starts of family {j}. -/\ndef ds{j} : List Nat :=\n  ' +
                         '\n    '.join(textwrap.wrap('[' + ', '.join(map(str, dcodes)) + ']', 112)) + '\n\n')
            hd = '' if full else f'\n    (hd : near {k} r ∈ {dl})'
            hd_use = f'(List.mem_range.2 (enc_lt {k} _))' if full else 'hd'
            st_thms.append(f'''{dsdef}set_option maxRecDepth 100000 in
theorem start{tag} : startsOK certA certCtl .{q0} {wl} {dl} = true := by decide +kernel

/-- **Exits** of every run from start word {w} (head first) in state {q0}. -/
theorem exits_of_start{tag} {{fuel acc : Nat}} {{l r : List Bool}} (hs : r.headD false :: l = {wl}){hd}
    {{n : Nat}} {{r' : List Bool}} {{q' : St}} (h : MR.lrun {delta} fuel acc l r .{q0} = some (.exL n r' q')) :
    q' ∈ ({exl} : List St) :=
  lrun_exL (by decide) cert_check (inv_of_starts start{tag} {hd_use} hs) h
''')
            if not allow_halt:
                st_thms.append(f'''theorem not_halt_of_start{tag} {{fuel acc : Nat}} {{l r : List Bool}} (hs : r.headD false :: l = {wl}){hd} :
    MR.lrun {delta} fuel acc l r .{q0} ≠ some .halt :=
  lrun_not_halt (by decide) cert_check (inv_of_starts start{tag} {hd_use} hs)
''')
    hdr = info or {}
    src = f'''import {imp}
import TM.PdsExit

/-!
# Exit states against a wall (generated by `tools/py/pdsexit`; do not edit by hand)

Machine {m.text}{' (mirrored: wall on the right)' if m.mirrored else ''}, K = {k}, start state(s)
{', '.join(sorted({s[0] for s in starts}))}, stack `{hdr.get('stack', '?')}`, far side `{hdr.get('far', '?')}` then
`{hdr.get('far_then', '0')}`.  Certificate: {nst} automaton states, {len(edges)} edges, {n} control triples; checked by
the kernel in {nch} chunks.  Exits allowed: {''.join(sorted(exits))}; halts {'allowed' if allow_halt else 'excluded'}.
-/

namespace {machine_ns}
namespace {ns}

open TM TM.PdsExit

def certA : SA := ⟨[
    {adjs}],
  [{', '.join(map(str, bots))}]⟩

def certCtl : List (Nat × St × Nat) := [
    {ctls}]

/-- The closure check of one triple. -/
abbrev C := chk {delta} {k} certA certCtl {exl} {hb}

{chr(10).join(chunks)}
{chr(10).join(tails)}
theorem cert_check : check {delta} {k} certA certCtl {exl} {hb} = true := tail0

{chr(10).join(st_thms)}
end {ns}
end {machine_ns}
'''
    os.makedirs(outdir, exist_ok=True)
    path = os.path.join(outdir, ns + '.lean')
    open(path, 'w').write(src)
    return {'file': path, 'states': nst, 'edges': len(edges), 'ctl': n, 'chunks': nch}
