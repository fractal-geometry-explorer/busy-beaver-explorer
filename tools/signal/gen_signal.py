"""Write lean/Signal.lean of a machine: the word of the cut next to the start cell is eventually periodic.

usage: python3 gen_signal.py MACHINE NAMESPACE DRIVEN CUT SKIP [PERIOD [K [HIST]]] > Signal.lean
  DRIVEN  the irregular side, R or L; the other side sends the signal
  CUT     the cut between the cells CUT-1 and CUT
  SKIP    how many periods after the lead-in the general proof takes over
  PERIOD  crossings in a period (default 102; 0: found from the run)
  K, HIST window of K cells, histories of HIST crossings (default 3 and 3)
The uses: 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC--- H112382 R 0 2
          1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- H69718 L 1 2
          1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE H21494 R 0 2 4 1 2
          1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE H142609 L 0 2 4 1 2
The file rests on TM.Signal; everything found here (tables of crossing histories, sweeps) is checked by Lean.
"""
import sys

M, NS, DD, CUT, SKIP = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
P, K, HIST = (int(sys.argv[i]) if len(sys.argv) > i else d for i, d in ((6, 102), (7, 3), (8, 3)))
OD = "L" if DD == "R" else "R"
T = {}
for s, r in enumerate(M.split("_")):
    for b in (0, 1):
        x = r[3 * b:3 * b + 3]
        T["ABCDEF"[s], b] = None if x[0] == "-" else (int(x[0]), x[1], x[2])


def push(c, e):
    return (c + e)[-HIST:]


# ---- the run: events at the cut, histories of the cuts on the driven side (upper case: into the driven side)
def run(limit_events, limit_steps=10**9):
    t, x, s, hist, ev, i = {}, 0, "A", {}, [], 0
    lo = hi = 0
    while len(ev) < limit_events and i < limit_steps:
        w, d, q = T[s, t.get(x, 0)]
        t[x] = w
        c = x + 1 if d == "R" else x      # the cut crossed
        hist[c] = push(hist.get(c, "#"), q if d == DD else q.lower())
        if c == CUT:
            ev.append((d, q))
        x += 1 if d == "R" else -1
        s = q
        i += 1
        lo, hi = min(lo, x), max(hi, x)
    return ev, i, t, x, s, hist, lo, hi


ev = run(4000, 4 * 10**6)[0]
if P == 0:
    P = next((p for p in range(2, len(ev) // 6, 2) if all(ev[i] == ev[i + p] for i in range(len(ev) // 2, len(ev) - p))), 0)
    if P == 0:
        raise SystemExit("no period")
N0 = len(ev) - P
while N0 > 0 and ev[N0 - 1] == ev[N0 - 1 + P]:
    N0 -= 1
if ev[N0][0] != OD:
    N0 += 1                                # phase 0: a crossing out of the driven side
per = ev[N0:N0 + P]
I1 = N0 + SKIP * P                         # the crossing after which everything is stated for all lengths
_, T0, tape, X0, S0, hist, LO, HI = run(I1)
assert ev[I1 - 1][0] == DD
st = [q for _, q in per]

# ---- the cells on both sides at step T0, nearest to the cut first
if DD == "R":
    driven = [tape.get(CUT + j, 0) for j in range(HI - CUT + 1)]
    dctx = [hist.get(CUT + j, "#") for j in range(HI - CUT + 2)]
    driver = [tape.get(CUT - 1 - j, 0) for j in range(CUT - LO)]
else:
    driven = [tape.get(CUT - 1 - j, 0) for j in range(CUT - LO)]
    dctx = [hist.get(CUT - j, "#") for j in range(CUT - LO + 1)]
    driver = [tape.get(CUT + j, 0) for j in range(HI - CUT + 1)]

# ---- least closed tables
inn, out, on, win = {}, {}, set(), set()
away_seed = {("#", 0, "#")} | {(dctx[j], driven[j], dctx[j + 1]) for j in range(K, len(driven))}
assert dctx[len(driven)] == "#"
win.add((0, (), tuple(driven[:K]), dctx[K], S0))
while True:
    n = (len(on), len(win), sum(map(len, inn.values())), sum(map(len, out.values())))
    for c, b, d in away_seed:
        for s in inn.get(c, ()):
            on.add((push(c, s), b, d, s))
    for c, b, d, s in list(on):
        r = T[s, b]
        if r is None:
            continue
        w, dr, q = r
        if dr == DD:
            inn.setdefault(d, set()).add(q)
            d2 = push(d, q)
            for e in list(out.get(d2, ())):
                on.add((c, w, push(d2, e.lower()), e))
        else:
            out.setdefault(c, set()).add(q)
            c2 = push(c, q.lower())
            for e in list(inn.get(c2, ())):
                on.add((push(c2, e), w, d, e))
    for c, l, r, d, s in list(win):
        t = T[s, r[0]]
        if t is None:
            continue
        w, dr, q = t
        if dr == DD:
            if len(r) == 1:
                inn.setdefault(d, set()).add(q)
                d2 = push(d, q)
                for e in list(out.get(d2, ())):
                    win.add((c, l, (w,), push(d2, e.lower()), e))
            else:
                win.add((c, (w,) + l, r[1:], d, q))
        elif l:
            win.add((c, l[1:], (l[0], w) + r[1:], d, q))
        else:
            assert q == st[c], ("wrong answer", c, q)
            win.add(((c + 2) % P, (), (w,) + r[1:], d, st[(c + 1) % P]))
    if len(on) + len(win) > 20000:
        raise SystemExit("tables too large")
    if n == (len(on), len(win), sum(map(len, inn.values())), sum(map(len, out.values()))):
        break
# note: a window row (c, ..) has c = the next crossing (out of the driven side)
ctx = sorted({c for c, *_ in on} | {d for _, _, d, _ in on} | set(inn) | set(out) | {push(c, s) for c in inn for s in inn[c]}
             | {push(c, s.lower()) for c in out for s in out[c]} | {d for *_, d, _ in win} | {"#"} | set(dctx[K:]), key=lambda c: (c != "#", c))
cid = {c: i for i, c in enumerate(ctx)}
sys.stderr.write(f"{M}: lead-in {N0}, start at crossing {I1}, step {T0}, contexts {len(ctx)}, positions {len(on)}, window {len(win)}, tape {len(driven)}+{len(driver)}\n")


# ---- the driving side: symbolic runs u w^n v 0..., one per crossing
def grow():
    """u, w, v at phase 0 from two real tapes"""
    def side(k):
        _, _, t, _, _, _, lo, hi = run(k)
        a = [t.get(CUT - 1 - j, 0) for j in range(CUT - lo)] if DD == "R" else [t.get(CUT + j, 0) for j in range(hi - CUT + 1)]
        while a and a[-1] == 0:
            a.pop()
        return a
    return side(I1), side(I1 + P), side(I1 + 2 * P)


ERR = set()


class Stuck(Exception):
    pass


def one_copy(u, w, s, away):
    """away: from far = u w X, near = Y to far = u X, near = v Y in state s; returns (steps, v)"""
    far, near, q = list(u) + list(w), [], s
    for k in range(1, 400):
        if not far:
            return None
        t = T[q, far[0]]
        if t is None:
            return None
        far.pop(0)
        if t[1] == OD:
            near.insert(0, t[0])
        else:
            if not near:
                return None
            far[:0] = [near.pop(0), t[0]]
        q = t[2]
        if q == s and far == list(u):
            return k, near
    return None


def back_copy(u, v, s):
    """from far = u X, near = v Y to far = u w X, near = Y in state s"""
    far, near, q = list(u), list(v), s
    for k in range(1, 400):
        if not far:
            return None
        t = T[q, far[0]]
        if t is None:
            return None
        far.pop(0)
        if t[1] == OD:
            near.insert(0, t[0])
        else:
            if not near:
                return None
            far[:0] = [near.pop(0), t[0]]
        q = t[2]
        if q == s and not near and far[:len(u)] == list(u):
            return k, far[len(u):]
    return None


def lb(l):
    return "[" + ", ".join("true" if x else "false" for x in l) + "]"


def sweep(p, form):
    """The driving side is entered in state st[p]; returns the next form and Lean steps."""
    u, w, v = map(list, form)
    q = st[p]
    proof = []            # ('s', k, term) or ('a'/'b', data)
    front, mode, back = [], "far", []   # near = front (then w^n then back, in mode near)
    k = 0

    def term():
        if mode == "far":
            return f"⟨app {lb(u)} (rep n {lb(w)} (app {lb(v)} blank)), {lb(front)}, .{q}⟩"
        return f"⟨app {lb(u)} blank, {lb(front)} ++ repL n {lb(w)} {lb(back)}, .{q}⟩"
    start = term()
    for _ in range(100000):
        if mode == "far" and len(u) <= 14:
            r = one_copy(u, w, q, True)
            if r:
                if k:
                    proof.append(("s", k, term()))
                k = 0
                kk, vv = r
                proof.append(("a", kk, list(u), list(w), vv, q, list(v), list(front)))
                w, back, front, mode = vv, front, [], "near"
                u = u + v
                proof.append(("t", term()))
                continue
        if mode == "near" and not front:
            for j in range(1, min(len(u), 16) + 1):
                r = back_copy(u[:j], w, q)
                if r and len(r[1]) == len(w):
                    if k:
                        proof.append(("s", k, term()))
                    k = 0
                    kk, ww = r
                    proof.append(("b", kk, u[:j], ww, list(w), q, u[j:], list(back)))
                    v, u = u[j:], u[:j]
                    w, front, back, mode = ww, back, [], "far"
                    proof.append(("t", term()))
                    break
            if mode == "far":
                continue
        if not u:
            if mode == "far":
                raise Stuck((p, "far", front[:20], w, q))
            u.append(0)               # blank tape
        t = T[q, u[0]]
        b = u.pop(0)
        if t[1] == OD:
            front.insert(0, t[0])
        elif front:
            u[:0] = [front.pop(0), t[0]]
        elif mode == "near":
            raise Stuck((p, "back", u[:20], w, q))
        else:
            if k:
                u.insert(0, b)
                proof.append(("s", k, term()))
                u.pop(0)
            u.insert(0, t[0])
            assert t[2] == st[(p + 1) % P], ("wrong signal", p)
            return start, (u, w, v), proof, t[2]
        q = t[2]
        k += 1
    raise Stuck((p, "long"))


def shift(form, least):
    """copies moved from behind the repeated word to its front, so that the head has room"""
    (u, w, v), m = form, 0
    while len(u) < least and v[:len(w)] == w:
        u, v, m = u + w, v[len(w):], m + 1
    return (u, w, v), m


def build():
    last = Stuck("the start tape is too short")
    for least in range(6, 40, 2):
        try:
            return build1(least)
        except Stuck as e:
            last = e
    raise SystemExit(f"no symbolic run: {last} ALL {sorted(ERR)[:12]}")


def build1(least):
    a, b, c = grow()
    ln = len(b) - len(a)
    # w = the ln cells inserted: find u with a = u v, b = u w v, c = u w w v
    pos = [i for i in range(len(a) + 1) if a[:i] == b[:i] and b[i + ln:] == a[i:] and c == a[:i] + 2 * b[i:i + ln] + a[i:]]
    for i in reversed(pos):
        for cv in range(0, 9):
            for cu in range(0, 5):
                w = b[i:i + ln]
                form = (a[:i] + w * cu, w, w * cv + a[i:])
                if len(form[0]) + len(form[2]) > len(a):
                    continue               # the start must be a member of the family
                try:
                    f, res = form, []
                    for p in range(0, P, 2):
                        r = sweep(p, f)
                        res.append((p, f, r))
                        f, m = shift(r[1], max(least, len(form[0])) if p == P - 2 else least)
                        res[-1] += (m,)
                    # closing: f = u1 w1^n v1 against u0 w^(n+1) v0
                    z = close(f, form)
                    last = Stuck("not closed")
                    if z:
                        return cu + cv, res, form, f, z
                except Stuck as e:
                    last = e
                    ERR.add(str(e)[:90])
    raise last


def close(f, g):
    (u1, w1, v1), (u0, w0, v0) = f, g
    if len(u1) < len(u0) or u1[:len(u0)] != u0:
        return None
    x = u1[len(u0):]
    if x + w1 != w0 + x:
        return None
    a, b = x + v1, w0 + v0
    m = max(len(a), len(b))
    if a + [0] * (m - len(a)) != b + [0] * (m - len(b)):
        return None
    return x, m - len(a), m - len(b)


c0, res, form0, form1, (xs, z1, z0) = build()
sys.stderr.write(f"driving side: extra copies {c0}, sweeping phases {sum(any(q[0] == 'a' for q in r[2]) for _, _, r, _ in res)}, longest pieces {max(len(f[0]) + len(f[2]) for _, f, _, _ in res)}\n")
base = form0[0] + form0[2]
d0 = list(driver)
while d0 and d0[-1] == 0:
    d0.pop()
n0 = (len(d0) - len(base)) // len(form0[1])
assert n0 >= 0 and form0[0] + form0[1] * n0 + form0[2] == d0, (n0, len(d0), len(base))

# ---- Lean
o = []
A = o.append


def qs(l):
    return "[" + ", ".join("." + q for q in l) + "]"


def wrap(items, ind="    ", width=118):
    lines, cur = [], ind
    for i, it in enumerate(items):
        piece = it + (", " if i < len(items) - 1 else "")
        if len(cur) + len(piece) > width:
            lines.append(cur.rstrip())
            cur = ind
        cur += piece
    lines.append(cur)
    return "\n".join(lines)


word = " ".join(q if d == DD else q.lower() for d, q in per)
A(f"""import Machine
import TM.Signal

/-!
# {M}: the word of the cut at the start cell is periodic

Generated by `tools/signal/gen_signal.py`; do not edit by hand.  The method is `tools/lean/TM/Signal.lean`.

The cut is the gap between the cells {CUT - 1} and {CUT} (the run starts at cell 0).  Its word is the list of the head's crossings,
each with its direction and the state after it.  `signal`: at every time the word so far is a beginning of one fixed
word `sig`, whose first {N0} crossings are listed in `lead` and which then repeats the {P} crossings of `period` for ever
({P // 2} out of the irregular side, {P // 2} into it).  `signal_period` spells the repetition out.

The proof needs no knowledge of the irregular part.  On that side (direction {DD}) every cut has one of {len(ctx)} memories, its
last {HIST} crossings, and the table `cells` of {len(on)} positions is closed; with that, the {K} cells next to the cut always answer as
the word says (`window`, {len(win)} positions).  On the other side the tape is a fixed end, a word repeated n times and a fixed
rest; `send_0` to `send_{P - 2}` follow the head through it for every n, and n grows by 1 in a period (`again`).

The word is finite if the machine halts or stops coming back to the cut; neither is decided here.
-/

namespace {NS}.Signal

open TM TM.Signal

set_option maxRecDepth 100000

/-- The crossings before the period: states only, the directions alternate, starting with {ev[0][0]}. -/
def lead : List St :=
  [
{wrap(["." + q for _, q in ev[:N0]])}]

/-- The states of the period. -/
def period : List St :=
  [
{wrap(["." + q for q in st])}]

/-- The state after crossing `i`. -/
def sigSt (i : Nat) : St := if i < {N0} then lead.getD i .A else period.getD ((i - {N0}) % {P}) .A

/-- The word: crossing `i`. -/
def sig (i : Nat) : Dir × St := (if i % 2 = 0 then .{ev[0][0]} else .{'R' if ev[0][0] == 'L' else 'L'}, sigSt i)

theorem signal_period (i : Nat) (h : {N0} ≤ i) : sig (i + {P}) = sig i := by
  have e : (i + {P} - {N0}) % {P} = (i - {N0}) % {P} := by omega
  have e2 : (i + {P}) % 2 = i % 2 := by omega
  simp only [sig, sigSt, e, e2, show ¬ i + {P} < {N0} by omega, show ¬ i < {N0} by omega, ite_false]
""")

A("/-! ## The irregular side -/\n")
A("/-- The memories: " + ", ".join(f"{i} = `{c}`" for i, c in enumerate(ctx[:4])) + ", ...: the last crossings, capital = into this side, `#` = the start. -/")


def rowsdef(name, typ, rows, doc=None):
    if doc:
        A(f"/-- {doc} -/")
    A(f"def {name} : {typ} :=\n  [\n" + ",\n".join(wrap(r, "    ").replace("    ", "    [", 1) + "]" if r else "    []" for r in rows) + "]\n")


rowsdef("inn", "List (List (St × Nat))", [[f"(.{s}, {cid[push(c, s)]})" for s in sorted(inn.get(c, ()))] for c in ctx])
rowsdef("out", "List (List (St × Nat))", [[f"(.{s}, {cid[push(c, s.lower())]})" for s in sorted(out.get(c, ()))] for c in ctx])
BB = ("false", "true")
rowsdef("cells", "List (List (List Bool × List Bool × Nat × St))",
        [[f"([], [{BB[b]}], {cid[d]}, .{s})" for c2, b, d, s in sorted(on, key=lambda z: (z[1], cid[z[2]], z[3])) if c2 == c] for c in ctx],
        "One cell with the head on it: by the memory of the cut in front, the cell, the memory of the cut behind, the state.")
rowsdef("window", "List (List (List Bool × List Bool × Nat × St))",
        [[f"({lb(l)}, {lb(r)}, {cid[d]}, .{s})" for c2, l, r, d, s in sorted(win, key=lambda z: (z[0], len(z[1]), z[1], z[2], cid[z[3]], z[4])) if c2 == c] for c in range(P)],
        f"The {K} cells next to the cut with the head on them, by the place in the period of the next crossing.")
A(f"""abbrev A : Lang Nat St := lang inn out
abbrev W : Lang Nat St := cyc {P} (fun p => period.getD p .A)

theorem cells_closed : Closed trans .{DD} A A (tab cells) := closed_of_check (by decide +kernel)
theorem window_closed : Closed trans .{DD} W A (tab window) := closed_of_check (by decide +kernel)
theorem blank_cell : Away A (tab cells) 0 false 0 := by decide +kernel
""")

A("/-! ## The sending side -/\n")
A(f"""/-- This side at a place in the period, with `n` copies of the repeated word: nearest cell first. -/
def side : Nat → Nat → Tape""")
for p, f, _, m in res:
    A(f"  | {p}, n => app {lb(f[0])} (rep n {lb(f[1])} (app {lb(f[2])} blank))")
A("  | _, _ => blank\n")
for p, f, (start, f2, proof, e), _ in res:
    tgt = f"app {lb(f2[0])} (rep n {lb(f2[1])} (app {lb(f2[2])} blank))"
    A(f"theorem send_{p} (n : Nat) : Leaves trans .{OD} ⟨side {p} n, [], .{st[p]}⟩ .{e} ({tgt}) := by")
    if not proof:
        A(f"  exact ⟨0, _, rfl, rfl⟩\n")
        continue
    names, cur = [], start
    i = 0
    while i < len(proof):
        q = proof[i]
        nm = f"h{len(names)}"
        if q[0] == "s":
            A(f"  have {nm} : hrun trans .{OD} {q[1]} {cur} = some {q[2]} := rfl")
            cur = q[2]
            names.append(nm)
            i += 1
        elif q[0] == "a":
            _, kk, u, w, v, s, rest, fr = q
            nxt = proof[i + 1][1]
            A(f"  obtain ⟨m{len(names)}, {nm}⟩ := cross_away (δ := trans) (a := .{OD}) (k := {kk}) (u := {lb(u)}) (w := {lb(w)}) (v := {lb(v)}) (s := .{s})")
            A(f"    (fun _ _ => rfl) n (app {lb(rest)} blank) {lb(fr)}")
            cur = nxt
            names.append(nm)
            i += 2
        else:
            _, kk, u, w, v, s, rest, fr = q
            nxt = proof[i + 1][1]
            A(f"  obtain ⟨m{len(names)}, {nm}⟩ := cross_back (δ := trans) (a := .{OD}) (k := {kk}) (u := {lb(u)}) (w := {lb(w)}) (v := {lb(v)}) (s := .{s})")
            A(f"    (fun _ _ => rfl) n (app {lb(rest)} blank) {lb(fr)}")
            cur = nxt
            names.append(nm)
            i += 2
    t = names[0]
    for nm in names[1:]:
        t = f"hrun_seq ({t}) {nm}" if " " in t else f"hrun_seq {t} {nm}"
    A(f"  exact ⟨_, _, {t}, rfl⟩\n")

(u1, w1, v1), (u0, w0, v0) = form1, form0
PAD = f"""  have z : ∀ k, app (List.replicate k false) blank = blank := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, app_cons, ih, cons_false_blank]
  have e : app {lb(xs + v1)} blank = app {lb(w0 + v0)} blank := by
    have a := congrArg (app {lb(xs + v1)}) (z {z1})
    have b := congrArg (app {lb(w0 + v0)}) (z {z0})
    rw [app_app] at a b
    exact a.symm.trans b
""" if z0 or z1 else ""
A(f"""/-- A copy behind the repeated word may be counted in front of it. -/
theorem move (n : Nat) (u w v : List Bool) :
    app u (rep n w (app (w ++ v) blank)) = app (u ++ w) (rep n w (app v blank)) := by
  rw [← app_app w v, rep_app_comm, rep_succ, app_app]

/-- After a period the side is the one of the start with one copy more. -/
theorem again (n : Nat) : app {lb(u1)} (rep n {lb(w1)} (app {lb(v1)} blank)) = side 0 (n + 1) := by
{PAD}  show app {lb(u0)} (app {lb(xs)} (rep n {lb(w1)} (app {lb(v1)} blank))) = _
  rw [rep_rotate n {lb(xs)} {lb(w1)} {lb(w0)} rfl]
  show app {lb(u0)} (rep n {lb(w0)} (app {lb(xs + v1)} blank)) = app {lb(u0)} (rep (n + 1) {lb(w0)} (app {lb(v0)} blank))
  rw [{'e, ' if PAD else ''}← rep_app_comm, app_app]
  rfl

theorem send (p : Nat) (h : p < {P}) (h2 : p % 2 = 0) (n : Nat) :
    ∃ X n', Leaves trans .{OD} ⟨side p n, [], period.getD p .A⟩ (period.getD ((p + 1) % {P}) .A) X ∧ X = side ((p + 2) % {P}) n' := by
  have hp : ∃ k, k < {P // 2} ∧ p = 2 * k := ⟨p / 2, by omega, by omega⟩
  obtain ⟨k, hk, rfl⟩ := hp
  match k, hk with""")
for p, f, (_, (u, w, v), _, _), m in res:
    eqs = []
    for _ in range(m):
        eqs.append(f"(move n {lb(u)} {lb(w)} {lb(v[len(w):])})")
        u, v = u + w, v[len(w):]
    if p == P - 2:
        eqs.append("(again n)")
    e = eqs[0] if eqs else "rfl"
    for q in eqs[1:]:
        e = f"({e}.trans {q})"
    A(f"  | {p // 2}, _ => exact ⟨_, {'n + 1' if p == P - 2 else 'n'}, send_{p} n, {e}⟩")
A(f"  | k + {P // 2}, hk => exact absurd hk (by omega)\n")

path = [(driven[j], cid[dctx[j + 1]]) for j in range(K, len(driven))]
A(f"""/-! ## The run from blank tape and the theorem -/

/-- The sending side when crossing `i` comes next. -/
def V (i : Nat) (X : Tape) : Prop := {N0} ≤ i ∧ ∃ n, X = side ((i - {N0}) % {P}) n

/-- The irregular side beyond its first {K} cells at step {T0}, with the memories of the cuts behind the cells. -/
def there : List (Bool × Nat) :=
  [
{wrap([f"({BB[b]}, {d})" for b, d in path])}]

theorem there_ok : Path A (tab cells) 0 {cid[dctx[K]]} there := by decide +kernel
""")
if DD == "R":
    # left list = driver nearest first, right list = driven
    ll, rr, hx = driver, driven, CUT
else:
    ll, rr, hx = driven[1:], [driven[0]] + driver, CUT - 1
A(f"""/-- The tape at step {T0}, on both sides of the head. -/
def left0 : List Bool :=
  [
{wrap([BB[b] for b in ll])}]
def right0 : List Bool :=
  [
{wrap([BB[b] for b in rr])}]

/-- The first {T0} steps, up to crossing {I1 - 1}. -/
theorem opening : (match frun trans {CUT} {T0} ⟨[], [], .A, 0, []⟩ with
    | none => false
    | some f => decide (f.l = left0 ∧ f.r = right0 ∧ f.st = .{S0} ∧ f.x = {hx} ∧ f.w.reverse = pre sig {I1})) = true := by
  decide +kernel
""")
A(f"""theorem at_opening : ∃ f : FT St, frun trans {CUT} {T0} ⟨[], [], .A, 0, []⟩ = some f ∧
    f.tr = ⟨em .{DD} ⟨app {lb(driven[:K])} (app (there.map Prod.fst) blank), [], .{S0}⟩ (side 0 {n0}),
      pos {CUT} .{DD} (⟨app {lb(driven[:K])} (app (there.map Prod.fst) blank), [], .{S0}⟩ : H St), pre sig {I1}⟩ := by
  have h := opening
  cases e : frun trans {CUT} {T0} ⟨[], [], .A, 0, []⟩ with
  | none => rw [e] at h; cases h
  | some f =>
    rw [e] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := of_decide_eq_true h
    refine ⟨f, rfl, ?_⟩
    simp only [FT.tr, h1, h2, h3, h4, h5]
    SIDEEQ

/-- **The word of the cut**: whatever the machine does, the crossings up to any time are a beginning of `sig`. -/
theorem signal (t : Nat) (S : Tr St) (h : trun trans {CUT} t (start .A) = some S) : S.w = pre sig S.w.length := by
  obtain ⟨f, hf, ht⟩ := at_opening
  have h0 : trun trans {CUT} {T0} (start .A) = some f.tr := by
    have := frun_tr trans {CUT} {T0} ⟨[], [], .A, 0, []⟩
    rw [hf] at this
    exact this
  rw [ht] at h0
  rcases Nat.lt_or_ge t {T0} with hlt | hge
  · -- before: a beginning of the word at step {T0}
    have h1 := trun_add trans {CUT} t ({T0} - t) (start .A)
    rw [show t + ({T0} - t) = {T0} by omega, h0, h] at h1
    exact pre_of_prefix (trun_prefix _ _ _ h1.symm)
  · obtain ⟨n, rfl⟩ : ∃ n, t = {T0} + n := ⟨t - {T0}, by omega⟩
    rw [trun_add, h0] at h
    refine word_ok (σ := sig) (V := V) (a := .{DD}) ?_ ?_ n {I1} _ _ ?_ ?_ ?_ S h
    · intro i
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · simp only [sig, h, show (i + 1) % 2 = 1 by omega]; rfl
      · simp only [sig, h, show (i + 1) % 2 = 0 by omega]; rfl
    · rintro i X hi ⟨hN, n, rfl⟩
      have h2 : i % 2 = {N0 % 2} := by
        rcases Nat.mod_two_eq_zero_or_one i with h | h
        · FIRSTPAR
        · SECONDPAR
      obtain ⟨X', n', hL, hX⟩ := send ((i - {N0}) % {P}) (by omega) (by omega) n
      have e1 : ((i - {N0}) % {P} + 1) % {P} = (i + 1 - {N0}) % {P} := by omega
      have e2 : ((i - {N0}) % {P} + 2) % {P} = (i + 2 - {N0}) % {P} := by omega
      refine ⟨X', ?_, by omega, n', hX.trans (by rw [e2])⟩
      rw [e1] at hL
      simpa only [sig, sigSt, show ¬ i < {N0} by omega, show ¬ i + 1 < {N0} by omega, ite_false, opp] using hL
    · rfl
    · exact ⟨by omega, {n0}, rfl⟩
    · intro m
      refine only_of_cyc (P := {P}) (N := {N0}) (st := fun p => period.getD p .A) ?_ m {I1} _ (by omega) ?_
      · intro i hi
        simp only [sig, sigSt, show ¬ i < {N0} by omega, ite_false]
      · exact ((block_ok window_closed m).1 _ _ _ _ _ _ _ (by decide +kernel)
          (tape_ok cells_closed blank_cell there _ there_ok m)).mono

end {NS}.Signal""")
s = "\n".join(o)
good, bad = "exact h", "exfalso; simp only [sig, h] at hi; exact absurd hi (by decide)"
s = s.replace("FIRSTPAR", good if N0 % 2 == 0 else bad).replace("SECONDPAR", good if N0 % 2 == 1 else bad)
pad = len(driver) - len(d0)
s = s.replace("SIDEEQ", "rfl" if pad == 0 else f"""have z : app {lb([0] * pad)} blank = blank := by simp [cons_false_blank]
    have z2 := congrArg (app {lb(d0)}) z
    rw [app_app] at z2
    first
      | exact congrArg (fun X => (⟨em .{DD} ⟨app {lb(driven[:K])} (app (there.map Prod.fst) blank), [], .{S0}⟩ X, {hx}, pre sig {I1}⟩ : Tr St)) z2""")
print(s)
