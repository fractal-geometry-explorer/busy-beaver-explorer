"""Write lean/Tokens.lean: the one-call rules of the token transducer of roundmap.py, each proved from the
transition table with the left side and the caller's side arbitrary (pieces by `rfl`, joined with `steps_seq`).

usage: python3 gen_tokens.py > ../lean/Tokens.lean"""
M = "1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---"
T = {}
for i, g in enumerate(M.split("_")):
    for b in (0, 1):
        e = g[3 * b:3 * b + 3]
        T["ABCDEF"[i], b] = None if e == "---" else (int(e[0]), e[1], e[2])

# (name, cells outward, kind, left answer to C-calls) -> generated from the table
RULES = [
    ("K_c", "00", "C", None), ("Kp_cA", "01", "C", "A"), ("Kp_cB", "01", "C", "B"),
    ("Q_cA", "10", "C", "A"), ("Q_cB", "10", "C", "B"),
    ("V_cA", "1100", "C", "A"), ("V_cB", "1100", "C", "B"), ("Vp_cA", "0110", "C", "A"),
    ("W_c", "0001", "C", None), ("Wp_cB", "0101", "C", "B"),
    ("K_d", "00", "D", None), ("Q_d", "10", "D", None), ("V_d", "1100", "D", None),
]


def B(x):
    return "true" if x else "false"


def lst(cells):
    return "[" + ", ".join(B(int(c)) for c in cells) + "]"


def simulate(w, kind, leftC):
    """Pieces of one call: list of (k, start, end) as Lean config strings, and the subcalls, the answer, w'."""
    w = [int(c) for c in w]
    n = len(w)
    j = 0
    s = 'C' if kind == 'C' else 'D'
    # tapes: left of head inside token = w[j+1:] then L{idx}; right = reversed w[:j] then R
    Rbase = "r" if kind == 'C' else "(cons true r)"
    callerbit = 1
    Li = 0

    def Rtape(jj):
        inner = list(reversed(w[:jj]))
        base = Rbase if kind == 'C' else ("(cons %s r)" % B(callerbit))
        return "(app %s %s)" % (lst(inner), base) if inner else base

    def cfg_in(jj, st):
        left = "(app %s L%d)" % (lst(w[jj + 1:]), Li)
        return "⟨%s, cons %s %s, .%s⟩" % (left, B(w[jj]), Rtape(jj), st)
    pieces, subs = [], []
    start = "⟨TM.tail (app %s L0), cons (app %s L0 0) %s, .%s⟩" % (lst(w), lst(w), Rbase, s)
    k = 0
    cur_start = start
    while True:
        tr = T[s, w[j]]
        assert tr is not None
        wr, d, s2 = tr
        w[j] = wr
        k += 1
        if d == 'L':
            j += 1
        else:
            j -= 1
        s = s2
        if j == n:            # call to the left
            Rx = Rtape(n)
            pieces.append((k, cur_start, "⟨TM.tail L%d, cons (L%d 0) %s, .%s⟩" % (Li, Li, Rx, s)))
            if s == 'D':
                assert w[-1] == 1             # a D-unit leaves with our leftmost cell 1 (the reflector)
                r, typ = 'A', 'd'
            else:
                r = leftC
                typ = 'c' + r.lower()
            subs.append((typ, Rx))
            Li += 1
            s = r
            j = n - 1
            k = 0
            cur_start = "⟨L%d, %s, .%s⟩" % (Li, Rx, s)
        elif j < 0:
            final_left = "(app %s L%d)" % (lst(w), Li)
            if kind == 'C':
                pieces.append((k, cur_start, "⟨%s, r, .%s⟩" % (final_left, s)))
                return pieces, subs, s, "".join(map(str, w)), Li
            # D-unit: the caller's cell reflects C, ends on A
            if s == 'A':
                assert callerbit == 1
                pieces.append((k, cur_start, "⟨%s, cons true r, .A⟩" % final_left))
                return pieces, subs, 'A', "".join(map(str, w)), Li
            assert s == 'C'
            # C on the caller cell: C1 -> 0 L E ; C0 -> 1 L D
            if callerbit == 1:
                callerbit, s = 0, 'E'
            else:
                callerbit, s = 1, 'D'
            k += 1
            j = 0


def main():
    out = []
    P = out.append
    P("import Machine\n")
    P("/-! The token transducer of the round map (`py/roundmap.py`): one call into one token, for every rule the run")
    P("uses.  A token is a short word of cells read from the head outwards (V = 1100, K = 00, Q = 10 and the forms")
    P("they take during a round); the left side `L` and the caller's side `r` are arbitrary.  A *C-call* enters the")
    P("left side in state C and comes back in state A or B; a *D-unit* enters in state D with a 1 as the caller's")
    P("cell, may bounce off that cell (C on 1 goes on as E, C on 0 as D), and comes back in state A with the cell 1")
    P("again.  `Side cs n L L'` says that the left side answers the calls `cs` in order, in at least `n` steps in all,")
    P("and becomes `L'`.  A rule needs one step more than the calls it sends.  Written by")
    P("`py/gen_tokens.py`; every piece of a rule is checked by `rfl`. -/\n")
    P("namespace H130046\n\nopen TM\n")
    P("/-- A C-call into the left side `l`, answered in state `t` after at least `n` steps; the left side becomes `l'`. -/")
    P("def CallC (n : Nat) (t : St) (l l' : Tape) : Prop :=\n  ∀ r : Tape, ∃ k, n ≤ k ∧ steps k ⟨TM.tail l, cons (l 0) r, .C⟩ = some ⟨l', r, t⟩\n")
    P("/-- A D-unit into the left side `l` (the caller's cell is 1 and turns the head back when it comes in state C). -/")
    P("def CallD (n : Nat) (l l' : Tape) : Prop :=\n  ∀ r : Tape, ∃ k, n ≤ k ∧ steps k ⟨TM.tail l, cons (l 0) (cons true r), .D⟩ = some ⟨l', cons true r, .A⟩\n")
    P("/-- The kinds of call: a C-call answered A, a C-call answered B, a D-unit. -/")
    P("inductive Call where\n  | ca | cb | d\n  deriving DecidableEq, Repr\n")
    P("/-- What a call means. -/")
    P("def Call.holds : Call → Nat → Tape → Tape → Prop\n  | .ca, n, l, l' => CallC n .A l l'\n  | .cb, n, l, l' => CallC n .B l l'\n  | .d, n, l, l' => CallD n l l'\n")
    P("/-- The left side answers the calls in order, in at least `n` steps in all. -/")
    P("def Side : List Call → Nat → Tape → Tape → Prop\n  | [], n, l, l' => n = 0 ∧ l' = l\n  | c :: cs, n, l, l'' => ∃ a b, n = a + b ∧ ∃ l', c.holds a l l' ∧ Side cs b l' l''\n")
    P("theorem Side.append {cs ds : List Call} {n m : Nat} {l l' l'' : Tape} (h₁ : Side cs n l l') (h₂ : Side ds m l' l'') :\n"
      "    Side (cs ++ ds) (n + m) l l'' := by\n  induction cs generalizing l n with\n"
      "  | nil => obtain ⟨rfl, rfl⟩ := h₁; rw [Nat.zero_add]; exact h₂\n"
      "  | cons c cs ih => obtain ⟨a, b, rfl, m, hm, hr⟩ := h₁; exact ⟨a, _, Nat.add_assoc .., m, hm, ih hr⟩\n")
    P("theorem Side.split {cs ds : List Call} {n : Nat} {l l'' : Tape} (h : Side (cs ++ ds) n l l'') :\n"
      "    ∃ a b l', n = a + b ∧ Side cs a l l' ∧ Side ds b l' l'' := by\n  induction cs generalizing l n with\n"
      "  | nil => exact ⟨0, n, l, (Nat.zero_add n).symm, ⟨rfl, rfl⟩, h⟩\n  | cons c cs ih =>\n    obtain ⟨a, b, rfl, m, hm, hr⟩ := h\n"
      "    obtain ⟨a', b', l', rfl, h1, h2⟩ := ih hr\n    exact ⟨a + a', b', l', (Nat.add_assoc ..).symm, ⟨a, a', rfl, m, hm, h1⟩, h2⟩\n")
    for name, w, kind, leftC in RULES:
        pieces, subs, ans, w2, nL = simulate(w, kind, leftC)
        calls = [t for t, _ in subs]
        ccall = {"ca": ".ca", "cb": ".cb", "d": ".d"}
        Lf = "M" if calls else "L0"
        cost = "(n + 1)" if calls else "1"
        concl = ("CallC %s .%s (app %s L0) (app %s %s)" % (cost, ans, lst(w), lst(w2), Lf)) if kind == 'C' else \
                ("CallD %s (app %s L0) (app %s %s)" % (cost, lst(w), lst(w2), Lf))
        Ls = "L0" + (" M" if calls else "")
        P("/-- %s: %s %s → %s, answers %s, sends %s. -/" % (name, w, "C-call" if kind == 'C' else "D-unit", w2, ans,
                                                           " ".join(calls) if calls else "nothing"))
        if calls:
            hyp = "(h : Side [%s] n L0 M)" % ", ".join(ccall[c] for c in calls)
        else:
            hyp = ""
        P("theorem tok_%s %s(%s : Tape) %s :\n    %s := by" % (name, "{n : Nat} " if calls else "", Ls, hyp, concl))
        P("  intro r")
        if calls:
            names = "".join("a%d, b%d, rfl, L%d, h%d, " % (i, i, i, i) for i in range(1, nL))
            P("  obtain ⟨%sa%d, _, rfl, Mx, h%d, rfl, rfl⟩ := h" % (names, nL, nL))
        for i, (k, a, b) in enumerate(pieces):
            if calls:
                a = a.replace("L%d" % nL, "M"); b = b.replace("L%d" % nL, "M")
            P("  have p%d : steps %d %s =\n      some %s := rfl" % (i, k, a, b))
        for i, (typ, Rx) in enumerate(subs):
            if calls:
                Rx = Rx.replace("L%d" % nL, "M")
            if typ == 'd':
                # Rx is (app (true :: rest) base) or (cons true base)
                assert Rx.startswith("(app [true") or Rx.startswith("(cons true"), Rx
                if Rx.startswith("(app [true, "):
                    arg = "(app [" + Rx[len("(app [true, "):]
                elif Rx.startswith("(app [true]"):
                    arg = Rx[len("(app [true] "):-1]
                else:
                    arg = Rx[len("(cons true "):-1]
                P("  obtain ⟨k%d, g%d, e%d⟩ := h%d %s" % (i + 1, i + 1, i + 1, i + 1, arg))
            else:
                P("  obtain ⟨k%d, g%d, e%d⟩ := h%d %s" % (i + 1, i + 1, i + 1, i + 1, Rx))
        chain = "p%d" % (len(pieces) - 1)
        for i in range(len(pieces) - 2, -1, -1):
            chain = "steps_seq trans p%d (steps_seq trans e%d (%s))" % (i, i + 1, chain)
        P("  exact ⟨_, %s, %s⟩" % ("by omega" if calls else "by decide", chain))
        P("")
    P("end H130046")
    print("\n".join(out))


if __name__ == "__main__":
    main()
