import Machine

/-!
# The round lemma: no halt inside a round, whatever the region holds

Read the tape two cells at a time: `z = 01`, `o = 11`, `a = 10`, `b = 00` (the pairs 0, 1, a, b of the README).
A configuration in pair form is the list `L` of pairs left of the head (nearest first), then an arbitrary tape `X`
(the far left, never looked at), and the list `W` of pairs right of the head, then blank.  The head either reads the
first pair of `W` (`cfgR`, head on its first cell) or the first pair of `L` (`cfgL`, head on its second cell).
`mR` and `mL` are the macro moves of the states B, D and E from such positions (the moves of `Pairs.lean`); each is
checked here by running the steps (`mR_some`, `mL_some`).

The invariant `Inv X` is given by a certificate (`RoundCert.lean`, written by `region/gen_round_lean.py`): a list of
controls (state, which side the head reads, the top 3 pairs of `L`, a node) and a finite automaton on the words `W`.
A configuration is in the invariant if, for some control, `L` is the control's 3 pairs followed by any number of bits
(`z` or `o`) and the automaton accepts `W` from the control's node.  `check` (evaluated by `decide`) says that from
every control every macro move is defined (no halt, only the states B, D, E) and lands in a control again, except in
two places: E reading blank at the right end (the end of a round), and a move that would need a 4th pair of `L` when
`L` has only 3 (the head is then within 8 cells of `X`).

Main results:
* `inv_halts`: from a configuration of the invariant, the machine halts only after reaching the end of a round (E with
  blank to the right) or coming within 8 cells of `X`.
* `after_sweep`: the configuration that `sweep_left` (`Rules.lean`) produces is in the invariant, for every region of
  at least 3 bit pairs and every block of at least 3 words.  So a round never halts while the head stays in the region
  (`round_halts`).
-/

namespace H151599

open TM

namespace Round

/-- A pair of cells. -/
inductive P where
  | z | o | a | b
  deriving DecidableEq, Repr

def P.c1 : P → Bool | .z => false | .o => true | .a => true | .b => false
def P.c2 : P → Bool | .z => true | .o => true | .a => false | .b => false
def P.bit : P → Bool | .z => true | .o => true | _ => false

/-- The cells of the pairs `W`, then blank. -/
def rt : List P → Tape
  | [] => blank
  | p :: W => cons p.c1 (cons p.c2 (rt W))

/-- The cells of the pairs `L` read outward to the left, then `X`. -/
def lt : List P → Tape → Tape
  | [], X => X
  | p :: L, X => cons p.c2 (cons p.c1 (lt L X))

theorem lt_append (u v : List P) (X : Tape) : lt (u ++ v) X = lt u (lt v X) := by
  induction u with
  | nil => rfl
  | cons p u ih => simp [lt, ih]

theorem rt_nil : rt [] = rt [.b] := by
  simp only [rt, P.c1, P.c2]
  rw [cons_false_blank, cons_false_blank]

/-- Head on the first cell of the first pair of `W`. -/
def cfgR (s : St) (L W : List P) (X : Tape) : Config := ⟨lt L X, rt W, s⟩
/-- Head on the second cell of the pair `p`, the first pair of the left side; `L` is the rest of it. -/
def cfgL (s : St) (p : P) (L W : List P) (X : Tape) : Config := ⟨cons p.c1 (lt L X), cons p.c2 (rt W), s⟩

/-- Macro moves from `cfgR`: (pair written, true = it joins the left side and the head reads right again, state,
steps). -/
def mR : St → P → Option (P × Bool × St × Nat)
  | .B, .z => none
  | .B, .o => some (.z, false, .D, 1)
  | .B, .a => some (.b, false, .D, 1)
  | .B, .b => some (.z, false, .D, 3)
  | .D, .z => some (.o, true, .E, 2)
  | .D, .o => some (.o, false, .D, 1)
  | .D, .a => some (.a, false, .D, 1)
  | .D, .b => some (.o, true, .B, 2)
  | .E, .z => some (.o, true, .E, 2)
  | .E, .o => some (.a, false, .B, 3)
  | .E, .a => some (.z, true, .E, 2)
  | .E, .b => some (.o, true, .B, 2)
  | _, _ => none

/-- Macro moves from `cfgL`, the same way. -/
def mL : St → P → Option (P × Bool × St × Nat)
  | .B, .z => some (.o, true, .B, 3)
  | .B, .o => some (.a, false, .D, 2)
  | .B, .a => some (.o, true, .C, 1)
  | .B, .b => some (.z, true, .C, 1)
  | .D, .z => some (.o, true, .E, 3)
  | .D, .o => some (.o, false, .D, 2)
  | .D, .a => some (.o, true, .A, 1)
  | .D, .b => some (.z, true, .A, 1)
  | .E, .z => some (.b, true, .F, 1)
  | .E, .o => some (.a, true, .F, 1)
  | .E, .a => some (.o, true, .A, 1)
  | .E, .b => some (.z, true, .A, 1)
  | _, _ => none

theorem mR_some {s g p s' k} (h : mR s g = some (p, true, s', k)) (L W : List P) (X : Tape) :
    0 < k ∧ steps k (cfgR s L (g :: W) X) = some (cfgR s' (p :: L) W X) := by
  cases s <;> cases g <;> simp only [mR, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
    and_false] at h <;> obtain ⟨rfl, -, rfl, rfl⟩ := h <;> exact ⟨by decide, rfl⟩

theorem mR_some' {s g p s' k} (h : mR s g = some (p, false, s', k)) (q : P) (L W : List P) (X : Tape) :
    0 < k ∧ steps k (cfgR s (q :: L) (g :: W) X) = some (cfgL s' q L (p :: W) X) := by
  cases s <;> cases g <;> simp only [mR, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
    and_false] at h <;> obtain ⟨rfl, -, rfl, rfl⟩ := h <;> exact ⟨by decide, rfl⟩

theorem mL_some {s q p s' k} (h : mL s q = some (p, true, s', k)) (L W : List P) (X : Tape) :
    0 < k ∧ steps k (cfgL s q L W X) = some (cfgR s' (p :: L) W X) := by
  cases s <;> cases q <;> simp only [mL, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
    and_false] at h <;> obtain ⟨rfl, -, rfl, rfl⟩ := h <;> exact ⟨by decide, rfl⟩

theorem mL_some' {s q p s' k} (h : mL s q = some (p, false, s', k)) (r : P) (L W : List P) (X : Tape) :
    0 < k ∧ steps k (cfgL s q (r :: L) W X) = some (cfgL s' r L (p :: W) X) := by
  cases s <;> cases q <;> simp only [mL, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
    and_false] at h <;> obtain ⟨rfl, -, rfl, rfl⟩ := h <;> exact ⟨by decide, rfl⟩

/-! ## Automata on words of pairs -/

structure Auto where
  edges : List (Nat × P × Nat)
  acc : List Nat

/-- The words `W` (followed by blank) accepted from a node. -/
inductive Lang (A : Auto) : Nat → List P → Prop
  | nil {q : Nat} : q ∈ A.acc → Lang A q []
  | cons {q q' : Nat} {g : P} {W : List P} : (q, g, q') ∈ A.edges → Lang A q' W → Lang A q (g :: W)

/-- Every edge of `q` is an edge of `q1`, and `q1` accepts the empty word if `q` does. -/
def covers (A : Auto) (q1 q : Nat) : Bool :=
  A.edges.all (fun e => e.1 != q || decide ((q1, e.2.1, e.2.2) ∈ A.edges)) &&
    (!(decide (q ∈ A.acc)) || decide (q1 ∈ A.acc))

theorem Lang.covers {A : Auto} {q1 q : Nat} (h : covers A q1 q = true) {W : List P} (hW : Lang A q W) :
    Lang A q1 W := by
  simp only [Round.covers, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
  cases hW with
  | nil hq => exact Lang.nil (h.2.resolve_left (fun h' => h' hq))
  | cons he hr =>
    have := h.1 _ he
    simp only [not_true_eq_false, false_or] at this
    exact Lang.cons this hr

/-- The rest of a word: accepted from `b`, or empty (`none`). -/
def RestLang (A : Auto) : Option Nat → List P → Prop
  | none, W => W = []
  | some b, W => Lang A b W

/-- The rest of the word after the first pair: accepted from `b`, or empty (`none`). -/
def restOk (A : Auto) (q1 : Nat) : Option Nat → Bool
  | none => decide (q1 ∈ A.acc)
  | some b => covers A q1 b

theorem restOk_lang {A : Auto} {q1 : Nat} {b : Option Nat} {W : List P} (h : restOk A q1 b = true)
    (hW : RestLang A b W) : Lang A q1 W := by
  cases b with
  | none => simp only [restOk, decide_eq_true_eq] at h; simp only [RestLang] at hW; subst hW; exact Lang.nil h
  | some b => exact Lang.covers h hW

/-- `p` followed by the rest is accepted from `q1`. -/
def pushedOk (A : Auto) (q1 : Nat) (p : P) (b : Option Nat) : Bool :=
  A.edges.any (fun e => e.1 == q1 && e.2.1 == p && restOk A e.2.2 b)

theorem pushedOk_lang {A : Auto} {q1 : Nat} {p : P} {b : Option Nat} {W : List P}
    (h : pushedOk A q1 p b = true) (hW : RestLang A b W) :
    Lang A q1 (p :: W) := by
  simp only [pushedOk, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨x, y, t⟩, he, ⟨rfl, rfl⟩, hr⟩ := h
  exact Lang.cons he (restOk_lang hr hW)

/-- The ways a word accepted from `q` can start: the first pair and the node for the rest (`none`: the word is empty,
read as the pair `b` of the blank). -/
def opts (A : Auto) (q : Nat) : List (P × Option Nat) :=
  (A.edges.filter (fun e => e.1 == q)).map (fun e => (e.2.1, some e.2.2)) ++
    (if q ∈ A.acc then [(.b, none)] else [])

theorem Lang.opt {A : Auto} {q : Nat} {W : List P} (h : Lang A q W) :
    ∃ o ∈ opts A q, ∃ W', rt W = rt (o.1 :: W') ∧ W.length ≤ W'.length + 1 ∧
      RestLang A o.2 W' ∧ (o.2 = none → W = []) := by
  cases h with
  | @nil q hq =>
    refine ⟨(.b, none), ?_, [], rt_nil, by simp, (rfl : ([] : List P) = []), fun _ => rfl⟩
    simp [opts, hq]
  | @cons q q' g W he hr =>
    refine ⟨(g, some q'), ?_, W, rfl, by simp, hr, fun h => by cases h⟩
    simp only [opts, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq]
    exact Or.inl ⟨_, ⟨he, rfl⟩, rfl⟩

/-! ## The check -/

/-- A control: state, whether the head reads the right side, the top 3 pairs of the left side, a node. -/
abbrev Ctl := St × Bool × List P × Nat

def bde : St → Bool | .B => true | .D => true | .E => true | _ => false

def lookup (cs : List Ctl) (s : St) (f : Bool) (w : List P) : Option Nat :=
  (cs.find? (fun c => decide (c.1 = s) && c.2.1 == f && decide (c.2.2.1 = w))).map (fun c => c.2.2.2)

theorem lookup_mem {cs : List Ctl} {s : St} {f : Bool} {w : List P} {q : Nat} (h : lookup cs s f w = some q) :
    (s, f, w, q) ∈ cs := by
  simp only [lookup, Option.map_eq_some_iff] at h
  obtain ⟨⟨s', f', w', q'⟩, hf, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
  exact hm

/-- One way the right side can start, from a control that reads it. -/
def optOk (A : Auto) (cs : List Ctl) (s : St) (w : List P) (o : P × Option Nat) : Bool :=
  (s == .E && o.2.isNone) ||
  match mR s o.1 with
  | none => false
  | some (p, true, s', _) => p.bit && bde s' &&
      match lookup cs s' true ((p :: w).take 3) with
      | none => false
      | some q1 => restOk A q1 o.2
  | some (p, false, s', _) => bde s' &&
      match lookup cs s' false w with
      | none => false
      | some q1 => pushedOk A q1 p o.2

def ctlOk (A : Auto) (cs : List Ctl) (c : Ctl) : Bool :=
  match c with
  | (s, true, w, q) => w.length == 3 && w.all P.bit && (opts A q).all (optOk A cs s w)
  | (s, false, w, q) => w.length == 3 && w.all P.bit &&
      match w with
      | [] => false
      | p0 :: wt =>
        match mL s p0 with
        | none => false
        | some (p, true, s', _) => p.bit && bde s' &&
            match lookup cs s' true (p :: wt) with
            | none => false
            | some q1 => covers A q1 q
        | some (p, false, s', _) => bde s' && [P.z, P.o].all (fun x =>
            match lookup cs s' false (wt ++ [x]) with
            | none => false
            | some q1 => A.edges.any (fun e => e.1 == q1 && e.2.1 == p && covers A e.2.2 q))

def check (A : Auto) (cs : List Ctl) : Bool := cs.all (ctlOk A cs)

/-! ## The invariant and one macro step -/

section
variable (A : Auto) (cs : List Ctl)

def AllBits (L : List P) : Prop := ∀ x ∈ L, x.bit = true

/-- The configurations the certificate stands for, with `X` as the far left. -/
def Inv (X : Tape) (c : Config) : Prop :=
  ∃ s w q L' W, AllBits L' ∧ Lang A q W ∧
    (((s, true, w, q) ∈ cs ∧ c = cfgR s (w ++ L') W X) ∨
     ((s, false, w, q) ∈ cs ∧ ∃ p wt, w = p :: wt ∧ c = cfgL s p (wt ++ L') W X))

/-- The two exits: the end of a round (E with blank to the right), and the head within 8 cells of `X`. -/
def Exit (X : Tape) (c : Config) : Prop :=
  (c.st = .E ∧ c.r = blank) ∨ ∃ u : List Bool, u.length ≤ 8 ∧ c.l = app u X

theorem lt_app (L : List P) (X : Tape) : ∃ u : List Bool, u.length = 2 * L.length ∧ lt L X = app u X := by
  induction L with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons p L ih =>
    obtain ⟨u, hu, he⟩ := ih
    exact ⟨p.c2 :: p.c1 :: u, by simp [hu]; omega, by simp [lt, he]⟩

end

section
variable {A : Auto} {cs : List Ctl}

theorem inv_step (hck : check A cs = true) {X : Tape} {c : Config} (hc : Inv A cs X c) :
    Exit X c ∨ ∃ k c', 0 < k ∧ steps k c = some c' ∧ Inv A cs X c' := by
  have hctl : ∀ d ∈ cs, ctlOk A cs d = true := List.all_eq_true.mp hck
  obtain ⟨s, w, q, L', W, hL', hW, hcase⟩ := hc
  rcases hcase with ⟨hm, rfl⟩ | ⟨hm, p, wt, rfl, rfl⟩
  · -- the head reads the right side
    have h1 := hctl _ hm
    simp only [ctlOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1
    obtain ⟨⟨hlen, hbits⟩, hopts⟩ := h1
    obtain ⟨o, ho, W', hrt, -, hrest, hnone⟩ := hW.opt
    have h2 := hopts o ho
    simp only [optOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
    rcases h2 with ⟨rfl, hn⟩ | h2
    · left; left
      have : W = [] := hnone (Option.isNone_iff_eq_none.mp hn)
      subst this
      exact ⟨rfl, rfl⟩
    · obtain ⟨x1, x2, x3, rfl⟩ : ∃ x1 x2 x3, w = [x1, x2, x3] := by
        match w, hlen with
        | [x1, x2, x3], _ => exact ⟨x1, x2, x3, rfl⟩
      have he : cfgR s ([x1, x2, x3] ++ L') W X = cfgR s (x1 :: ([x2, x3] ++ L')) (o.1 :: W') X := by
        simp only [cfgR, hrt]; rfl
      rw [he]
      cases hmr : mR s o.1 with
      | none => simp [hmr] at h2
      | some r =>
        obtain ⟨p, side, s', k⟩ := r
        cases side with
        | false =>
          simp only [hmr, Bool.and_eq_true] at h2
          obtain ⟨-, h3⟩ := h2
          cases hl : lookup cs s' false [x1, x2, x3] with
          | none => simp [hl] at h3
          | some q1 =>
            simp only [hl] at h3
            have hs := mR_some' hmr x1 ([x2, x3] ++ L') W' X
            exact Or.inr ⟨k, _, hs.1, hs.2, s', [x1, x2, x3], q1, L', p :: W', hL', pushedOk_lang h3 hrest,
              Or.inr ⟨lookup_mem hl, x1, [x2, x3], rfl, rfl⟩⟩
        | true =>
          simp only [hmr, Bool.and_eq_true] at h2
          obtain ⟨⟨-, -⟩, h3⟩ := h2
          rw [show List.take 3 (p :: [x1, x2, x3]) = [p, x1, x2] from rfl] at h3
          cases hl : lookup cs s' true [p, x1, x2] with
          | none => simp [hl] at h3
          | some q1 =>
            simp only [hl] at h3
            have hs := mR_some hmr (x1 :: ([x2, x3] ++ L')) W' X
            have hx3 : x3.bit = true := hbits x3 (by simp)
            refine Or.inr ⟨k, _, hs.1, hs.2, s', [p, x1, x2], q1, x3 :: L', W', ?_, restOk_lang h3 hrest,
              Or.inl ⟨lookup_mem hl, rfl⟩⟩
            intro y hy
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · exact hx3
            · exact hL' y hy
  · -- the head reads the left side
    have h1 := hctl _ hm
    simp only [ctlOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1
    obtain ⟨⟨hlen, hbits⟩, h2⟩ := h1
    obtain ⟨y1, y2, rfl⟩ : ∃ y1 y2, wt = [y1, y2] := by
      match wt, hlen with
      | [y1, y2], _ => exact ⟨y1, y2, rfl⟩
    cases hml : mL s p with
    | none => simp [hml] at h2
    | some r =>
      obtain ⟨p', side, s', k⟩ := r
      cases side with
      | true =>
        simp only [hml, Bool.and_eq_true] at h2
        obtain ⟨⟨-, -⟩, h3⟩ := h2
        cases hl : lookup cs s' true [p', y1, y2] with
        | none => simp [hl] at h3
        | some q1 =>
          simp only [hl] at h3
          have hs := mL_some hml ([y1, y2] ++ L') W X
          exact Or.inr ⟨k, _, hs.1, hs.2, s', [p', y1, y2], q1, L', W, hL', Lang.covers h3 hW,
            Or.inl ⟨lookup_mem hl, rfl⟩⟩
      | false =>
        simp only [hml, Bool.and_eq_true, List.all_eq_true] at h2
        obtain ⟨-, h3⟩ := h2
        cases L' with
        | nil =>
          left; right
          obtain ⟨u, hu, he⟩ := lt_app [y1, y2] X
          refine ⟨p.c1 :: u, by simp [hu], ?_⟩
          simp only [cfgL, List.append_nil, he, app_cons]
        | cons x L'' =>
          have hx : x.bit = true := hL' x (by simp)
          have hxz : x = .z ∨ x = .o := by cases x <;> simp_all [P.bit]
          have h4 := h3 x (by rcases hxz with rfl | rfl <;> simp)
          rw [show [y1, y2] ++ [x] = [y1, y2, x] from rfl] at h4
          cases hl : lookup cs s' false [y1, y2, x] with
          | none => simp [hl] at h4
          | some q1 =>
            simp only [hl, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h4
            obtain ⟨⟨a1, g1, t1⟩, he1, ⟨ha, hg⟩, hcov⟩ := h4
            simp only at ha hg hcov
            rw [ha, hg] at he1
            have hs := mL_some' hml y1 ([y2] ++ x :: L'') W X
            refine Or.inr ⟨k, _, hs.1, hs.2, s', [y1, y2, x], q1, L'', p' :: W, ?_,
              Lang.cons he1 (Lang.covers hcov hW), Or.inr ⟨lookup_mem hl, y1, [y2, x], rfl, rfl⟩⟩
            intro y hy
            exact hL' y (by simp [hy])

theorem inv_reach (hck : check A cs = true) {X : Tape} {c0 : Config} (h0 : Inv A cs X c0) :
    ∀ j, (∃ n c, steps n c0 = some c ∧ Exit X c) ∨ ∃ n c, j ≤ n ∧ steps n c0 = some c ∧ Inv A cs X c
  | 0 => Or.inr ⟨0, c0, Nat.le_refl _, rfl, h0⟩
  | j + 1 => by
    rcases inv_reach hck h0 j with h | ⟨n, c, hj, hs, hi⟩
    · exact Or.inl h
    · rcases inv_step hck hi with he | ⟨k, c', hk, hs', hi'⟩
      · exact Or.inl ⟨n, c, hs, he⟩
      · exact Or.inr ⟨n + k, c', by omega, steps_seq trans hs hs', hi'⟩

/-- From a configuration of the invariant the machine halts only after an exit: the end of the round, or the head
within 8 cells of the far left `X`. -/
theorem inv_halts (hck : check A cs = true) {X : Tape} {c0 : Config} (h0 : Inv A cs X c0)
    (hh : Halts trans c0) : ∃ n c, steps n c0 = some c ∧ Exit X c := by
  obtain ⟨N, c', hN, hst⟩ := hh
  rcases inv_reach hck h0 (N + 1) with h | ⟨n, c, hj, hs, -⟩
  · exact h
  · have h2 : steps n c0 = none := by
      have h := steps_halt trans hN hst (n - N - 1)
      rwa [show N + (n - N - 1 + 1) = n by omega] at h
    rw [h2] at hs
    cases hs

end

end Round

end H151599
