import TM

/-!
# The joint machine J of the R04 pair

`J` runs `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD` (X) and `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` (Y) on one
tape of three symbols: `0`, `1`, and `2`, a *mark*, a cell where X has a 1 and Y a 0.  Its states are numbers:
`0`-`5` are X's `A`-`F` (Y's `F`, `A`, `B`, `C`, `D`, `E`), `6` is X in `F` while Y is in its `C`, and `7` is X in
`D` while Y is in its `A` halfway through a three-step detour.  `Pair.lean` proves that every step of J is one step of
X and one or three steps of Y.

This file has J's semantics and a closed tape language for it, as in `TM.CTL` but with symbols that are numbers:
the automata read each side of the head outward, `closed` and `starts` are computations, and `noBad` says the only
place J can stop is state `0` reading `1`, where X and Y both halt.
-/

namespace R04

open TM

/-- One side of the tape, nearest cell first; symbols are `0`, `1`, `2`. -/
abbrev JT := Nat → Nat

def jcons (a : Nat) (s : JT) : JT := fun n =>
  match n with
  | 0 => a
  | n + 1 => s n

def jtail (s : JT) : JT := fun n => s (n + 1)

def jblank : JT := fun _ => 0

@[simp] theorem jcons_zero (a : Nat) (s : JT) : jcons a s 0 = a := rfl
@[simp] theorem jcons_succ (a : Nat) (s : JT) (n : Nat) : jcons a s (n + 1) = s n := rfl
@[simp] theorem jtail_jcons (a : Nat) (s : JT) : jtail (jcons a s) = s := rfl

theorem jcons_head_tail (t : JT) : jcons (t 0) (jtail t) = t := by
  funext n; cases n <;> rfl

theorem jtail_jblank : jtail jblank = jblank := rfl

theorem jcons_zero_blank : jcons 0 jblank = jblank := by
  funext n; cases n <;> rfl

structure JC where
  l : JT
  r : JT
  st : Nat

/-- J's table: `(write, move, next state)`; `none` stops J. -/
def jδ : Nat → Nat → Option (Nat × Dir × Nat)
  | 0, 0 => some (1, .R, 1)
  | 1, 0 => some (1, .R, 2)
  | 1, 1 => some (1, .R, 5)
  | 2, 0 => some (1, .L, 3)
  | 2, 1 => some (2, .R, 0)
  | 3, 0 => some (1, .L, 1)
  | 3, 1 => some (0, .L, 4)
  | 4, 0 => some (1, .L, 5)
  | 4, 1 => some (1, .L, 6)
  | 4, 2 => some (1, .L, 5)
  | 5, 0 => some (0, .R, 1)
  | 5, 1 => some (0, .L, 3)
  | 6, 2 => some (0, .L, 7)
  | 7, 1 => some (0, .L, 4)
  | _, _ => none

def jstep (c : JC) : Option JC :=
  match jδ c.st (c.r 0) with
  | none => none
  | some (w, .R, s) => some ⟨jcons w c.l, jtail c.r, s⟩
  | some (w, .L, s) => some ⟨jtail c.l, jcons (c.l 0) (jcons w (jtail c.r)), s⟩

/-- `n` steps of J (the last one last). -/
def jsteps : Nat → JC → Option JC
  | 0, c => some c
  | n + 1, c => (jsteps n c).bind jstep

/-- J's start: X after its first step (`1 B>` on blank tape); the 1 it wrote is a mark, as Y has not written it. -/
def jinit : JC := ⟨jcons 2 jblank, jblank, 1⟩

/-! ## Closed tape languages over numbered symbols -/

structure Auto where
  edges : List (Nat × Nat × Nat)
  acc : List Nat

inductive Lang (M : Auto) : Nat → JT → Prop
  | blank {q : Nat} : q ∈ M.acc → Lang M q jblank
  | cons {q q' x : Nat} {t : JT} : (q, x, q') ∈ M.edges → Lang M q' t → Lang M q (jcons x t)

def Auto.pops (M : Auto) (q : Nat) : List (Nat × Nat) :=
  (M.edges.filter (fun e => e.1 == q)).map (fun e => e.2) ++ (if q ∈ M.acc then [(0, q)] else [])

theorem Lang.pop {M : Auto} {q : Nat} {t : JT} (h : Lang M q t) :
    ∃ p ∈ M.pops q, t 0 = p.1 ∧ Lang M p.2 (jtail t) := by
  cases h with
  | blank hq => exact ⟨(0, q), by simp [Auto.pops, hq], rfl, by rw [jtail_jblank]; exact Lang.blank hq⟩
  | @cons _ q' x t he ht =>
    refine ⟨(x, q'), ?_, rfl, ht⟩
    simp only [Auto.pops, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq]
    exact Or.inl ⟨_, ⟨he, rfl⟩, rfl⟩

def Inv (ML MR : Auto) (S : List (Nat × Nat × Nat)) (c : JC) : Prop :=
  ∃ ql qr, (c.st, ql, qr) ∈ S ∧ Lang ML ql c.l ∧ Lang MR qr c.r

def okR (ML : Auto) (S : List (Nat × Nat × Nat)) (s' w ql qr' : Nat) : Bool :=
  ML.edges.any (fun e => e.2.1 == w && e.2.2 == ql && decide ((s', e.1, qr') ∈ S))

def okL (MR : Auto) (S : List (Nat × Nat × Nat)) (s' y w ql' qr' : Nat) : Bool :=
  MR.edges.any (fun e1 => e1.2.1 == w && e1.2.2 == qr' &&
    MR.edges.any (fun e0 => e0.2.1 == y && e0.2.2 == e1.1 && decide ((s', ql', e0.1) ∈ S)))

/-- Closure, and no stop except state `0` reading `1`. -/
def closed (ML MR : Auto) (S : List (Nat × Nat × Nat)) : Bool :=
  S.all (fun a => (MR.pops a.2.2).all (fun p =>
    match jδ a.1 p.1 with
    | none => a.1 == 0 && p.1 == 1
    | some (w, .R, s') => okR ML S s' w a.2.1 p.2
    | some (w, .L, s') => (ML.pops a.2.1).all (fun y => okL MR S s' y.1 w y.2 p.2)))

/-- `jinit` is in the set. -/
def starts (ML MR : Auto) (S : List (Nat × Nat × Nat)) : Bool :=
  S.any (fun a => a.1 == 1 && decide (a.2.2 ∈ MR.acc) &&
    ML.edges.any (fun e => e.1 == a.2.1 && e.2.1 == 2 && decide (e.2.2 ∈ ML.acc)))

theorem inv_step {ML MR : Auto} {S : List (Nat × Nat × Nat)} (hS : closed ML MR S = true) {c c' : JC}
    (hc : Inv ML MR S c) (hs : jstep c = some c') : Inv ML MR S c' := by
  obtain ⟨ql, qr, hmem, hl, hr⟩ := hc
  obtain ⟨⟨x, qr'⟩, hp, hx, hr'⟩ := hr.pop
  simp only [closed, List.all_eq_true] at hS
  have h1 := hS _ hmem _ hp
  simp only at hx hr' h1
  unfold jstep at hs
  rw [hx] at hs
  cases hδ : jδ c.st x with
  | none => rw [hδ] at hs; cases hs
  | some t =>
    obtain ⟨w, d, s'⟩ := t
    rw [hδ] at hs h1
    cases d with
    | R =>
      simp only [Option.some.injEq] at hs
      subst hs
      simp only [okR, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      obtain ⟨⟨p, w', q⟩, he, ⟨hw, hq⟩, hm⟩ := h1
      simp only at hw hq hm
      subst hw hq
      exact ⟨p, qr', hm, Lang.cons he hl, hr'⟩
    | L =>
      simp only [Option.some.injEq] at hs
      subst hs
      obtain ⟨⟨y, ql'⟩, hy, hy0, hl'⟩ := hl.pop
      simp only [List.all_eq_true] at h1
      have h2 := h1 _ hy
      simp only [okL, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      obtain ⟨⟨p1, w', q1⟩, he1, ⟨hw, hq1⟩, ⟨p0, y', q0⟩, he0, ⟨hy', hq0⟩, hm⟩ := h2
      simp only at hw hq1 hy' hq0 hm hy0
      subst hw hq1 hy' hq0
      refine ⟨ql', p0, hm, hl', ?_⟩
      rw [hy0]
      exact Lang.cons he0 (Lang.cons he1 hr')

theorem inv_init {ML MR : Auto} {S : List (Nat × Nat × Nat)} (h₀ : starts ML MR S = true) :
    Inv ML MR S jinit := by
  simp only [starts, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h₀
  obtain ⟨⟨s, ql, qr⟩, hm, ⟨hs, hr⟩, ⟨q, x, q'⟩, he, ⟨hq, hx⟩, hacc⟩ := h₀
  simp only at hs hr hq hx hacc
  subst hs hq hx
  exact ⟨_, _, hm, Lang.cons he (Lang.blank hacc), Lang.blank hr⟩

theorem reach {ML MR : Auto} {S : List (Nat × Nat × Nat)} (hS : closed ML MR S = true)
    (h₀ : starts ML MR S = true) : ∀ (n : Nat) {c : JC}, jsteps n jinit = some c → Inv ML MR S c
  | 0, c, h => by simp [jsteps] at h; exact h ▸ inv_init h₀
  | n + 1, c, h => by
    simp only [jsteps] at h
    cases hn : jsteps n jinit with
    | none => rw [hn] at h; cases h
    | some d =>
      rw [hn] at h
      exact inv_step hS (reach hS h₀ n hn) h

/-- In the set, J stops only in state `0` reading `1`. -/
theorem stop_ok {ML MR : Auto} {S : List (Nat × Nat × Nat)} (hS : closed ML MR S = true) {c : JC}
    (hc : Inv ML MR S c) (hs : jstep c = none) : c.st = 0 ∧ c.r 0 = 1 := by
  obtain ⟨ql, qr, hmem, _, hr⟩ := hc
  obtain ⟨⟨x, qr'⟩, hp, hx, _⟩ := hr.pop
  simp only [closed, List.all_eq_true] at hS
  have h1 := hS _ hmem _ hp
  simp only at hx h1
  unfold jstep at hs
  rw [hx] at hs
  cases hδ : jδ c.st x with
  | none =>
    rw [hδ] at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨h1.1, hx.trans h1.2⟩
  | some t =>
    rw [hδ] at hs
    obtain ⟨w, d, s'⟩ := t
    cases d <;> cases hs

end R04
