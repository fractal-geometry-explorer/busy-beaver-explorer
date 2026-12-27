import Macro

/-!
# 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---: the complete visit map, rebuilds and halt included

`Macro.lean` proves the ordinary visits.  Here is every other visit, so that the machine halts exactly when a map on
counter lists says so.  A list is `(k, ps)`: the last counter and the pairs (separator right of a counter, the
counter), nearest first.  `scan k bl ps` is the carry on its way left: `bl` the counters it has crossed, nearest
first; `v = bl.headD k` the counter just right of the head.

* `v` odd, separator 0: the carry crosses the next counter;
* `v` odd, separator 1, a counter `c + 1` beyond: it loses one and the visit ends (`turn`);
* `v` odd, separator 1, an empty counter beyond, then a separator 0 and a counter `d`: `v` becomes `v + d + 1` and the
  carry goes on beyond `d` (`join`);
* `v` odd, separator 1, an empty counter beyond, then a separator 1: **the machine halts**;
* `v` even, separator 1: `v` loses one, the visit ends; separator 0 and a counter `c + 1`: that one loses one;
* `v` even, separator 0 and an empty counter: the list is rebuilt from `v` (`rebuild`), the counter beyond loses one, or,
  if that one is empty too, the next one is added to `v`;
* the left end: the list is rebuilt from `v` (even) or from a new counter in front (odd).

A rebuild adds one to `v` and to the last counter, turns every separator between them into 1, and puts a new last counter
2 behind a separator 0.  `red` rewrites the same tape without an empty counter that has a separator 0 on its right and
a 1 (or the end of the tape) on its left.  `visit` is `scan` followed by `red`.

* `visit_ok`: for every list in this normal form, one visit of the machine is one `visit`, and it halts within the
  visit if `visit` says `halt`;
* `halts_iff`: the machine halts from such a list exactly when iterating `visit` reaches `halt`.

Written by hand (`py/visit.py` is the Python mirror, checked against the machine).
-/

namespace H16609

open TM

inductive Out
  | go (k : Nat) (ps : List (Bool × Nat))
  | halt
  | stuck
  deriving DecidableEq, Repr

/-- `v` gains `w + 1`, the separators right of it become 1, the last counter gains 1, a new last counter 2. -/
def rebuild (k : Nat) : List Nat → Nat → List (Bool × Nat) → Out
  | [], w, left => .go 2 ((false, k + w + 2) :: left)
  | v :: bl, w, left => .go 2 ((false, k + 1) :: (bl.reverse.map (fun b => (true, b)) ++ (true, v + w + 1) :: left))

/-- The last counter and the crossed counters after `v` has taken up `d` and an empty counter. -/
def joinK (k : Nat) (bl : List Nat) (d : Nat) : Nat := match bl with | [] => k + d + 1 | _ :: _ => k
def joinB (bl : List Nat) (d : Nat) : List Nat := match bl with | [] => [] | v :: bl' => (v + d + 1) :: bl'

/-- `v` even at a separator 1. -/
def lose (k : Nat) (bl : List Nat) (c : Nat) (rest : List (Bool × Nat)) : Out :=
  match bl with
  | [] => .go (k + 2) ((false, c) :: rest)
  | v :: bl' => if v = 0 then .stuck else .go (k + 3) (back bl' ++ (false, v - 1) :: (false, c) :: rest)

/-- `v` even at a separator 0, the counter `c` beyond. -/
def lower (k : Nat) (bl : List Nat) : Nat → List (Bool × Nat) → Out
  | c + 1, rest => .go (k + 3) (back bl ++ (false, c) :: rest)
  | 0, (false, x + 1) :: r => rebuild k bl 0 ((true, x) :: r)
  | 0, (false, 0) :: (false, w) :: r => rebuild k bl w r
  | _, _ => .stuck

/-- The carry on its way left, halt included. -/
def carry : Nat → List Nat → List (Bool × Nat) → Out
  | k, bl, [] => if bl.headD k % 2 = 1 then rebuild k (0 :: bl) 0 [] else rebuild k bl 0 []
  | k, bl, (false, c) :: rest => if bl.headD k % 2 = 1 then carry k (c :: bl) rest else lower k bl c rest
  | k, bl, (true, c + 1) :: rest =>
    if bl.headD k % 2 = 1 then .go (k + 3) (back bl ++ (false, c) :: rest) else lose k bl (c + 1) rest
  | k, bl, [(true, 0)] => if bl.headD k % 2 = 1 then rebuild (joinK k bl 0) (joinB bl 0) 0 [] else lose k bl 0 []
  | k, bl, (true, 0) :: (false, d) :: r =>
    if bl.headD k % 2 = 1 then carry (joinK k bl d) (joinB bl d) r else lose k bl 0 ((false, d) :: r)
  | k, bl, (true, 0) :: (true, d) :: r => if bl.headD k % 2 = 1 then .halt else lose k bl 0 ((true, d) :: r)

/-- The normal form of `c` followed by `ps`, on the same tape. -/
def red (c : Nat) : List (Bool × Nat) → Nat × List (Bool × Nat)
  | [] => (c, [])
  | (s, d) :: ps =>
    match s, red d ps with
    | false, (0, []) => (c, [])
    | false, (0, (true, a) :: r) => (c + a + 1, r)
    | s, (d', ps') => (c, (s, d') :: ps')

/-- One visit. -/
def visit (k : Nat) (ps : List (Bool × Nat)) : Out :=
  match carry k [] ps with
  | .go k' ps' => .go (red k' ps').1 (red k' ps').2
  | o => o

def next : Out → Out
  | .go k ps => visit k ps
  | o => o

/-- `n` visits. -/
def orbit : Nat → Out → Out
  | 0, o => o
  | n + 1, o => orbit n (next o)

/-- The normal form: behind a separator 0, an empty counter has another separator 0. -/
def NF : List (Bool × Nat) → Prop
  | [] => True
  | (s, c) :: ps => (s = false → c = 0 → ∃ d r, ps = (false, d) :: r) ∧ NF ps

/-! ## Tapes -/

/-- The head on the first separator of `ps`, or on the blank left of the list. -/
def P (k : Nat) (bl : List Nat) : List (Bool × Nat) → Config
  | [] => ⟨blank, cons false (encB bl k), par (bl.headD k)⟩
  | (s, c) :: rest => ⟨u c (encLT rest blank), cons s (encB bl k), par (bl.headD k)⟩

theorem P_split (ps : List (Bool × Nat)) : ∃ s L, encLT ps blank = cons s L ∧
    ∀ k bl, P k bl ps = ⟨L, cons s (encB bl k), par (bl.headD k)⟩ := by
  cases ps with
  | nil => exact ⟨false, blank, cons_false_blank.symm, fun _ _ => rfl⟩
  | cons p rest => obtain ⟨s, c⟩ := p; exact ⟨s, _, rfl, fun _ _ => rfl⟩

theorem par_odd {v : Nat} (h : v % 2 = 1) : par v = .E := by
  unfold par; exact ite_eq_right_iff.mpr (fun h' => absurd h' (by omega))

theorem par_even {v : Nat} (h : ¬ v % 2 = 1) : par v = .D := by
  unfold par; exact ite_eq_left_iff.mpr (fun h' => absurd (by omega) h')

/-! ## The join -/

theorem join (d : Nat) (s : Bool) (L R : Tape) :
    Reach ⟨cons false (u d (cons s L)), cons true R, .E⟩ ⟨L, cons s (ones (2 * d + 2) R), par d⟩ := by
  obtain ⟨b, rfl | rfl⟩ := even_or_odd d
  · have hp : par (2 * b) = .D := par_even (by omega)
    rw [hp]
    cases b with
    | zero =>
      cases s
      · exact reach_of (by omega) (join_z0 L R)
      · exact reach_of (by omega) (join_z1 L R)
    | succ b =>
      rw [u_two]
      have e : ones (2 * (2 * (b + 1)) + 2) R = cons true (rep (b + 1) [true, true, true, true] (cons true R)) := by
        rw [ones_four]; show _ = ones 1 (ones (4 * (b + 1)) (ones 1 R))
        rw [ones_add, ones_add]; congr 1 <;> omega
      rw [e]
      cases s
      · exact reach_of (by omega) (join_e0 b L R)
      · exact reach_of (by omega) (join_e1 b L R)
  · have hp : par (2 * b + 1) = .E := par_odd (by omega)
    rw [hp, u_odd]
    have e : ones (2 * (2 * b + 1) + 2) R =
        cons true (cons true (cons true (rep b [true, true, true, true] (cons true R)))) := by
      rw [ones_four]; show _ = ones 3 (ones (4 * b) (ones 1 R))
      rw [ones_add, ones_add]; congr 1 <;> omega
    rw [e]
    cases s
    · exact reach_of (by omega) (join_o0 b L R)
    · exact reach_of (by omega) (join_o1 b L R)

theorem join_enc (k : Nat) (bl : List Nat) (d : Nat) :
    ones (2 * d + 2) (encB bl k) = encB (joinB bl d) (joinK k bl d) := by
  cases bl with
  | nil => show ones _ (ones _ _) = ones _ _; rw [ones_add]; congr 1; simp only [joinK]; omega
  | cons v bl => show ones _ (ones _ _) = ones _ _; rw [ones_add]; congr 1; omega

theorem join_par (k : Nat) (bl : List Nat) (d : Nat) (h : bl.headD k % 2 = 1) :
    par ((joinB bl d).headD (joinK k bl d)) = par d := by
  have key : ∀ v, v % 2 = 1 → par (v + d + 1) = par d := by
    intro v hv
    by_cases hd : d % 2 = 1
    · rw [par_odd hd, par_odd (by omega)]
    · rw [par_even hd, par_even (by omega)]
  cases bl with
  | nil => exact key k h
  | cons v bl => exact key v h

theorem join_P (k : Nat) (bl : List Nat) (d : Nat) (r : List (Bool × Nat)) (h : bl.headD k % 2 = 1) :
    Reach ⟨cons false (u d (encLT r blank)), cons true (encB bl k), .E⟩ (P (joinK k bl d) (joinB bl d) r) := by
  obtain ⟨s, L, h1, h2⟩ := P_split r
  rw [h1, h2, ← join_enc, join_par k bl d h]
  exact join d s L _

/-! ## The rebuild -/

theorem ones_pairs (n : Nat) (R : Tape) : ones (2 * n) R = rep n [true, true] R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    show cons true (cons true (ones (2 * n) R)) = cons true (cons true (rep n [true, true] R))
    rw [ih]

theorem lead (n : Nat) (X : Tape) : rep n [true, false] (cons true X) = cons true (u n X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show cons true (cons false (rep n [true, false] (cons true X))) = cons true (cons false (cons true (u n X)))
    rw [ih]

theorem over (n : Nat) (X R : Tape) :
    steps (n * 2) ⟨cons true X, ones (2 * n) R, .C⟩ = some ⟨cons true (u n X), R, .C⟩ := by
  have h : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .C⟩ = some ⟨app [] (app [true, false] L), R, .C⟩ :=
    fun _ _ => rfl
  have h2 := cross_r trans h n (cons true X) R
  simp only [app] at h2
  rw [ones_pairs, ← lead]
  exact h2

/-- C over a block and the separator behind it, which becomes 1. -/
theorem pass (n : Nat) (X R : Tape) :
    steps (n * 2 + 1) ⟨cons true X, ones (2 * n) (cons false R), .C⟩ = some ⟨cons true (cons true (u n X)), R, .D⟩ :=
  steps_seq trans (over n X _) rfl

theorem fin (n : Nat) (X : Tape) :
    ∃ m, steps (m + 1) ⟨cons true X, ones (2 * (n + 1)) blank, .C⟩ = some ⟨u 2 (cons false (u n X)), blank, .A⟩ := by
  have h : ∀ Y : Tape, steps 10 ⟨cons true (cons false (cons true Y)), blank, .C⟩ =
      some ⟨u 2 (cons false Y), blank, .A⟩ := fun _ => rfl
  exact ⟨(n + 1) * 2 + 9, steps_congr trans (by omega) (steps_seq trans (over (n + 1) X blank) (h (u n X)))⟩

/-- On a 1, D and C do the same. -/
theorem D_as_C (n : Nat) (L R : Tape) : steps (n + 1) ⟨L, cons true R, .D⟩ = steps (n + 1) ⟨L, cons true R, .C⟩ := rfl

/-- The way back of a rebuild, over the counters `bl` and the last one. -/
theorem passes (k : Nat) : ∀ (bl : List Nat) (X : Tape), (∀ p ∈ bl, 1 ≤ p) →
    Reach ⟨cons true X, encB bl k, .D⟩
      ⟨u 2 (cons false (u (k + 1) (encLT (bl.reverse.map (fun b => (true, b))) X))), blank, .A⟩ := by
  intro bl
  induction bl with
  | nil =>
    intro X _
    obtain ⟨m, hm⟩ := fin (k + 1) X
    refine ⟨m, ?_⟩
    have e : encB [] k = cons true (ones (2 * k + 3) blank) := rfl
    rw [e, D_as_C]
    exact hm
  | cons p bl ih =>
    intro X hp
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp p (by simp); omega⟩
    have e : encB ((p' + 1) :: bl) k = cons true (ones (2 * p' + 1) (cons false (encB bl k))) := rfl
    have h1 : Reach ⟨cons true X, encB ((p' + 1) :: bl) k, .D⟩ ⟨cons true (cons true (u (p' + 1) X)), encB bl k, .D⟩ := by
      refine ⟨(p' + 1) * 2, ?_⟩
      rw [e, D_as_C]
      exact pass (p' + 1) X (encB bl k)
    refine reach_trans h1 ?_
    have h := ih (cons true (u (p' + 1) X)) (fun q hq => hp q (by simp [hq]))
    rw [List.reverse_cons, List.map_append, encLT_append]
    exact h

theorem rebuild_ok (k : Nat) (bl : List Nat) (w : Nat) (left : List (Bool × Nat)) (hbl : ∀ p ∈ bl.drop 1, 1 ≤ p) :
    ∃ ps', rebuild k bl w left = .go 2 ps' ∧
      Reach ⟨cons true (cons false (cons true (u w (encLT left blank)))), encB bl k, .C⟩ (V 2 ps') := by
  cases bl with
  | nil =>
    refine ⟨_, rfl, ?_⟩
    obtain ⟨m, hm⟩ := fin (k + 1) (u (w + 1) (encLT left blank))
    refine ⟨m, ?_⟩
    rw [u_add, show k + 1 + (w + 1) = k + w + 2 by omega] at hm
    exact hm
  | cons v bl =>
    refine ⟨_, rfl, ?_⟩
    have h1 : Reach ⟨cons true (u (w + 1) (encLT left blank)), encB (v :: bl) k, .C⟩
        ⟨cons true (cons true (u v (u (w + 1) (encLT left blank)))), encB bl k, .D⟩ :=
      ⟨v * 2, pass v _ (encB bl k)⟩
    refine reach_trans h1 ?_
    have h := passes k bl (cons true (u v (u (w + 1) (encLT left blank)))) (fun p hp => hbl p (by simpa using hp))
    have e : u v (u (w + 1) (encLT left blank)) = u (v + w + 1) (encLT left blank) := by rw [u_add]; rfl
    rw [e] at h ⊢
    unfold V
    show Reach _ ⟨u 2 (cons false (u (k + 1) (encLT (bl.reverse.map (fun b => (true, b)) ++ (true, v + w + 1) :: left) blank))),
      blank, .A⟩
    rw [encLT_append]
    exact h

/-- D on a separator 0 with an empty counter beyond: B, C and D turn the head. -/
theorem pull (L R : Tape) :
    Reach ⟨cons false (cons false L), cons false R, .D⟩ ⟨cons true (cons false (cons true L)), R, .C⟩ := ⟨4, rfl⟩

/-- E on the blank left of the list. -/
theorem pull_front (R : Tape) :
    Reach ⟨blank, cons false R, .E⟩ ⟨cons true (cons false (cons true blank)), cons false R, .C⟩ := ⟨5, rfl⟩

/-- E on a separator 1, then an empty counter, then a separator 1: F reads a 1. -/
theorem stop (L R : Tape) : TM.Halts trans ⟨cons true L, cons true R, .E⟩ := ⟨1, _, rfl, rfl⟩

/-! ## One visit -/

/-- What an outcome says about the machine started from `c`. -/
def Sem (c : Config) : Out → Prop
  | .go k ps => 1 ≤ k ∧ Reach c (V k ps)
  | .halt => TM.Halts trans c
  | .stuck => False

theorem halts_of_reach {c c' : Config} (h : Reach c c') (h' : TM.Halts trans c') : TM.Halts trans c := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, d, hm, hd⟩ := h'
  exact ⟨n + 1 + m, d, steps_seq trans hn hm, hd⟩

theorem Sem.pre {c c' : Config} (h : Reach c c') : ∀ {o : Out}, Sem c' o → Sem c o
  | .go _ _, h' => ⟨h'.1, reach_trans h h'.2⟩
  | .halt, h' => halts_of_reach h h'
  | .stuck, h' => h'

theorem rebuild_sem (k : Nat) (bl : List Nat) (w : Nat) (left : List (Bool × Nat)) (hbl : ∀ p ∈ bl.drop 1, 1 ≤ p)
    {c : Config} (h : Reach c ⟨cons true (cons false (cons true (u w (encLT left blank)))), encB bl k, .C⟩) :
    Sem c (rebuild k bl w left) := by
  obtain ⟨ps', e, hr⟩ := rebuild_ok k bl w left hbl
  rw [e]
  exact ⟨by omega, reach_trans h hr⟩

/-- An empty crossed counter never has a separator 1 on its left. -/
def Free (bl : List Nat) (ps : List (Bool × Nat)) : Prop := bl.head? = some 0 → ∀ c r, ps ≠ (true, c) :: r

theorem lose_sem (k : Nat) (bl : List Nat) (c : Nat) (rest : List (Bool × Nat)) (hbl : ∀ p ∈ bl.drop 1, 1 ≤ p)
    (hf : Free bl ((true, c) :: rest)) (hv : ¬ bl.headD k % 2 = 1) :
    Sem (P k bl ((true, c) :: rest)) (lose k bl c rest) := by
  cases bl with
  | nil =>
    refine ⟨by omega, scan_turns k [] true c rest (k + 2, (false, c) :: rest) hbl (by simp) ?_⟩
    have hv' : ¬ k % 2 = 1 := hv
    simp [scan, hv']
  | cons v bl =>
    have hv' : ¬ v % 2 = 1 := hv
    have h0 : v ≠ 0 := by
      rintro rfl
      exact hf rfl c rest rfl
    simp only [lose, h0, ↓reduceIte]
    refine ⟨by omega, scan_turns k (v :: bl) true c rest (k + 3, back bl ++ (false, v - 1) :: (false, c) :: rest) hbl
      (by simp) ?_⟩
    simp [scan, hv', h0]

theorem lower_sem (k : Nat) (bl : List Nat) (c : Nat) (rest : List (Bool × Nat)) (hbl : ∀ p ∈ bl.drop 1, 1 ≤ p)
    (hn : NF ((false, c) :: rest)) (hv : ¬ bl.headD k % 2 = 1) :
    Sem (P k bl ((false, c) :: rest)) (lower k bl c rest) := by
  have hp := par_even hv
  cases c with
  | succ c =>
    refine ⟨by omega, scan_turns k bl false (c + 1) rest (k + 3, back bl ++ (false, c) :: rest) hbl
      (fun h => hv h.1) ?_⟩
    unfold scan
    simp only [hv, ↓reduceIte, Bool.false_eq_true, Nat.add_sub_cancel, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false]
  | zero =>
    obtain ⟨d, r, rfl⟩ := hn.1 rfl rfl
    cases d with
    | succ x =>
      refine rebuild_sem k bl 0 ((true, x) :: r) hbl ?_
      show Reach ⟨_, _, par (bl.headD k)⟩ _
      rw [hp]
      exact pull (cons true (u x (encLT r blank))) (encB bl k)
    | zero =>
      obtain ⟨w, r', rfl⟩ := hn.2.1 rfl rfl
      refine rebuild_sem k bl w r' hbl ?_
      show Reach ⟨_, _, par (bl.headD k)⟩ _
      rw [hp]
      exact pull (u w (encLT r' blank)) (encB bl k)

theorem drop_join (bl : List Nat) (d : Nat) : (joinB bl d).drop 1 = bl.drop 1 := by cases bl <;> rfl

theorem free_join (bl : List Nat) (d : Nat) (ps : List (Bool × Nat)) : Free (joinB bl d) ps := by
  intro h
  cases bl with
  | nil => simp [joinB] at h
  | cons v bl => simp [joinB] at h

/-- **The carry, for every list.** -/
theorem carry_sem : ∀ (ps : List (Bool × Nat)) (k : Nat) (bl : List Nat), (∀ p ∈ bl.drop 1, 1 ≤ p) → NF ps →
    Free bl ps → Sem (P k bl ps) (carry k bl ps)
  | [], k, bl, hbl, _, _ => by
    unfold carry
    by_cases hv : bl.headD k % 2 = 1
    · rw [ite_eq_left hv]
      refine rebuild_sem k (0 :: bl) 0 [] ?_ ?_
      · intro p hp
        cases bl with
        | nil => simp at hp
        | cons v bl' =>
          simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons] at hp
          rcases hp with rfl | hp
          · simp [List.headD] at hv; omega
          · exact hbl p (by simpa using hp)
      · show Reach ⟨_, _, par (bl.headD k)⟩ _
        rw [par_odd hv]
        exact pull_front (encB bl k)
    · rw [ite_eq_right hv]
      refine rebuild_sem k bl 0 [] hbl ?_
      show Reach ⟨_, _, par (bl.headD k)⟩ _
      rw [par_even hv]
      have h := pull blank (encB bl k)
      rw [cons_false_blank, cons_false_blank] at h
      exact h
  | (false, c) :: rest, k, bl, hbl, hn, _ => by
    unfold carry
    by_cases hv : bl.headD k % 2 = 1
    · rw [ite_eq_left hv]
      refine Sem.pre ?_ (carry_sem rest k (c :: bl) ?_ hn.2 ?_)
      · obtain ⟨s, L, h1, h2⟩ := P_split rest
        rw [h2]
        show Reach ⟨u c (encLT rest blank), _, par (bl.headD k)⟩ _
        rw [par_odd hv, h1]
        exact cross c s L (encB bl k)
      · intro p hp
        cases bl with
        | nil => simp at hp
        | cons v bl' =>
          simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons] at hp
          rcases hp with rfl | hp
          · simp [List.headD] at hv; omega
          · exact hbl p (by simpa using hp)
      · intro h0 c' r' e
        have hc : c = 0 := by simpa using h0
        obtain ⟨d, r, e2⟩ := hn.1 rfl hc
        rw [e2] at e
        simp at e
    · rw [ite_eq_right hv]
      exact lower_sem k bl c rest hbl hn hv
  | (true, c + 1) :: rest, k, bl, hbl, _, hf => by
    unfold carry
    by_cases hv : bl.headD k % 2 = 1
    · rw [ite_eq_left hv]
      refine ⟨by omega, scan_turns k bl true (c + 1) rest (k + 3, back bl ++ (false, c) :: rest) hbl (by simp) ?_⟩
      unfold scan
      simp only [hv, ↓reduceIte, Nat.add_sub_cancel, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false]
    · rw [ite_eq_right hv]
      exact lose_sem k bl (c + 1) rest hbl hf hv
  | [(true, 0)], k, bl, hbl, _, hf => by
    unfold carry
    by_cases hv : bl.headD k % 2 = 1
    · rw [ite_eq_left hv]
      have h := join_P k bl 0 [] hv
      have hp : par ((joinB bl 0).headD (joinK k bl 0)) = .D := by rw [join_par k bl 0 hv]; rfl
      refine rebuild_sem _ _ 0 [] (by rw [drop_join]; exact hbl) (reach_trans (b := P (joinK k bl 0) (joinB bl 0) []) ?_ ?_)
      · show Reach ⟨blank, cons true _, par (bl.headD k)⟩ _
        rw [par_odd hv]
        have e : cons false (u 0 (encLT [] blank)) = blank := cons_false_blank
        rw [e] at h
        exact h
      · show Reach ⟨blank, _, par _⟩ _
        rw [hp]
        have h := pull blank (encB (joinB bl 0) (joinK k bl 0))
        rw [cons_false_blank, cons_false_blank] at h
        exact h
    · rw [ite_eq_right hv]
      exact lose_sem k bl 0 [] hbl hf hv
  | (true, 0) :: (false, d) :: r, k, bl, hbl, hn, hf => by
    unfold carry
    by_cases hv : bl.headD k % 2 = 1
    · rw [ite_eq_left hv]
      refine Sem.pre ?_ (carry_sem r (joinK k bl d) (joinB bl d) (by rw [drop_join]; exact hbl) hn.2.2 (free_join bl d r))
      show Reach ⟨_, _, par (bl.headD k)⟩ _
      rw [par_odd hv]
      exact join_P k bl d r hv
    · rw [ite_eq_right hv]
      exact lose_sem k bl 0 _ hbl hf hv
  | (true, 0) :: (true, d) :: r, k, bl, hbl, _, hf => by
    unfold carry
    by_cases hv : bl.headD k % 2 = 1
    · rw [ite_eq_left hv]
      show TM.Halts trans ⟨_, _, par (bl.headD k)⟩
      rw [par_odd hv]
      exact stop _ _
    · rw [ite_eq_right hv]
      exact lose_sem k bl 0 _ hbl hf hv

/-! ## The normal form -/

theorem red_spec : ∀ (ps : List (Bool × Nat)) (c : Nat),
    c ≤ (red c ps).1 ∧ NF (red c ps).2 ∧ u (red c ps).1 (encLT (red c ps).2 blank) = u c (encLT ps blank)
  | [], c => ⟨Nat.le_refl _, trivial, rfl⟩
  | (s, d) :: ps, c => by
    obtain ⟨_, h2, h3⟩ := red_spec ps d
    unfold red
    generalize red d ps = q at h2 h3
    obtain ⟨d', ps'⟩ := q
    simp only at h2 h3
    have tape : u c (encLT ((s, d') :: ps') blank) = u c (encLT ((s, d) :: ps) blank) := by
      show u c (cons s (u d' (encLT ps' blank))) = u c (cons s (u d (encLT ps blank)))
      rw [h3]
    have keep : ∀ (hn : s = false → d' = 0 → ∃ a r, ps' = (false, a) :: r), c ≤ c ∧ NF ((s, d') :: ps') ∧
        u c (encLT ((s, d') :: ps') blank) = u c (encLT ((s, d) :: ps) blank) :=
      fun hn => ⟨Nat.le_refl _, ⟨hn, h2⟩, tape⟩
    cases s with
    | true => exact keep (fun h => by cases h)
    | false =>
      cases d' with
      | succ d' => exact keep (fun _ h => by cases h)
      | zero =>
        cases ps' with
        | nil =>
          refine ⟨Nat.le_refl _, trivial, ?_⟩
          rw [← tape]
          show u c blank = u c (cons false blank)
          rw [cons_false_blank]
        | cons p r =>
          obtain ⟨t, a⟩ := p
          cases t with
          | false => exact keep (fun _ _ => ⟨a, r, rfl⟩)
          | true =>
            refine ⟨by show c ≤ c + a + 1; omega, h2.2, ?_⟩
            rw [← tape]
            show u (c + a + 1) (encLT r blank) = u c (u 1 (u a (encLT r blank)))
            rw [u_add, u_add]; congr 1; omega

theorem start_P (k : Nat) (hk : 1 ≤ k) (ps : List (Bool × Nat)) : Reach (V k ps) (P k [] ps) := by
  obtain ⟨s, L, h1, h2⟩ := P_split ps
  unfold V
  rw [h1, h2]
  exact start k hk s L

/-- What one `visit` says about the machine. -/
def Good (c : Config) : Out → Prop
  | .go k ps => 1 ≤ k ∧ NF ps ∧ Reach c (V k ps)
  | .halt => TM.Halts trans c
  | .stuck => False

/-- **One visit is one step of the map**, for every list in normal form. -/
theorem visit_ok (k : Nat) (hk : 1 ≤ k) (ps : List (Bool × Nat)) (hn : NF ps) : Good (V k ps) (visit k ps) := by
  have h := Sem.pre (start_P k hk ps) (carry_sem ps k [] (by simp) hn (by intro h; simp at h))
  unfold visit
  cases hc : carry k [] ps with
  | go k' ps' =>
    rw [hc] at h
    obtain ⟨h1, h2, h3⟩ := red_spec ps' k'
    refine ⟨Nat.le_trans h.1 h1, h2, ?_⟩
    have e : V (red k' ps').1 (red k' ps').2 = V k' ps' := by unfold V; rw [h3]
    rw [e]
    exact h.2
  | halt => rw [hc] at h; exact h
  | stuck => rw [hc] at h; exact h

/-! ## The whole run -/

theorem steps_after {a n : Nat} {c c' : Config} (h : steps a c = some c') : steps (a + n) c = steps n c' := by
  show TM.steps trans (a + n) c = _
  replace h : TM.steps trans a c = some c' := h
  induction a generalizing c with
  | zero => simp at h; subst h; rw [Nat.zero_add]
  | succ a ih =>
    rw [show a + 1 + n = a + n + 1 by omega]
    cases hs : TM.step trans c with
    | none => simp [TM.steps, hs] at h
    | some d =>
      rw [steps_succ_of_step trans a hs] at h
      rw [steps_succ_of_step trans (a + n) hs]
      exact ih h

theorem halts_of_orbit : ∀ (n k : Nat) (ps : List (Bool × Nat)), 1 ≤ k → NF ps → orbit n (.go k ps) = .halt →
    TM.Halts trans (V k ps)
  | 0, _, _, _, _, h => by simp [orbit] at h
  | n + 1, k, ps, hk, hn, h => by
    have hg := visit_ok k hk ps hn
    have h' : orbit n (visit k ps) = .halt := h
    cases hv : visit k ps with
    | go k' ps' =>
      rw [hv] at hg h'
      exact halts_of_reach hg.2.2 (halts_of_orbit n k' ps' hg.1 hg.2.1 h')
    | halt => rw [hv] at hg; exact hg
    | stuck => rw [hv] at hg; exact hg.elim

theorem orbit_of_halts (n : Nat) : ∀ (k : Nat) (ps : List (Bool × Nat)), 1 ≤ k → NF ps →
    (∃ c, steps n (V k ps) = some c ∧ step c = none) → ∃ m, orbit m (.go k ps) = .halt := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro k ps hk hn ⟨c, hc, hs⟩
    have hg := visit_ok k hk ps hn
    cases hv : visit k ps with
    | go k' ps' =>
      rw [hv] at hg
      obtain ⟨h1, h2, j, hj⟩ := hg
      by_cases hle : j + 1 ≤ n
      · have hrest : steps (n - (j + 1)) (V k' ps') = some c := by
          rw [← steps_after hj, show j + 1 + (n - (j + 1)) = n by omega]; exact hc
        obtain ⟨m, hm⟩ := ih (n - (j + 1)) (by omega) k' ps' h1 h2 ⟨c, hrest, hs⟩
        refine ⟨m + 1, ?_⟩
        show orbit m (visit k ps) = .halt
        rw [hv]; exact hm
      · have h3 := steps_halt trans hc hs (j - n)
        rw [show n + (j - n + 1) = j + 1 by omega] at h3
        rw [show TM.steps trans (j + 1) (V k ps) = some (V k' ps') from hj] at h3
        cases h3
    | halt => exact ⟨1, hv⟩
    | stuck => rw [hv] at hg; exact hg.elim

/-- **The machine halts from a list exactly when the map reaches `halt`.** -/
theorem halts_iff (k : Nat) (ps : List (Bool × Nat)) (hk : 1 ≤ k) (hn : NF ps) :
    TM.Halts trans (V k ps) ↔ ∃ n, orbit n (.go k ps) = .halt :=
  ⟨fun ⟨n, c, h1, h2⟩ => orbit_of_halts n k ps hk hn ⟨c, h1, h2⟩, fun ⟨n, h⟩ => halts_of_orbit n k ps hk hn h⟩

end H16609
