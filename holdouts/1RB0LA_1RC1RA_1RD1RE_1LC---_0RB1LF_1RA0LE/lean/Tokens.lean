/-
  Token machine of 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE (abstract level; the link to the Turing machine is
  checked by simulation, `python3 py/charge_life.py check 3e8`, not proved here).

  A configuration: kind D (state D reading 0) or S (C reading a 1 after a right move); L = closed blocks of 1s,
  nearest first (single-0 separators; missing blocks count as 0); c = open block left of the head; g = head gap
  (none = blank to the right); R = chains (k, z): k ones at step 2 then z zeros (none = blank end), nearest first.
-/
namespace Tok

structure Cfg where
  isD : Bool
  L : List Nat
  c : Nat
  g : Option Nat
  R : List (Nat × Option Nat)
deriving Repr, DecidableEq

inductive Res where
  | ok (y : Cfg)
  | halt
deriving Repr

def hd0 : List Nat → Nat
  | [] => 0
  | b :: _ => b
def tl0 : List Nat → List Nat
  | [] => []
  | _ :: l => l

/-- push a chain of k ones followed by g-1 zeros (g = head gap, none = blank). -/
def push (R : List (Nat × Option Nat)) (k : Nat) : Option Nat → List (Nat × Option Nat)
  | none => (k, none) :: R
  | some g =>
    if g = 2 then
      match R with
      | (k2, z2) :: r => (k + k2, z2) :: r
      | [] => [(k, some 1)]
    else (k, some (g - 1)) :: R

def step (x : Cfg) : Res :=
  if x.isD then
    if x.c % 2 = 1 then .ok ⟨false, x.L, 1, some 0, push x.R ((x.c + 1) / 2) x.g⟩
    else
      let b2 := hd0 x.L
      let b3 := hd0 (tl0 x.L)
      .ok ⟨true, tl0 (tl0 x.L), b3 + 3, some (b2 + 1), push x.R (x.c / 2) x.g⟩
  else
    match x.R with
    | [] => .halt
    | (k, none) :: _ => .ok ⟨true, (x.c + 1) :: x.L, 2 * k, none, []⟩
    | (k, some z) :: rest =>
      if z = 2 then .ok ⟨false, (x.c + 1) :: x.L, 2 * k - 1, some 0, rest⟩
      else if z = 1 ∨ z = 3 then .halt
      else if 4 ≤ z then .ok ⟨true, (x.c + 1) :: x.L, 2 * k, some (z - 3), rest⟩
      else -- z = 0: a defect `11`
        match rest with
        | [] => .halt
        | (k2, z2) :: rest2 =>
          if k = 1 then
            .ok ⟨true, tl0 (tl0 x.L), hd0 (tl0 x.L) + 3, some (hd0 x.L + 1),
                 (k2 + (x.c - 1) / 2, z2) :: rest2⟩
          else if 2 ≤ k2 then .ok ⟨true, x.L, x.c + 4, some (2 * k - 3), (k2 - 1, z2) :: rest2⟩
          else match z2 with
            | none => .ok ⟨true, x.L, x.c + 4, none, []⟩
            | some z2 => .ok ⟨true, x.L, x.c + 4, some (2 * k - 2 + z2), rest2⟩

/-- The one dangerous shape: S at a defect whose next chain is a lone 1 followed by a finite gap. -/
def Danger (x : Cfg) : Prop :=
  x.isD = false ∧ ∃ k z2 rest, 2 ≤ k ∧ x.R = (k, some 0) :: (1, some z2) :: rest

/-- Right side: every gap even, every chain nonempty, only the last chain is open (blank after it). -/
def GoodR : List (Nat × Option Nat) → Prop
  | [] => True
  | [(k, none)] => 1 ≤ k
  | (_, none) :: _ :: _ => False
  | (k, some z) :: r => 1 ≤ k ∧ z % 2 = 0 ∧ r ≠ [] ∧ GoodR r

/-- The parity law at token level. -/
def Good (x : Cfg) : Prop :=
  (∀ b ∈ x.L, b % 2 = 0) ∧ GoodR x.R ∧
  (if x.isD then 2 ≤ x.c ∧ ((x.g = none ∧ x.R = []) ∨ (∃ g, x.g = some g ∧ g % 2 = 1 ∧ x.R ≠ []))
   else x.c % 2 = 1 ∧ x.R ≠ [])

theorem hd0_even {L : List Nat} (h : ∀ b ∈ L, b % 2 = 0) : hd0 L % 2 = 0 := by
  cases L with
  | nil => rfl
  | cons b l => exact h b (List.mem_cons_self ..)

theorem tl0_even {L : List Nat} (h : ∀ b ∈ L, b % 2 = 0) : ∀ b ∈ tl0 L, b % 2 = 0 := by
  cases L with
  | nil => intro b hb; cases hb
  | cons b l => intro x hx; exact h x (List.mem_cons_of_mem _ hx)

theorem goodR_cons {k : Nat} {z : Nat} {r : List (Nat × Option Nat)} :
    GoodR ((k, some z) :: r) ↔ (1 ≤ k ∧ z % 2 = 0 ∧ r ≠ [] ∧ GoodR r) := by
  simp [GoodR]

theorem good_D {L : List Nat} {c g : Nat} {R : List (Nat × Option Nat)} (hL : ∀ b ∈ L, b % 2 = 0)
    (hR : GoodR R) (hc : 2 ≤ c) (hg : g % 2 = 1) (hne : R ≠ []) : Good ⟨true, L, c, some g, R⟩ :=
  ⟨hL, hR, by simp only [ite_true]; exact ⟨hc, Or.inr ⟨g, rfl, hg, hne⟩⟩⟩

theorem good_Dend {L : List Nat} {c : Nat} (hL : ∀ b ∈ L, b % 2 = 0) (hc : 2 ≤ c) :
    Good ⟨true, L, c, none, []⟩ :=
  ⟨hL, by simp [GoodR], by simp; omega⟩

theorem good_S {L : List Nat} {c g : Nat} {R : List (Nat × Option Nat)} (hL : ∀ b ∈ L, b % 2 = 0)
    (hR : GoodR R) (hc : c % 2 = 1) (hne : R ≠ []) : Good ⟨false, L, c, some g, R⟩ :=
  ⟨hL, hR, by simp only [Bool.false_eq_true, ite_false]; exact ⟨hc, hne⟩⟩

/-- Pushing a chain keeps the right side good when the head gap is odd. -/
theorem push_good {R : List (Nat × Option Nat)} {k g : Nat} (hk : 1 ≤ k) (hg : g % 2 = 1)
    (hR : GoodR R) (hne : R ≠ []) : GoodR (push R k (some g)) ∧ push R k (some g) ≠ [] := by
  have h2 : g ≠ 2 := by omega
  simp only [push, h2, ite_false]
  refine ⟨?_, by simp⟩
  rw [goodR_cons]; exact ⟨hk, by omega, hne, hR⟩

/-- **Parity step.** One token step from a configuration obeying the parity law either obeys it again or starts
    from the dangerous shape (a defect followed by a lone 1 and a finite gap). -/
theorem good_step (x y : Cfg) (hx : Good x) (hs : step x = .ok y) : Good y ∨ Danger x := by
  obtain ⟨hL, hR, hh⟩ := hx
  cases hD : x.isD with
  | true =>
    simp only [hD, ite_true] at hh
    obtain ⟨hc, hg⟩ := hh
    simp only [step, hD, ite_true] at hs
    by_cases hco : x.c % 2 = 1
    · simp only [hco, ite_true] at hs
      cases hs
      left
      rcases hg with ⟨hgn, hRn⟩ | ⟨g, hgs, hgo, hne⟩
      · rw [hgn, hRn]
        exact good_S hL (by simp [push, GoodR]; omega) rfl (by simp [push])
      · rw [hgs]
        have hp := push_good (k := (x.c + 1) / 2) (by omega) hgo hR hne
        exact good_S hL hp.1 rfl hp.2
    · simp only [hco, ite_false] at hs
      cases hs
      left
      have h2 := hd0_even hL
      rcases hg with ⟨hgn, hRn⟩ | ⟨g, hgs, hgo, hne⟩
      · rw [hgn, hRn]
        exact good_D (tl0_even (tl0_even hL)) (by simp [push, GoodR]; omega) (by omega) (by omega)
          (by simp [push])
      · rw [hgs]
        have hp := push_good (k := x.c / 2) (by omega) hgo hR hne
        exact good_D (tl0_even (tl0_even hL)) hp.1 (by omega) (by omega) hp.2
  | false =>
    simp only [hD, Bool.false_eq_true, ite_false] at hh
    obtain ⟨hc, hne⟩ := hh
    simp only [step, hD, Bool.false_eq_true, ite_false] at hs
    have hLc : ∀ b ∈ (x.c + 1) :: x.L, b % 2 = 0 := by
      intro b hb
      simp at hb
      rcases hb with hb | hb
      · omega
      · exact hL b hb
    match hRx : x.R, hR, hne, hs with
    | [], _, hne, _ => exact absurd rfl hne
    | (k, none) :: r, hR, _, hs =>
      cases r with
      | cons _ _ => simp [GoodR] at hR
      | nil =>
        simp only at hs
        cases hs
        left
        simp [GoodR] at hR
        exact good_Dend hLc (by omega)
    | (k, some z) :: rest, hR, _, hs =>
      rw [goodR_cons] at hR
      obtain ⟨hk, hz, hrne, hr⟩ := hR
      simp only at hs
      by_cases h2 : z = 2
      · simp only [h2, ite_true] at hs
        cases hs
        left
        exact good_S hLc hr (by omega) hrne
      · simp only [h2, ite_false] at hs
        have h13 : ¬ (z = 1 ∨ z = 3) := by omega
        simp only [h13, ite_false] at hs
        by_cases h4 : 4 ≤ z
        · simp only [h4, ite_true] at hs
          cases hs
          left
          exact good_D hLc hr (by omega) (by omega) hrne
        · simp only [h4, ite_false] at hs
          have hz0 : z = 0 := by omega
          match hrest : rest, hr, hrne, hs with
          | [], _, hrne, _ => exact absurd rfl hrne
          | (k2, z2) :: rest2, hr, _, hs =>
            have hL2 := tl0_even (tl0_even hL)
            have hb2 := hd0_even hL
            have hR2 : ∀ k', 1 ≤ k' → GoodR ((k', z2) :: rest2) := by
              intro k' hk'
              cases z2 with
              | none =>
                cases rest2 with
                | nil => simp [GoodR]; omega
                | cons _ _ => simp [GoodR] at hr
              | some z2 =>
                rw [goodR_cons] at hr ⊢
                obtain ⟨_, b, c, d⟩ := hr
                exact ⟨hk', b, c, d⟩
            have hk2 : 1 ≤ k2 := by
              cases z2 with
              | none =>
                cases rest2 with
                | nil => simp [GoodR] at hr; omega
                | cons _ _ => simp [GoodR] at hr
              | some z2 => rw [goodR_cons] at hr; omega
            by_cases hk1 : k = 1
            · simp only [hk1, ite_true] at hs
              cases hs
              left
              exact good_D hL2 (hR2 _ (by omega)) (by omega) (by omega) (by simp)
            · simp only [hk1, ite_false] at hs
              by_cases hk2' : 2 ≤ k2
              · simp only [hk2', ite_true] at hs
                cases hs
                left
                exact good_D hL (hR2 _ (by omega)) (by omega) (by omega) (by simp)
              · simp only [hk2', ite_false] at hs
                cases z2 with
                | none =>
                  simp only at hs
                  cases hs
                  left
                  exact good_Dend hL (by omega)
                | some z2 =>
                  right
                  refine ⟨hD, k, z2, rest2, by omega, ?_⟩
                  rw [hRx, hz0, show k2 = 1 by omega]

/-- From a configuration obeying the parity law the machine does not halt at the next token step. -/
theorem good_no_halt (x : Cfg) (hx : Good x) : step x ≠ .halt := by
  obtain ⟨hL, hR, hh⟩ := hx
  intro hs
  cases hD : x.isD with
  | true =>
    simp only [step, hD, ite_true] at hs
    split at hs <;> cases hs
  | false =>
    simp only [hD, Bool.false_eq_true, ite_false] at hh
    obtain ⟨hc, hne⟩ := hh
    simp only [step, hD, Bool.false_eq_true, ite_false] at hs
    match hRx : x.R, hR, hne, hs with
    | [], _, hne, _ => exact hne rfl
    | (k, none) :: _, _, _, hs => simp at hs
    | (k, some z) :: rest, hR, _, hs =>
      rw [goodR_cons] at hR
      obtain ⟨hk, hz, hrne, hr⟩ := hR
      simp only at hs
      by_cases h2 : z = 2
      · simp [h2] at hs
      · have h13 : ¬ (z = 1 ∨ z = 3) := by omega
        simp only [h2, h13, ite_false] at hs
        by_cases h4 : 4 ≤ z
        · simp [h4] at hs
        · simp only [h4, ite_false] at hs
          match rest, hrne, hs with
          | [], hrne, _ => exact hrne rfl
          | (k2, z2) :: rest2, _, hs =>
            simp only at hs
            split at hs
            · cases hs
            · split at hs
              · cases hs
              · cases z2 <;> simp at hs

/-! ## The charge table

A *charge* is the mod-4 irregularity of a token: a block `b ≡ 0 (mod 4)`, a chain of even length, a gap
`z ≡ 0 (mod 4)` (a defect `z = 0` included), an open block `c ≡ 3 or 0 (mod 4)` at D (`≡ 3` at S), a head gap
`g ≡ 1 (mod 4)`. Each rule hands the charge of one input token to one output token; these lemmas are the entries
of the table (README, "The charge life cycle"). Missing left blocks count as 0, which is charged: the left end is
the only source. -/

/-- D, c odd: the open block becomes the pushed chain. -/
theorem ch_Dodd (c : Nat) (h : c % 2 = 1) : (c + 1) / 2 % 2 = 0 ↔ c % 4 = 3 := by omega
/-- D, c even: the open block becomes the pushed chain. -/
theorem ch_Deven (c : Nat) (h : c % 2 = 0) : c / 2 % 2 = 0 ↔ c % 4 = 0 := by omega
/-- D: the head gap becomes the pushed gap. -/
theorem ch_push (g : Nat) (h : g % 2 = 1) : (g - 1) % 4 = 0 ↔ g % 4 = 1 := by omega
/-- D, c even (and S at a k = 1 defect): the second block popped becomes the open block. -/
theorem ch_b3 (b : Nat) (h : b % 2 = 0) : (b + 3) % 4 = 3 ↔ b % 4 = 0 := by omega
/-- D, c even (and S at a k = 1 defect): the first block popped becomes the head gap. -/
theorem ch_b2 (b : Nat) : (b + 1) % 4 = 1 ↔ b % 4 = 0 := by omega
/-- S (z = 2, z ≥ 4 or blank): the open block is closed. -/
theorem ch_close (c : Nat) (h : c % 2 = 1) : (c + 1) % 4 = 0 ↔ c % 4 = 3 := by omega
/-- S, z = 2: the chain becomes the open block of the next S. -/
theorem ch_S2 (k : Nat) (h : 1 ≤ k) : (2 * k - 1) % 4 = 3 ↔ k % 2 = 0 := by omega
/-- S, z ≥ 4 or blank: the chain becomes the open block at D. -/
theorem ch_Sgap (k : Nat) : (2 * k) % 4 = 0 ↔ k % 2 = 0 := by omega
/-- S, z ≥ 4: the gap becomes the head gap (a 4-gap gives g = 1, which is pushed as a defect). -/
theorem ch_Sgap_g (z : Nat) (h : z % 2 = 0) (h4 : 4 ≤ z) : (z - 3) % 4 = 1 ↔ z % 4 = 0 := by omega
/-- S at a defect (k ≥ 2): the defect's chain becomes the head gap. -/
theorem ch_Sdef_g (k : Nat) (h : 2 ≤ k) : (2 * k - 3) % 4 = 1 ↔ k % 2 = 0 := by omega
/-- S at a defect (k ≥ 2): the open block keeps its class. -/
theorem ch_Sdef_c (c : Nat) : (c + 4) % 4 = c % 4 := by omega
/-- S at a defect (k ≥ 2, next chain k2 ≥ 2): the defect's own charge flips the next chain; two charges
    (defect and even chain) annihilate, one moves on. -/
theorem ch_Sdef_next (k2 : Nat) (h : 2 ≤ k2) : (k2 - 1) % 2 = 0 ↔ k2 % 2 = 1 := by omega
/-- S at a k = 1 defect: the next chain absorbs the open block; the defect's charge disappears. -/
theorem ch_Sdef1 (k2 c : Nat) (hc : c % 2 = 1) :
    (k2 + (c - 1) / 2) % 2 = 0 ↔ (k2 % 2 = 0 ↔ c % 4 = 1) := by omega

end Tok
