import Machine
import ReChain
import Break
import Ovf

/-!
# 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---: a long top run gives the cascade room

`Ovf.lean`'s theorem `ovf` holds whenever `casc` returns a result. This file shows when it does: **for every chain
of Q0 rows (digits `1000`/`1010`, blocks `110`) in front of a top run of `k ≥ 4·(number of blocks) + 2` digits 1**
(`casc_room`). The re-typed chain's room starts at `2^k − 1` (the top run's zeros) and each block costs at most a
factor 16 of it (a third for its own re-typed multiplier, a third for the digit it may turn into one). Kernel only.
-/

set_option linter.unusedSimpArgs false

namespace H122751

open TM

/-! ## Rows: what `upd` keeps, and adding calls in two parts -/

theorem bool_mod (x : Nat) : ((x % 2 == 1) : Bool).toNat = x % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem treg_upd_ty (x : TReg) (n : Nat) : (x.upd n).ty = x.ty := by cases x <;> rfl
theorem treg_upd_nx (x : TReg) (n : Nat) : (x.upd n).nx = x.nx := by cases x <;> rfl

theorem treg_add (x : TReg) (a b : Nat) :
    x.carry (a + b) = x.carry a + (x.upd a).carry b ∧ (x.upd a).upd b = x.upd (a + b) := by
  cases x <;> simp only [TReg.carry, TReg.upd, bool_mod] <;> (try refine ⟨?_, ?_⟩) <;>
    first
    | omega
    | rfl
    | trivial
    | (congr 2; omega)

theorem pr_upd_tn (r : PR) (n : Nat) : (r.upd n).ty = r.ty ∧ (r.upd n).nx = r.nx := by
  cases r with
  | r x => exact ⟨treg_upd_ty x n, treg_upd_nx x n⟩
  | j => cases n <;> exact ⟨rfl, rfl⟩

theorem pr_add (r : PR) (a b : Nat) :
    r.carry (a + b) = r.carry a + (r.upd a).carry b ∧ (r.upd a).upd b = r.upd (a + b) := by
  cases r with
  | r x =>
    obtain ⟨h1, h2⟩ := treg_add x a b
    exact ⟨h1, by simp only [PR.upd]; rw [h2]⟩
  | j =>
    cases a with
    | zero => simp [PR.carry, PR.upd]
    | succ a =>
      rw [show a + 1 + b = (a + b) + 1 by omega]
      simp only [PR.carry, PR.upd, TReg.carry, TReg.upd, bool_mod]
      refine ⟨by omega, ?_⟩
      congr 3; omega

theorem pr_carry_mono (r : PR) {c n : Nat} (h : c ≤ n) : r.carry c ≤ r.carry n := by
  have := (pr_add r c (n - c)).1
  rw [show c + (n - c) = n by omega] at this
  omega

/-- The chain takes `n` calls without a carry off its far end. -/
def capOK (rows : List PR) (n : Nat) : Prop := ∃ rs', pabsorb rows n = some rs'

theorem cap_cons (r : PR) (rows : List PR) (n : Nat) : capOK (r :: rows) n ↔ capOK rows (r.carry n) := by
  simp only [capOK, pabsorb, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, rs2, h, _⟩; exact ⟨rs2, h⟩
  · rintro ⟨rs2, h⟩; exact ⟨_, rs2, h, rfl⟩

theorem cap_mono : ∀ (rows : List PR) (n c : Nat), c ≤ n → capOK rows n → capOK rows c := by
  intro rows
  induction rows with
  | nil =>
    intro n c hc h
    obtain ⟨rs', h⟩ := h
    simp only [pabsorb] at h
    by_cases hn : n = 0
    · subst hn; have : c = 0 := by omega
      subst this; exact ⟨[], by simp [pabsorb]⟩
    · simp [hn] at h
  | cons r rows ih =>
    intro n c hc h
    rw [cap_cons] at h ⊢
    exact ih _ _ (pr_carry_mono r hc) h

theorem cap_after : ∀ (rows : List PR) (a b : Nat) (rows2 : List PR), pabsorb rows a = some rows2 →
    capOK rows (a + b) → capOK rows2 b := by
  intro rows
  induction rows with
  | nil =>
    intro a b rows2 h1 h2
    obtain ⟨rs', h2⟩ := h2
    simp only [pabsorb] at h1 h2
    by_cases ha : a = 0
    · subst ha; simp at h1; subst h1
      by_cases hb : b = 0
      · subst hb; exact ⟨[], by simp [pabsorb]⟩
      · simp [hb] at h2
    · simp [ha] at h1
  | cons r rows ih =>
    intro a b rows2 h1 h2
    simp only [pabsorb, Option.map_eq_some_iff] at h1
    obtain ⟨rs2, h1, rfl⟩ := h1
    rw [cap_cons, (pr_add r a b).1] at h2
    rw [cap_cons]
    exact ih _ _ _ h1 h2

/-- The (protocol answered, protocol used) of each region. -/
def tn (rows : List PR) : List (Nat × Nat) := rows.map fun r => (r.ty, r.nx)

theorem pabsorb_tn : ∀ (rows : List PR) (n : Nat) (rows2 : List PR), pabsorb rows n = some rows2 →
    tn rows2 = tn rows := by
  intro rows
  induction rows with
  | nil =>
    intro n rows2 h
    simp only [pabsorb] at h
    by_cases hn : n = 0
    · subst hn; simp at h; subst h; rfl
    · simp [hn] at h
  | cons r rows ih =>
    intro n rows2 h
    simp only [pabsorb, Option.map_eq_some_iff] at h
    obtain ⟨rs2, h1, rfl⟩ := h
    have := ih _ _ h1
    simp only [tn, List.map_cons] at this ⊢
    rw [this, (pr_upd_tn r n).1, (pr_upd_tn r n).2]

def pwfbTN : List (Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | p :: q :: rs => q.1 == p.2 && pwfbTN (q :: rs)

theorem pwfb_tn : ∀ rows : List PR, pwfb rows = pwfbTN (tn rows)
  | [] => rfl
  | [_] => rfl
  | r :: r2 :: rs => by
    simp only [pwfb, pwfbTN, tn, List.map_cons]
    rw [pwfb_tn (r2 :: rs)]; rfl

theorem headIs_tn (t : Nat) : ∀ rows : List PR, headIs t rows = (match tn rows with
    | [] => true
    | p :: _ => p.1 == t)
  | [] => rfl
  | _ :: _ => rfl

theorem pabsorb_fit (rows rows2 : List PR) (n t : Nat) (h : pabsorb rows n = some rows2) :
    pwfb rows2 = pwfb rows ∧ headIs t rows2 = headIs t rows := by
  have := pabsorb_tn rows n rows2 h
  rw [pwfb_tn, pwfb_tn rows, headIs_tn, headIs_tn t rows, this]
  exact ⟨rfl, rfl⟩

/-! ## The cascade has room -/

theorem fit_cons (r : PR) (rows : List PR) (t : Nat) (hp : pwfb rows = true) (hh : headIs t rows = true)
    (hn : r.nx = t) : pwfb (r :: rows) = true := by
  cases rows with
  | nil => rfl
  | cons r2 rest =>
    simp only [headIs, beq_iff_eq] at hh
    simp only [pwfb, Bool.and_eq_true, beq_iff_eq]
    exact ⟨hh.trans hn.symm, hp⟩

theorem okD (rows : List PR) : okOut (.brk .D rows) = true ↔ pwfb rows = true ∧ headIs 3 rows = true := by
  simp [okOut]
theorem okF (rows : List PR) : okOut (.brk .F rows) = true ↔ pwfb rows = true ∧ headIs 2 rows = true := by
  simp [okOut]
theorem okC (rows : List PR) : okOut (.brk .C rows) = true ↔ pwfb rows = true ∧ headIs 2 rows = true := by
  simp [okOut]
theorem okA (rows : List PR) : okOut (.abs rows) = true ↔ pwfb rows = true ∧ headIs 0 rows = true := by
  simp [okOut]

/-- What the cascade keeps after a suffix of the chain: the re-typed chain fits, has room `2^e − 1` (`2^(e+2) − 1`
right after a block broke with F or C, which the next region spends), and a D-break leaves a digit `0010`/`1010`
or the multiplier `1010` in front. -/
def Inv : Res → Nat → Prop
  | .brk .D rows, e => okOut (.brk .D rows) = true ∧ capOK rows (2 ^ e - 1) ∧
      ((∃ b rest, rows = .r (.t6 b) :: rest) ∨ (∃ rest, rows = .r .t7 :: rest))
  | .brk .F rows, e => okOut (.brk .F rows) = true ∧ capOK rows (2 ^ (e + 2) - 1)
  | .brk .C rows, e => okOut (.brk .C rows) = true ∧ capOK rows (2 ^ (e + 2) - 1)
  | .abs rows, e => okOut (.abs rows) = true ∧ capOK rows (2 ^ e - 1)
  | _, _ => False

theorem okOut_of_inv (o : Res) (e : Nat) (h : Inv o e) : okOut o = true := by
  match o, h with
  | .brk .D _, h => exact h.1
  | .brk .F _, h => exact h.1
  | .brk .C _, h => exact h.1
  | .abs _, h => exact h.1

theorem cap_by (rows : List PR) (n c : Nat) (h : capOK rows n) (hc : c ≤ n) : capOK rows c := cap_mono rows n c hc h

theorem pab_of_cap (rows : List PR) (n c : Nat) (h : capOK rows n) (hc : c ≤ n) :
    ∃ r2, pabsorb rows c = some r2 := cap_mono rows n c hc h

theorem step_t0_room (b : Bool) (m0 : Nat) (o0 : Res) (e : Nat) (he : 2 ≤ e) (hi : Inv o0 e) :
    ∃ m o, cstep (.t0 b) m0 o0 = some (m, o) ∧ Inv o e := by
  have hQ : 4 ≤ 2 ^ e := by
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) he; simpa using this
  have h4 : 2 ^ (e + 2) = 2 ^ e * 4 := by rw [Nat.pow_add]
  match o0, hi with
  | .abs rows, ⟨hok, hc⟩ =>
    rw [okA] at hok
    refine ⟨_, _, rfl, ?_⟩
    refine ⟨(okA _).2 ⟨fit_cons _ _ 0 hok.1 hok.2 rfl, rfl⟩, ?_⟩
    rw [cap_cons]; exact cap_by _ _ _ hc (by simp [PR.carry, TReg.carry]; omega)
  | .brk .D rows, ⟨hok, hc, _⟩ =>
    rw [okD] at hok
    refine ⟨_, _, rfl, ?_⟩
    refine ⟨(okD _).2 ⟨fit_cons _ _ 3 hok.1 hok.2 rfl, rfl⟩, ?_, Or.inl ⟨false, rows, rfl⟩⟩
    rw [cap_cons]; exact cap_by _ _ _ hc (by simp [t6f, PR.carry, TReg.carry]; omega)
  | .brk .F rows, ⟨hok, hc⟩ =>
    rw [okF] at hok
    obtain ⟨r2, hr2⟩ := pab_of_cap rows _ 2 hc (by omega)
    obtain ⟨f1, f2⟩ := pabsorb_fit rows r2 2 2 hr2
    refine ⟨2 * m0 + 1 - b.toNat, .brk .D (.r .t7 :: r2), by simp [cstep, hr2], ?_⟩
    refine ⟨(okD _).2 ⟨fit_cons _ _ 2 (f1.trans hok.1) (f2.trans hok.2) rfl, rfl⟩, ?_, Or.inr ⟨r2, rfl⟩⟩
    rw [cap_cons]
    exact cap_after rows 2 _ r2 hr2 (cap_by _ _ _ hc (by simp only [PR.carry, TReg.carry]; omega))
  | .brk .C rows, ⟨hok, hc⟩ =>
    rw [okC] at hok
    obtain ⟨r2, hr2⟩ := pab_of_cap rows _ 2 hc (by omega)
    obtain ⟨f1, f2⟩ := pabsorb_fit rows r2 2 2 hr2
    refine ⟨2 * m0 + 1 - b.toNat, .brk .D (.r .t7 :: r2), by simp [cstep, hr2], ?_⟩
    refine ⟨(okD _).2 ⟨fit_cons _ _ 2 (f1.trans hok.1) (f2.trans hok.2) rfl, rfl⟩, ?_, Or.inr ⟨r2, rfl⟩⟩
    rw [cap_cons]
    exact cap_after rows 2 _ r2 hr2 (cap_by _ _ _ hc (by simp only [PR.carry, TReg.carry]; omega))

theorem step_t1_room (m0 : Nat) (o0 : Res) (d : Nat) (hd : 2 ≤ d) (hi : Inv o0 (d + 4)) :
    ∃ m o, cstep .t1 m0 o0 = some (m, o) ∧ Inv o d := by
  have hP : 4 ≤ 2 ^ d := by
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) hd; simpa using this
  have hQ : 2 ^ (d + 4) = 2 ^ d * 16 := by rw [Nat.pow_add]
  have hQ2 : 2 ^ (d + 4 + 2) = 2 ^ d * 64 := by rw [Nat.pow_add, Nat.pow_add]; omega
  have h4 : 2 ^ (d + 2) = 2 ^ d * 4 := by rw [Nat.pow_add]
  rcases (by omega : m0 % 3 = 0 ∨ m0 % 3 = 1 ∨ m0 % 3 = 2) with hj | hj | hj
  · -- 0 calls before
    match o0, hi with
    | .abs rows, ⟨hok, hc⟩ =>
      rw [okA] at hok
      obtain ⟨r2, hr2⟩ := pab_of_cap rows _ (2 - m0 % 3) hc (by omega)
      obtain ⟨f1, f2⟩ := pabsorb_fit rows r2 _ 0 hr2
      refine ⟨m0 / 3, .abs (.r .t1 :: r2), by simp [cstep, hr2], ?_⟩
      refine ⟨(okA _).2 ⟨fit_cons _ _ 0 (f1.trans hok.1) (f2.trans hok.2) rfl, rfl⟩, ?_⟩
      rw [cap_cons]
      exact cap_after rows _ _ r2 hr2 (cap_by _ _ _ hc (by simp only [PR.carry, TReg.carry]; omega))
    | .brk .D rows, ⟨hok, hc, hshape⟩ =>
      rw [okD] at hok
      rcases hshape with ⟨b, rest, rfl⟩ | ⟨rest, rfl⟩
      · refine ⟨m0 / 3, .brk .D (.r .t7 :: .r (.t16 b) :: rest), by simp [cstep, hj], ?_⟩
        have hp := hok.1
        refine ⟨(okD _).2 ⟨?_, rfl⟩, ?_, Or.inr ⟨_, rfl⟩⟩
        · have hr : pwfb (.r (.t16 b) :: rest) = true := by
            cases rest with
            | nil => rfl
            | cons r3 rest => simp only [pwfb, Bool.and_eq_true, beq_iff_eq] at hp ⊢; exact hp
          exact fit_cons _ _ 2 hr rfl rfl
        · rw [cap_cons] at hc
          rw [cap_cons, cap_cons]
          exact cap_by _ _ _ hc (by cases b <;> simp only [PR.carry, TReg.carry, Bool.toNat_false, Bool.toNat_true] <;> omega)
      · refine ⟨m0 / 3, .brk .D (.r .t7 :: .r .t18 :: rest), by simp [cstep, hj], ?_⟩
        have hp := hok.1
        refine ⟨(okD _).2 ⟨?_, rfl⟩, ?_, Or.inr ⟨_, rfl⟩⟩
        · have hr : pwfb (.r .t18 :: rest) = true := by
            cases rest with
            | nil => rfl
            | cons r3 rest => simp only [pwfb, Bool.and_eq_true, beq_iff_eq] at hp ⊢; exact hp
          exact fit_cons _ _ 2 hr rfl rfl
        · rw [cap_cons] at hc
          rw [cap_cons, cap_cons]
          exact cap_by _ _ _ hc (by simp only [PR.carry, TReg.carry]; omega)
    | .brk .F rows, ⟨hok, hc⟩ =>
      rw [okF] at hok
      refine ⟨m0 / 3, .abs (.j :: rows), by simp [cstep, hj], ?_⟩
      refine ⟨(okA _).2 ⟨fit_cons _ _ 2 hok.1 hok.2 rfl, rfl⟩, ?_⟩
      rw [cap_cons]
      obtain ⟨n, hn⟩ : ∃ n, 2 ^ d - 1 = n + 1 := ⟨2 ^ d - 2, by omega⟩
      rw [hn]; exact cap_by _ _ _ hc (by simp only [PR.carry, Bool.toNat_false, Bool.toNat_true]; omega)
    | .brk .C rows, ⟨hok, hc⟩ =>
      rw [okC] at hok
      obtain ⟨r2, hr2⟩ := pab_of_cap rows _ 1 hc (by omega)
      obtain ⟨f1, f2⟩ := pabsorb_fit rows r2 1 2 hr2
      refine ⟨m0 / 3, .abs (.r (.t4 false) :: r2), by simp [cstep, hj, hr2], ?_⟩
      refine ⟨(okA _).2 ⟨fit_cons _ _ 2 (f1.trans hok.1) (f2.trans hok.2) rfl, rfl⟩, ?_⟩
      rw [cap_cons]
      exact cap_after rows 1 _ r2 hr2 (cap_by _ _ _ hc (by simp only [PR.carry, TReg.carry, Bool.toNat_false, Bool.toNat_true]; omega))
  · -- 1 calls before
    match o0, hi with
    | .abs rows, ⟨hok, hc⟩ =>
      rw [okA] at hok
      obtain ⟨r2, hr2⟩ := pab_of_cap rows _ (2 - m0 % 3) hc (by omega)
      obtain ⟨f1, f2⟩ := pabsorb_fit rows r2 _ 0 hr2
      refine ⟨m0 / 3, .abs (.r .t1 :: r2), by simp [cstep, hr2], ?_⟩
      refine ⟨(okA _).2 ⟨fit_cons _ _ 0 (f1.trans hok.1) (f2.trans hok.2) rfl, rfl⟩, ?_⟩
      rw [cap_cons]
      exact cap_after rows _ _ r2 hr2 (cap_by _ _ _ hc (by simp only [PR.carry, TReg.carry]; omega))
    | .brk .D rows, ⟨hok, hc, _⟩ =>
      rw [okD] at hok
      refine ⟨m0 / 3, .brk .F (.r (.t16 false) :: rows), by simp [cstep, hj], ?_⟩
      refine ⟨(okF _).2 ⟨fit_cons _ _ 3 hok.1 hok.2 rfl, rfl⟩, ?_⟩
      rw [cap_cons]; exact cap_by _ _ _ hc (by simp only [PR.carry, TReg.carry, Bool.toNat_false, Bool.toNat_true]; omega)
    | .brk .F rows, ⟨hok, hc⟩ =>
      rw [okF] at hok
      obtain ⟨r2, hr2⟩ := pab_of_cap rows _ 2 hc (by omega)
      obtain ⟨f1, f2⟩ := pabsorb_fit rows r2 2 2 hr2
      refine ⟨m0 / 3, .abs (.r (.t4 false) :: r2), by simp [cstep, hj, hr2], ?_⟩
      refine ⟨(okA _).2 ⟨fit_cons _ _ 2 (f1.trans hok.1) (f2.trans hok.2) rfl, rfl⟩, ?_⟩
      rw [cap_cons]
      exact cap_after rows 2 _ r2 hr2 (cap_by _ _ _ hc (by simp only [PR.carry, TReg.carry, Bool.toNat_false, Bool.toNat_true]; omega))
    | .brk .C rows, ⟨hok, hc⟩ =>
      rw [okC] at hok
      obtain ⟨r2, hr2⟩ := pab_of_cap rows _ 2 hc (by omega)
      obtain ⟨f1, f2⟩ := pabsorb_fit rows r2 2 2 hr2
      refine ⟨m0 / 3, .abs (.r (.t4 false) :: r2), by simp [cstep, hj, hr2], ?_⟩
      refine ⟨(okA _).2 ⟨fit_cons _ _ 2 (f1.trans hok.1) (f2.trans hok.2) rfl, rfl⟩, ?_⟩
      rw [cap_cons]
      exact cap_after rows 2 _ r2 hr2 (cap_by _ _ _ hc (by simp only [PR.carry, TReg.carry, Bool.toNat_false, Bool.toNat_true]; omega))
  · -- 2 calls before
    match o0, hi with
    | .abs rows, ⟨hok, hc⟩ =>
      rw [okA] at hok
      obtain ⟨r2, hr2⟩ := pab_of_cap rows _ (2 - m0 % 3) hc (by omega)
      obtain ⟨f1, f2⟩ := pabsorb_fit rows r2 _ 0 hr2
      refine ⟨m0 / 3, .abs (.r .t1 :: r2), by simp [cstep, hr2], ?_⟩
      refine ⟨(okA _).2 ⟨fit_cons _ _ 0 (f1.trans hok.1) (f2.trans hok.2) rfl, rfl⟩, ?_⟩
      rw [cap_cons]
      exact cap_after rows _ _ r2 hr2 (cap_by _ _ _ hc (by simp only [PR.carry, TReg.carry]; omega))
    | .brk .D rows, ⟨hok, hc, _⟩ =>
      rw [okD] at hok
      refine ⟨m0 / 3, .brk .C (.r (.t16 false) :: rows), by simp [cstep, hj], ?_⟩
      refine ⟨(okC _).2 ⟨fit_cons _ _ 3 hok.1 hok.2 rfl, rfl⟩, ?_⟩
      rw [cap_cons]; exact cap_by _ _ _ hc (by simp only [PR.carry, TReg.carry, Bool.toNat_false, Bool.toNat_true]; omega)
    | .brk .F rows, ⟨hok, hc⟩ =>
      rw [okF] at hok
      obtain ⟨r2, hr2⟩ := pab_of_cap rows _ 2 hc (by omega)
      obtain ⟨f1, f2⟩ := pabsorb_fit rows r2 2 2 hr2
      refine ⟨m0 / 3, .brk .C (.r .t18 :: r2), by simp [cstep, hj, hr2], ?_⟩
      refine ⟨(okC _).2 ⟨fit_cons _ _ 2 (f1.trans hok.1) (f2.trans hok.2) rfl, rfl⟩, ?_⟩
      rw [cap_cons]
      exact cap_after rows 2 _ r2 hr2 (cap_by _ _ _ hc (by simp only [PR.carry, TReg.carry, Bool.toNat_false, Bool.toNat_true]; omega))
    | .brk .C rows, ⟨hok, hc⟩ =>
      rw [okC] at hok
      obtain ⟨r2, hr2⟩ := pab_of_cap rows _ 2 hc (by omega)
      obtain ⟨f1, f2⟩ := pabsorb_fit rows r2 2 2 hr2
      refine ⟨m0 / 3, .brk .C (.r .t18 :: r2), by simp [cstep, hj, hr2], ?_⟩
      refine ⟨(okC _).2 ⟨fit_cons _ _ 2 (f1.trans hok.1) (f2.trans hok.2) rfl, rfl⟩, ?_⟩
      rw [cap_cons]
      exact cap_after rows 2 _ r2 hr2 (cap_by _ _ _ hc (by simp only [PR.carry, TReg.carry, Bool.toNat_false, Bool.toNat_true]; omega))


/-- The number of blocks `110` in a chain. -/
def nT : List TReg → Nat
  | [] => 0
  | .t1 :: rs => nT rs + 1
  | _ :: rs => nT rs

/-- A chain of Q0 rows only: digits `t0` and blocks `t1`. -/
def OnlyQ0 : List TReg → Prop
  | [] => True
  | x :: rs => (x = .t1 ∨ ∃ b, x = .t0 b) ∧ OnlyQ0 rs

theorem pwfb_zeros : ∀ k, pwfb (List.replicate k t6f) = true
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have := pwfb_zeros (k + 1)
    simp only [List.replicate] at this ⊢
    simp only [pwfb, Bool.and_eq_true, beq_iff_eq]
    exact ⟨rfl, this⟩

theorem cap_zeros : ∀ k n, n < 2 ^ k → capOK (List.replicate k t6f) n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this; exact ⟨[], by simp [pabsorb]⟩
  | succ k ih =>
    intro n hn
    simp only [List.replicate]
    rw [cap_cons]
    apply ih
    simp only [t6f, PR.carry, TReg.carry, Bool.toNat_false]
    rw [Nat.pow_succ] at hn; omega

/-- **The cascade has room when the top run is long.** For a chain of Q0 rows with `t` blocks `110` in front of a
top run of `k ≥ 4·t + 2` digits 1, `casc` returns a result, so `ovf` applies. -/
theorem casc_room (k : Nat) : ∀ rs : List TReg, OnlyQ0 rs → 4 * nT rs + 2 ≤ k →
    ∃ m o, casc rs k = some (m, o) ∧ Inv o (k - 4 * nT rs) := by
  intro rs
  induction rs with
  | nil =>
    intro _ hk
    have hk1 : 1 ≤ k := by simp [nT] at hk; omega
    have hok : okOut (.brk .D (List.replicate k t6f)) = true := by
      rw [okD]
      refine ⟨pwfb_zeros k, ?_⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rfl
    refine ⟨0, .brk .D (List.replicate k t6f), by simp [casc, hok], ?_⟩
    simp only [nT, Nat.mul_zero, Nat.sub_zero]
    refine ⟨hok, cap_zeros k _ (by have := Nat.one_le_two_pow (n := k); omega), Or.inl ⟨false, List.replicate (k - 1) t6f, ?_⟩⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rfl
  | cons x rs ih =>
    intro hq hk
    obtain ⟨hx, hq'⟩ := hq
    rcases hx with rfl | ⟨b, rfl⟩
    · have hk' : 4 * nT rs + 2 ≤ k := by simp [nT] at hk; omega
      obtain ⟨m0, o0, hc, hi⟩ := ih hq' hk'
      have he : k - 4 * nT rs = (k - 4 * nT (TReg.t1 :: rs)) + 4 := by simp [nT] at hk ⊢; omega
      rw [he] at hi
      obtain ⟨m, o, hs, hi'⟩ := step_t1_room m0 o0 _ (by simp [nT] at hk ⊢; omega) hi
      refine ⟨m, o, ?_, hi'⟩
      simp [casc, hc, hs, okOut_of_inv o _ hi']
    · have hk' : 4 * nT rs + 2 ≤ k := by simpa [nT] using hk
      obtain ⟨m0, o0, hc, hi⟩ := ih hq' hk'
      obtain ⟨m, o, hs, hi'⟩ := step_t0_room b m0 o0 _ (by omega) hi
      refine ⟨m, o, ?_, by simpa [nT] using hi'⟩
      simp [casc, hc, hs, okOut_of_inv o _ hi']

/-- **The overflow of a whole chain, unconditionally for long top runs.** A chain of Q0 rows with `t` blocks in
front of a top run of `k ≥ 4·t + 2` digits 1 and the end `1 0` takes some number `m` of normal Q0 calls, and the
next call breaks with D, F or C or is absorbed, leaving the re-typed chain `casc` computes. -/
theorem ovf_long (Z : Tape) (k : Nat) (rs : List TReg) (hq : OnlyQ0 rs) (hk : 4 * nT rs + 2 ≤ k) :
    ∃ m o L1, casc rs k = some (m, o) ∧ Pn Q0 m (tencs rs (dones k (wo (wz Z)))) L1 ∧ Out o L1 (wd0t Z) := by
  obtain ⟨m, o, hc, _⟩ := casc_room k rs hq hk
  obtain ⟨L1, h1, h2⟩ := ovf Z k rs m o hc
  exact ⟨m, o, L1, hc, h1, h2⟩

end H122751
