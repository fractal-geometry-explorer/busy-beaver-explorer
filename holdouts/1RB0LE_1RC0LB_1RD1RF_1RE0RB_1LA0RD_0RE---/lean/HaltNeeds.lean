import Game

/-!
# 1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---: what a halt needs

The four rules of `Game.lean` cover every sweep but one kind.  `Bad T` says that `T`, read from the head leftwards, is
made of blocks `01`, separators `00110` and words `001110` up to a `001111`.  From every E-record with a tape of finite
length that is not `Bad` the machine reaches another E-record (`prog`), so a halting run from blank tape has an
E-record that is `Bad` (`halt_needs`).
-/

namespace H3006

open TM

/-- `01`, `00110` and `001110` in any order, then `001111`. -/
inductive Bad : Tape → Prop
  | here (L : Tape) : Bad (app [false, false, true, true, true, true] L)
  | block {L : Tape} : Bad L → Bad (app [false, true] L)
  | sep {L : Tape} : Bad L → Bad (app sS L)
  | three {L : Tape} : Bad L → Bad (app [false, false, true, true, true, false] L)

/-- All cells from the `n`-th on are 0. -/
def Fin (n : Nat) (T : Tape) : Prop := ∀ i, n ≤ i → T i = false

theorem Fin.zero {T : Tape} (h : Fin 0 T) : T = blank := by
  funext i; exact h i (Nat.zero_le _)

theorem Fin.tail {n : Nat} {a : Bool} {T : Tape} (h : Fin (n + 1) (cons a T)) : Fin n T :=
  fun i hi => h (i + 1) (by omega)

theorem Fin.mono {m n : Nat} {T : Tape} (h : Fin m T) (hm : m ≤ n) : Fin n T := fun i hi => h i (by omega)

theorem Fin.tail' {n : Nat} {a : Bool} {T : Tape} (h : Fin n (cons a T)) : Fin n T :=
  (h.mono (Nat.le_succ n)).tail

theorem split (T : Tape) : T = cons (T 0) (tail T) := by funext i; cases i <;> rfl

/-- The nearest cells of a tape: one of the five words, a block or a separator. -/
theorem seven (T : Tape) : (∃ L, T = cons true L) ∨ (∃ L, T = app [false, true] L) ∨
    (∃ L, T = app [false, false, false] L) ∨ (∃ L, T = app [false, false, true, false] L) ∨ (∃ L, T = app sS L) ∨
    (∃ L, T = app [false, false, true, true, true, false] L) ∨
    (∃ L, T = app [false, false, true, true, true, true] L) := by
  have h0 := split T
  have h1 := split (tail T)
  have h2 := split (tail (tail T))
  have h3 := split (tail (tail (tail T)))
  have h4 := split (tail (tail (tail (tail T))))
  have h5 := split (tail (tail (tail (tail (tail T)))))
  cases a0 : T 0
  case true => exact .inl ⟨_, by rw [a0] at h0; exact h0⟩
  cases a1 : tail T 0
  case true => exact .inr (.inl ⟨_, by rw [a0, h1, a1] at h0; exact h0⟩)
  cases a2 : tail (tail T) 0
  case false => exact .inr (.inr (.inl ⟨_, by rw [a0, h1, a1, h2, a2] at h0; exact h0⟩))
  cases a3 : tail (tail (tail T)) 0
  case false => exact .inr (.inr (.inr (.inl ⟨_, by rw [a0, h1, a1, h2, a2, h3, a3] at h0; exact h0⟩)))
  cases a4 : tail (tail (tail (tail T))) 0
  case false => exact .inr (.inr (.inr (.inr (.inl ⟨_, by rw [a0, h1, a1, h2, a2, h3, a3, h4, a4] at h0; exact h0⟩))))
  cases a5 : tail (tail (tail (tail (tail T)))) 0
  case false =>
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, by rw [a0, h1, a1, h2, a2, h3, a3, h4, a4, h5, a5] at h0; exact h0⟩)))))
  case true =>
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, by rw [a0, h1, a1, h2, a2, h3, a3, h4, a4, h5, a5] at h0; exact h0⟩)))))

/-- With a first right block of at least 2, the signal turns at every finite tape that is not `Bad`. -/
theorem turns : ∀ (n : Nat) (T : Tape), Fin n T → ∀ y, (∃ T', Trn y T T') ∨ Bad T
  | 0, T, h, y => by rw [h.zero]; exact .inl ⟨_, trn_edge y⟩
  | n + 1, T, h, y => by
    rcases seven T with ⟨L, e⟩ | ⟨L, e⟩ | ⟨L, e⟩ | ⟨L, e⟩ | ⟨L, e⟩ | ⟨L, e⟩ | ⟨L, e⟩ <;> subst e
    · exact .inl ⟨_, trn_1 y L⟩
    · rcases turns n L h.tail.tail' (y + 1) with ⟨T', t⟩ | t
      · exact .inl ⟨T', trn_blk (j := 1) t⟩
      · exact .inr (.block t)
    · exact .inl ⟨_, trn_000 y L⟩
    · exact .inl ⟨_, trn_0010 y L⟩
    · rcases turns n L h.tail.tail'.tail'.tail'.tail' 0 with ⟨T', t⟩ | t
      · exact .inl ⟨_, trn_S t⟩
      · exact .inr (.sep t)
    · rcases turns n L h.tail.tail'.tail'.tail'.tail'.tail' (y + 3) with ⟨T', t⟩ | t
      · exact .inl ⟨T', trn_001110 t⟩
      · exact .inr (.three t)
    · exact .inr (.here L)

/-- The run goes on from the E-record `T` to another one. -/
def On (T : Tape) : Prop := ∃ n T', 1 ≤ n ∧ steps n (erec T) = some (erec T')

theorem on_two {y : Nat} {T T' : Tape} (h : Trn y T T') : On (blk (y + 2) T) := by
  obtain ⟨n, h⟩ := h
  exact ⟨_, _, by omega, sweep_single h⟩

theorem on_sep {z : Nat} {T T' : Tape} (h : Trn 0 T T') : On (blk z (app sS T)) := by
  obtain ⟨n, h⟩ := h
  match z with
  | 0 => exact ⟨_, _, by omega, sweep_zero h []⟩
  | 1 => exact ⟨_, _, by omega, sweep_one h []⟩
  | z + 2 => exact ⟨_, _, by omega, sweep_two h z []⟩

theorem on_000_0 (L : Tape) : On (blk 0 (app [false, false, false] L)) :=
  ⟨18, app [true, true, false, false, true, false, true] L, by omega, rfl⟩

theorem on_000_1 (L : Tape) : On (blk 1 (app [false, false, false] L)) :=
  ⟨29, app [true, true, false, true, false, true] L, by omega, by
    have h : steps 29 (erec (blk 1 (app [false, false, false] L))) =
        some ⟨cons true (app [true, true, false, true, false, true] L), cons false (cons false blank), .E⟩ := rfl
    rw [cons_false_blank, cons_false_blank] at h; exact h⟩

/-- Every E-record with a finite tape is followed by another one, or it is `Bad`. -/
theorem prog : ∀ (n : Nat) (T : Tape), Fin n T → ∀ z, On (blk z T) ∨ Bad T := by
  have short : ∀ (T : Tape), (∀ y, ∃ T', Trn y T T') → On (blk 0 T) → On (blk 1 T) → ∀ z, On (blk z T) := by
    intro T h h0 h1 z
    match z with
    | 0 => exact h0
    | 1 => exact h1
    | z + 2 => obtain ⟨T', t⟩ := h z; exact on_two t
  intro n
  induction n with
  | zero =>
    intro T h z
    rw [h.zero]
    have e : blank = app [false, false, false] blank := by simp only [app_cons, app_nil, cons_false_blank]
    exact .inl (short _ (fun y => ⟨_, trn_edge y⟩) (by rw [e]; exact on_000_0 _) (by rw [e]; exact on_000_1 _) z)
  | succ n ih =>
    intro T h z
    rcases seven T with ⟨L, e⟩ | ⟨L, e⟩ | ⟨L, e⟩ | ⟨L, e⟩ | ⟨L, e⟩ | ⟨L, e⟩ | ⟨L, e⟩ <;> subst e
    · exact .inl ⟨_, _, by omega, record1_d1 z L⟩
    · rcases ih L h.tail.tail' (z + 1) with t | t
      · rw [blk_add] at t; exact .inl t
      · exact .inr (.block t)
    · exact .inl (short _ (fun y => ⟨_, trn_000 y L⟩) (on_000_0 L) (on_000_1 L) z)
    · exact .inl (short _ (fun y => ⟨_, trn_0010 y L⟩)
        ⟨18, app [false, true, false, true, false, true] L, by omega, rfl⟩
        ⟨22, app [false, true, false, true, false, true, false, true] L, by omega, rfl⟩ z)
    · rcases turns n L h.tail.tail'.tail'.tail'.tail' 0 with ⟨T', t⟩ | t
      · exact .inl (on_sep t)
      · exact .inr (.sep t)
    · rcases turns n L h.tail.tail'.tail'.tail'.tail'.tail' (z + 1) with ⟨T', m, t⟩ | t
      · refine .inl ⟨1 + (2 * z + (22 + (m + 1))), T', by omega, steps_seq trans (e_start _) (steps_seq trans (across z _ _)
          (steps_seq trans (sig_001110 L _) ?_))⟩
        rw [← rep_add, show 3 + z = z + 1 + 2 by omega]
        exact steps_seq trans (t blank) (d_end T')
      · exact .inr (.three t)
    · exact .inr (.here L)

/-- After `s` steps the head has seen at most `s` cells. -/
theorem seen {c : Config} : ∀ {s : Nat} {c₀ : Config} {e : Nat}, TM.steps trans s c₀ = some c →
    (∀ i, e < i → c₀.l i = false ∧ c₀.r i = false) → ∀ i, e + s < i → c.l i = false ∧ c.r i = false
  | 0, c₀, e, h, hb, i, hi => by cases h; exact hb i hi
  | s + 1, c₀, e, h, hb, i, hi => by
    cases h₁ : TM.step trans c₀ with
    | none => simp [TM.steps, h₁] at h
    | some c₁ =>
      rw [TM.steps_succ_of_step trans s h₁] at h
      refine seen (e := e + 1) h (fun i hi => ?_) i (by omega)
      obtain ⟨i, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
      have a := hb (i + 1) (by omega)
      have b := hb (i + 2 + 1) (by omega)
      simp only [TM.step] at h₁
      split at h₁
      · cases h₁
      · cases h₁; exact ⟨a.1, b.2⟩
      · cases h₁; exact ⟨b.1, a.2⟩

/-- The same for the run from blank tape in any state, once it has an E-record. -/
theorem halt_needs_from {q : St} {n₀ : Nat} {T₀ : Tape} (h₀ : steps n₀ (blankCfg q) = some (erec T₀))
    (h : Halts trans (blankCfg q)) : ∃ n T, steps n (blankCfg q) = some (erec T) ∧ Bad T := by
  apply Classical.byContradiction
  intro hn
  refine not_halts_of_forall trans (fun N => ?_) h
  have far : ∀ N, ∃ n T, N ≤ n ∧ steps n (blankCfg q) = some (erec T) := by
    intro N
    induction N with
    | zero => exact ⟨_, _, Nat.zero_le _, h₀⟩
    | succ N ih =>
      obtain ⟨n, T, hN, e⟩ := ih
      have hf : Fin (n + 1) T := fun i hi =>
        (seen e (e := 0) (fun _ _ => ⟨rfl, rfl⟩) (i + 1) (by omega)).1
      rcases prog _ T hf 0 with ⟨m, T', hm, e'⟩ | hb
      · exact ⟨n + m, T', by omega, steps_seq trans e e'⟩
      · exact absurd ⟨n, T, e, hb⟩ hn
  obtain ⟨n, T, hN, e⟩ := far N
  rw [show n = N + (n - N) by omega] at e
  exact steps_le trans e

/-- **What a halt needs.**  If the machine halts from blank tape, then at some E-record of its run the tape, read from
the head leftwards, is made of `01`, `00110` and `001110` up to a `001111`. -/
theorem halt_needs (h : HaltsFromBlank) : ∃ n T, steps n init = some (erec T) ∧ Bad T :=
  halt_needs_from reach431 h

end H3006
