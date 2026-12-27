import Link
import Program

/-! # The steps of a round

Machine: 1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---.  The runs of `Link.lean` once more, with a lower bound for the number of
steps (`P36869.TVc` in the twin's `Program.lean`), so that the program there gives lower bounds for this machine's running time
too (`still_running`).  Written by `py/farlink.py` from `Link.lean`.
-/

namespace Q83189

open TM (cons tail blank app)
open Z36869 (T)
open K83189 (steps E sq blank_pad app_blank_ext E_x_nil)
open P36869 (TVc far B flat b9)

def FA (c : Nat) (w w' : List T) : Prop := ∃ n, c ≤ n ∧ ∀ L : TM.Tape,
  steps n ⟨app [true, false] L, E w, .B⟩ = some ⟨tail L, cons (L 0) (app [false, false] (E w')), .E⟩
def FH1 (c : Nat) (w w' : List T) : Prop := ∃ n, c ≤ n ∧ ∀ L : TM.Tape,
  steps n ⟨app [true, false] L, E w, .C⟩ = some ⟨tail L, cons (L 0) (app [false, false, true, false] (E w')), .E⟩
def FH2 (c : Nat) (w w' : List T) : Prop := ∃ n, c ≤ n ∧ ∀ L : TM.Tape,
  steps n ⟨app [true, true] L, E w, .C⟩ = some ⟨tail L, cons (L 0) (app [false, false, false, false] (E w')), .D⟩
def FO1 (c : Nat) (w w' : List T) : Prop := ∃ n, c ≤ n ∧ ∀ L : TM.Tape,
  steps n ⟨app [false, false] L, cons false (E w), .B⟩ = some ⟨tail L, cons (L 0) (app [false, false] (E w')), .E⟩
def FO2 (c : Nat) (w w' : List T) : Prop := ∃ n, c ≤ n ∧ ∀ L : TM.Tape,
  steps n ⟨app [true, false] L, cons false (E w), .C⟩ = some ⟨tail L, cons (L 0) (app [false, false] (E w')), .E⟩

/-- What a token visit means for this machine: a run from each entry form of its kind. -/
def Means : Z36869.TK → Nat → List T → List T → Prop
  | .A, c, w, w' => FA c w w'
  | .Eh, c, w, w' => FH1 c w w' ∧ FH2 c w w'
  | .E0, c, w, w' => FO1 c w w' ∧ FO2 c w w'

theorem aL_FA {c d : Nat} {a b w : List T} (h0 : Means .A c w a) (h1 : Means .A d a b) : FA (c + d) (.L :: w) (.L :: b) := by
  obtain ⟨n0, l0, g0⟩ := h0
  obtain ⟨n1, l1, g1⟩ := h1
  exact ⟨6 + n0 + 7 + n1 + 12, by omega, fun L => sq (sq (sq (sq (show steps 6 ⟨app [true, false] L, app [true, false, true, false] (E w), .B⟩ = some ⟨app [true, false, true, true, true, false] L, app [] (E w), .B⟩ from rfl) (g0 (app [true, true, true, false] L))) (show steps 7 ⟨app [true, true, false] L, app [true, false, false] (E a), .E⟩ = some ⟨app [true, false, true, false, true, false] L, app [] (E a), .B⟩ from rfl)) (g1 (app [true, false, true, false] L))) (show steps 12 ⟨app [false, true, false] L, app [true, false, false] (E b), .E⟩ = some ⟨tail L, cons (L 0) (app [false, false, true, false, true, false] (E b)), .E⟩ from rfl)⟩

theorem aO_FA {w : List T}  : FA 1 (.O :: w) (.I :: w) := by
  exact ⟨3, by omega, fun L => (show steps 3 ⟨app [true, false] L, app [false, false, false] (E w), .B⟩ = some ⟨tail L, cons (L 0) (app [false, false, true, false, false] (E w)), .E⟩ from rfl)⟩

theorem aI_FA {c : Nat} {a w : List T} (h0 : Means .A c w a) : FA c (.I :: w) (.O :: a) := by
  obtain ⟨n0, l0, g0⟩ := h0
  exact ⟨3 + n0 + 3, by omega, fun L => sq (sq (show steps 3 ⟨app [true, false] L, app [true, false, false] (E w), .B⟩ = some ⟨app [true, false, true, true, false] L, app [] (E w), .B⟩ from rfl) (g0 (app [true, true, false] L))) (show steps 3 ⟨app [true, false] L, app [true, false, false] (E a), .E⟩ = some ⟨tail L, cons (L 0) (app [false, false, false, false, false] (E a)), .E⟩ from rfl)⟩

theorem aNil_FA  : FA 1 [] [.I] := by
  refine ⟨3, by omega, fun L => ?_⟩
  have s := (show steps 3 ⟨app [true, false] L, app [] (app (List.replicate 14 false) blank), .B⟩ = some ⟨tail L, cons (L 0) (app [false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false] blank), .E⟩ from rfl)
  rw [blank_pad, app_blank_ext [false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false] [false, false, true, false, false] (by decide)] at s
  exact s

theorem axO_FA {w : List T}  : FA 1 (.x :: .O :: w) (.O :: .x :: w) := by
  exact ⟨9, by omega, fun L => (show steps 9 ⟨app [true, false] L, app [true, false, false, false, false] (E w), .B⟩ = some ⟨tail L, cons (L 0) (app [false, false, false, false, false, true, false] (E w)), .E⟩ from rfl)⟩

theorem axI_FA {c : Nat} {e w : List T} (h0 : Means .Eh c w e) : FA c (.x :: .I :: w) (.L :: .O :: e) := by
  obtain ⟨⟨n0, l0, g0FH1⟩, ⟨m0, k0, g0FH2⟩⟩ := h0
  exact ⟨17 + m0 + 13, by omega, fun L => sq (sq (show steps 17 ⟨app [true, false] L, app [true, false, true, false, false] (E w), .B⟩ = some ⟨app [true, true, false, true, false, true, false] L, app [] (E w), .C⟩ from rfl) (g0FH2 (app [false, true, false, true, false] L))) (show steps 13 ⟨app [true, false, true, false] L, app [false, false, false, false, false] (E e), .D⟩ = some ⟨tail L, cons (L 0) (app [false, false, true, false, true, false, false, false, false] (E e)), .E⟩ from rfl)⟩

theorem axL_FA {c d : Nat} {a b w : List T} (h0 : Means .A c (.x :: w) a) (h1 : Means .A d a b) : FA (c + d) (.x :: .L :: w) (.L :: b) := by
  obtain ⟨n0, l0, g0⟩ := h0
  obtain ⟨n1, l1, g1⟩ := h1
  exact ⟨6 + n0 + 7 + n1 + 12, by omega, fun L => sq (sq (sq (sq (show steps 6 ⟨app [true, false] L, app [true, false, true, false, true, false] (E w), .B⟩ = some ⟨app [true, false, true, true, true, false] L, app [true, false] (E w), .B⟩ from rfl) (g0 (app [true, true, true, false] L))) (show steps 7 ⟨app [true, true, false] L, app [true, false, false] (E a), .E⟩ = some ⟨app [true, false, true, false, true, false] L, app [] (E a), .B⟩ from rfl)) (g1 (app [true, false, true, false] L))) (show steps 12 ⟨app [false, true, false] L, app [true, false, false] (E b), .E⟩ = some ⟨tail L, cons (L 0) (app [false, false, true, false, true, false] (E b)), .E⟩ from rfl)⟩

theorem a1_FA {c : Nat} {e w : List T} (h0 : Means .Eh c w e) : FA c (.one :: w) (.O :: e) := by
  obtain ⟨⟨n0, l0, g0FH1⟩, ⟨m0, k0, g0FH2⟩⟩ := h0
  exact ⟨1 + m0 + 1, by omega, fun L => sq (sq (show steps 1 ⟨app [true, false] L, app [true] (E w), .B⟩ = some ⟨app [true, true, false] L, app [] (E w), .C⟩ from rfl) (g0FH2 (app [false] L))) (show steps 1 ⟨app [] L, app [false, false, false, false, false] (E e), .D⟩ = some ⟨tail L, cons (L 0) (app [false, false, false, false, false] (E e)), .E⟩ from rfl)⟩

theorem hL_FH1 {c : Nat} {e w : List T} (h0 : Means .Eh c w e) : FH1 c (.L :: w) (.L :: e) := by
  obtain ⟨⟨n0, l0, g0FH1⟩, ⟨m0, k0, g0FH2⟩⟩ := h0
  exact ⟨8 + n0 + 12, by omega, fun L => sq (sq (show steps 8 ⟨app [true, false] L, app [true, false, true, false] (E w), .C⟩ = some ⟨app [true, false, true, false, true, false] L, app [] (E w), .C⟩ from rfl) (g0FH1 (app [true, false, true, false] L))) (show steps 12 ⟨app [false, true, false] L, app [true, false, false, true, false] (E e), .E⟩ = some ⟨tail L, cons (L 0) (app [false, false, true, false, true, false, true, false] (E e)), .E⟩ from rfl)⟩

theorem hL_FH2 {c : Nat} {e w : List T} (h0 : Means .Eh c w e) : FH2 c (.L :: w) (.L :: e) := by
  obtain ⟨⟨n0, l0, g0FH1⟩, ⟨m0, k0, g0FH2⟩⟩ := h0
  exact ⟨8 + n0 + 8, by omega, fun L => sq (sq (show steps 8 ⟨app [true, true] L, app [true, false, true, false] (E w), .C⟩ = some ⟨app [true, false, true, false, true, true] L, app [] (E w), .C⟩ from rfl) (g0FH1 (app [true, false, true, true] L))) (show steps 8 ⟨app [false, true, true] L, app [true, false, false, true, false] (E e), .E⟩ = some ⟨tail L, cons (L 0) (app [false, false, false, false, true, false, true, false] (E e)), .D⟩ from rfl)⟩

theorem hO_FH1 {w : List T}  : FH1 1 (.O :: w) (.one :: w) := by
  exact ⟨11, by omega, fun L => (show steps 11 ⟨app [true, false] L, app [false, false, false] (E w), .C⟩ = some ⟨tail L, cons (L 0) (app [false, false, true, false, true] (E w)), .E⟩ from rfl)⟩

theorem hO_FH2 {w : List T}  : FH2 1 (.O :: w) (.one :: w) := by
  exact ⟨7, by omega, fun L => (show steps 7 ⟨app [true, true] L, app [false, false, false] (E w), .C⟩ = some ⟨tail L, cons (L 0) (app [false, false, false, false, true] (E w)), .D⟩ from rfl)⟩

theorem hI_FH1 {c : Nat} {e w : List T} (h0 : Means .E0 c w e) : FH1 c (.I :: w) e := by
  obtain ⟨⟨n0, l0, g0FO1⟩, ⟨m0, k0, g0FO2⟩⟩ := h0
  exact ⟨4 + m0 + 6, by omega, fun L => sq (sq (show steps 4 ⟨app [true, false] L, app [true, false, false] (E w), .C⟩ = some ⟨app [true, false, true, false] L, app [false] (E w), .C⟩ from rfl) (g0FO2 (app [true, false] L))) (show steps 6 ⟨app [false] L, app [true, false, false] (E e), .E⟩ = some ⟨tail L, cons (L 0) (app [false, false, true, false] (E e)), .E⟩ from rfl)⟩

theorem hI_FH2 {c : Nat} {e w : List T} (h0 : Means .E0 c w e) : FH2 c (.I :: w) e := by
  obtain ⟨⟨n0, l0, g0FO1⟩, ⟨m0, k0, g0FO2⟩⟩ := h0
  exact ⟨4 + m0 + 2, by omega, fun L => sq (sq (show steps 4 ⟨app [true, true] L, app [true, false, false] (E w), .C⟩ = some ⟨app [true, false, true, true] L, app [false] (E w), .C⟩ from rfl) (g0FO2 (app [true, true] L))) (show steps 2 ⟨app [true] L, app [true, false, false] (E e), .E⟩ = some ⟨tail L, cons (L 0) (app [false, false, false, false] (E e)), .D⟩ from rfl)⟩

theorem hNil_FH1  : FH1 1 [] [.I] := by
  refine ⟨11, by omega, fun L => ?_⟩
  have s := (show steps 11 ⟨app [true, false] L, app [] (app (List.replicate 14 false) blank), .C⟩ = some ⟨tail L, cons (L 0) (app [false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false] blank), .E⟩ from rfl)
  rw [blank_pad, app_blank_ext [false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false] [false, false, true, false, true, false, false] (by decide)] at s
  exact s

theorem hNil_FH2  : FH2 1 [] [.I] := by
  refine ⟨7, by omega, fun L => ?_⟩
  have s := (show steps 7 ⟨app [true, true] L, app [] (app (List.replicate 14 false) blank), .C⟩ = some ⟨tail L, cons (L 0) (app [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false] blank), .D⟩ from rfl)
  rw [blank_pad, app_blank_ext [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false] [false, false, false, false, true, false, false] (by decide)] at s
  exact s

theorem oO_FO1 {w : List T}  : FO1 1 (.O :: w) (.L :: w) := by
  exact ⟨15, by omega, fun L => (show steps 15 ⟨app [false, false] L, app [false, false, false, false] (E w), .B⟩ = some ⟨tail L, cons (L 0) (app [false, false, true, false, true, false] (E w)), .E⟩ from rfl)⟩

theorem oO_FO2 {w : List T}  : FO2 1 (.O :: w) (.L :: w) := by
  exact ⟨11, by omega, fun L => (show steps 11 ⟨app [true, false] L, app [false, false, false, false] (E w), .C⟩ = some ⟨tail L, cons (L 0) (app [false, false, true, false, true, false] (E w)), .E⟩ from rfl)⟩

theorem oL_FO1 {c : Nat} {a w : List T} (h0 : Means .A c (.x :: w) a) : FO1 c (.L :: w) (.O :: a) := by
  obtain ⟨n0, l0, g0⟩ := h0
  exact ⟨9 + n0 + 3, by omega, fun L => sq (sq (show steps 9 ⟨app [false, false] L, app [false, true, false, true, false] (E w), .B⟩ = some ⟨app [true, false, true, true, false] L, app [true, false] (E w), .B⟩ from rfl) (g0 (app [true, true, false] L))) (show steps 3 ⟨app [true, false] L, app [true, false, false] (E a), .E⟩ = some ⟨tail L, cons (L 0) (app [false, false, false, false, false] (E a)), .E⟩ from rfl)⟩

theorem oL_FO2 {c : Nat} {a w : List T} (h0 : Means .A c (.x :: w) a) : FO2 c (.L :: w) (.O :: a) := by
  obtain ⟨n0, l0, g0⟩ := h0
  exact ⟨5 + n0 + 3, by omega, fun L => sq (sq (show steps 5 ⟨app [true, false] L, app [false, true, false, true, false] (E w), .C⟩ = some ⟨app [true, false, true, true, false] L, app [true, false] (E w), .B⟩ from rfl) (g0 (app [true, true, false] L))) (show steps 3 ⟨app [true, false] L, app [true, false, false] (E a), .E⟩ = some ⟨tail L, cons (L 0) (app [false, false, false, false, false] (E a)), .E⟩ from rfl)⟩

theorem oI_FO1 {w : List T}  : FO1 1 (.I :: w) (.O :: .one :: w) := by
  exact ⟨15, by omega, fun L => (show steps 15 ⟨app [false, false] L, app [false, true, false, false] (E w), .B⟩ = some ⟨tail L, cons (L 0) (app [false, false, false, false, false, true] (E w)), .E⟩ from rfl)⟩

theorem oI_FO2 {w : List T}  : FO2 1 (.I :: w) (.O :: .one :: w) := by
  exact ⟨11, by omega, fun L => (show steps 11 ⟨app [true, false] L, app [false, true, false, false] (E w), .C⟩ = some ⟨tail L, cons (L 0) (app [false, false, false, false, false, true] (E w)), .E⟩ from rfl)⟩

theorem oNil_FO1  : FO1 1 [] [.L] := by
  refine ⟨15, by omega, fun L => ?_⟩
  have s := (show steps 15 ⟨app [false, false] L, app [false] (app (List.replicate 14 false) blank), .B⟩ = some ⟨tail L, cons (L 0) (app [false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false] blank), .E⟩ from rfl)
  rw [blank_pad, app_blank_ext [false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false] [false, false, true, false, true, false] (by decide)] at s
  exact s

theorem oNil_FO2  : FO2 1 [] [.L] := by
  refine ⟨11, by omega, fun L => ?_⟩
  have s := (show steps 11 ⟨app [true, false] L, app [false] (app (List.replicate 14 false) blank), .C⟩ = some ⟨tail L, cons (L 0) (app [false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false] blank), .E⟩ from rfl)
  rw [blank_pad, app_blank_ext [false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false] [false, false, true, false, true, false] (by decide)] at s
  exact s

/-- One round, in at least the steps of its visit of A. -/
theorem round_run {c : Nat} {S a : List T} (h0 : FA c S a) :
    ∃ n, c ≤ n ∧ ∀ L, steps n ⟨app [false, false] L, app [false, false, false, true, false] (E S), .E⟩ =
      some ⟨L, app [false, false, false, true, false, true, false] (E a), .E⟩ := by
  obtain ⟨n0, l0, g0⟩ := h0
  exact ⟨7 + n0 + 16, by omega, fun L => sq (sq (show steps 7 ⟨app [false, false] L, app [false, false, false, true, false] (E S), .E⟩ = some ⟨app [true, false, true, true, false, false, false] L, app [] (E S), .B⟩ from rfl) (g0 (app [true, true, false, false, false] L))) (show steps 16 ⟨app [true, false, false, false] L, app [true, false, false] (E a), .E⟩ = some ⟨app [] L, app [false, false, false, true, false, true, false] (E a), .E⟩ from rfl)⟩

/-- **Every token rule is a run of this machine, in at least the steps that `TVc` counts.** -/
theorem sound {k c w w'} (h : TVc k c w w') : Means k c w w' := by
  induction h with
  | aL _ _ ih1 ih2 => exact aL_FA ih1 ih2
  | aO w => exact aO_FA
  | aI _ ih => exact aI_FA ih
  | aNil => exact aNil_FA
  | axO w => exact axO_FA
  | axI _ ih => exact axI_FA ih
  | axL _ _ ih1 ih2 => exact axL_FA ih1 ih2
  | a1 _ ih => exact a1_FA ih
  | axEnd _ ih => show FA _ [.x] _; unfold FA; rw [E_x_nil]; exact ih
  | hL _ ih => exact ⟨hL_FH1 ih, hL_FH2 ih⟩
  | hO w => exact ⟨hO_FH1, hO_FH2⟩
  | hI _ ih => exact ⟨hI_FH1 ih, hI_FH2 ih⟩
  | hNil => exact ⟨hNil_FH1, hNil_FH2⟩
  | oO w => exact ⟨oO_FO1, oO_FO2⟩
  | oL _ ih => exact ⟨oL_FO1 ih, oL_FO2 ih⟩
  | oI w => exact ⟨oI_FO1, oI_FO2⟩
  | oNil => exact ⟨oNil_FO1, oNil_FO2⟩

/-- After `n` steps the machine is at the start of a round with the tape `x w`. -/
def At (n : Nat) (w : List T) : Prop :=
  steps n H83189.init = some ⟨blank, app [false, false, false, true, false] (E (.x :: w)), .E⟩

theorem next {n w a c} (h : At n w) (g : TVc .A c (.x :: w) a) : ∃ m, n + c ≤ m ∧ At m a := by
  obtain ⟨m, l, hm⟩ := round_run (sound g)
  refine ⟨n + m, by omega, ?_⟩
  have h2 := hm blank
  rw [show app [false, false] blank = blank by simp only [TM.app_cons, TM.app_nil, TM.cons_false_blank]] at h2
  exact sq h h2

/-- **If the program says that `k` rounds from round 9 on take `N` steps, the machine is still running after `N` steps.** -/
theorem still_running {f k N : Nat} (h : far f k N b9 = true) : ∃ c, steps N H83189.init = some c := by
  obtain ⟨m, r, l, h⟩ := P36869.far_sound (At := At) next (n := 7834) (show At 7834 (flat b9) from K83189.round9) h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  exact TM.steps_le _ h

end Q83189
