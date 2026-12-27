import Defect
import LaneRounds

/-! # The steps of a round

Machine: 1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF, read on the mirrored tape.  `Defect.lean` proves that the rules are runs of
the machine; here the same is proved with a lower bound for the number of steps, so that `LaneRounds.lean` gives lower bounds
for the running time (`still_running`).
-/

set_option linter.unusedSimpArgs false

namespace P17826

open Z36869 (T enc bits pre enc_x_nil enc_one_nil)
open D17826 (steps seq zc At blank3 enc_x)
open P36869 (flat)
open TM (cons tail blank)

/-- `D17826.Vis` in at least `c` steps. -/
def VisC (c : Nat) (S S' : TM.Tape) : Prop :=
  ∃ n, c ≤ n ∧ ∀ L : TM.Tape, steps n ⟨cons true (cons false L), S, .C⟩ =
    some ⟨tail L, cons (L 0) (cons true (cons false S')), .A⟩

theorem vis1 {c : Nat} {S T a S' : TM.Tape} (F : TM.Tape → TM.Tape) (n m : Nat) (h : VisC c T a)
    (h1 : ∀ L, steps n ⟨cons true (cons false L), S, .C⟩ = some ⟨cons true (cons false (F L)), T, .C⟩)
    (h2 : ∀ L, steps m ⟨tail (F L), cons (F L 0) (cons true (cons false a)), .A⟩ =
      some ⟨tail L, cons (L 0) (cons true (cons false S')), .A⟩) : VisC c S S' := by
  obtain ⟨k, hk, H⟩ := h
  exact ⟨n + k + m, by omega, fun L => seq (seq (h1 L) (H (F L))) (h2 L)⟩

theorem vis2 {c d : Nat} {S T a b S' : TM.Tape} (F G : TM.Tape → TM.Tape) (n k m : Nat) (h : VisC c T a) (h' : VisC d a b)
    (h1 : ∀ L, steps n ⟨cons true (cons false L), S, .C⟩ = some ⟨cons true (cons false (F L)), T, .C⟩)
    (h2 : ∀ L, steps k ⟨tail (F L), cons (F L 0) (cons true (cons false a)), .A⟩ =
      some ⟨cons true (cons false (G L)), a, .C⟩)
    (h3 : ∀ L, steps m ⟨tail (G L), cons (G L 0) (cons true (cons false b)), .A⟩ =
      some ⟨tail L, cons (L 0) (cons true (cons false S')), .A⟩) : VisC (c + d) S S' := by
  obtain ⟨p, hp, H⟩ := h
  obtain ⟨q, hq, H'⟩ := h'
  exact ⟨n + p + k + q + m, by omega, fun L => seq (seq (seq (seq (h1 L) (H (F L))) (h2 L)) (H' (G L))) (h3 L)⟩

theorem v0 (s : TM.Tape) : VisC 1 (cons false s) (cons true s) := ⟨3, by omega, fun _ => rfl⟩

theorem vI {c s a} (h : VisC c s a) :
    VisC c (cons true (cons false (cons false s))) (cons false (cons false (cons false a))) :=
  vis1 (fun L => cons true (cons true (cons false L))) 5 7 h (fun _ => rfl) (fun _ => rfl)

theorem vL {c d s a b} (h : VisC c s a) (h' : VisC d a b) :
    VisC (c + d) (cons true (cons false (cons true (cons false s)))) (cons true (cons false (cons true (cons false b)))) :=
  vis2 (fun L => cons false (cons true (cons true (cons false L))))
    (fun L => cons true (cons true (cons true (cons false L)))) 6 3 16 h h' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem vIO {c d s a b} (h : VisC c s a) (h' : VisC d a b) :
    VisC (c + d) (cons true (cons true (cons false (cons false (cons false (cons false (cons false s)))))))
      (cons false (cons false (cons false (cons true (cons false (cons true (cons false b))))))) :=
  vis2 (fun L => cons false (cons true (cons true (cons false (cons true (cons true (cons false L)))))))
    (fun L => cons true (cons true (cons true (cons false (cons true (cons true (cons false L))))))) 23 3 23 h h'
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem vII {c s a} (h : VisC c (cons true s) a) :
    VisC c (cons true (cons true (cons false (cons false (cons true (cons false (cons false s)))))))
      (cons false (cons false (cons false (cons true (cons false (cons false a)))))) :=
  vis1 (fun L => cons true (cons true (cons false (cons false (cons true (cons false L)))))) 16 20 h
    (fun _ => rfl) (fun _ => rfl)

theorem vIL {c d s a b} (h : VisC c (cons true (cons false s)) a) (h' : VisC d a b) :
    VisC (c + d) (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false s))))))))
      (cons false (cons false (cons false (cons true (cons false (cons false b)))))) :=
  vis2 (fun L => cons false (cons true (cons false (cons false (cons true (cons false L))))))
    (fun L => cons true (cons true (cons false (cons false (cons true (cons false L)))))) 10 3 20 h h'
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- **Every rule is a visit of the machine, in at least the steps that `TVc` counts.** -/
theorem soundC {c w a} (h : TVc c w a) : VisC c (enc w) (enc a) := by
  induction h with
  | aL _ _ h1 h2 => simp only [enc, bits, pre, zc] at *; exact vL h1 h2
  | aO w => simp only [enc, bits, pre, zc]; exact v0 _
  | aI _ h1 => simp only [enc, bits, pre, zc] at *; exact vI h1
  | aNil =>
    have h := v0 blank
    have e : enc [.I] = cons true blank := by
      show Z36869.cons true (Z36869.cons false (Z36869.cons false blank)) = _
      rw [zc, TM.cons_false_blank, TM.cons_false_blank]
    rw [e]; rw [TM.cons_false_blank] at h; exact h
  | xO w => simp only [enc, bits, pre, zc]; exact vI (v0 _)
  | xI _ h1 =>
    simp only [enc, bits, pre, zc] at *
    obtain ⟨n, l, h⟩ := vL (v0 _) h1
    exact ⟨n, by omega, h⟩
  | axL _ _ h1 h2 => simp only [enc, bits, pre, zc] at *; exact vL h1 h2
  | xEnd _ h1 => rw [enc_x_nil]; exact h1
  | oO w => simp only [enc, bits, pre, zc]; exact vI (v0 _)
  | oL w => simp only [enc, bits, pre, zc]; exact ⟨9, by omega, fun _ => rfl⟩
  | oIO _ _ h1 h2 => simp only [enc, bits, pre, zc] at *; exact vIO h1 h2
  | oII _ h1 => simp only [enc, bits, pre, zc] at *; exact vII h1
  | oIL _ _ h1 h2 => simp only [enc, bits, pre, zc] at *; exact vIL h1 h2
  | oIEnd _ _ h1 h2 =>
    have e : enc [.one, .I] = enc [.one, .I, .O] := by
      simp only [enc, bits, pre, zc]
      show _ = cons true (cons true (cons false (cons false (cons false (cons false (cons false blank))))))
      rw [blank3]; rfl
    rw [e]
    simp only [enc, bits, pre, zc] at *
    exact vIO h1 h2
  | oEnd _ h1 => rw [enc_one_nil]; exact h1

/-- After `n` steps the machine is at the start of a round with the tape `x w`. -/
def Start (n : Nat) (w : List T) : Prop := steps n H17826.init = some (At (enc (.x :: w)))

theorem next {n w a b c} (h : Start n w) (g : TVc c (.x :: w) a) (e : enc a = enc b) :
    ∃ m, n + c ≤ m ∧ Start m b := by
  obtain ⟨m, l, hm⟩ := soundC g
  refine ⟨n + (m + 5), by omega, ?_⟩
  show steps _ _ = _
  rw [enc_x, ← e]
  exact seq h (seq (hm (cons true blank)) rfl)

/-- **If the program says that `k` rounds from round 13 on take `N` steps, the machine is still running after `N` steps.** -/
theorem still_running {f k N : Nat} (h : far f k N b13 = true) : ∃ c, steps N H17826.init = some c := by
  obtain ⟨m, r, l, h⟩ := far_sound (At := Start) next (n := 133679) (show Start 133679 (flat b13) from D17826.round13) h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  exact TM.steps_le _ h

end P17826
