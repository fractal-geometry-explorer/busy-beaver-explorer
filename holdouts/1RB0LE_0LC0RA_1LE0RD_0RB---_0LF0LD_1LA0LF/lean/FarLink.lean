import Fuel
import Program

/-! # The steps of a round

Machine: 1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF, read on the mirrored tape.  `Link.lean` proves that the token rules are
runs of the machine; here the same is proved with a lower bound for the number of steps, so that `Program.lean` gives lower
bounds for the running time (`still_running`).
-/

namespace P36869

open Z36869 (T TK enc bits pre enc_x_nil)
open L36869 (seq seq3 zc enc_x)
open TM (cons tail blank)

/-- `L36869.Vis` in at least `c` steps. -/
def VisC (c : Nat) (X : L36869.St) (S S' : TM.Tape) : Prop :=
  ∃ n, c ≤ n ∧ ∀ R : TM.Tape, L36869.steps n ⟨tail S, TM.cons (S 0) R, X⟩ = some ⟨S', R, .B⟩

theorem c_a0 (s : TM.Tape) : VisC 1 .A (cons false s) (cons true s) := ⟨1, Nat.le_refl _, fun _ => rfl⟩

theorem c_a1 {c d s e r} (he : VisC c .E s e) (hp : VisC d .B (cons false e) r) : VisC (c + d) .A (cons true s) r := by
  obtain ⟨n, l, hn⟩ := he; obtain ⟨m, k, hm⟩ := hp
  exact ⟨1 + n + m, by omega, fun R => seq3 (c1 := ⟨tail s, cons (s 0) (cons false R), .E⟩) rfl (hn _) (hm _)⟩

theorem c_e00 {c t a} (h : VisC c .A t a) : VisC c .E (cons false (cons false t)) (cons true (cons false a)) := by
  obtain ⟨n, l, hn⟩ := h
  exact ⟨2 + n + 2, by omega, fun R => seq3 (c1 := ⟨tail t, cons (t 0) (cons true (cons false R)), .A⟩) rfl (hn _) rfl⟩

theorem c_e10 {c t e} (h : VisC c .E t e) : VisC c .E (cons true (cons false t)) (cons true (cons false e)) := by
  obtain ⟨n, l, hn⟩ := h
  exact ⟨4 + n + 2, by omega, fun R => seq3 (c1 := ⟨tail t, cons (t 0) (cons true (cons false R)), .E⟩) rfl (hn _) rfl⟩

theorem c_e01 {c d t f r} (hf : VisC c .F (cons true t) f) (hp : VisC d .B (cons false f) r) :
    VisC (c + d) .E (cons false (cons true t)) r := by
  obtain ⟨n, l, hn⟩ := hf; obtain ⟨m, k, hm⟩ := hp
  exact ⟨1 + n + m, by omega, fun R => seq3 (c1 := ⟨t, cons true (cons false R), .F⟩) rfl (hn _) (hm _)⟩

theorem c_f10 {c u a} (h : VisC c .A u a) : VisC c .F (cons true (cons false u)) (cons true (cons false a)) := by
  obtain ⟨n, l, hn⟩ := h
  exact ⟨2 + n + 2, by omega, fun R => seq3 (c1 := ⟨tail u, cons (u 0) (cons true (cons false R)), .A⟩) rfl (hn _) rfl⟩

theorem c_p0 {c v e} (h : VisC c .E v e) : VisC c .B (cons false (cons false v)) (cons true (cons false e)) := by
  obtain ⟨n, l, hn⟩ := h
  exact ⟨2 + n + 2, by omega, fun R => seq3 (c1 := ⟨tail v, cons (v 0) (cons true (cons false R)), .E⟩) rfl (hn _) rfl⟩

theorem c_p1 (v : TM.Tape) : VisC 0 .B (cons false (cons true v)) (cons false (cons false v)) :=
  ⟨3, by omega, fun _ => rfl⟩

/-- What a token visit means for the machine, with the steps it takes at least. -/
def MeansC : TK → Nat → List T → List T → Prop
  | .A, c, w, w' => VisC c .A (enc w) (enc w')
  | .Eh, c, w, w' => VisC c .E (enc w) (cons true (cons false (enc w')))
  | .E0, c, w, w' => VisC c .E (cons false (enc w)) (enc w')

/-- **Every token rule is a run of the machine, in at least the steps that `TVc` counts.** -/
theorem soundC {k c w w'} (h : TVc k c w w') : MeansC k c w w' := by
  have a_blank : VisC 1 .A blank (cons true blank) := by
    have h := c_a0 blank; rwa [TM.cons_false_blank] at h
  have e_blank : VisC 1 .E blank (cons true (cons false (cons true blank))) := by
    have h := c_e00 a_blank; rwa [TM.cons_false_blank, TM.cons_false_blank] at h
  have eI : enc [T.I] = cons true blank := by
    show Z36869.cons true (Z36869.cons false (Z36869.cons false blank)) = _
    rw [zc, TM.cons_false_blank, TM.cons_false_blank]
  induction h with
  | aL _ _ ih1 ih2 => simp only [MeansC, enc, bits, pre, zc] at *; exact c_a1 (c_e01 (c_f10 ih1) (c_p1 _)) (c_p0 (c_e00 ih2))
  | aO w => simp only [MeansC, enc, bits, pre, zc] at *; exact c_a0 _
  | aI _ ih => simp only [MeansC, enc, bits, pre, zc] at *; exact c_a1 (c_e00 ih) (c_p1 _)
  | aNil => show VisC 1 .A blank _; rw [eI]; exact a_blank
  | axO w => simp only [MeansC, enc, bits, pre, zc] at *; exact c_a1 (c_e00 (c_a0 _)) (c_p1 _)
  | axI _ ih =>
    simp only [MeansC, enc, bits, pre, zc] at *
    obtain ⟨n, l, h⟩ := c_a1 (c_e01 (c_f10 (c_a0 _)) (c_p1 _)) (c_p0 (c_e00 (c_a1 ih (c_p1 _))))
    exact ⟨n, by omega, h⟩
  | axL _ _ ih1 ih2 => simp only [MeansC, enc, bits, pre, zc] at *; exact c_a1 (c_e01 (c_f10 ih1) (c_p1 _)) (c_p0 (c_e00 ih2))
  | a1 _ ih => simp only [MeansC, enc, bits, pre, zc] at *; exact c_a1 ih (c_p1 _)
  | axEnd _ ih => show VisC _ .A (enc [.x]) _; rw [enc_x_nil]; exact ih
  | hL _ ih => simp only [MeansC, enc, bits, pre, zc] at *; exact c_e10 (c_e10 ih)
  | hO w => simp only [MeansC, enc, bits, pre, zc] at *; exact c_e00 (c_a0 _)
  | hI _ ih => simp only [MeansC, enc, bits, pre, zc] at *; exact c_e10 ih
  | hNil => show VisC 1 .E blank (cons true (cons false (enc [T.I]))); rw [eI]; exact e_blank
  | oO w => simp only [MeansC, enc, bits, pre, zc] at *; exact c_e00 (c_a0 _)
  | oL _ ih => simp only [MeansC, enc, bits, pre, zc] at *; exact c_e01 (c_f10 ih) (c_p1 _)
  | oI w => simp only [MeansC, enc, bits, pre, zc] at *; exact c_e01 (c_f10 (c_a0 _)) (c_p1 _)
  | oNil =>
    have e : enc [T.L] = cons true (cons false (cons true blank)) := by
      show Z36869.cons true (Z36869.cons false (Z36869.cons true (Z36869.cons false blank))) = _
      rw [zc, TM.cons_false_blank]
    show VisC 1 .E (cons false blank) _
    rw [e, TM.cons_false_blank]; exact e_blank

/-- After `n` steps the machine is at the start of a round with the tape `x w`. -/
def At (n : Nat) (w : List T) : Prop :=
  L36869.steps n H36869.init = some ⟨cons false (enc (.x :: w)), blank, .A⟩

theorem next {n w a c} (h : At n w) (g : TVc .A c (.x :: w) a) : ∃ m, n + c ≤ m ∧ At m a := by
  obtain ⟨m, l, hm⟩ := c_e00 (soundC g)
  refine ⟨n + (6 + m + 1), by omega, ?_⟩
  have h3 : L36869.steps 1 ⟨cons true (cons false (enc a)), cons true (cons false blank), .B⟩ =
      some ⟨cons false (cons true (cons false (enc a))), blank, .A⟩ := by
    conv => rhs; rw [← TM.cons_false_blank]
    rfl
  have h4 : L36869.steps (6 + m + 1) ⟨cons false (enc (.x :: w)), blank, .A⟩ =
      some ⟨cons false (cons true (cons false (enc a))), blank, .A⟩ := seq3 (c1 := ⟨cons false (enc (.x :: w)), cons false (cons true (cons false blank)), .E⟩) rfl (hm _) h3
  show L36869.steps _ _ = _
  rw [enc_x]
  exact seq h h4

/-- **If the program says that `k` rounds from round 9 on take `N` steps, the machine is still running after `N` steps.** -/
theorem still_running {f k N : Nat} (h : far f k N b9 = true) : ∃ c, L36869.steps N H36869.init = some c := by
  obtain ⟨m, r, l, h⟩ := far_sound (At := At) next (n := 5848) (show At 5848 (flat b9) from F36869.round9) h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  exact TM.steps_le _ h


end P36869
