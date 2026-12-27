import Seg

/-!
# Chaining segments

Ninth piece of the certificate (`CERT_PLAN.md`).  A segment theorem gives the list run up to the normal form of a
crossing state (`Reach`).  Segments compose (`Reach.trans`), and the normal form does not change the tape
(`cfg_nf`), so a chain from the start to a packed state `ps` and a halt from `cfg (absP ps)` give the halt from
blank tape (`halts_of_chain`).
-/

open TM

namespace H58953

/-- `n` list steps lead from `a` to `b`, up to the normal form. -/
def Reach (n : Nat) (a b : AS) : Prop := ∃ X, arun n a = some X ∧ nfA X = nfA b

theorem Reach.trans {n m : Nat} {a b c : AS} (h1 : Reach n a b) (h2 : Reach (m + 1) b c) :
    Reach (n + (m + 1)) a c := by
  obtain ⟨X, hX, eX⟩ := h1
  obtain ⟨Y, hY, eY⟩ := h2
  refine ⟨Y, ?_, eY⟩
  rw [arun_add, hX]
  show arun (m + 1) X = some Y
  rw [← arun_nf, eX, arun_nf]
  exact hY

theorem reach_seg (P : Par) (N H H2 : Nat) (ps ps' : PS) (h : segRun P N H H2 ps = some ps') :
    Reach N (absP ps) (absP ps') := segRun_sound P N H H2 ps ps' h

theorem zl2_nfO (O : List Bool) : ∀ (N : List Bool) (X : Tape),
    zl2 (nfO N O).1 (cons true (zl2 (nfO N O).2 X)) = zl2 N (cons true (zl2 O X)) := by
  induction O with
  | nil => intro N X; rfl
  | cons a O ih =>
    intro N X
    cases a with
    | false =>
      show zl2 (nfO (N ++ [false]) O).1 (cons true (zl2 (nfO (N ++ [false]) O).2 X)) = _
      rw [ih, zl2_append]
      rfl
    | true => rfl

theorem cfg_nf (a : AS) : cfg (nfA a) = cfg a := by
  cases a with
  | T w p s r => rfl
  | T2 N O p s r =>
    show Turn2 (nfO N O).1 (nfO N O).2 p s (rt r) = Turn2 N O p s (rt r)
    unfold Turn2
    rw [zl2_nfO]
  | EO W Z p =>
    cases Z with
    | none => rfl
    | some O =>
      show (⟨zl2 (nfO W O).1 (cons true (zl2 (nfO W O).2 (pre p))), cons true blank, .A⟩ : Config) =
        ⟨zl2 W (cons true (zl2 O (pre p))), cons true blank, .A⟩
      rw [zl2_nfO]

/-- **The halt from a chain of segments.** -/
theorem halts_of_chain (n : Nat) (ps : PS) (hr : Reach n (absP P0) (absP ps)) (hh : Halts trans (cfg (absP ps))) :
    HaltsFromBlank := by
  obtain ⟨X, hX, eX⟩ := hr
  rw [absP_P0] at hX
  apply halts_of_list_run n X hX
  have : cfg X = cfg (absP ps) := by rw [← cfg_nf X, eX, cfg_nf]
  rw [this]; exact hh

end H58953
