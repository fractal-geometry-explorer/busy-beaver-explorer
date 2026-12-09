import TM.Insert
import TM.Sync

/-!
# Two runs that differ only left of a cut, where the left part is a shield

Cut the tape at a fixed cell.  `P Ls Ll` relates two possible contents of the part left of the cut (as left streams,
nearest cell first).  `Shield δ P` says: whenever the head crosses the cut leftwards (in any state that a left move
can enter), with related left parts, both runs come back across the cut in the same state, without ever looking
right of the cut, and leave related left parts.  Nothing is assumed about the part right of the cut: it may be any
tape, and the head may do anything there.

* `halts_iff_of_shield`: if `Shield δ P` and `P Ls Ll`, two configurations that have the same cells right of the
  cut, the same head position right of the cut and the same state, and left parts `Ls` and `Ll`, halt together.

Kernel only (no `native_decide`).
-/

namespace TM

set_option linter.unusedSectionVars false

variable {Q : Type} [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q))

/-- `P` is a shield: every visit to the left part, from either related content, returns across the cut in the same
state, for every tape right of the cut, with related new contents. -/
def Shield (P : Tape → Tape → Prop) : Prop :=
  ∀ Ls Ll, P Ls Ll → ∀ (s : Q) (b w : Bool) (q : Q), δ s b = some (w, .L, q) →
    ∃ ks kl s' Ls' Ll', P Ls' Ll' ∧ ∀ R : Tape,
      steps δ ks ⟨tail Ls, cons (Ls 0) R, q⟩ = some ⟨Ls', R, s'⟩ ∧
      steps δ kl ⟨tail Ll, cons (Ll 0) R, q⟩ = some ⟨Ll', R, s'⟩

/-- The relation with its sides exchanged is a shield too. -/
theorem shield_flip {P : Tape → Tape → Prop} (h : Shield δ P) : Shield δ (fun a b => P b a) := by
  intro Ls Ll hp s b w q hq
  obtain ⟨ks, kl, s', Ls', Ll', hp', hr⟩ := h Ll Ls hp s b w q hq
  exact ⟨kl, ks, s', Ll', Ls', hp', fun R => ⟨(hr R).2, (hr R).1⟩⟩

/-- One direction: a halt of the run from the first left part gives a halt of the run from the second. -/
theorem shield_fwd {P : Tape → Tape → Prop} (hS : Shield δ P) :
    ∀ (n : Nat) (Ls Ll : Tape) (lw : List Bool) (R : Tape) (s : Q) (ch : Cfg Q), P Ls Ll →
      steps δ n ⟨app lw Ls, R, s⟩ = some ch → step δ ch = none → Halts δ ⟨app lw Ll, R, s⟩ := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro Ls Ll lw R s ch hp h1 h2
    rcases hd : δ s (R 0) with _ | ⟨w, d, s'⟩
    · exact ⟨0, _, rfl, by simp [step, hd]⟩
    · cases n with
      | zero =>
        simp at h1; subst h1; simp only [step, hd] at h2; cases d <;> simp at h2
      | succ n =>
        cases d with
        | R =>
          have hs : ∀ L : Tape, step δ ⟨app lw L, R, s⟩ = some ⟨app (w :: lw) L, tail R, s'⟩ := by
            intro L; simp [step, hd]
          rw [steps_succ_of_step δ n (hs Ls)] at h1
          exact Sync.halts_of_steps δ (steps_one δ (hs Ll)) (ih n (by omega) Ls Ll (w :: lw) (tail R) s' ch hp h1 h2)
        | L =>
          cases lw with
          | cons b lw' =>
            have hs : ∀ L : Tape, step δ ⟨app (b :: lw') L, R, s⟩ =
                some ⟨app lw' L, cons b (cons w (tail R)), s'⟩ := by
              intro L; simp [step, hd]
            rw [steps_succ_of_step δ n (hs Ls)] at h1
            exact Sync.halts_of_steps δ (steps_one δ (hs Ll))
              (ih n (by omega) Ls Ll lw' (cons b (cons w (tail R))) s' ch hp h1 h2)
          | nil =>
            have hs : ∀ L : Tape, step δ ⟨app [] L, R, s⟩ =
                some ⟨tail L, cons (L 0) (cons w (tail R)), s'⟩ := by
              intro L; simp [step, hd]
            rw [steps_succ_of_step δ n (hs Ls)] at h1
            obtain ⟨ks, kl, s'', Ls', Ll', hp', hr⟩ := hS Ls Ll hp s (R 0) w s' hd
            obtain ⟨hks, hrest⟩ := Sync.halt_after δ (hr (cons w (tail R))).1 h1 h2
            have hl := ih (n - ks) (by omega) Ls' Ll' [] (cons w (tail R)) s'' ch hp' hrest h2
            exact Sync.halts_of_steps δ (steps_one δ (hs Ll)) (Sync.halts_of_steps δ (hr (cons w (tail R))).2 hl)

/-- **The two runs halt together.** -/
theorem halts_iff_of_shield {P : Tape → Tape → Prop} (hS : Shield δ P) {Ls Ll : Tape} (hp : P Ls Ll)
    (lw : List Bool) (R : Tape) (s : Q) : Halts δ ⟨app lw Ls, R, s⟩ ↔ Halts δ ⟨app lw Ll, R, s⟩ := by
  constructor
  · rintro ⟨n, ch, h1, h2⟩; exact shield_fwd δ hS n Ls Ll lw R s ch hp h1 h2
  · rintro ⟨n, ch, h1, h2⟩
    exact shield_fwd δ (shield_flip δ hS) n Ll Ls lw R s ch hp h1 h2

end TM
