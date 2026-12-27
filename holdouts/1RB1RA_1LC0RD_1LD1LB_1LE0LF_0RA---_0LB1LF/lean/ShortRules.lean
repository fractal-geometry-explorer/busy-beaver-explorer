import Machine

/-!
# 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF: eleven short rules that cover every trip

Written by hand (27 December 2026).  Write `A>r` for the head in state A on the first cell of `r`, and `l<B r`, `l<F r`
for the head in B or F on the last cell of `l`.  From any of these forms the machine is back in one of them after at
most 8 steps, by one of these rules, unless the tape is `1000<B`, which halts:

    A>1 -> 1A>          A>00 -> <B 11         A>010 -> 101A>          A>011 -> 01A>0
    1<B0 -> 01A>        1<B1 -> <B 00         10<B -> <B 11           100<B -> <F 011
    0000<B -> 0A>111    1<F -> <F 1           0<F -> <B 0

Except for the F rules this is the list of 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE, whose table differs in one entry.
`halts_iff` says that a run from one of the forms halts exactly when it meets `1000<B`.
-/

namespace H99431

open TM

/-- `l A> r`. -/
abbrev AR (l r : Tape) : Config := ⟨l, r, .A⟩
/-- `l x <B r`: the head is in state B on the cell `x`. -/
abbrev BL (l : Tape) (x : Bool) (r : Tape) : Config := ⟨l, cons x r, .B⟩

/-- `l x <F r`: the head is in state F on the cell `x`. -/
abbrev FL (l : Tape) (x : Bool) (r : Tape) : Config := ⟨l, cons x r, .F⟩

theorem a_one (l r : Tape) : steps 1 (AR l (cons true r)) = some (AR (cons true l) r) := rfl

theorem a_00 (l r : Tape) (x : Bool) :
    steps 3 (AR (cons x l) (cons false (cons false r))) = some (BL l x (cons true (cons true r))) := rfl

theorem a_010 (l r : Tape) :
    steps 5 (AR l (cons false (cons true (cons false r)))) =
      some (AR (cons true (cons false (cons true l))) r) := rfl

theorem a_011 (l r : Tape) :
    steps 8 (AR l (cons false (cons true (cons true r)))) =
      some (AR (cons true (cons false l)) (cons false r)) := rfl

theorem b_turn (l r : Tape) :
    steps 4 (BL l true (cons false r)) = some (AR (cons true (cons false l)) r) := rfl

theorem b_11 (l r : Tape) (x : Bool) :
    steps 3 (BL (cons x l) true (cons true r)) = some (BL l x (cons false (cons false r))) := rfl

theorem b_10 (l r : Tape) (x : Bool) :
    steps 2 (BL (cons true (cons x l)) false r) = some (BL l x (cons true (cons true r))) := rfl

theorem b_100 (l r : Tape) (x : Bool) :
    steps 3 (BL (cons false (cons true (cons x l))) false r) =
      some (FL l x (cons false (cons true (cons true r)))) := rfl

theorem f_1 (l r : Tape) (x : Bool) : steps 1 (FL (cons x l) true r) = some (FL l x (cons true r)) := rfl

theorem f_0 (l r : Tape) (x : Bool) : steps 1 (FL (cons x l) false r) = some (BL l x (cons false r)) := rfl

theorem b_0000 (l r : Tape) :
    steps 4 (BL (cons false (cons false (cons false l))) false r) =
      some (AR (cons false l) (cons true (cons true (cons true r)))) := rfl

/-- `1000<B` halts. -/
theorem b_1000 (l r : Tape) :
    steps 4 (BL (cons false (cons false (cons true l))) false r) = none := rfl

/-- One of the three forms. -/
def Form (c : Config) : Prop := (∃ l r, c = AR l r) ∨ (∃ l x r, c = BL l x r) ∨ (∃ l x r, c = FL l x r)

/-- `1000<B`. -/
def Halting (c : Config) : Prop := ∃ l r, c = BL (cons false (cons false (cons true l))) false r

theorem split (t : Tape) : ∃ x u, t = cons x u := ⟨t 0, tail t, funext fun n => by cases n <;> rfl⟩

/-- From any form the machine reaches one of the forms again after 1 to 8 steps, unless it is at `1000<B`. -/
theorem next_form (c : Config) (h : Form c) :
    Halting c ∨ ∃ k c', 1 ≤ k ∧ k ≤ 8 ∧ steps k c = some c' ∧ Form c' := by
  rcases h with ⟨l, r, rfl⟩ | ⟨l, x, r, rfl⟩ | ⟨l, x, r, rfl⟩
  · obtain ⟨a, r, rfl⟩ := split r
    cases a with
    | true => exact .inr ⟨1, _, by decide, by decide, a_one l r, .inl ⟨_, _, rfl⟩⟩
    | false =>
      obtain ⟨b, r, rfl⟩ := split r
      cases b with
      | false =>
        obtain ⟨y, l, rfl⟩ := split l
        exact .inr ⟨3, _, by decide, by decide, a_00 l r y, .inr (.inl ⟨_, _, _, rfl⟩)⟩
      | true =>
        obtain ⟨d, r, rfl⟩ := split r
        cases d with
        | false => exact .inr ⟨5, _, by decide, by decide, a_010 l r, .inl ⟨_, _, rfl⟩⟩
        | true => exact .inr ⟨8, _, by decide, by decide, a_011 l r, .inl ⟨_, _, rfl⟩⟩
  · obtain ⟨y, l, rfl⟩ := split l
    cases x with
    | true =>
      obtain ⟨a, r, rfl⟩ := split r
      cases a with
      | false => exact .inr ⟨4, _, by decide, by decide, b_turn _ r, .inl ⟨_, _, rfl⟩⟩
      | true => exact .inr ⟨3, _, by decide, by decide, b_11 l r y, .inr (.inl ⟨_, _, _, rfl⟩)⟩
    | false =>
      obtain ⟨z, l, rfl⟩ := split l
      cases y with
      | true => exact .inr ⟨2, _, by decide, by decide, b_10 l r z, .inr (.inl ⟨_, _, _, rfl⟩)⟩
      | false =>
        obtain ⟨w, l, rfl⟩ := split l
        cases z with
        | true => exact .inr ⟨3, _, by decide, by decide, b_100 l r w, .inr (.inr ⟨_, _, _, rfl⟩)⟩
        | false =>
          cases w with
          | true => exact .inl ⟨l, r, rfl⟩
          | false => exact .inr ⟨4, _, by decide, by decide, b_0000 l r, .inl ⟨_, _, rfl⟩⟩
  · obtain ⟨y, l, rfl⟩ := split l
    cases x with
    | true => exact .inr ⟨1, _, by decide, by decide, f_1 l r y, .inr (.inr ⟨_, _, _, rfl⟩)⟩
    | false => exact .inr ⟨1, _, by decide, by decide, f_0 l r y, .inr (.inl ⟨_, _, _, rfl⟩)⟩

/-- The configuration `c` runs into `1000<B`. -/
def Meets1000 (c : Config) : Prop := ∃ n c', steps n c = some c' ∧ Halting c'

theorem defined_of_not_meets : ∀ (n : Nat) (c : Config), Form c → ¬ Meets1000 c → ∃ c', steps n c = some c' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c hc hm
    rcases next_form c hc with hh | ⟨k, d, h1, _, hs, hd⟩
    · exact absurd ⟨0, c, rfl, hh⟩ hm
    · by_cases hnk : n ≤ k
      · have e : k = n + (k - n) := by omega
        rw [e] at hs
        exact steps_le trans hs
      · obtain ⟨c', hc'⟩ := ih (n - k) (by omega) d hd (fun ⟨m, x, hx, hX⟩ => hm ⟨k + m, x, steps_seq trans hs hx, hX⟩)
        exact ⟨c', steps_congr trans (by omega) (steps_seq trans hs hc')⟩

/-- A run from one of the forms halts exactly when it meets `1000<B`. -/
theorem halts_iff (c : Config) (hc : Form c) : TM.Halts trans c ↔ Meets1000 c := by
  constructor
  · intro h
    exact Classical.byContradiction fun hm =>
      TM.not_halts_of_forall trans (fun n => defined_of_not_meets n c hc hm) h
  · rintro ⟨n, c', hs, l, r, rfl⟩
    refine Classical.byContradiction fun hn => ?_
    have h4 : steps (n + 3) c = some ⟨l, cons true (cons true (cons true (cons true r))), .E⟩ :=
      steps_seq trans hs rfl
    exact hn ⟨n + 3, _, h4, rfl⟩

/-- From blank tape the machine halts exactly when its run meets `1000<B`. -/
theorem blank_halts_iff : HaltsFromBlank ↔ Meets1000 init := halts_iff init (.inl ⟨_, _, rfl⟩)

end H99431
