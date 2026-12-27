import Rules
import RunMap

/-!
# The program `next` follows the machine

`cfg` is the tape a position of the program stands for, `next_spec` says that one move of the program is a run of the machine,
`go_blank` that a run of the program from the tape after 138 steps bounds the time without a halt from blank tape.
-/

namespace H8646

open TM

/-- The tape of a list of runs, starting on the first cell of the first run. -/
def den : Runs → Tape
  | .nil => blank
  | .run r L => rep r [true] (cons false (den L))
  | .ones m L => rep (m + 1) [true, false] (den L)

def cfg (f : Bool) (x : Nat) (L R : Runs) : Config :=
  if f then ⟨cons false (den L), rep x [true] (cons false (den R)), .F⟩
  else ⟨rep x [true] (cons false (den L)), cons true (cons false (den R)), .C⟩

/-! ## The lists -/

theorem den_pushOnes (m : Nat) (L : Runs) : den (pushOnes m L) = rep (m + 1) [true, false] (den L) := by
  unfold pushOnes
  split
  · show rep _ _ _ = rep _ _ (rep _ _ _)
    rw [← rep_add]; congr 1; omega
  · rfl

theorem den_pushN (n : Nat) (L : Runs) : den (pushN n L) = rep n [true, false] (den L) := by
  unfold pushN
  split
  · next h => subst h; rfl
  · rw [den_pushOnes]; congr 1; omega

theorem den_push (r : Nat) (L : Runs) : den (push r L) = rep r [true] (cons false (den L)) := by
  unfold push
  split
  · next h => subst h; exact den_pushOnes 0 L
  · rfl

/-- `pop` takes the nearest run off the tape. -/
theorem pop_spec (L : Runs) : ∃ (y : Nat) (T : Runs), den L = rep y [true] (cons false (den T)) ∧
    ∀ (α : Type) (K : Nat → Runs → α), pop L K = K y T := by
  cases L with
  | nil => exact ⟨0, .nil, cons_false_blank.symm, fun _ _ => rfl⟩
  | run r T => exact ⟨r, T, rfl, fun _ _ => rfl⟩
  | ones m T =>
    refine ⟨1, if m = 0 then T else .ones (m - 1) T, ?_, fun _ _ => rfl⟩
    cases m with
    | zero => rfl
    | succ m => rfl

theorem ones_snoc (n : Nat) (X : Tape) : rep n [true] (cons true X) = rep (n + 1) [true] X := rep_app_comm n [true] X
theorem ones_pairs (n : Nat) (X : Tape) : rep n [true, true] X = rep (2 * n) [true] X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih]; rfl
theorem gap_ones (n : Nat) (X : Tape) : rep n [false, true] (cons false X) = cons false (rep n [true, false] X) :=
  (rep_rotate n [false] [true, false] [false, true] rfl X).symm
theorem fours (n : Nat) (X : Tape) : rep n [false, true, false, true] X = rep (2 * n) [false, true] X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih]; rfl
/-- `n` single ones and a run of `x + 1` on the left, behind a gap. -/
theorem left_ones (n x : Nat) (X : Tape) :
    rep (n + 1) [false, true] (rep x [true] X) = cons false (rep n [true, false] (rep (x + 1) [true] X)) :=
  (rep_app_comm n [false, true] _).symm.trans (gap_ones n _)

/-! ## The moves -/

theorem Ge.of {a b b' : Config} {n m : Nat} (h : steps n a = some b) (e : b = b') (hm : m ≤ n) : ReachGe trans a b' m :=
  ⟨n, hm, e ▸ h⟩

/-- The state in which a walk to the left arrives. -/
def bd (s : Nat) : St := if s % 2 = 0 then .B else .D

theorem bd_congr {s t : Nat} (h : s % 2 = t % 2) : bd s = bd t := by unfold bd; rw [h]

theorem bd_step (s : Nat) (V X : Tape) (c : Bool) :
    steps 1 ⟨cons c V, cons true X, bd s⟩ = some ⟨V, cons c (cons true X), bd (s + 1)⟩ := by
  unfold bd
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega)]; rfl
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl

/-- B and D walk over a run and arrive at the gap behind it. -/
theorem walk_bd (y : Nat) : ∀ (s : Nat) (V X : Tape),
    steps (y + 1) ⟨rep y [true] (cons false V), cons true X, bd s⟩ = some ⟨V, cons false (rep (y + 1) [true] X), bd (s + y + 1)⟩ := by
  induction y with
  | zero => intro s V X; exact bd_step s V X false
  | succ y ih =>
    intro s V X
    have h := steps_seq trans (bd_step s (rep y [true] (cons false V)) X true) (ih (s + 1) V (cons true X))
    rw [ones_snoc] at h
    have e : 1 + (y + 1) = y + 1 + 1 := by omega
    have e2 : s + 1 + y + 1 = s + (y + 1) + 1 := by omega
    rw [e, e2] at h; exact h

/-- C zigzags over its run and joins the run behind it. -/
theorem c_spec (x y : Nat) (L R T : Runs) (hL : den L = rep y [true] (cons false (den T))) :
    ReachGe trans (cfg false x L R)
      ⟨den T, cons false (rep (y + x % 2 + 2) [true] (cons false (den (pushN (x / 2) R)))), bd (x + y)⟩ (2 * x + 4) := by
  have hx := Nat.mod_add_div x 2
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have z := zigzag (x / 2) (cons false (den L)) (cons false (den R))
    rw [ones_pairs, gap_ones, ← den_pushN, show 2 * (x / 2) = x by omega] at z
    have w : steps (4 + y) ⟨cons false (den L), cons true (cons false (den (pushN (x / 2) R))), .C⟩
        = some ⟨den T, cons false (rep (y + 2) [true] (cons false (den (pushN (x / 2) R)))), bd (0 + y)⟩ := by
      rw [hL]
      cases y with
      | zero => exact bridge_0 _ _
      | succ y =>
        have b := steps_seq trans (bridge_1 (rep y [true] (cons false (den T))) (cons false (den (pushN (x / 2) R))))
          (walk_bd y 0 (den T) (cons true (cons true (cons false (den (pushN (x / 2) R))))))
        rw [ones_snoc, ones_snoc] at b
        exact b
    refine Ge.of (steps_seq trans z w) ?_ (by omega)
    rw [h, bd_congr (show (0 + y) % 2 = (x + y) % 2 by omega)]
  · have z := zigzag (x / 2) (cons true (cons false (den L))) (cons false (den R))
    rw [ones_pairs, ones_snoc, gap_ones, ← den_pushN, show 2 * (x / 2) + 1 = x by omega] at z
    have w : steps 8 ⟨cons true (cons false (den L)), cons true (cons false (den (pushN (x / 2) R))), .C⟩
        = some ⟨den L, cons true (cons true (cons true (cons false (den (pushN (x / 2) R))))), bd 0⟩ := rfl
    have v := walk_bd y 0 (den T) (cons true (cons true (cons false (den (pushN (x / 2) R)))))
    rw [← hL, ones_snoc, ones_snoc] at v
    refine Ge.of (steps_seq trans (steps_seq trans z w) v) ?_ (by omega)
    rw [h, bd_congr (show (0 + y + 1) % 2 = (x + y) % 2 by omega)]

/-- D on a gap: the gap moves one cell to the right. -/
theorem d_spec (r k : Nat) (T R T' : Runs) (hT : den T = rep k [true] (cons false (den T'))) :
    ReachGe trans ⟨den T, cons false (rep (r + 1) [true] (cons false (den R))), .D⟩ (cfg true r (push (k + 1) T') R) 0 := by
  refine Ge.of (gapD (den T) (rep r [true] (cons false (den R)))) ?_ (Nat.zero_le _)
  show _ = Cfg.mk (cons false (den _)) _ _
  rw [den_push, hT]; rfl

/-- B on a gap: C goes on in the next run. -/
theorem b_spec (r k : Nat) (T R T' : Runs) (hT : den T = rep (k + 1) [true] (cons false (den T'))) :
    ReachGe trans ⟨den T, cons false (rep r [true] (cons false (den R))), .B⟩ (cfg false k T' (push r R)) 0 := by
  rw [hT]
  refine Ge.of (gapB_1 _ _) ?_ (Nat.zero_le _)
  show _ = Cfg.mk _ (cons true (cons false (den _))) _
  rw [den_push]; rfl

/-- B on the first blank cell at the left end. -/
theorem b_end (r : Nat) (R : Runs) :
    ReachGe trans ⟨blank, cons false (rep (r + 1) [true] (cons false (den R))), .B⟩ (cfg true (r + 2) (.ones 0 .nil) R) 0 := by
  have h : ∀ X Y : Tape, steps 8 ⟨cons false (cons false X), cons false (cons true Y), .B⟩
      = some ⟨cons false (cons true X), cons true (cons true Y), .F⟩ := fun _ _ => rfl
  have h := h blank (rep r [true] (cons false (den R)))
  rw [cons_false_blank, cons_false_blank] at h
  refine Ge.of h ?_ (Nat.zero_le _)
  show _ = Cfg.mk (cons false (cons true (cons false blank))) _ _
  rw [cons_false_blank]; rfl

/-- F crosses its run and `2 j` single ones. -/
theorem f_ones (x j : Nat) (L Y : Tape) :
    steps (x + 4 * j) ⟨L, rep x [true] (rep (2 * j) [false, true] Y), .F⟩ = some ⟨rep (2 * j) [false, true] (rep x [true] L), Y, .F⟩ := by
  have h := steps_seq trans (runF x L (rep (2 * j) [false, true] Y)) (by rw [← fours]; exact shiftF j _ Y)
  rw [fours] at h; exact h

/-- F fills the last gap of the tape and the cell behind it. -/
theorem wall_end (L : Tape) : steps 3 ⟨L, cons false blank, .F⟩ = some ⟨cons true L, cons true (cons false blank), .C⟩ := by
  have h : ∀ X : Tape, steps 3 ⟨L, cons false (cons false (cons false X)), .F⟩ = some ⟨cons true L, cons true (cons false X), .C⟩ :=
    fun _ => rfl
  have h := h blank
  rw [cons_false_blank, cons_false_blank] at h
  rw [cons_false_blank]; exact h

/-- One move of the program is a run of the machine. -/
theorem next_spec {α : Type} (z : α) (K : Bool → Nat → Runs → Runs → Nat → α) (f : Bool) (x : Nat) (L R : Runs) :
    next z K f x L R = z ∨
      ∃ f' x' L' R' d, next z K f x L R = K f' x' L' R' d ∧ ReachGe trans (cfg f x L R) (cfg f' x' L' R') d := by
  cases f with
  | false =>
    obtain ⟨y, T, hL, eL⟩ := pop_spec L
    have c := c_spec x y L R T hL
    unfold next
    simp only [Bool.false_eq_true, ite_false, eL]
    unfold bd at c
    split
    · next h =>
      rw [ite_eq_left h] at c
      split
      · exact .inr ⟨_, _, _, _, _, rfl, (c.trans trans (b_end (y + x % 2 + 1) _)).mono trans (by omega)⟩
      · obtain ⟨k, T', hT, eT⟩ := pop_spec T
        rw [eT]
        split
        · exact .inl rfl
        · next hk =>
          rw [show k = k - 1 + 1 by omega] at hT
          exact .inr ⟨_, _, _, _, _, rfl, (c.trans trans (b_spec _ _ _ _ _ hT)).mono trans (by omega)⟩
    · next h =>
      rw [ite_eq_right h] at c
      obtain ⟨k, T', hT, eT⟩ := pop_spec T
      rw [eT]
      exact .inr ⟨_, _, _, _, _, rfl, (c.trans trans (d_spec _ _ _ _ _ hT)).mono trans (by omega)⟩
  | true =>
    unfold next
    simp only [ite_true]
    split
    · exact .inr ⟨_, _, _, _, _, rfl,
        Ge.of (steps_seq trans (runF x (cons false (den L)) (cons false blank)) (wall_end _)) rfl (by omega)⟩
    · next r R =>
      split
      · next hr =>
        obtain ⟨z, rfl⟩ : ∃ z, r = z + 2 := ⟨r - 2, by omega⟩
        refine .inr ⟨_, _, _, _, _, rfl, Ge.of (steps_seq trans (runF x _ _) (bounce _ (rep z [true] (cons false (den R))))) ?_ (Nat.le_refl _)⟩
        show _ = Cfg.mk _ (cons true (cons false (den _))) _
        rw [den_push]; rfl
      · exact .inl rfl
    · next m R =>
      obtain ⟨r, R', hR, eR⟩ := pop_spec R
      rw [eR]
      split
      · next hm =>
        split
        · next hr =>
          obtain ⟨z, rfl⟩ : ∃ z, r = z + 1 := ⟨r - 1, by omega⟩
          have a := steps_seq trans (f_ones x (m / 2) (cons false (den L)) _)
            (pass _ (rep z [true] (cons false (den R'))))
          have e : rep (2 * (m / 2)) [false, true] (cons false (cons true (cons false (cons true (rep z [true] (cons false (den R')))))))
              = cons false (den (.ones m R)) := by
            rw [show 2 * (m / 2) = m by omega]
            show _ = cons false (rep (m + 1) [true, false] _)
            rw [← gap_ones, ← rep_app_comm, hR]; rfl
          rw [e] at a
          refine .inr ⟨_, _, _, _, _, rfl, Ge.of a ?_ (by omega)⟩
          show _ = Cfg.mk (cons false (den _)) _ _
          rw [den_pushOnes, den_push, ← left_ones, show 2 * (m / 2) = m by omega]; rfl
        · exact .inl rfl
      · next hm =>
        have e : rep (2 * (m / 2 + 1)) [false, true] (cons false (den R)) = cons false (den (.ones m R)) := by
          rw [show 2 * (m / 2 + 1) = m + 1 by omega]; exact gap_ones _ _
        have e2 : rep (2 * (m / 2 + 1)) [false, true] (rep x [true] (cons false (den L))) = cons false (den (pushN m (push (x + 1) L))) := by
          rw [show 2 * (m / 2 + 1) = m + 1 by omega, left_ones, den_pushN, den_push]
        split
        · next hr =>
          obtain ⟨z, rfl⟩ : ∃ z, r = z + 2 := ⟨r - 2, by omega⟩
          have a := steps_seq trans (f_ones x (m / 2 + 1) (cons false (den L)) (cons false (den R)))
            (by rw [hR]; exact bounce _ (rep z [true] (cons false (den R'))))
          rw [e, e2] at a
          refine .inr ⟨_, _, _, _, _, rfl, Ge.of a ?_ (by omega)⟩
          show _ = Cfg.mk _ (cons true (cons false (den _))) _
          rw [den_push]; rfl
        · split
          · have a := steps_seq trans (f_ones x (m / 2 + 1) (cons false (den L)) (cons false (den .nil))) (wall_end _)
            rw [e, e2] at a
            exact .inr ⟨_, _, _, _, _, rfl, Ge.of a rfl (by omega)⟩
          · exact .inl rfl

theorem go_spec (n : Nat) (c₀ : Config) : ∀ (fuel : Nat) (f : Bool) (x : Nat) (L R : Runs) (t : Nat),
    go n fuel f x L R t = true → ReachGe trans c₀ (cfg f x L R) t → ∃ c, steps n c₀ = some c := by
  intro fuel
  induction fuel with
  | zero => intro f x L R t h; cases h
  | succ fuel ih =>
    intro f x L R t h ht
    unfold go at h
    rcases next_spec false (fun f x L R d => if n ≤ t + d then true else go n fuel f x L R (t + d)) f x L R with e | ⟨f', x', L', R', d, e, s⟩
    · rw [e] at h; cases h
    · rw [e] at h
      have a := ht.trans trans s
      split at h
      · next hn => exact (a.mono trans hn).runs trans
      · exact ih f' x' L' R' (t + d) h a

/-- The tape after 138 steps. -/
theorem start_spec : steps 138 init = some (cfg true 3 (.ones 0 .nil) (.run 6 (.ones 0 (.run 4 .nil)))) := by
  have h := blank_reaches (δ := trans) (q := .A) (n := 138) (c := ⟨[false, true], [true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false], .F⟩) (by decide +kernel)
  refine h.trans ?_
  show some (Cfg.mk (cons false (cons true blank)) _ _) = some (Cfg.mk (cons false (cons true (cons false blank))) _ _)
  rw [cons_false_blank]; rfl

/-- A run of the program gives a time without a halt from blank tape. -/
theorem go_blank (n fuel : Nat) (h : goBlank n fuel = true) : ∃ c, steps n init = some c :=
  go_spec n init fuel _ _ _ _ _ h (ReachGe.of_steps trans start_spec)

/-- No halt in the first 10^6 steps, checked by the kernel. -/
theorem no_halt_1e6 : ∃ c, steps (10 ^ 6) init = some c := go_blank (10 ^ 6) (10 ^ 6) (by decide +kernel)

end H8646
