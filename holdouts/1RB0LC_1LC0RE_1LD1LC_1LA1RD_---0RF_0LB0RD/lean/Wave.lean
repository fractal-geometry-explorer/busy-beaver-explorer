import Machine
import Rules

/-!
# 1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD: the run as a counter with two carry waves per cycle

Written by hand on top of the generated `Rules.lean`.  The tape right of the head is a list of *digits* (blocks of
1s, each followed by one 0), nearest first; left of the head a wave leaves *slots* (blocks of 1s with a 0 on each
side), nearest first, on top of a base tape `B`.

* `S0 ds` is a cycle start `0^inf A> 0 1 1 0 1^d₀ 0 1^d₁ 0 … 0^inf` (`ds = [d₀, d₁, …]`).
* `Zp p n L R` is a wave inside a digit, `L 0 1^p 0 0 0 D> 1^n 0 R`: each zigzag (`zig`) takes two cells of the
  digit, gives one to the slot `p` on its left and one to the next digit on its right.
* `Cc L m R` is the way back, `L C> 0 1^m 0 R`.

A wave entering a digit with `n` ones (wave value `a = n + 2`) and next digit `r`:

* `n = 2k`: after `k` zigzags the digit is used up; the slot `k + 1` is closed and the wave goes on into the next
  digit, which now holds `r + k` ones (`zend0`).  With no next digit (`r = 0`, past the end) and `k = 0`, state E
  reads a 0 and the machine halts (`halt`); a last digit `1` with `k = 0` stops the wave (`zspec`).
* `n = 2k + 1`: after `k` zigzags the wave stops (`zend1`) and the head goes back left; every slot `s` it crosses
  becomes the digit `s + 1` (`retS`, `ret0`).

A cycle (`next`) is two waves: the first starts on the first digit `x` with `n = x + 2` over the base slot `2`; back
at the left end that slot is a `1`, and the second wave starts on the new first digit (`e1`); back at the left end
again, the next cycle starts (`e0`).  `halts_iff` says that the machine halts from blank tape exactly when iterating
`next` from the digits `[4, 6, 8, 5]` (reached at step 544) ends in `none`, i.e. when a wave runs past the last digit
with the value `2`.  In terms of `a` (`py/model.py`): the machine halts iff a wave leaves the tape with `a = 2^t - 2`.
-/

namespace H100296

open TM

set_option maxRecDepth 20000

/-! ## Tapes and configurations -/

/-- Digits, nearest first, each followed (outward) by one 0; then blank tape. -/
def RT : List Nat → Tape
  | [] => blank
  | d :: ds => rep d [true] (cons false (RT ds))

/-- Slots, nearest first, each with a 0 on both sides; then the base tape `B`. -/
def SL (B : Tape) : List Nat → Tape
  | [] => B
  | s :: ss => cons false (rep s [true] (cons false (SL B ss)))

/-- A cycle start: the head at the left end in state A, the low digit `2`, then the digits `ds`. -/
def S0 (ds : List Nat) : Config := ⟨blank, cons false (cons true (cons true (cons false (RT ds)))), .A⟩

/-- A wave inside a digit: `L 0 1^p 0 0 0 D> 1^n 0 R`. -/
def Zp (p n : Nat) (L R : Tape) : Config :=
  ⟨cons false (cons false (cons false (rep p [true] (cons false L)))), rep n [true] (cons false R), .D⟩

/-- The way back: `L C> 0 1^m 0 R`. -/
def Cc (L : Tape) (m : Nat) (R : Tape) : Config := ⟨L, cons false (rep m [true] (cons false R)), .C⟩

def Reach (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem Reach.trans {a b c : Config} (h₁ : Reach a b) (h₂ : Reach b c) : Reach a c := by
  obtain ⟨n, hn⟩ := h₁; obtain ⟨m, hm⟩ := h₂; exact ⟨n + m, steps_seq H100296.trans hn hm⟩

theorem Reach.of_steps {n : Nat} {a b : Config} (h : steps n a = some b) : Reach a b := ⟨n, h⟩

theorem Reach.refl (c : Config) : Reach c c := ⟨0, rfl⟩

theorem rep_t_cons (n : Nat) (s : Tape) : rep n [true] (cons true s) = rep (n + 1) [true] s :=
  rep_app_comm n [true] s

/-- Past the last digit the next digit is `0`. -/
theorem RT_pad : RT [] = RT [0] := by
  simp only [RT, rep_zero, cons_false_blank]

/-! ## The pieces, in the shapes above -/

theorem st' (x : Nat) (ds : List Nat) : steps 60 (S0 (x :: ds)) = some (Zp 1 (x + 2) (SL blank [2]) (RT ds)) := by
  cases ds with
  | nil =>
    have h := st x 0 blank
    simp only [S0, Zp, SL, RT, rep_zero, rep_succ, app_cons, app_nil, cons_false_blank] at h ⊢
    exact h
  | cons z ds =>
    have h := st x z (RT ds)
    simp only [S0, Zp, SL, RT, rep_zero, rep_succ, app_cons, app_nil, cons_false_blank] at h ⊢
    exact h

theorem zig' (p n r : Nat) (L : Tape) (ds : List Nat) :
    Reach (Zp p (n + 2) L (RT (r :: ds))) (Zp (p + 1) n L (RT ((r + 1) :: ds))) :=
  ⟨_, zig p n r L (RT ds)⟩

theorem zigs (i : Nat) : ∀ (p n r : Nat) (L : Tape) (ds : List Nat),
    Reach (Zp p (n + 2 * i) L (RT (r :: ds))) (Zp (p + i) n L (RT ((r + i) :: ds))) := by
  induction i with
  | zero => intro p n r L ds; exact Reach.refl _
  | succ i ih =>
    intro p n r L ds
    rw [show n + 2 * (i + 1) = (n + 2 * i) + 2 by omega]
    have h := (zig' p (n + 2 * i) r L ds).trans (ih (p + 1) n (r + 1) L ds)
    rw [show p + 1 + i = p + (i + 1) by omega, show r + 1 + i = r + (i + 1) by omega] at h
    exact h

theorem zend0' (p y : Nat) (L : Tape) (ds : List Nat) :
    Reach (Zp p 0 L (RT ((y + 2) :: ds))) (Zp 1 y (SL L [p]) (RT ds)) := by
  cases ds with
  | nil =>
    have h := zend0 0 p y L blank
    refine ⟨5, ?_⟩
    simp only [Zp, SL, RT, rep_zero, rep_succ, app_cons, app_nil, cons_false_blank] at h ⊢
    exact h
  | cons g ds => exact ⟨_, zend0 g p y L (RT ds)⟩

theorem zend1' (p y : Nat) (L : Tape) (ds : List Nat) :
    Reach (Zp p 1 L (RT (y :: ds))) (Cc L (p + 2) (RT ((y + 2) :: ds))) := by
  have h := zend1 p y L (RT ds)
  rw [rep_t_cons] at h
  exact ⟨_, h⟩

theorem zspec' (p : Nat) (L : Tape) : Reach (Zp p 0 L (RT [1])) (Cc (SL L [p]) 2 (RT [1])) := by
  have h := zspec p L
  have e : RT [1] = cons true blank := by simp only [RT, rep_succ, rep_zero, app_cons, app_nil, cons_false_blank]
  rw [e]
  exact ⟨_, h⟩

theorem ret1 (s m : Nat) (L R : Tape) (hs : 1 ≤ s) :
    Reach (Cc (SL L [s]) m R) (Cc L (s - 1) (rep (m + 2) [true] (cons false R))) := by
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 1 := ⟨s - 1, by omega⟩
  cases a with
  | zero => exact Reach.of_steps (ret0 m L R)
  | succ a =>
    have h := retS a m L R
    exact Reach.of_steps h

/-- The way back over all slots. -/
def ret : List Nat → Nat → List Nat → Nat × List Nat
  | [], m, R => (m, R)
  | s :: ss, m, R => ret ss (s - 1) ((m + 2) :: R)

theorem retAll (B : Tape) : ∀ (ss : List Nat) (m : Nat) (R : List Nat), (∀ s ∈ ss, 1 ≤ s) →
    Reach (Cc (SL B ss) m (RT R)) (Cc B (ret ss m R).1 (RT (ret ss m R).2)) := by
  intro ss
  induction ss with
  | nil => intro m R _; exact Reach.refl _
  | cons s ss ih =>
    intro m R hs
    have h1 := ret1 s m (SL B ss) (RT R) (hs s (by simp))
    have h2 := ih (s - 1) ((m + 2) :: R) (fun t ht => hs t (by simp [ht]))
    exact h1.trans h2

theorem halts_of_reach {c c' : Config} (h : Reach c c') (h' : Halts trans c') : Halts trans c := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, c'', hm, hs⟩ := h'
  exact ⟨n + m, c'', steps_seq H100296.trans hn hm, hs⟩

/-- An even wave value 2 past the last digit: E reads a 0. -/
theorem Z_zero_halts (p : Nat) (L : Tape) : Halts trans (Zp p 0 L (RT [])) :=
  ⟨3, _, halt p L, rfl⟩

/-! ## The digits: all at least 2, except the last, which is at least 1 -/

def Good : List Nat → Prop
  | [] => True
  | [d] => 1 ≤ d
  | d :: e :: ds => 2 ≤ d ∧ Good (e :: ds)

theorem good_cons {x : Nat} {R : List Nat} (hx : 2 ≤ x) (h : Good R) : Good (x :: R) := by
  cases R with
  | nil => simp only [Good]; omega
  | cons e R => exact ⟨hx, h⟩

theorem good_tail {r : Nat} {ds : List Nat} (h : Good (r :: ds)) : Good ds := by
  cases ds with
  | nil => trivial
  | cons e ds => exact h.2

theorem good_ret : ∀ (ss : List Nat) (m : Nat) (R : List Nat), (∀ s ∈ ss, 1 ≤ s) → Good R →
    Good (ret ss m R).2 := by
  intro ss
  induction ss with
  | nil => intro m R _ h; exact h
  | cons s ss ih =>
    intro m R hs h
    exact ih (s - 1) ((m + 2) :: R) (fun t ht => hs t (by simp [ht])) (good_cons (by omega) h)

/-! ## A wave -/

/-- A wave past the last digit, `n` ones, slots `ss`: `none` is a halt. -/
def waveL (n : Nat) (ss : List Nat) : Option (Nat × List Nat) :=
  if n % 2 = 1 then some (ret ss (n / 2 + 3) [n / 2 + 2])
  else if n = 0 then none
  else if n = 2 then some (ret (2 :: ss) 2 [1])
  else waveL (n / 2 - 2) ((n / 2 + 1) :: ss)
termination_by n
decreasing_by omega

/-- A wave entering a digit with `n` ones, digits `ds` to its right, slots `ss` to its left: the value and digits
when the head is back over the base tape, or `none` for a halt. -/
def wave : Nat → List Nat → List Nat → Option (Nat × List Nat)
  | n, [], ss => waveL n ss
  | n, r :: ds, ss =>
    if n % 2 = 1 then some (ret ss (n / 2 + 3) ((r + n / 2 + 2) :: ds))
    else if 2 ≤ r + n / 2 then wave (r + n / 2 - 2) ds ((n / 2 + 1) :: ss)
    else some (ret ((n / 2 + 1) :: ss) 2 [1])

theorem slots_cons {k : Nat} {ss : List Nat} (hs : ∀ s ∈ ss, 1 ≤ s) (hk : 1 ≤ k) : ∀ s ∈ k :: ss, 1 ≤ s := by
  intro s h; simp only [List.mem_cons] at h; rcases h with rfl | h
  · exact hk
  · exact hs s h

theorem waveL_some (B : Tape) (n : Nat) : ∀ (ss : List Nat) (m : Nat) (R : List Nat), (∀ s ∈ ss, 1 ≤ s) →
    waveL n ss = some (m, R) → Reach (Zp 1 n (SL B ss) (RT [])) (Cc B m (RT R)) ∧ Good R := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro ss m R hs h
  unfold waveL at h
  by_cases h1 : n % 2 = 1
  · simp only [h1, ite_true, Option.some.injEq] at h
    obtain ⟨k, rfl⟩ : ∃ k, n = 1 + 2 * k := ⟨n / 2, by omega⟩
    have e1 : (1 + 2 * k) / 2 = k := by omega
    rw [e1] at h
    have r1 := zigs k 1 1 0 (SL B ss) []
    have r2 := zend1' (1 + k) (0 + k) (SL B ss) []
    have r3 := retAll B ss (1 + k + 2) [0 + k + 2] hs
    rw [show 1 + k + 2 = k + 3 by omega, show 0 + k + 2 = k + 2 by omega] at r3
    rw [h] at r3
    rw [RT_pad]
    refine ⟨(r1.trans r2).trans ?_, ?_⟩
    · rw [show 1 + k + 2 = k + 3 by omega, show 0 + k + 2 = k + 2 by omega]; exact r3
    · have g := good_ret ss (k + 3) [k + 2] hs (by simp only [Good]; omega)
      rw [h] at g; exact g
  by_cases h0 : n = 0
  · subst h0; simp at h
  by_cases h2 : n = 2
  · subst h2
    simp only [show (2 : Nat) % 2 = 1 ↔ False by decide, ite_false, ite_true] at h
    simp at h
    have r1 := zigs 1 1 0 0 (SL B ss) []
    have r2 := zspec' 2 (SL B ss)
    have r3 := retAll B (2 :: ss) 2 [1] (slots_cons hs (by omega))
    rw [h] at r3
    refine ⟨?_, ?_⟩
    · rw [RT_pad]; exact (r1.trans r2).trans r3
    · have g := good_ret (2 :: ss) 2 [1] (slots_cons hs (by omega)) (by simp only [Good]; omega)
      rw [h] at g; exact g
  · simp only [h1, h0, h2, ite_false] at h
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 4 := ⟨n / 2 - 2, by omega⟩
    have e1 : (2 * k + 4) / 2 = k + 2 := by omega
    rw [e1, show k + 2 - 2 = k by omega] at h
    obtain ⟨r, g⟩ := ih k (by omega) ((k + 2 + 1) :: ss) m R (slots_cons hs (by omega)) h
    have r1 := zigs (k + 2) 1 0 0 (SL B ss) []
    have r2 := zend0' (1 + (k + 2)) k (SL B ss) []
    rw [show 0 + (k + 2) = k + 2 by omega, show 0 + 2 * (k + 2) = 2 * k + 4 by omega] at r1
    refine ⟨?_, g⟩
    rw [RT_pad]
    rw [show 1 + (k + 2) = k + 2 + 1 by omega] at r1 r2
    exact (r1.trans r2).trans r

theorem waveL_none (B : Tape) (n : Nat) : ∀ (ss : List Nat), waveL n ss = none →
    Halts trans (Zp 1 n (SL B ss) (RT [])) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro ss h
  unfold waveL at h
  by_cases h1 : n % 2 = 1
  · simp [h1] at h
  by_cases h0 : n = 0
  · subst h0; exact Z_zero_halts 1 _
  by_cases h2 : n = 2
  · subst h2; simp at h
  · simp only [h1, h0, h2, ite_false] at h
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 4 := ⟨n / 2 - 2, by omega⟩
    have e1 : (2 * k + 4) / 2 = k + 2 := by omega
    rw [e1, show k + 2 - 2 = k by omega] at h
    have hh := ih k (by omega) ((k + 2 + 1) :: ss) h
    have r1 := zigs (k + 2) 1 0 0 (SL B ss) []
    have r2 := zend0' (1 + (k + 2)) k (SL B ss) []
    rw [show 0 + (k + 2) = k + 2 by omega, show 0 + 2 * (k + 2) = 2 * k + 4 by omega] at r1
    rw [show 1 + (k + 2) = k + 2 + 1 by omega] at r1 r2
    rw [RT_pad]
    exact halts_of_reach (r1.trans r2) hh

theorem wave_some (B : Tape) (ds : List Nat) : ∀ (n : Nat) (ss : List Nat) (m : Nat) (R : List Nat),
    (∀ s ∈ ss, 1 ≤ s) → Good ds → wave n ds ss = some (m, R) →
    Reach (Zp 1 n (SL B ss) (RT ds)) (Cc B m (RT R)) ∧ Good R := by
  induction ds with
  | nil => intro n ss m R hs _ h; exact waveL_some B n ss m R hs h
  | cons r ds ih =>
    intro n ss m R hs hg h
    simp only [wave] at h
    by_cases h1 : n % 2 = 1
    · simp only [h1, ite_true, Option.some.injEq] at h
      obtain ⟨k, rfl⟩ : ∃ k, n = 1 + 2 * k := ⟨n / 2, by omega⟩
      have e1 : (1 + 2 * k) / 2 = k := by omega
      rw [e1] at h
      have r1 := zigs k 1 1 r (SL B ss) ds
      have r2 := zend1' (1 + k) (r + k) (SL B ss) ds
      have r3 := retAll B ss (1 + k + 2) ((r + k + 2) :: ds) hs
      rw [show 1 + k + 2 = k + 3 by omega] at r2 r3
      rw [h] at r3
      refine ⟨(r1.trans r2).trans r3, ?_⟩
      have g := good_ret ss (k + 3) ((r + k + 2) :: ds) hs (good_cons (by omega) (good_tail hg))
      rw [h] at g; exact g
    · simp only [h1, ite_false] at h
      obtain ⟨k, rfl⟩ : ∃ k, n = 0 + 2 * k := ⟨n / 2, by omega⟩
      have e1 : (0 + 2 * k) / 2 = k := by omega
      rw [e1] at h
      have r1 := zigs k 1 0 r (SL B ss) ds
      by_cases h2 : 2 ≤ r + k
      · simp only [h2, ite_true] at h
        obtain ⟨y, hy⟩ : ∃ y, r + k = y + 2 := ⟨r + k - 2, by omega⟩
        rw [hy, show y + 2 - 2 = y by omega] at h
        obtain ⟨r3, g⟩ := ih y ((k + 1) :: ss) m R (slots_cons hs (by omega)) (good_tail hg) h
        have r2 := zend0' (1 + k) y (SL B ss) ds
        rw [hy] at r1
        rw [show 1 + k = k + 1 by omega] at r1 r2
        exact ⟨(r1.trans r2).trans r3, g⟩
      · simp only [h2, ite_false, Option.some.injEq] at h
        -- only a last digit 1 with k = 0 is left
        obtain ⟨hr, hds⟩ : r = 1 ∧ ds = [] := by
          cases ds with
          | nil => simp only [Good] at hg; exact ⟨by omega, rfl⟩
          | cons e ds => have := hg.1; omega
        have hk : k = 0 := by omega
        subst hk
        subst hr; subst hds
        have r2 := zspec' 1 (SL B ss)
        have r3 := retAll B (1 :: ss) 2 [1] (slots_cons hs (by omega))
        rw [h] at r3
        refine ⟨?_, ?_⟩
        · exact r2.trans r3
        · have g := good_ret (1 :: ss) 2 [1] (slots_cons hs (by omega)) (by simp only [Good]; omega)
          rw [h] at g; exact g

theorem wave_none (B : Tape) (ds : List Nat) : ∀ (n : Nat) (ss : List Nat),
    Good ds → wave n ds ss = none → Halts trans (Zp 1 n (SL B ss) (RT ds)) := by
  induction ds with
  | nil => intro n ss _ h; exact waveL_none B n ss h
  | cons r ds ih =>
    intro n ss hg h
    simp only [wave] at h
    by_cases h1 : n % 2 = 1
    · simp [h1] at h
    · simp only [h1, ite_false] at h
      obtain ⟨k, rfl⟩ : ∃ k, n = 0 + 2 * k := ⟨n / 2, by omega⟩
      have e1 : (0 + 2 * k) / 2 = k := by omega
      rw [e1] at h
      by_cases h2 : 2 ≤ r + k
      · simp only [h2, ite_true] at h
        obtain ⟨y, hy⟩ : ∃ y, r + k = y + 2 := ⟨r + k - 2, by omega⟩
        rw [hy, show y + 2 - 2 = y by omega] at h
        have hh := ih y ((k + 1) :: ss) (good_tail hg) h
        have r1 := zigs k 1 0 r (SL B ss) ds
        have r2 := zend0' (1 + k) y (SL B ss) ds
        rw [hy] at r1
        rw [show 1 + k = k + 1 by omega] at r1 r2
        exact halts_of_reach (r1.trans r2) hh
      · simp [h2] at h

/-! ## A cycle: two waves -/

def next : List Nat → Option (List Nat)
  | [] => none
  | x :: ds =>
    match wave (x + 2) ds [] with
    | none => none
    | some (m, R) =>
      match wave m R [] with
      | none => none
      | some (m2, R2) => some ((m2 + 2) :: R2)

/-- Digits of a cycle start: at least one; all at least 2 except the last, which is at least 1. -/
def Inv (ds : List Nat) : Prop := ds ≠ [] ∧ Good ds

/-- Back at the left end after the first wave: the second wave starts on the first digit `m + 2`. -/
theorem mid (m : Nat) (R : List Nat) :
    Reach (Cc (SL blank [2]) m (RT R)) (Zp 1 m (SL blank [1]) (RT R)) := by
  have h1 := ret1 2 m blank (RT R) (by omega)
  have h2 : Reach (Cc blank 1 (rep (m + 2) [true] (cons false (RT R))))
      (Zp 1 0 blank (RT ((m + 2) :: R))) := by
    have h := e1 (m + 2) (RT R)
    refine ⟨6, ?_⟩
    simp only [Cc, Zp, RT, rep_zero, cons_false_blank] at h ⊢
    exact h
  exact (h1.trans h2).trans (zend0' 1 m blank R)

/-- Back at the left end after the second wave: the next cycle start. -/
theorem fin (m : Nat) (R : List Nat) : Reach (Cc (SL blank [1]) m (RT R)) (S0 ((m + 2) :: R)) := by
  have h1 := ret1 1 m blank (RT R) (by omega)
  exact h1.trans (Reach.of_steps (e0 (m + 2) (RT R)))

theorem next_some (ds ds' : List Nat) (hi : Inv ds) (h : next ds = some ds') :
    (∃ n, 1 ≤ n ∧ steps n (S0 ds) = some (S0 ds')) ∧ Inv ds' := by
  obtain ⟨hne, hg⟩ := hi
  match ds, hne, hg, h with
  | x :: rs, _, hg, h =>
    simp only [next] at h
    cases hw : wave (x + 2) rs [] with
    | none => rw [hw] at h; cases h
    | some p =>
      obtain ⟨m, R⟩ := p
      rw [hw] at h
      simp only at h
      cases hw2 : wave m R [] with
      | none => rw [hw2] at h; cases h
      | some q =>
        obtain ⟨m2, R2⟩ := q
        rw [hw2] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨r1, g1⟩ := wave_some (SL blank [2]) rs (x + 2) [] m R (by simp) (good_tail hg) hw
        obtain ⟨r2, g2⟩ := wave_some (SL blank [1]) R m [] m2 R2 (by simp) g1 hw2
        have hst := st' x rs
        obtain ⟨n1, hn1⟩ := r1.trans ((mid m R).trans (r2.trans (fin m2 R2)))
        refine ⟨⟨60 + n1, by omega, steps_seq H100296.trans hst hn1⟩, by simp, good_cons (by omega) g2⟩

theorem next_none (ds : List Nat) (hi : Inv ds) (h : next ds = none) : Halts trans (S0 ds) := by
  obtain ⟨hne, hg⟩ := hi
  match ds, hne, hg, h with
  | x :: rs, _, hg, h =>
    simp only [next] at h
    have r0 := Reach.of_steps (st' x rs)
    cases hw : wave (x + 2) rs [] with
    | none =>
      exact halts_of_reach r0 (wave_none (SL blank [2]) rs (x + 2) [] (good_tail hg) hw)
    | some p =>
      obtain ⟨m, R⟩ := p
      rw [hw] at h
      simp only at h
      obtain ⟨r1, g1⟩ := wave_some (SL blank [2]) rs (x + 2) [] m R (by simp) (good_tail hg) hw
      cases hw2 : wave m R [] with
      | none =>
        exact halts_of_reach ((r0.trans r1).trans (mid m R)) (wave_none (SL blank [1]) R m [] g1 hw2)
      | some q => rw [hw2] at h; cases h

/-! ## From blank tape -/

/-- The digits at the `k`-th cycle start (`none` once a wave has halted the machine). -/
def iter : Nat → Option (List Nat)
  | 0 => some [4, 6, 8, 5]
  | k + 1 => (iter k).bind next

theorem start' : steps 544 init = some (S0 [4, 6, 8, 5]) := by
  show steps 544 ⟨blank, blank, .A⟩ = some (S0 [4, 6, 8, 5])
  simp only [S0, RT, rep_succ, rep_zero, app_cons, app_nil, cons_false_blank]
  exact start

theorem reach (k : Nat) : ∀ ds, iter k = some ds → Inv ds ∧ ∃ n, k ≤ n ∧ steps n init = some (S0 ds) := by
  induction k with
  | zero =>
    intro ds h; cases h
    exact ⟨⟨by simp, by simp only [Good]; omega⟩, 544, by omega, start'⟩
  | succ k ih =>
    intro ds h
    simp only [iter] at h
    cases hk : iter k with
    | none => rw [hk] at h; cases h
    | some ds0 =>
      rw [hk] at h
      obtain ⟨i0, n, hn, hs⟩ := ih ds0 hk
      obtain ⟨⟨m, hm, hs'⟩, i⟩ := next_some ds0 ds i0 h
      exact ⟨i, n + m, by omega, steps_seq H100296.trans hs hs'⟩

/-- **The machine halts from blank tape exactly when the digit iteration reaches `none`**, i.e. when a carry
wave runs past the last digit with the value 2. -/
theorem halts_iff : HaltsFromBlank ↔ ∃ k, iter k = none := by
  constructor
  · intro hh
    refine Classical.byContradiction fun hno => ?_
    have hall : ∀ k, ∃ ds, iter k = some ds := by
      intro k
      cases hk : iter k with
      | none => exact absurd ⟨k, hk⟩ hno
      | some ds => exact ⟨ds, rfl⟩
    apply not_halts_of_forall H100296.trans _ hh
    apply forall_of_unbounded H100296.trans (fun m => ∃ c', steps m init = some c')
    · intro n
      obtain ⟨ds, hds⟩ := hall n
      obtain ⟨_, m, hm, hs⟩ := reach n ds hds
      exact ⟨m, hm, _, hs⟩
    · intro m hm; exact hm
  · rintro ⟨k, hk⟩
    induction k with
    | zero => simp [iter] at hk
    | succ k ih =>
      simp only [iter] at hk
      cases hk' : iter k with
      | none => exact ih hk'
      | some ds =>
        rw [hk'] at hk
        obtain ⟨i, n, _, hs⟩ := reach k ds hk'
        exact halts_of_reach (Reach.of_steps hs) (next_none ds i hk)

end H100296
