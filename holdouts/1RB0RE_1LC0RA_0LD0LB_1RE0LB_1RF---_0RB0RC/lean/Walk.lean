import Events
import Rules

/-!
# The Collatz-like walk of 1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC, proved

The tape is a frozen part `T`, a segment `1^(X+1) 0 (10)^y`, its companion `1^(a+1) 0 (10)^b` and a tail with one number:

* `P c`: `1 0 (10)^c`;
* `Q h k`: `1^(2h+1) 0 (10)^(2k+4) 0 1 0 0 1 0 (10)^(k-1)`.

`next` is the map from one such configuration to the next one, and `next_ok` proves it for all sizes and every `T`.  Three
numbers matter: a *continue* turns `k` into about `5k/2`, a *push* freezes the segment and turns `k` into about `k/2`.
-/

namespace H98520

open TM

/-! ## Tapes -/

/-- `n` copies of `01`, read away from the head (on the tape `(10)^n`). -/
abbrev ft (n : Nat) (T : Tape) : Tape := rep n [false, true] T
/-- `n` ones. -/
abbrev on (n : Nat) (T : Tape) : Tape := rep n [true] T
/-- The block `1^(x+1) 0 (10)^p`. -/
def tk (x p : Nat) (T : Tape) : Tape := ft (p + 1) (on x T)
/-- Segment and companion. -/
def K (X y a b : Nat) (T : Tape) : Tape := cons false (tk a b (cons false (tk X y T)))
/-- State A on the blank right end. -/
def R (l : Tape) : Config := ⟨l, blank, .A⟩
/-- `1^N (10)^p 0 1 0 0 (10)^q`. -/
def W (T : Tape) (N p q : Nat) : Tape :=
  ft q (cons false (cons false (cons true (cons false (ft p (on N T))))))
/-- Half a push: the new segment, still with the shape `1^(N+1) 0 (10)^4 0 1 1 1 0 0 1 0 (10)^D`. -/
def U (T : Tape) (N D : Nat) : Tape := ft (D + 1) (cons false (tk 2 0 (cons false (tk N 4 T))))

theorem ft_pull (n : Nat) (T : Tape) : rep n [false, true] (cons false (cons true T)) = cons false (cons true (rep n [false, true] T)) :=
  rep_app_comm n [false, true] T

theorem on_pull (n : Nat) (T : Tape) : rep n [true] (cons true T) = cons true (rep n [true] T) :=
  rep_app_comm n [true] T

theorem rep_two (n : Nat) (T : Tape) : rep n [true, true] T = rep (2 * n) [true] T := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ]; show cons true (cons true _) = cons true (cons true _); rw [ih]

theorem rep_s (n : Nat) (a b : Bool) (T : Tape) : rep (n + 1) [a, b] T = cons a (cons b (rep n [a, b] T)) := rfl
theorem rep_s1 (n : Nat) (a : Bool) (T : Tape) : rep (n + 1) [a] T = cons a (rep n [a] T) := rfl
theorem rep_z (w : List Bool) (T : Tape) : rep 0 w T = T := rfl
theorem ft2 (T : Tape) : rep 2 [false, true] T = cons false (cons true (cons false (cons true T))) := rfl
theorem ft1 (T : Tape) : rep 1 [false, true] T = cons false (cons true T) := rfl
theorem on1 (T : Tape) : rep 1 [true] T = cons true T := rfl
theorem on2 (T : Tape) : rep 2 [true] T = cons true (cons true T) := rfl

/-- Later configurations. -/
def Rch (c c' : Config) : Prop := ∃ t, 0 < t ∧ steps t c = some c'
def Rch0 (c c' : Config) : Prop := ∃ t, steps t c = some c'

theorem Rch.then0 {a b c : Config} (h : Rch a b) (g : Rch0 b c) : Rch a c := by
  obtain ⟨t, h0, ht⟩ := h; obtain ⟨u, hu⟩ := g
  exact ⟨t + u, by omega, steps_seq trans ht hu⟩

theorem Rch.to0 {a b : Config} (h : Rch a b) : Rch0 a b := let ⟨t, _, h⟩ := h; ⟨t, h⟩

/-- Later, after at least `m` steps. -/
def RchN (m : Nat) (c c' : Config) : Prop := ∃ t, 0 < t ∧ m ≤ t ∧ steps t c = some c'
def RchN0 (m : Nat) (c c' : Config) : Prop := ∃ t, m ≤ t ∧ steps t c = some c'

theorem Rch.thenN {m : Nat} {a b c : Config} (h : Rch a b) (g : RchN0 m b c) : RchN m a c := by
  obtain ⟨t, h0, ht⟩ := h; obtain ⟨u, hm, hu⟩ := g
  exact ⟨t + u, by omega, by omega, steps_seq trans ht hu⟩

theorem Rch.toN {a b : Config} (h : Rch a b) : RchN 0 a b := let ⟨t, h0, h⟩ := h; ⟨t, h0, Nat.zero_le _, h⟩

/-- A rule, rewritten. -/
theorem Rch.of {n : Nat} {d d' c c' : Config} (h : steps n d = some d') (h0 : 0 < n)
    (hc : steps n d = some d' → steps n c = some c') : Rch c c' := ⟨n, h0, hc h⟩

theorem Rch0.refl (a : Config) : Rch0 a a := ⟨0, rfl⟩

/-- Both sides of a rule in one normal form: literal cells first, then the repeats. -/
macro "nf" : tactic => `(tactic| simp only [R, W, K, U, tk, ft, on, rep_s, rep_s1, rep_z, ft2, ft1, on1, on2, ft_pull, on_pull, rep_two,
  Nat.mul_add, Nat.mul_one, Nat.add_zero, Nat.zero_add] at *)

/-! ## Batches of sweeps -/

theorem sw1 (T : Tape) (N b q : Nat) : RchN0 (8 * b + 8) (R (W T (N + 4) (b + 2) q)) (R (W T N (b + 4) (q + 1))) := by
  cases q with
  | zero => exact ⟨8 * b + 34, by omega, by have h := ev_sweep0 b (on N T); nf; exact h⟩
  | succ q => exact ⟨8 * b + 4 * q + 38, by omega, by have h := sweep b q (on N T); nf; exact h⟩

/-- `k` sweeps, with a lower bound on their steps. -/
theorem sw (T : Tape) (r : Nat) : ∀ k b q,
    RchN0 (8 * (k * k) + 8 * (b * k)) (R (W T (4 * k + r) (b + 2) q)) (R (W T r (b + 2 + 2 * k) (q + k)))
  | 0, b, q => ⟨0, by simp, by simp⟩
  | k + 1, b, q => by
    obtain ⟨t, h1, ht⟩ := sw1 T (4 * k + r) b q
    obtain ⟨u, h2, hu⟩ := sw T r k (b + 2) (q + 1)
    refine ⟨t + u, ?_, steps_seq trans (c' := R (W T (4 * k + r) (b + 4) (q + 1))) ?_ ?_⟩
    · have e1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
      have e2 : b * (k + 1) = b * k + b := by rw [Nat.mul_add]; omega
      have e3 : (b + 2) * k = b * k + 2 * k := by rw [Nat.add_mul]
      omega
    · rw [show 4 * (k + 1) + r = 4 * k + r + 4 by omega]; exact ht
    · rw [show b + 2 + 2 * (k + 1) = b + 2 + 2 + 2 * k by omega, show q + (k + 1) = q + 1 + k by omega]; exact hu

theorem sp (T : Tape) : ∀ m b, Rch0 (R (ft (b + 1) (on (2 * m) T))) (R (ft (b + 1 + 2 * m) T))
  | 0, b => Rch0.refl _
  | m + 1, b => by
    have h := sweep_p b (on (2 * m) T)
    obtain ⟨u, hu⟩ := sp T m (b + 2)
    refine ⟨_, steps_seq trans (c' := R (ft (b + 3) (on (2 * m) T))) (a := 4 * b + 10) (b := u) ?_ ?_⟩
    · nf; exact h
    · rw [show b + 1 + 2 * (m + 1) = b + 2 + 1 + 2 * m by omega]; exact hu

/-! ## The states -/

/-- The tail. -/
inductive Tail where
  | P (c : Nat)
  | Q (two : Bool) (k : Nat)
  deriving DecidableEq, Repr

/-- Segment `X.y`, companion `a.b`, tail. -/
structure S where
  X : Nat
  y : Nat
  a : Nat
  b : Nat
  t : Tail
  deriving DecidableEq, Repr

/-- The configuration of a state, with `T` to the left of the segment. -/
def S.tape (s : S) (T : Tape) : Tape :=
  match s.t with
  | .P c => ft (c + 1) (K s.X s.y s.a s.b T)
  | .Q h k => W (K s.X s.y s.a s.b T) (if h then 2 else 0) (2 * k + 5) k

/-- The new last block `1^N`, after its sweeps, is a tail `Q`. -/
theorem to_Q (T : Tape) (N : Nat) (h : Bool) (k : Nat) (e : N = 4 * k + (if h then 2 else 0)) :
    RchN0 (k * k) (R (W T N 5 0)) (R (W T (if h then 2 else 0) (2 * k + 5) k)) := by
  subst e
  obtain ⟨t, h1, g⟩ := sw T (if h then 2 else 0) k 3 0
  rw [show 3 + 2 + 2 * k = 2 * k + 5 by omega, Nat.zero_add] at g
  exact ⟨t, by omega, g⟩

/-! ## The events, in these words -/

section
variable (X y a b c C D : Nat) (T : Tape)

theorem p4 : Rch (R (ft (c + 4) (K X y (a + 4) (b + 2) T))) (R (W (K X y a (b + 4) T) (2 * c + 2) 5 0)) :=
  Rch.of (ev_p4 b c (on a (cons false (tk X y T)))) (by omega) (fun h => by nf; exact h)

theorem p4z : Rch (R (ft (c + 4) (K X y (a + 4) 0 T))) (R (W (K X y a 2 T) (2 * c + 2) 5 0)) :=
  Rch.of (ev_p4z c (on a (cons false (tk X y T)))) (by omega) (fun h => by nf; exact h)

theorem p2 : Rch (R (ft (c + 4) (K (X + 4) (y + 2) 2 (b + 3) T))) (R (W (K X (y + 4) (2 * b + 4) 3 T) (2 * c) 5 0)) :=
  Rch.of (ev_p2 b c y (cons true (on X T))) (by omega) (fun h => by nf; exact h)

theorem p2z : Rch (R (ft (c + 4) (K (X + 4) (y + 2) 2 2 T))) (R (W (K X (y + 4) 2 3 T) (2 * c) 5 0)) :=
  Rch.of (ev_p2z c y (cons true (on X T))) (by omega) (fun h => by nf; exact h)

theorem p0 : Rch (R (ft (c + 4) (K (X + 4) (y + 2) 0 (b + 3) T))) (R (ft (c + 5) (K X (y + 4) (2 * b + 6) 0 T))) :=
  Rch.of (ev_p0 b c y (cons true (on X T))) (by omega) (fun h => by nf; exact h)

theorem q24 : Rch (R (W (K X y (a + 4) (b + 2) T) 2 (C + 5) (D + 2))) (R (ft (D + 8) (on (2 * C + 6) (K X y a (b + 4) T)))) :=
  Rch.of (ev_q24 C D b (on a (cons false (tk X y T)))) (by omega) (fun h => by nf; exact h)

theorem q24z : Rch (R (W (K X y (a + 4) 0 T) 2 (C + 5) (D + 2))) (R (ft (D + 8) (on (2 * C + 6) (K X y a 2 T)))) :=
  Rch.of (ev_q24z C D (on a (cons false (tk X y T)))) (by omega) (fun h => by nf; exact h)

theorem q22 : Rch (R (W (K (X + 4) (y + 2) 2 (b + 3) T) 2 (C + 5) (D + 2)))
    (R (ft (D + 8) (on (2 * C + 4) (K X (y + 4) (2 * b + 4) 3 T)))) :=
  Rch.of (ev_q22 C D b y (cons true (on X T))) (by omega) (fun h => by nf; exact h)

theorem q22z : Rch (R (W (K (X + 4) (y + 2) 2 2 T) 2 (C + 5) (D + 2))) (R (ft (D + 8) (on (2 * C + 4) (K X (y + 4) 2 3 T)))) :=
  Rch.of (ev_q22z C D y (cons true (on X T))) (by omega) (fun h => by nf; exact h)

theorem q00 : Rch (R (W (K (X + 4) (y + 2) 0 (b + 3) T) 0 (C + 6) (D + 2)))
    (R (ft (D + 8) (on (2 * C + 6) (K X (y + 4) (2 * b + 2) 2 T)))) :=
  Rch.of (ev_q00 C D b y (cons true (on X T))) (by omega) (fun h => by nf; exact h)

theorem q04 : Rch (R (W (K X y (a + 4) (b + 2) T) 0 (C + 6) (D + 2))) (R (U (K X y a (b + 4) T) (2 * C + 2) (D + 1))) :=
  Rch.of (ev_q04 C D b (on a (cons false (tk X y T)))) (by omega) (fun h => by nf; exact h)

theorem q04z : Rch (R (W (K X y (a + 4) 0 T) 0 (C + 6) (D + 2))) (R (U (K X y a 2 T) (2 * C + 2) (D + 1))) :=
  Rch.of (ev_q04z C D (on a (cons false (tk X y T)))) (by omega) (fun h => by nf; exact h)

theorem q02 : Rch (R (W (K (X + 4) (y + 2) 2 (b + 3) T) 0 (C + 6) (D + 2)))
    (R (U (K X (y + 4) (2 * b + 4) 3 T) (2 * C) (D + 1))) :=
  Rch.of (ev_q02 C D b y (cons true (on X T))) (by omega) (fun h => by nf; exact h)

theorem q02z : Rch (R (W (K (X + 4) (y + 2) 2 2 T) 0 (C + 6) (D + 2))) (R (U (K X (y + 4) 2 3 T) (2 * C) (D + 1))) :=
  Rch.of (ev_q02z C D y (cons true (on X T))) (by omega) (fun h => by nf; exact h)

theorem q20 : Rch (R (W (K (X + 4) (y + 2) 0 (b + 3) T) 2 (C + 5) (D + 2)))
    (R (W (K X (y + 4) (2 * b + 6) 0 T) 0 (C + 6) (D + 3))) :=
  Rch.of (ev_q20 C D b y (cons true (on X T))) (by omega) (fun h => by nf; exact h)

theorem pu : Rch (R (U T (X + 8) (D + 4))) (R (W (K X 8 0 3 T) (2 * D) 5 0)) :=
  Rch.of (ev_pu D (cons true (on X T))) (by omega) (fun h => by nf; exact h)
end

/-! ## The map -/

/-- The companion's step: four ones become two pairs, or it is refilled from its pairs and the segment ticks. -/
def comp (X y a b : Nat) : Option (Nat × Nat × Nat × Nat) :=
  match a with
  | 0 => if 4 ≤ X then some (X - 4, y + 2, 2 * b - 4, 2) else none
  | 1 => none
  | 2 => if 4 ≤ X then some (X - 4, y + 2, 2 * b - 2, 3) else none
  | 3 => none
  | a + 4 => some (X, y, a, b + 2)

/-- What an event subtracts: 0, 1 or 2 for a companion with at least four, two, no ones. -/
def kind (a : Nat) : Nat := if a = 0 then 2 else if a = 2 then 1 else 0

/-- **The map.**  `none`: the segment is used up (`X < 4` at a tick) or the tail is too short for the rules. -/
def next (s : S) : Option S :=
  match comp s.X s.y s.a s.b with
  | none => none
  | some (X, y, a, b) =>
    match s.t with
    | .P c =>
      if c < 3 then none else
      match kind s.a with
      | 0 => some ⟨X, y, a, b, .Q (c % 2 == 1) ((c - 2) / 2)⟩
      | 1 => some ⟨X, y, a, b, .Q (c % 2 == 0) ((c - 3) / 2)⟩
      | _ => some ⟨X, y, a, b, .Q (c % 2 == 0) ((c - 1) / 2)⟩
    | .Q two k =>
      if two = (kind s.a != 2) then
        if k < 2 then none else some ⟨X, y, a, b, .P (5 * k + if kind s.a = 0 then 11 else 9)⟩
      else
        match kind s.a with
        | 0 => if k < 5 then none else some ⟨4 * k - 8, 8, 0, 3, .Q (k % 2 == 0) ((k - 5) / 2)⟩
        | 1 => if k < 5 then none else some ⟨4 * k - 10, 8, 0, 3, .Q (k % 2 == 0) ((k - 5) / 2)⟩
        | _ => if k < 4 then none else some ⟨4 * k - 6, 8, 0, 3, .Q (k % 2 == 1) ((k - 4) / 2)⟩

/-- The companions that occur. -/
def Good (s : S) : Prop :=
  2 ≤ s.y ∧ s.a % 2 = 0 ∧ s.b ≠ 1 ∧ (s.a = 0 → 3 ≤ s.b) ∧ (s.a = 2 → 2 ≤ s.b) ∧ (s.a = 4 → 2 ≤ s.b)

theorem Good.cases {X y a b : Nat} {t : Tail} (h : Good ⟨X, y, a, b, t⟩) :
    ∃ y', y = y' + 2 ∧ ((a = 0 ∧ ∃ b', b = b' + 3) ∨ (a = 2 ∧ (b = 2 ∨ ∃ b', b = b' + 3)) ∨
      (∃ a', a = a' + 4 ∧ ((b = 0 ∧ 2 ≤ a') ∨ ∃ b', b = b' + 2))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h4 h5 h6
  refine ⟨y - 2, by omega, ?_⟩
  by_cases a0 : a = 0
  · exact .inl ⟨a0, b - 3, by have := h4 a0; omega⟩
  by_cases a2 : a = 2
  · refine .inr (.inl ⟨a2, ?_⟩)
    by_cases b2 : b = 2
    · exact .inl b2
    · exact .inr ⟨b - 3, by have := h5 a2; omega⟩
  refine .inr (.inr ⟨a - 4, by omega, ?_⟩)
  by_cases b0 : b = 0
  · exact .inl ⟨b0, by omega⟩
  · exact .inr ⟨b - 2, by omega⟩

/-- A round that ends in tail `Q h k` has made `k` sweeps of growing length: at least `k * k` steps. -/
def S.lo (s : S) : Nat :=
  match s.t with
  | .P _ => 0
  | .Q _ k => k * k

/-- `next` is what the machine does, in at least `s'.lo` steps. -/
def Ok (s s' : S) : Prop := ∀ T, ∃ T', RchN s'.lo (R (s.tape T)) (R (s'.tape T'))

/-- From tail `P` with a rule that makes the new last block `N`. -/
theorem ok_P {s : S} {X y a b N : Nat} {h : Bool} {k : Nat} (e : N = 4 * k + (if h then 2 else 0))
    (H : ∀ T, Rch (R (s.tape T)) (R (W (K X y a b T) N 5 0))) : Ok s ⟨X, y, a, b, .Q h k⟩ :=
  fun T => ⟨T, (H T).thenN (to_Q _ N h k e)⟩

theorem ok_cont {s : S} {X y a b m D c : Nat} (e : c + 1 = D + 8 + 2 * m)
    (H : ∀ T, Rch (R (s.tape T)) (R (ft (D + 8) (on (2 * m) (K X y a b T))))) : Ok s ⟨X, y, a, b, .P c⟩ :=
  fun T => ⟨T, (H T).then0 (by
    have g := sp (K X y a b T) m (D + 7)
    show Rch0 _ (R (ft (c + 1) _)); rw [e]; exact g) |>.toN⟩

theorem ok_push {s : S} {X y a b X' N D k : Nat} {h : Bool} (hN : N = X' + 8) (e : 2 * D = 4 * k + (if h then 2 else 0))
    (H : ∀ T, Rch (R (s.tape T)) (R (U (K X y a b T) N (D + 4)))) : Ok s ⟨X', 8, 0, 3, .Q h k⟩ :=
  fun T => ⟨K X y a b T, by subst hN; exact ((H T).then0 (pu X' D _).to0).thenN (to_Q _ _ h k e)⟩

theorem halves (c : Nat) : ∃ j, c = 2 * j ∨ c = 2 * j + 1 := ⟨c / 2, by omega⟩

/-- Tail `P c`. -/
theorem next_P {X y a b c : Nat} {s' : S} (g : Good ⟨X, y, a, b, .P c⟩) (h : next ⟨X, y, a, b, .P c⟩ = some s') :
    Ok ⟨X, y, a, b, .P c⟩ s' ∧ Good s' := by
  obtain ⟨y, rfl, hc⟩ := g.cases
  by_cases c3 : c < 3
  · revert h; unfold next; split <;> simp [c3]
  obtain ⟨c, rfl⟩ : ∃ d, c = d + 3 := ⟨c - 3, by omega⟩
  obtain ⟨j, hj⟩ := halves c
  rcases hc with ⟨rfl, b, rfl⟩ | ⟨rfl, hb⟩ | ⟨a, rfl, hb⟩
  · by_cases hX : 4 ≤ X
    · obtain ⟨X, rfl⟩ : ∃ x, X = x + 4 := ⟨X - 4, by omega⟩
      have e : next ⟨X + 4, y + 2, 0, b + 3, .P (c + 3)⟩ =
          some ⟨X, y + 4, 2 * b + 2, 2, .Q ((c + 3) % 2 == 0) ((c + 2) / 2)⟩ := by
        simp [next, comp, kind]; omega
      rw [e] at h; cases h
      refine ⟨ok_P (N := 2 * c + 4) ?_ (fun T => ?_), ?_⟩
      · rcases hj with rfl | rfl
        · rw [show (2 * j + 3) % 2 = 1 by omega]; simp; omega
        · rw [show (2 * j + 1 + 3) % 2 = 0 by omega]; simp; omega
      · exact (p0 X y b c T).then0 (p4z X (y + 4) (2 * b + 2) (c + 1) T).to0
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
    · simp [next, comp, hX] at h
  · by_cases hX : 4 ≤ X
    · obtain ⟨X, rfl⟩ : ∃ x, X = x + 4 := ⟨X - 4, by omega⟩
      have e : next ⟨X + 4, y + 2, 2, b, .P (c + 3)⟩ =
          some ⟨X, y + 4, 2 * b - 2, 3, .Q ((c + 3) % 2 == 0) (c / 2)⟩ := by
        simp [next, comp, kind]
      rw [e] at h; cases h
      have eN : 2 * c = 4 * (c / 2) + (if ((c + 3) % 2 == 0) = true then 2 else 0) := by
        rcases hj with rfl | rfl
        · rw [show (2 * j + 3) % 2 = 1 by omega]; simp; omega
        · rw [show (2 * j + 1 + 3) % 2 = 0 by omega]; simp; omega
      rcases hb with rfl | ⟨b, rfl⟩
      · exact ⟨ok_P eN (fun T => p2z X y c T), by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega⟩
      · rw [show 2 * (b + 3) - 2 = 2 * b + 4 by omega]
        exact ⟨ok_P eN (fun T => p2 X y b c T), by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega⟩
    · simp [next, comp, hX] at h
  · have e : next ⟨X, y + 2, a + 4, b, .P (c + 3)⟩ = some ⟨X, y + 2, a, b + 2, .Q ((c + 3) % 2 == 1) ((c + 1) / 2)⟩ := by
      simp [next, comp, kind]
    rw [e] at h; cases h
    have eN : 2 * c + 2 = 4 * ((c + 1) / 2) + (if ((c + 3) % 2 == 1) = true then 2 else 0) := by
      rcases hj with rfl | rfl
      · rw [show (2 * j + 3) % 2 = 1 by omega]; simp; omega
      · rw [show (2 * j + 1 + 3) % 2 = 0 by omega]; simp; omega
    have g' := g
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g'
    simp only at g1 g2 g3 g4 g5 g6
    rcases hb with ⟨rfl, ha⟩ | ⟨b, rfl⟩
    · exact ⟨ok_P eN (fun T => p4z X (y + 2) a c T), by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega⟩
    · exact ⟨ok_P eN (fun T => p4 X (y + 2) a b c T), by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega⟩

theorem good_new (X : Nat) (t : Tail) : Good ⟨X, 8, 0, 3, t⟩ := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-- Tail `Q`, two ones. -/
theorem next_Q2 {X y a b k : Nat} {s' : S} (g : Good ⟨X, y, a, b, .Q true k⟩) (h : next ⟨X, y, a, b, .Q true k⟩ = some s') :
    Ok ⟨X, y, a, b, .Q true k⟩ s' ∧ Good s' := by
  obtain ⟨y, rfl, hc⟩ := g.cases
  rcases hc with ⟨rfl, b, rfl⟩ | ⟨rfl, hb⟩ | ⟨a, rfl, hb⟩
  · by_cases hX : 4 ≤ X ∧ 4 ≤ k
    · obtain ⟨X, rfl⟩ : ∃ x, X = x + 4 := ⟨X - 4, by omega⟩
      obtain ⟨k, rfl⟩ : ∃ x, k = x + 4 := ⟨k - 4, by omega⟩
      have e : next ⟨X + 4, y + 2, 0, b + 3, .Q true (k + 4)⟩ =
          some ⟨4 * k + 10, 8, 0, 3, .Q ((k + 4) % 2 == 1) (k / 2)⟩ := by
        simp [next, comp, kind]; omega
      rw [e] at h; cases h
      refine ⟨ok_push (X := X) (y := y + 4) (a := 2 * b + 2) (b := 2) (N := 4 * k + 18) (D := k + 1 - 1 + 0) (by omega) ?_ (fun T => ?_), good_new _ _⟩
      · obtain ⟨j, hj⟩ := halves k
        rcases hj with rfl | rfl
        · rw [show (2 * j + 4) % 2 = 0 by omega]; simp; omega
        · rw [show (2 * j + 1 + 4) % 2 = 1 by omega]; simp; omega
      · have h1 := q20 X y b (2 * k + 8) (k + 2) T
        have h2 := q04z X (y + 4) (2 * b + 2) (2 * k + 8) (k + 3) T
        rw [show 2 * (2 * k + 8) + 2 = 4 * k + 18 by omega] at h2
        exact h1.then0 h2.to0
    · rcases (by omega : ¬ 4 ≤ X ∨ k < 4) with q | q <;> revert h <;> unfold next comp kind <;> by_cases h4 : 4 ≤ X <;> simp only [h4, ite_true, ite_false] <;> simp_all
  · by_cases hX : 4 ≤ X ∧ 2 ≤ k
    · obtain ⟨X, rfl⟩ : ∃ x, X = x + 4 := ⟨X - 4, by omega⟩
      obtain ⟨k, rfl⟩ : ∃ x, k = x + 2 := ⟨k - 2, by omega⟩
      have e : next ⟨X + 4, y + 2, 2, b, .Q true (k + 2)⟩ = some ⟨X, y + 4, 2 * b - 2, 3, .P (5 * k + 19)⟩ := by
        simp [next, comp, kind]; omega
      rw [e] at h; cases h
      rcases hb with rfl | ⟨b, rfl⟩
      · refine ⟨ok_cont (m := 2 * k + 6) (D := k) (by omega) (fun T => ?_), by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega⟩
        have h1 := q22z X y (2 * k + 4) k T
        rwa [show 2 * (2 * k + 4) + 4 = 2 * (2 * k + 6) by omega] at h1
      · rw [show 2 * (b + 3) - 2 = 2 * b + 4 by omega]
        refine ⟨ok_cont (m := 2 * k + 6) (D := k) (by omega) (fun T => ?_), by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega⟩
        have h1 := q22 X y b (2 * k + 4) k T
        rwa [show 2 * (2 * k + 4) + 4 = 2 * (2 * k + 6) by omega] at h1
    · rcases (by omega : ¬ 4 ≤ X ∨ k < 2) with q | q <;> revert h <;> unfold next comp kind <;> by_cases h4 : 4 ≤ X <;> simp only [h4, ite_true, ite_false] <;> simp_all
  · by_cases hk : 2 ≤ k
    · obtain ⟨k, rfl⟩ : ∃ x, k = x + 2 := ⟨k - 2, by omega⟩
      have e : next ⟨X, y + 2, a + 4, b, .Q true (k + 2)⟩ = some ⟨X, y + 2, a, b + 2, .P (5 * k + 21)⟩ := by
        simp [next, comp, kind]; omega
      rw [e] at h; cases h
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g
      simp only at g1 g2 g3 g4 g5 g6
      rcases hb with ⟨rfl, ha⟩ | ⟨b, rfl⟩
      · refine ⟨ok_cont (m := 2 * k + 7) (D := k) (by omega) (fun T => ?_), by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega⟩
        have h1 := q24z X (y + 2) a (2 * k + 4) k T
        rwa [show 2 * (2 * k + 4) + 6 = 2 * (2 * k + 7) by omega] at h1
      · refine ⟨ok_cont (m := 2 * k + 7) (D := k) (by omega) (fun T => ?_), by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega⟩
        have h1 := q24 X (y + 2) a b (2 * k + 4) k T
        rwa [show 2 * (2 * k + 4) + 6 = 2 * (2 * k + 7) by omega] at h1
    · revert h; unfold next comp kind; simp; omega

/-- Tail `Q`, no ones. -/
theorem next_Q0 {X y a b k : Nat} {s' : S} (g : Good ⟨X, y, a, b, .Q false k⟩) (h : next ⟨X, y, a, b, .Q false k⟩ = some s') :
    Ok ⟨X, y, a, b, .Q false k⟩ s' ∧ Good s' := by
  obtain ⟨y, rfl, hc⟩ := g.cases
  have fin : ∀ k, 2 * (k + 0) = 4 * (k / 2) + (if ((k + 5) % 2 == 0) = true then 2 else 0) := by
    intro k
    obtain ⟨j, hj⟩ := halves k
    rcases hj with rfl | rfl
    · rw [show (2 * j + 5) % 2 = 1 by omega]; simp; omega
    · rw [show (2 * j + 1 + 5) % 2 = 0 by omega]; simp; omega
  rcases hc with ⟨rfl, b, rfl⟩ | ⟨rfl, hb⟩ | ⟨a, rfl, hb⟩
  · by_cases hX : 4 ≤ X ∧ 2 ≤ k
    · obtain ⟨X, rfl⟩ : ∃ x, X = x + 4 := ⟨X - 4, by omega⟩
      obtain ⟨k, rfl⟩ : ∃ x, k = x + 2 := ⟨k - 2, by omega⟩
      have e : next ⟨X + 4, y + 2, 0, b + 3, .Q false (k + 2)⟩ = some ⟨X, y + 4, 2 * b + 2, 2, .P (5 * k + 19)⟩ := by
        simp [next, comp, kind]; omega
      rw [e] at h; cases h
      refine ⟨ok_cont (m := 2 * k + 6) (D := k) (by omega) (fun T => ?_), by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega⟩
      have h1 := q00 X y b (2 * k + 3) k T
      rwa [show 2 * (2 * k + 3) + 6 = 2 * (2 * k + 6) by omega] at h1
    · rcases (by omega : ¬ 4 ≤ X ∨ k < 2) with q | q <;> revert h <;> unfold next comp kind <;> by_cases h4 : 4 ≤ X <;> simp only [h4, ite_true, ite_false] <;> simp_all
  · by_cases hX : 4 ≤ X ∧ 5 ≤ k
    · obtain ⟨X, rfl⟩ : ∃ x, X = x + 4 := ⟨X - 4, by omega⟩
      obtain ⟨k, rfl⟩ : ∃ x, k = x + 5 := ⟨k - 5, by omega⟩
      have e : next ⟨X + 4, y + 2, 2, b, .Q false (k + 5)⟩ = some ⟨4 * k + 10, 8, 0, 3, .Q ((k + 5) % 2 == 0) (k / 2)⟩ := by
        simp [next, comp, kind]; omega
      rw [e] at h; cases h
      rcases hb with rfl | ⟨b, rfl⟩
      · refine ⟨ok_push (X := X) (y := y + 4) (a := 2) (b := 3) (N := 4 * k + 18) (by omega) (fin k) (fun T => ?_), good_new _ _⟩
        have h1 := q02z X y (2 * k + 9) (k + 3) T
        rwa [show 2 * (2 * k + 9) = 4 * k + 18 by omega] at h1
      · refine ⟨ok_push (X := X) (y := y + 4) (a := 2 * b + 4) (b := 3) (N := 4 * k + 18) (by omega) (fin k) (fun T => ?_), good_new _ _⟩
        have h1 := q02 X y b (2 * k + 9) (k + 3) T
        rwa [show 2 * (2 * k + 9) = 4 * k + 18 by omega] at h1
    · rcases (by omega : ¬ 4 ≤ X ∨ k < 5) with q | q <;> revert h <;> unfold next comp kind <;> by_cases h4 : 4 ≤ X <;> simp only [h4, ite_true, ite_false] <;> simp_all
  · by_cases hk : 5 ≤ k
    · obtain ⟨k, rfl⟩ : ∃ x, k = x + 5 := ⟨k - 5, by omega⟩
      have e : next ⟨X, y + 2, a + 4, b, .Q false (k + 5)⟩ = some ⟨4 * k + 12, 8, 0, 3, .Q ((k + 5) % 2 == 0) (k / 2)⟩ := by
        simp [next, comp, kind]; omega
      rw [e] at h; cases h
      rcases hb with ⟨rfl, ha⟩ | ⟨b, rfl⟩
      · refine ⟨ok_push (X := X) (y := y + 2) (a := a) (b := 2) (N := 4 * k + 20) (by omega) (fin k) (fun T => ?_), good_new _ _⟩
        have h1 := q04z X (y + 2) a (2 * k + 9) (k + 3) T
        rwa [show 2 * (2 * k + 9) + 2 = 4 * k + 20 by omega] at h1
      · refine ⟨ok_push (X := X) (y := y + 2) (a := a) (b := b + 4) (N := 4 * k + 20) (by omega) (fin k) (fun T => ?_), good_new _ _⟩
        have h1 := q04 X (y + 2) a b (2 * k + 9) (k + 3) T
        rwa [show 2 * (2 * k + 9) + 2 = 4 * k + 20 by omega] at h1
    · revert h; unfold next comp kind; simp; omega

/-- **The map is the machine**: whatever stands to the left, a good state is followed by the state `next` gives. -/
theorem next_ok {s s' : S} (g : Good s) (h : next s = some s') : Ok s s' ∧ Good s' := by
  obtain ⟨X, y, a, b, t⟩ := s
  match t with
  | .P c => exact next_P g h
  | .Q true k => exact next_Q2 g h
  | .Q false k => exact next_Q0 g h

/-! ## The orbit -/

/-- The orbit of `s`; `none` once the map is undefined. -/
def orbit (s : S) : Nat → Option S
  | 0 => some s
  | n + 1 => (orbit s n).bind next

theorem orbit_reach {s : S} (g : Good s) (T : Tape) : ∀ n s', orbit s n = some s' →
    Good s' ∧ ∃ T' t, n ≤ t ∧ steps t (R (s.tape T)) = some (R (s'.tape T'))
  | 0, s', h => by cases h; exact ⟨g, T, 0, Nat.le_refl _, rfl⟩
  | n + 1, s', h => by
    cases e : orbit s n with
    | none => simp [orbit, e] at h
    | some u =>
      obtain ⟨gu, T', t, ht, hs⟩ := orbit_reach g T n u e
      obtain ⟨ok, g'⟩ := next_ok gu (by simpa [orbit, e] using h)
      obtain ⟨T'', v, hv, -, hw⟩ := ok T'
      exact ⟨g', T'', t + v, by omega, steps_seq trans hs hw⟩

/-- After any number of rounds the machine has made at least the steps of the last round. -/
theorem orbit_lo {s : S} (g : Good s) (T : Tape) (n : Nat) (s' : S) (h : orbit s (n + 1) = some s') :
    ∃ T' t, s'.lo ≤ t ∧ steps t (R (s.tape T)) = some (R (s'.tape T')) := by
  cases e : orbit s n with
  | none => simp [orbit, e] at h
  | some u =>
    obtain ⟨gu, T', t, _, hs⟩ := orbit_reach g T n u e
    obtain ⟨ok, _⟩ := next_ok gu (by simpa [orbit, e] using h)
    obtain ⟨T'', v, _, hv, hw⟩ := ok T'
    exact ⟨T'', t + v, by omega, steps_seq trans hs hw⟩

/-- **If the walk never leaves the map, the machine never halts.** -/
theorem not_halts_of_orbit {s : S} (g : Good s) (T : Tape) (h : ∀ n, orbit s n ≠ none) : ¬ TM.Halts trans (R (s.tape T)) :=
  TM.not_halts_of_forall trans (TM.forall_of_unbounded trans (fun t => ∃ c, steps t (R (s.tape T)) = some c)
    (fun n => by
      obtain ⟨s', hs⟩ := Option.ne_none_iff_exists'.mp (h n)
      obtain ⟨-, T', t, ht, e⟩ := orbit_reach g T n s' hs
      exact ⟨t, ht, _, e⟩) (fun _ h => h))

end H98520
