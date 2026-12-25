import TripRules

/-!
# The rounds of the Fibonacci counter

The three holdouts 1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---, 1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD--- and
1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC--- have one table up to renaming and mirroring.  Here: the table's round rule
for every level, counter and stack (`up`, `down`, `below`, `eat`, `bump`), and what is left: from a round start the
machine halts only after a hard round (`halts_hard`), a used-up counter in front of a first block larger than
`v (m+1) - 2`.

A round starts at `X m j r N`: on the left a chain of finished levels, on the right the counter `j` and the stack of
blocks `r ++ [N]`, first block next to the counter.  The head goes back and forth over the right tape; `Trip W W'` says
that one such trip turns `W` into `W'`, whatever is on the left.  All rounds are put together from trips.
-/

namespace H97509
open TM

abbrev f := false
abbrev t := true
abbrev one (X : Tape) : Tape := cons true X

/-! ### Words -/

abbrev P (n : Nat) (X : Tape) : Tape := rep n [t,f,t,f,f] X
abbrev S (X : Tape) : Tape := app [t,f,f,f] X
abbrev T (X : Tape) : Tape := app [t,f,t] X
/-- left words are written from the head outwards -/
abbrev Dl (n : Nat) (L : Tape) : Tape := rep n [f,t,f,f,f] L
abbrev El (n : Nat) (L : Tape) : Tape := rep n [f,f,f,t,f] L
abbrev Ml (L : Tape) : Tape := app [t,f,t,t,t,f,f,f] L

/-- the head at a left word of the chain -/
abbrev LT (L X : Tape) : Config := ⟨L, app [f,f,f,f,t,f,t] X, .B⟩
/-- the head at a left word of the converted stack -/
abbrev PT (L X : Tape) : Config := ⟨L, app [f,t,f,f,f] X, .D⟩
/-- the head after the pass over the finished levels -/
abbrev S11 (L X : Tape) : Config := ⟨app [t,t,f] L, app [f,t,f,f,f] X, .D⟩

/-- the stack: blocks `r`, last block `N` -/
def Yt : List Nat → Nat → Tape
  | [], N => P N (one blank)
  | n :: r, N => P n (S (Yt r N))

/-- the stack while its first block is being used up -/
def V : List Nat → Nat → Tape
  | [], N => T (app [f,t,f,f] (P (N-1) (one blank)))
  | n :: r, N => T (app [f,t,f,f] (P (n-1) (S (Yt r N))))

theorem ro10100 (n : Nat) (X : Tape) : cons f (rep n [t,f,t,f,f] X) = rep n [f,t,f,t,f] (cons f X) := rep_rotate n [f] [t,f,t,f,f] [f,t,f,t,f] rfl X
theorem ro01001 (n : Nat) (X : Tape) : cons t (rep n [f,t,f,f,t] X) = rep n [t,f,t,f,f] (cons t X) := rep_rotate n [t] [f,t,f,f,t] [t,f,t,f,f] rfl X
theorem ro10010 (n : Nat) (X : Tape) : cons f (rep n [t,f,f,t,f] X) = rep n [f,t,f,f,t] (cons f X) := rep_rotate n [f] [t,f,f,t,f] [f,t,f,f,t] rfl X
theorem ro00101 (n : Nat) (X : Tape) : cons t (rep n [f,f,t,f,t] X) = rep n [t,f,f,t,f] (cons t X) := rep_rotate n [t] [f,f,t,f,t] [t,f,f,t,f] rfl X
theorem ro01010 (n : Nat) (X : Tape) : cons f (rep n [f,t,f,t,f] X) = rep n [f,f,t,f,t] (cons f X) := rep_rotate n [f] [f,t,f,t,f] [f,f,t,f,t] rfl X
theorem ro00010 (n : Nat) (X : Tape) : cons f (rep n [f,f,f,t,f] X) = rep n [f,f,f,f,t] (cons f X) := rep_rotate n [f] [f,f,f,t,f] [f,f,f,f,t] rfl X
theorem ro00100 (n : Nat) (X : Tape) : cons f (rep n [f,f,t,f,f] X) = rep n [f,f,f,t,f] (cons f X) := rep_rotate n [f] [f,f,t,f,f] [f,f,f,t,f] rfl X
theorem ro01000 (n : Nat) (X : Tape) : cons f (rep n [f,t,f,f,f] X) = rep n [f,f,t,f,f] (cons f X) := rep_rotate n [f] [f,t,f,f,f] [f,f,t,f,f] rfl X
theorem ro10000 (n : Nat) (X : Tape) : cons f (rep n [t,f,f,f,f] X) = rep n [f,t,f,f,f] (cons f X) := rep_rotate n [f] [t,f,f,f,f] [f,t,f,f,f] rfl X
theorem ro00001 (n : Nat) (X : Tape) : cons t (rep n [f,f,f,f,t] X) = rep n [t,f,f,f,f] (cons t X) := rep_rotate n [t] [f,f,f,f,t] [t,f,f,f,f] rfl X
theorem ro11010 (n : Nat) (X : Tape) : cons f (rep n [t,t,f,t,f] X) = rep n [f,t,t,f,t] (cons f X) := rep_rotate n [f] [t,t,f,t,f] [f,t,t,f,t] rfl X
theorem ro10101 (n : Nat) (X : Tape) : cons t (rep n [t,f,t,f,t] X) = rep n [t,t,f,t,f] (cons t X) := rep_rotate n [t] [t,f,t,f,t] [t,t,f,t,f] rfl X
theorem ro01011 (n : Nat) (X : Tape) : cons t (rep n [f,t,f,t,t] X) = rep n [t,f,t,f,t] (cons t X) := rep_rotate n [t] [f,t,f,t,t] [t,f,t,f,t] rfl X
theorem ro10110 (n : Nat) (X : Tape) : cons f (rep n [t,f,t,t,f] X) = rep n [f,t,f,t,t] (cons f X) := rep_rotate n [f] [t,f,t,t,f] [f,t,f,t,t] rfl X
theorem ro01101 (n : Nat) (X : Tape) : cons t (rep n [f,t,t,f,t] X) = rep n [t,f,t,t,f] (cons t X) := rep_rotate n [t] [f,t,t,f,t] [t,f,t,t,f] rfl X


attribute [local irreducible] cons

open Lean Parser Tactic in
/-- bring a tape to a normal form: every repeated word as far to the head as it can go -/
macro "nf" l:(location)? : tactic => `(tactic| simp only [app_cons, app_nil, rep_succ, rep_zero, cons_false_blank, ro10100, ro01001, ro10010, ro00101, ro01010, ro00010, ro00100, ro01000, ro10000, ro00001, ro11010, ro10101, ro01011, ro10110, ro01101] $[$l]?)

/-! ### Runs -/

/-- reach in some number of steps -/
def R (c c' : Config) : Prop := ∃ n, steps n c = some c'
theorem R.rfl' (c : Config) : R c c := ⟨0, rfl⟩
theorem R.trans {a b c : Config} (h : R a b) (h' : R b c) : R a c := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'; exact ⟨_, steps_seq H97509.trans h h'⟩
theorem of {n : Nat} {c c' : Config} (h : steps n c = some c') : R c c' := ⟨n, h⟩
theorem cast {L L' X X' : Tape} {q : St} {K K' Y Y' : Tape} {p : St} (h : R ⟨L, X, q⟩ ⟨K, Y, p⟩)
    (a : L' = L) (b : X' = X) (c : K = K') (d : Y = Y') : R ⟨L', X', q⟩ ⟨K', Y', p⟩ := by
  subst a; subst b; subst c; subst d; exact h

/-- the same, in at least one step -/
def RP (c c' : Config) : Prop := ∃ n, steps (n+1) c = some c'
theorem RP.trans {a b c : Config} (h : RP a b) (h' : R b c) : RP a c := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'
  exact ⟨n + m, steps_congr H97509.trans (by omega) (steps_seq H97509.trans h h')⟩
theorem RP.toR {a b : Config} (h : RP a b) : R a b := by obtain ⟨n, h⟩ := h; exact ⟨_, h⟩
theorem ofP {n : Nat} {c c' : Config} (h : steps (n+1) c = some c') : RP c c' := ⟨n, h⟩
theorem castP {L L' X X' : Tape} {q : St} {K K' Y Y' : Tape} {p : St} (h : RP ⟨L, X, q⟩ ⟨K, Y, p⟩)
    (a : L' = L) (b : X' = X) (c : K = K') (d : Y = Y') : RP ⟨L', X', q⟩ ⟨K', Y', p⟩ := by
  subst a; subst b; subst c; subst d; exact h

/-! ### Trips -/

/-- the head goes right over `X` and comes back with `X'` -/
def Trip (X X' : Tape) : Prop :=
  (∃ Z, X' = one Z) ∧ ∀ L, R ⟨app [f,f,f] L, X, .A⟩ ⟨L, app [t,f,f] X', .B⟩

theorem trip_S {X X' : Tape} : Trip X X' → Trip (S X) (S X') := by
  rintro ⟨⟨Z, rfl⟩, h⟩
  refine ⟨⟨_, rfl⟩, fun L => ?_⟩
  exact (cast (of (g_S_in L X)) (by nf) (by nf) (by nf) rfl).trans
    ((h (app [t,f,t,t] L)).trans (cast (of (g_S_out L Z)) (by nf) (by nf) rfl (by nf)))

theorem trip_P1 {X X' : Tape} : Trip X X' → Trip (P 1 X) (P 1 X') := by
  rintro ⟨⟨Z, rfl⟩, h⟩
  refine ⟨⟨app [f,t,f,f,t] Z, by nf⟩, fun L => ?_⟩
  exact (cast (of (g_P_in L X)) (by nf) (by nf) (by nf) rfl).trans
    ((h (app [f,t,f,t,t] L)).trans (cast (of (g_P_out L Z)) (by nf) (by nf) rfl (by nf)))

theorem P_add (a b : Nat) (X : Tape) : P a (P b X) = P (a+b) X := (rep_add ..).symm

theorem trip_P (n : Nat) {X X' : Tape} (h : Trip X X') : Trip (P n X) (P n X') := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [P_add, Nat.add_comm 1 n] using trip_P1 ih

theorem trip_Y : ∀ (r : List Nat) (N : Nat), Trip (Yt r N) (Yt r (N+1))
  | [], N => by
    have h : Trip (one blank) (P 1 (one blank)) :=
      ⟨⟨app [f,t,f,f] (one blank), by nf⟩, fun L => cast (of (g_end L)) (by nf) rfl rfl (by nf)⟩
    have h2 := trip_P N h
    rw [P_add] at h2
    exact h2
  | n :: r, N => trip_P n (trip_S (trip_Y r N))

theorem trip_T (w : Nat) (Y : Tape) : Trip (T (P (w+1) Y)) (P 1 (T (P w Y))) :=
  ⟨⟨app [f,t,f,f,t,f,t] (P w Y), by nf⟩, fun L => cast (of (g_T L (P w Y))) (by nf) (by nf) rfl (by nf)⟩

theorem Yt_one : ∀ (r : List Nat) (N : Nat), (∀ a ∈ r, 1 ≤ a) → 1 ≤ N → ∃ Z, Yt r N = one Z
  | [], N, _, h => by obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩; exact ⟨_, rfl⟩
  | a :: r, N, h, _ => by
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by have := h a (by simp); omega⟩; exact ⟨_, rfl⟩

theorem trip_TS (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 1 ≤ N) :
    Trip (T (S (Yt r N))) (P 1 (V r N)) := by
  have key (Y : Tape) : Trip (T (S (P 1 Y))) (P 1 (T (app [f,t,f,f] Y))) :=
    ⟨⟨app [f,t,f,f] (T (app [f,t,f,f] Y)), by nf⟩, fun L => cast (of (g_TS L Y)) (by nf) (by nf) rfl (by nf)⟩
  cases r with
  | nil =>
    obtain ⟨k, rfl⟩ : ∃ k, N = 1 + k := ⟨N - 1, by omega⟩
    simpa only [Yt, V, P_add, Nat.add_sub_cancel_left] using key (P k (one blank))
  | cons a r =>
    obtain ⟨k, rfl⟩ : ∃ k, a = 1 + k := ⟨a - 1, by have := hr a (by simp); omega⟩
    simpa only [Yt, V, P_add, Nat.add_sub_cancel_left] using key (P k (S (Yt r N)))

/-! ### One left word -/

theorem pop {X X' : Tape} (h : Trip X X') (L : Tape) : R (PT (El 1 L) X) (PT L (P 1 X')) := by
  obtain ⟨⟨Z, rfl⟩, h⟩ := h
  exact (cast (of (g_pop_in L X)) (by nf) (by nf) (by nf) rfl).trans
    ((h (app [f,t,f,t,t,t,f] L)).trans (cast (of (g_pop_out L Z)) (by nf) (by nf) rfl (by nf)))

theorem zig {X X' : Tape} (h : Trip X X') (L : Tape) : R (LT (Dl 1 L) X) (LT L (P 1 X')) := by
  obtain ⟨⟨Z, rfl⟩, h⟩ := h
  exact (cast (of (g_zig_in L X)) (by nf) (by nf) (by nf) rfl).trans
    ((h (app [f,t,f,t,t,t,f,f,f] L)).trans (cast (of (g_zig_out L Z)) (by nf) (by nf) rfl (by nf)))

theorem mark (L X : Tape) : RP (LT (Ml L) X) (LT L (P 1 (T X))) :=
  castP (ofP (g_mark L X)) (by nf) (by nf) rfl (by nf)

/-- `n` left words over a stack -/
theorem pops (n : Nat) (Y : Nat → Tape) (hY : ∀ k, Trip (Y k) (Y (k+1))) :
    ∀ (i k : Nat) (L : Tape), R (PT (El n L) (P i (Y k))) (PT L (P (i+n) (Y (k+n)))) := by
  induction n with
  | zero => exact fun i k L => R.rfl' _
  | succ n ih =>
    intro i k L
    have h1 := pop (trip_P i (hY k)) (El n L)
    have h2 := ih (i+1) (k+1) L
    rw [P_add, Nat.add_comm 1 i] at h1
    rw [show i+(n+1) = i+1+n by omega, show k+(n+1) = k+1+n by omega]
    exact (cast h1 (by nf) rfl rfl rfl).trans h2

theorem zigs (n : Nat) (Y : Nat → Tape) (hY : ∀ k, Trip (Y k) (Y (k+1))) :
    ∀ (i k : Nat) (L : Tape), R (LT (Dl n L) (P i (Y k))) (LT L (P (i+n) (Y (k+n)))) := by
  induction n with
  | zero => exact fun i k L => R.rfl' _
  | succ n ih =>
    intro i k L
    have h1 := zig (trip_P i (hY k)) (Dl n L)
    have h2 := ih (i+1) (k+1) L
    rw [P_add, Nat.add_comm 1 i] at h1
    rw [show i+(n+1) = i+1+n by omega, show k+(n+1) = k+1+n by omega]
    exact (cast h1 (by nf) rfl rfl rfl).trans h2

/-- a zigzag that moves the marker `T` over `n` words -/
theorem zigT (n : Nat) : ∀ (i w : Nat) (L Y : Tape),
    R (LT (Dl n L) (P i (T (P (w+n) Y)))) (LT L (P (i+2*n) (T (P w Y)))) := by
  induction n with
  | zero => exact fun i w L Y => R.rfl' _
  | succ n ih =>
    intro i w L Y
    have h1 := zig (trip_P i (trip_T (w+n) Y)) (Dl n L)
    have h2 := ih (i+2) w L Y
    rw [P_add, P_add, show 1+i+1 = i+2 by omega] at h1
    rw [show i+2*(n+1) = i+2+2*n by omega]
    exact (cast h1 (by nf) rfl rfl rfl).trans h2

/-! ### The chain -/

/-- the levels: 0, 1, 3, 6, 11, 19, 32, ... -/
def v : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => v (n + 1) + v n + 2

theorem v_le (n : Nat) : v n ≤ v (n+1) := by
  cases n with
  | zero => decide
  | succ n => show v (n+1) ≤ v (n+1) + v n + 2; omega

/-- left tape beyond the d-block of level `m` (cell next to the head first) -/
def rest : Nat → Tape
  | 0 => app [t,f,t,t] blank
  | 1 => app [t,f,t,t,t,f,t,t] blank
  | n + 2 => Ml (Dl (v n) (rest n))

/-- the state at the start of a round: level `m`, counter `j`, blocks `r`, last block `N` -/
def X (m j : Nat) (r : List Nat) (N : Nat) : Config := LT (Ml (Dl (v m) (rest m))) (P j (S (Yt r N)))

theorem cross {W W' : Tape} (n : Nat) (h : Trip W W') (L : Tape) :
    R (S11 (Dl 1 L) (P (n+1) (T W))) (S11 (Dl (n+1) (Ml L)) W') := by
  obtain ⟨⟨Z, rfl⟩, h⟩ := h
  exact (cast (of (g_cr_in n L W)) (by nf) (by nf) (by nf) rfl).trans
    ((h (app [f,t,f] (El (n+1) (app [f,f,t,f,t,t,t,f,f,f] L)))).trans
      (cast (of (g_cr_out (app [f,t,f] (El n (app [f,f] (Ml L)))) Z)) (by nf) (by nf) (by nf) (by nf)))

/-- the pass over the finished levels -/
theorem pass' : ∀ (m x y : Nat), v m + 1 ≤ x → y + 2 * v (m+1) + 1 = x + v (m+2) → ∀ {U U' : Tape}, Trip U U' →
    R (LT (rest (m+1)) (P x U)) (S11 (Dl (v m + 1) (rest m)) (P y U'))
  | 0, x, y, hx, hy, U, U', h => by
    obtain rfl : y = x := by simp [v] at hy; omega
    obtain ⟨⟨Z, hZ⟩, h⟩ := trip_P y h
    rw [hZ] at h ⊢
    exact (cast (of (g_Q_in (P y U))) (by simp only [rest]; nf) (by nf) (by nf) rfl).trans
      ((h (app [f,t,f,f,f,f,t,f,f,f,t,f,t,t] blank)).trans
        (cast (of (g_Q_out Z)) (by nf) (by nf) (by simp only [rest, v]; nf) (by nf)))
  | 1, x, y, hx, hy, U, U', h => by
    obtain ⟨x, rfl⟩ : ∃ k, x = 1 + k := ⟨x - 1, by omega⟩
    obtain rfl : y = x := by simp [v] at hy; omega
    obtain ⟨⟨Z, hZ⟩, h⟩ := trip_P y h
    rw [hZ] at h ⊢
    rw [← P_add 1 y]
    exact (cast (of (g_P_in2 (P y U))) (by simp only [rest, v]; nf) (by nf) (by nf) rfl).trans
      ((h (app [f,t,f,f,f,f,t,f,f,f,f,t,f,f,f,t,f,t,t,t,f,t,t] blank)).trans
        (cast (of (g_P_out2 Z)) (by nf) (by nf) (by simp only [rest, v]; nf) (by nf)))
  | m + 2, x, y, hx, hy, U, U', h => by
    have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
    have e2 : v (m+3) = v (m+2) + v (m+1) + 2 := rfl
    have e3 : v (m+4) = v (m+3) + v (m+2) + 2 := rfl
    have e4 := v_le m
    change y + 2 * v (m+3) + 1 = x + v (m+4) at hy
    change v (m+2) + 1 ≤ x at hx
    obtain ⟨x, rfl⟩ : ∃ k, x = k + 1 + v (m+1) := ⟨x - v (m+1) - 1, by omega⟩
    obtain rfl : y = x := by omega
    have h1 := mark (Dl (v (m+1)) (rest (m+1))) (P (y + 1 + v (m+1)) U)
    have h2 := zigT (v (m+1)) 1 (y+1) (rest (m+1)) U
    have h3 := pass' m (1+2*v (m+1)) (v (m+2)) (by omega) (by omega) (trip_T y U)
    have h4 := cross (v (m+2)) (trip_P y h) (Dl (v m) (rest m))
    rw [P_add] at h3
    exact h1.toR.trans (h2.trans (h3.trans (cast h4 (by nf) rfl (by simp only [rest]) rfl)))

theorem pass (m x y : Nat) (hx : v m + 1 ≤ x) (hy : y + 2 * v (m+1) = x + v (m+2)) {U U' : Tape}
    (h : Trip U (P 1 U')) : R (LT (rest (m+1)) (P x U)) (S11 (Dl (v m + 1) (rest m)) (P y U')) := by
  obtain ⟨y, rfl⟩ : ∃ k, y = k + 1 := by
    refine ⟨y - 1, ?_⟩
    cases m with
    | zero => simp [v] at hy; omega
    | succ m =>
      have e1 : v (m+3) = v (m+2) + v (m+1) + 2 := rfl
      have e2 : v (m+2) = v (m+1) + v m + 2 := rfl
      have e3 := v_le m
      change y + 2 * v (m+2) = x + v (m+3) at hy
      omega
  have h1 := pass' m x y hx (by omega) h
  rwa [P_add] at h1

/-- from the start of a round to the end of the pass, when the counter is used up behind the marker -/
theorem down_pass (m : Nat) {U U' : Tape} (h : Trip (T U) (P 1 U')) :
    RP (LT (Ml (Dl (v (m+1)) (rest (m+1)))) (P (v (m+1)) U))
      (S11 (Dl (v m + 1) (rest m)) (P (v (m+2) + 1) U')) := by
  have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
  have e4 := v_le m
  have h1 := mark (Dl (v (m+1)) (rest (m+1))) (P (v (m+1)) U)
  have h2 := zigT (v (m+1)) 1 0 (rest (m+1)) U
  have h3 := pass m (1+2*v (m+1)) (v (m+2) + 1) (by omega) (by omega) h
  rw [Nat.zero_add] at h2
  exact h1.trans (h2.trans h3)

/-- the same with something left of the counter, for every level -/
theorem up_pass : ∀ (m w : Nat) {U U' : Tape}, Trip U U' →
    RP (LT (Ml (Dl (v m) (rest m))) (P (v m + (w + 1)) U)) (S11 (Dl (v (m+1) + 1) (rest (m+1))) (P w U'))
  | 0, w, U, U', h => by
    obtain ⟨⟨Z, hZ⟩, h⟩ := trip_P w h
    rw [hZ] at h ⊢
    exact (castP (ofP (g_P_in2 (P w U))) (by simp only [rest, v]; nf)
        (by rw [show v 0 + (w+1) = 1 + w by simp [v]; omega, ← P_add]; nf) (by nf) rfl).trans
      ((h (app [f,t,f,f,f,f,t,f,f,f,f,t,f,f,f,t,f,t,t,t,f,t,t] blank)).trans
        (cast (of (g_P_out2 Z)) (by nf) (by nf) (by simp only [rest, v]; nf) (by nf)))
  | m + 1, w, U, U', h => by
    have h1 := down_pass m (trip_T w U)
    have h2 := cross (v (m+2)) (trip_P w h) (Dl (v m) (rest m))
    rw [P_add] at h1
    exact h1.trans (cast h2 (by nf) rfl (by simp only [rest]) rfl)

/-! ### The stack -/

theorem trips_Y (r : List Nat) (N : Nat) : ∀ k, Trip (S (Yt r (N+k))) (S (Yt r (N+(k+1)))) :=
  fun k => trip_S (trip_Y r (N+k))

theorem popY (n i : Nat) (r : List Nat) (N : Nat) (L : Tape) :
    R (PT (El n L) (P i (S (Yt r N)))) (PT L (P (i+n) (S (Yt r (N+n))))) := by
  have h := pops n (fun k => S (Yt r (N+k))) (trips_Y r N) i 0 L
  simpa only [Nat.zero_add, Nat.add_zero] using h

theorem zigY (n i : Nat) (r : List Nat) (N : Nat) (L : Tape) :
    R (LT (Dl n L) (P i (S (Yt r N)))) (LT L (P (i+n) (S (Yt r (N+n))))) := by
  have h := zigs n (fun k => S (Yt r (N+k))) (trips_Y r N) i 0 L
  simpa only [Nat.zero_add, Nat.add_zero] using h

theorem sep {X X' : Tape} (h : Trip X X') (L : Tape) :
    R (PT (app [f,f,t,f,f,f,f,t,f,f] L) X) (PT (cons f L) (P 1 (S X'))) := by
  obtain ⟨⟨Z, rfl⟩, h⟩ := h
  exact (cast (of (g_sep_in L X)) (by nf) (by nf) (by nf) rfl).trans
    ((h (app [f,t,f,f,f,t,f,t,t,t,f,f] L)).trans (cast (of (g_sep_out L Z)) (by nf) (by nf) (by nf) (by nf)))

/-- the conversion: the stack is rebuilt with one more last block -/
theorem conv : ∀ (r : List Nat) (N : Nat) (L : Tape), (∀ a ∈ r, 1 ≤ a) → 4 ≤ N →
    R ⟨cons f L, app [t,f,f] (Yt r N), .A⟩ (PT (cons f L) (Yt (r ++ [N]) (N - 1 + r.sum)))
  | [], N, L, _, hN => by
    obtain ⟨b, rfl⟩ : ∃ k, N = k + 4 := ⟨N - 4, by omega⟩
    have h1 := g_conv_end b (cons f L)
    have h2 := popY b 4 [] 3 (cons f L)
    refine (cast (of h1) (by nf) (by simp only [Yt, one]; nf) (by nf) (by simp only [Yt, one]; nf)).trans
      (cast h2 rfl rfl rfl ?_)
    simp only [Yt, List.nil_append, List.sum_nil]
    rw [Nat.add_comm 4 b, show b+4-1+0 = 3+b by omega]
  | a :: r, N, L, hr, hN => by
    obtain ⟨a, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by have := hr a (by simp); omega⟩
    have hr' : ∀ x ∈ r, 1 ≤ x := fun x hx => hr x (by simp [hx])
    obtain ⟨Z, hZ⟩ := Yt_one r N hr' (by omega)
    have h1 : R ⟨cons f L, app [t,f,f] (Yt ((a+1) :: r) N), .A⟩
        ⟨cons f (app [f,t,f] (El (a+1) (cons f L))), app [t,f,f] (one Z), .A⟩ :=
      cast (of (g_conv a (cons f L) Z)) (by nf) (by simp only [Yt, hZ, one]; nf) (by nf) (by nf)
    rw [← hZ] at h1
    have h2 := conv r N (app [f,t,f] (El (a+1) (cons f L))) hr' hN
    obtain ⟨K, hK⟩ : ∃ K, El a (cons f L) = cons f K := by
      cases a with
      | zero => exact ⟨L, rfl⟩
      | succ a => exact ⟨app [f,f,t,f] (El a (cons f L)), by nf⟩
    have h3 := sep (trip_Y (r ++ [N]) (N - 1 + r.sum)) K
    have h4 := popY a 1 (r ++ [N]) (N - 1 + r.sum + 1) (cons f L)
    have hL : app [f,f,t,f,f,f,f,t,f,f] K = cons f (app [f,t,f] (El (a+1) (cons f L))) := by
      have : app [f,f,t,f,f,f,f,t,f,f] K = app [f,f,t,f,f,f,f,t,f] (cons f K) := by nf
      rw [this, ← hK]; nf
    rw [hL, ← hK] at h3
    refine h1.trans (h2.trans (h3.trans (cast h4 rfl rfl rfl ?_)))
    simp only [Yt, List.cons_append, List.sum_cons]
    rw [show 1+a = a+1 by omega, show N-1+r.sum+1+a = N-1+(a+1+r.sum) by omega]

/-- the last block on its way back -/
theorem low_back (n : Nat) (L : Tape) :
    R ⟨app [t,f] (El (n+1) L), app [f,t,f,t] blank, .B⟩ (PT L (P (2*(n+1)+1) (one blank))) := by
  have h2 := pops n (fun k => P k (one blank)) (trip_Y []) 0 3 L
  rw [P_add, P_add, Nat.zero_add, Nat.zero_add, show n+(3+n) = 2*(n+1)+1 by omega] at h2
  exact (cast (of (g_low_end (El n L))) (by nf) (by nf) rfl (by nf)).trans h2

/-- the blocks behind the first one, there and back -/
theorem low_stack : ∀ (r : List Nat) (N : Nat) (L : Tape), (∀ a ∈ r, 1 ≤ a) → 1 ≤ N →
    R ⟨app [t,f] L, app [f,t,f,t,f] (Yt r N), .B⟩ (PT L (S (Yt r (2*N+1+r.sum))))
  | [], N, L, _, hN => by
    obtain ⟨n, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    have h2 := low_back n (app [t,t,t,f] L)
    refine (cast (of (g_last n L)) (by nf) (by simp only [Yt, one]; nf) (by nf) (by nf)).trans (h2.trans ?_)
    exact cast (of (g_sepd L (app [f,t,f,f] (P (2*(n+1)) (one blank))))) (by nf) (by nf) rfl
      (by simp only [Yt, List.sum_nil, one, Nat.add_zero]; nf)
  | a :: r, N, L, hr, hN => by
    obtain ⟨a, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by have := hr a (by simp); omega⟩
    have hr' : ∀ x ∈ r, 1 ≤ x := fun x hx => hr x (by simp [hx])
    obtain ⟨Z, hZ⟩ := Yt_one r N hr' hN
    have h1 : R ⟨app [t,f] L, app [f,t,f,t,f] (Yt ((a+1) :: r) N), .B⟩
        ⟨app [t,f] (El (a+1) (app [t,t,t,f] L)), app [f,t,f,t,f] (one Z), .B⟩ :=
      cast (of (g_next a L Z)) (by nf) (by simp only [Yt, hZ, one]; nf) (by nf) (by simp only [one]; nf)
    rw [← hZ] at h1
    have h2 := low_stack r N (El (a+1) (app [t,t,t,f] L)) hr' hN
    have h3 := popY (a+1) 0 r (2*N+1+r.sum) (app [t,t,t,f] L)
    refine h1.trans (h2.trans (h3.trans ?_))
    refine cast (of (g_sepd L (app [f,t,f,f] (P a (S (Yt r (2*N+1+r.sum+(a+1)))))))) (by nf) ?_ rfl ?_
    · rw [Nat.zero_add]; nf
    · simp only [Yt, List.sum_cons]
      rw [show 2*N+1+(a+1+r.sum) = 2*N+1+r.sum+(a+1) by omega]; nf

/-- the long trip: a first block that is being used up comes back whole, and the last block doubles -/
theorem trip_V : ∀ (r : List Nat) (N : Nat), (∀ a ∈ r, 1 ≤ a) → 1 ≤ N →
    Trip (V r N) (S (Yt r (2*N+1+r.sum)))
  | [], N, _, hN => by
    obtain ⟨n, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    refine ⟨⟨_, rfl⟩, fun L => ?_⟩
    have h1 : R ⟨app [f,f,f] L, V [] (n+1), .A⟩ ⟨app [t,f] (El (n+1) (app [t,t] L)), app [f,t,f,t] blank, .B⟩ := by
      cases n with
      | zero => exact cast (of (g_Ve1 L)) (by nf) (by simp only [V, one, Nat.add_sub_cancel]; nf) (by nf) (by nf)
      | succ n => exact cast (of (g_Ve n L)) (by nf) (by simp only [V, one, Nat.add_sub_cancel]; nf) (by nf) (by nf)
    refine h1.trans ((low_back n (app [t,t] L)).trans ?_)
    exact cast (of (g_V_out L (app [f,t,f,f] (P (2*(n+1)) (one blank))))) (by nf) (by nf) rfl
      (by simp only [Yt, List.sum_nil, one, Nat.add_zero]; nf)
  | a :: r, N, hr, hN => by
    obtain ⟨a, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by have := hr a (by simp); omega⟩
    have hr' : ∀ x ∈ r, 1 ≤ x := fun x hx => hr x (by simp [hx])
    obtain ⟨Z, hZ⟩ := Yt_one r N hr' hN
    refine ⟨⟨_, rfl⟩, fun L => ?_⟩
    have h1 : R ⟨app [f,f,f] L, V ((a+1) :: r) N, .A⟩
        ⟨app [t,f] (El (a+1) (app [t,t] L)), app [f,t,f,t,f] (one Z), .B⟩ := by
      cases a with
      | zero => exact cast (of (g_V1 L Z)) (by nf) (by simp only [V, hZ, one, Nat.add_sub_cancel]; nf) (by nf) (by nf)
      | succ a =>
        exact cast (of (g_V a L Z)) (by nf) (by simp only [V, hZ, one, Nat.add_sub_cancel]; nf) (by nf) (by nf)
    rw [← hZ] at h1
    have h2 := low_stack r N (El (a+1) (app [t,t] L)) hr' hN
    have h3 := popY (a+1) 0 r (2*N+1+r.sum) (app [t,t] L)
    refine h1.trans (h2.trans (h3.trans ?_))
    refine cast (of (g_V_out L (app [f,t,f,f] (P a (S (Yt r (2*N+1+r.sum+(a+1)))))))) (by nf) ?_ rfl ?_
    · rw [Nat.zero_add]; nf
    · simp only [Yt, List.sum_cons]
      rw [show 2*N+1+(a+1+r.sum) = 2*N+1+r.sum+(a+1) by omega]; nf

/-! ### The rounds -/

/-- the start of a round is reached from the left of its last marker -/
theorem X_of_PT (L W : Tape) : R (PT (app [f,f] (Ml L)) W) (LT (Ml L) W) :=
  cast (of (g_start L W)) (by nf) (by nf) (by nf) (by nf)

/-- after the pass, with something left of the counter: the stack is rebuilt with one more last block -/
theorem finish (m e : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 4 ≤ N) :
    R (S11 (Dl (v m + 1) (rest m)) (P (e+1) (S (Yt r N)))) (X m (e+1) (r ++ [N]) (N + e + r.sum)) := by
  have h2 := conv ((e+1) :: r) N (cons f (Ml (Dl (v m) (rest m))))
    (by intro a ha; simp at ha; rcases ha with h | h; omega; exact hr a h) hN
  refine (cast (of (g_s11 (Dl (v m) (rest m)) (P e (S (Yt r N))))) (by nf) (by nf) (by nf)
    (by simp only [Yt]; nf)).trans (h2.trans ?_)
  refine cast (X_of_PT (Dl (v m) (rest m)) (P (e+1) (S (Yt (r ++ [N]) (N + e + r.sum))))) (by nf) ?_ rfl rfl
  simp only [Yt, List.cons_append, List.sum_cons]
  rw [show N - 1 + (e + 1 + r.sum) = N + e + r.sum by omega]

/-- The counter is at least two above its level: one level up. -/
theorem up (m e : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 3 ≤ N) :
    RP (X m (v m + (e + 2)) r N) (X (m+1) (e+1) (r ++ [N+1]) (N + 1 + e + r.sum)) :=
  (up_pass m (e+1) (trip_S (trip_Y r N))).trans (finish (m+1) e r (N+1) hr (by omega))

theorem T_zig (n : Nat) (r : List Nat) (N i : Nat) (L : Tape) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 1 ≤ N) :
    R (LT (Dl (n+2) L) (P i (T (S (Yt r N))))) (LT L (P (i+3+n) (S (Yt r (2*N+1+r.sum+n))))) := by
  have h1 := zig (trip_P i (trip_TS r N hr hN)) (Dl (n+1) L)
  have h2 := zig (trip_P (i+2) (trip_V r N hr hN)) (Dl n L)
  have h3 := zigY n (i+3) r (2*N+1+r.sum) L
  rw [P_add, P_add, show 1+i+1 = i+2 by omega] at h1
  rw [P_add, show 1+(i+2) = i+3 by omega] at h2
  exact (cast h1 (by nf) rfl rfl rfl).trans ((cast h2 (by nf) rfl rfl rfl).trans h3)

/-- The counter is at least two below its level: two levels down. -/
theorem down (m j q : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 1 ≤ N) (hq : v (m+2) = j + (q + 2)) :
    RP (X (m+2) j r N) (X m (v (m+2) + j + 2) r (2*N + r.sum + q + 1)) := by
  have h1 := mark (Dl (v (m+2)) (rest (m+2))) (P j (S (Yt r N)))
  have h2 := zigT j 1 0 (Dl (q+2) (rest (m+2))) (S (Yt r N))
  have h3 := T_zig q r N (1+2*j) (rest (m+2)) hr hN
  have e : Dl (v (m+2)) (rest (m+2)) = Dl j (Dl (q+2) (rest (m+2))) := by rw [hq]; exact rep_add ..
  rw [Nat.zero_add] at h2
  rw [e] at h1
  refine (castP h1 (by rw [← e]) rfl rfl rfl).trans (h2.trans (cast h3 rfl rfl (by simp only [rest]) ?_))
  rw [show 1+2*j+3+q = v (m+2) + j + 2 by omega, show 2*N+1+r.sum+q = 2*N+r.sum+q+1 by omega]

/-- The counter is one below its level: two levels down and one up. -/
theorem below (m j : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 2 ≤ N) (hj : v (m+2) = j + 1) :
    ∃ e, 2 * v (m+2) + 1 = v m + (e + 2) ∧
      RP (X (m+2) j r N) (X (m+1) (e+1) (r ++ [2*N+1+r.sum]) (2*N + 1 + r.sum + e + r.sum)) := by
  have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
  refine ⟨2 * v (m+2) - v m - 1, by omega, ?_⟩
  generalize he : 2 * v (m+2) - v m - 1 = e
  have h1 := mark (Dl (v (m+2)) (rest (m+2))) (P j (S (Yt r N)))
  have h2 := zigT j 1 0 (Dl 1 (rest (m+2))) (S (Yt r N))
  have h3 := zig (trip_P (1+2*j) (trip_TS r N hr (by omega))) (rest (m+2))
  have h4 := up_pass m (e+1) (trip_V r N hr (by omega))
  have e' : Dl (v (m+2)) (rest (m+2)) = Dl j (Dl 1 (rest (m+2))) := by rw [hj]; exact rep_add ..
  rw [Nat.zero_add] at h2
  rw [e'] at h1
  rw [P_add, P_add, show 1+(1+2*j)+1 = v m + (e+1+1) by omega] at h3
  refine (castP h1 (by rw [← e']) rfl rfl rfl).trans (h2.trans (h3.trans ?_))
  exact (cast h4.toR (by simp only [rest]) rfl rfl rfl).trans (finish (m+1) e r (2*N+1+r.sum) hr (by omega))

/-- The counter is at its level: one level down, and the first block joins the counter. -/
theorem eat (m a : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (ha : 1 ≤ a) (hN : 1 ≤ N) :
    RP (X (m+1) (v (m+1)) (a :: r) N) (X m (v (m+2) + 1 + a) r (N + v (m+2) + 2)) := by
  obtain ⟨a, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have h1 := down_pass m (trip_TS ((a+1) :: r) N (by intro x hx; simp at hx; rcases hx with h | h; omega; exact hr x h) hN)
  have h2 := cast (of (g_eat (v (m+2)) (Dl (v m) (rest m)) (P a (S (Yt r N)))))
    (K' := app [f,f,f] (app [f,t,f,t,t,t,f] (El (v (m+2) + 1) (app [f,f] (Ml (Dl (v m) (rest m)))))))
    (Y' := P a (S (Yt r N)))
    (L' := app [t,t,f] (Dl (v m + 1) (rest m))) (X' := app [f,t,f,f,f] (P (v (m+2) + 1) (V ((a+1) :: r) N)))
    (by nf) (by simp only [V, Nat.add_sub_cancel]; nf) (by nf) rfl
  obtain ⟨⟨Z, hZ⟩, h⟩ := trip_P a (trip_S (trip_Y r N))
  have h3 := h (app [f,t,f,t,t,t,f] (El (v (m+2) + 1) (app [f,f] (Ml (Dl (v m) (rest m))))))
  have h4 := popY (v (m+2) + 1) (a+1) r (N+1) (app [f,f] (Ml (Dl (v m) (rest m))))
  have h5 : R ⟨app [f,t,f,t,t,t,f] (El (v (m+2) + 1) (app [f,f] (Ml (Dl (v m) (rest m))))),
      app [t,f,f] (P a (S (Yt r (N+1)))), .B⟩
      (PT (El (v (m+2) + 1) (app [f,f] (Ml (Dl (v m) (rest m))))) (P (a+1) (S (Yt r (N+1))))) := by
    rw [Nat.add_comm a 1, ← P_add, hZ]
    exact cast (of (g_pop_out _ Z)) (by nf) (by nf) rfl (by nf)
  refine h1.trans (h2.trans (h3.trans (h5.trans (h4.trans (cast (X_of_PT _ _) rfl ?_ rfl rfl)))))
  rw [show a+1+(v (m+2)+1) = v (m+2)+1+(a+1) by omega, show N+1+(v (m+2)+1) = N+v (m+2)+2 by omega]

/-- a zigzag that moves the marker `T` over the first `n` words of the second block -/
theorem zigST (n : Nat) : ∀ (i k w : Nat) (L Y : Tape),
    R (LT (Dl n L) (P i (S (P k (T (P (w+n) Y)))))) (LT L (P (i+n) (S (P (k+n) (T (P w Y)))))) := by
  induction n with
  | zero => exact fun i k w L Y => R.rfl' _
  | succ n ih =>
    intro i k w L Y
    have h1 := zig (trip_P i (trip_S (trip_P k (trip_T (w+n) Y)))) (Dl n L)
    have h2 := ih (i+1) (k+1) w L Y
    rw [P_add, P_add, Nat.add_comm 1 i] at h1
    rw [show i+(n+1) = i+1+n by omega, show k+(n+1) = k+1+n by omega]
    exact (cast h1 (by nf) rfl rfl rfl).trans h2

/-- The counter is one above its level (a used-up counter) and the first block `a` is small: one level down, the first
block grows by one, and there is a new last block. -/
theorem bump (m a q : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (ha : 1 ≤ a) (hN : 3 ≤ N)
    (hq : v (m+2) = a + 2 + q) :
    RP (X (m+1) (v (m+1) + 1) (a :: r) N)
      (X m (v (m+2) + 1) ((a+1) :: r ++ [N+1]) (3*N + 3*r.sum + a + v (m+2))) := by
  have hr' : ∀ x ∈ a :: r, 1 ≤ x := by intro x hx; simp at hx; rcases hx with h | h; omega; exact hr x h
  have hr2 : ∀ x ∈ r ++ [N+1], 1 ≤ x := by intro x hx; simp at hx; rcases hx with h | h; exact hr x h; omega
  have h1 := up_pass (m+1) 0 (trip_S (trip_Y (a :: r) N))
  obtain ⟨Z, hZ⟩ := Yt_one (a :: r) (N+1) hr' (by omega)
  have e : Dl (v (m+2)) (rest (m+2)) = Dl a (Dl (q+2) (rest (m+2))) := by
    rw [show v (m+2) = a + (q + 2) by omega]; exact rep_add ..
  obtain ⟨K, hK⟩ : ∃ K, Dl (v (m+2)) (rest (m+2)) = cons f K := by
    rw [show v (m+2) = a + 1 + q + 1 by omega]; exact ⟨app [t,f,f,f] (Dl (a+1+q) (rest (m+2))), by nf⟩
  have h2 : R (S11 (Dl (v (m+2) + 1) (rest (m+2))) (P 0 (S (Yt (a :: r) (N+1)))))
      ⟨cons f (app [f,t,f,f,f,t,f,t,t,t,f,f,f] (Dl (v (m+2)) (rest (m+2)))), app [t,f,f] (Yt (a :: r) (N+1)), .A⟩ := by
    have e2 : Dl (v (m+2) + 1) (rest (m+2)) = app [f,t,f,f,f] (Dl (v (m+2)) (rest (m+2))) := by nf
    rw [e2, hK, hZ]
    exact cast (of (g_s110 K Z)) (by nf) (by simp only [one]; nf) (by nf) (by simp only [one]; nf)
  have h3 := conv (a :: r) (N+1) (app [f,t,f,f,f,t,f,t,t,t,f,f,f] (Dl (v (m+2)) (rest (m+2)))) hr' (by omega)
  rw [List.cons_append, show N+1-1+(a :: r).sum = N + a + r.sum by simp; omega] at h3
  obtain ⟨Z', hZ'⟩ := Yt_one (a :: (r ++ [N+1])) (N + a + r.sum)
    (by intro x hx; simp only [List.mem_cons] at hx; rcases hx with h | h; omega; exact hr2 x h) (by omega)
  have h4 : R (PT (cons f (app [f,t,f,f,f,t,f,t,t,t,f,f,f] (Dl (v (m+2)) (rest (m+2)))))
        (Yt (a :: (r ++ [N+1])) (N + a + r.sum)))
      (LT (Dl a (Dl (q+2) (rest (m+2)))) (P 1 (S (P 0 (T (P (0+a) (S (Yt (r ++ [N+1]) (N + a + r.sum))))))))) := by
    have e3 : P (0+a) (S (Yt (r ++ [N+1]) (N + a + r.sum))) = Yt (a :: (r ++ [N+1])) (N + a + r.sum) := by
      rw [Nat.zero_add, Yt]
    rw [e3, ← e, hZ']
    exact cast (of (g_e1 (Dl (v (m+2)) (rest (m+2))) Z')) (by nf) (by simp only [one]; nf) rfl (by simp only [one]; nf)
  have h5 := zigST a 1 0 0 (Dl (q+2) (rest (m+2))) (S (Yt (r ++ [N+1]) (N + a + r.sum)))
  have h6 := zig (trip_P (1+a) (trip_S (trip_P (0+a) (trip_TS (r ++ [N+1]) (N + a + r.sum) hr2 (by omega)))))
    (Dl (q+1) (rest (m+2)))
  have h7 := zig (trip_P (a+2) (trip_S (trip_P (a+1) (trip_V (r ++ [N+1]) (N + a + r.sum) hr2 (by omega)))))
    (Dl q (rest (m+2)))
  have h8 := zigY q (a+3) ((a+1) :: (r ++ [N+1])) (2 * (N + a + r.sum) + 1 + (r ++ [N+1]).sum) (rest (m+2))
  rw [P_add, P_add, show 1+(1+a) = a+2 by omega, Nat.zero_add] at h6
  rw [P_add, show 1+(a+2) = a+3 by omega] at h7
  rw [Nat.zero_add] at h4 h5
  refine h1.trans (h2.trans (h3.trans (h4.trans (h5.trans ((cast h6 (by nf) rfl rfl rfl).trans
    ((cast h7 (by nf) rfl rfl rfl).trans (cast h8 rfl rfl (by simp only [rest]) ?_)))))))
  rw [show a+3+q = v (m+2)+1 by omega, List.cons_append,
    show 2 * (N + a + r.sum) + 1 + (r ++ [N+1]).sum + q = 3*N + 3*r.sum + a + v (m+2) by simp; omega]

/-! ### All ordinary rounds together -/

/-- the numbers of a round start: level, counter, blocks, last block -/
structure Nums where
  m : Nat
  j : Nat
  r : List Nat
  N : Nat
  deriving DecidableEq, Repr

/-- the machine's configuration at a round start -/
def Nums.cfg (s : Nums) : Config := X s.m s.j s.r s.N

/-- The round rule as a relation between numbers. -/
inductive Next : Nums → Nums → Prop
  | up (m e : Nat) (r : List Nat) (N : Nat) :
      Next ⟨m, v m + (e + 2), r, N⟩ ⟨m+1, e+1, r ++ [N+1], N + 1 + e + r.sum⟩
  | down (m j q : Nat) (r : List Nat) (N : Nat) (h : v (m+2) = j + (q + 2)) :
      Next ⟨m+2, j, r, N⟩ ⟨m, v (m+2) + j + 2, r, 2*N + r.sum + q + 1⟩
  | below (m j e : Nat) (r : List Nat) (N : Nat) (h : v (m+2) = j + 1) (h' : 2 * v (m+2) + 1 = v m + (e + 2)) :
      Next ⟨m+2, j, r, N⟩ ⟨m+1, e+1, r ++ [2*N+1+r.sum], 2*N + 1 + r.sum + e + r.sum⟩
  | eat (m a : Nat) (r : List Nat) (N : Nat) :
      Next ⟨m+1, v (m+1), a :: r, N⟩ ⟨m, v (m+2) + 1 + a, r, N + v (m+2) + 2⟩
  | bump (m a q : Nat) (r : List Nat) (N : Nat) (h : v (m+2) = a + 2 + q) :
      Next ⟨m+1, v (m+1) + 1, a :: r, N⟩ ⟨m, v (m+2) + 1, (a+1) :: r ++ [N+1], 3*N + 3*r.sum + a + v (m+2)⟩

/-- what every round start from the second on satisfies -/
structure Good (s : Nums) : Prop where
  j : 1 ≤ s.j
  r : ∀ a ∈ s.r, 1 ≤ a
  N : 3 ≤ s.N
  fresh : v s.m + 2 ≤ s.j ∨ s.r ≠ []

/-- a used-up counter in front of a first block larger than `v (m+1) - 2` -/
def Hard (s : Nums) : Prop := ∃ m a r N, s = ⟨m, v m + 1, a :: r, N⟩ ∧ v (m+1) < a + 2

theorem Good.next {s t : Nums} (g : Good s) (h : Next s t) : Good t := by
  obtain ⟨hj, hr, hN, hf⟩ := g
  cases h with
  | up m e r N =>
    refine ⟨by simp, ?_, by simp only at hN ⊢; omega, .inr (by simp)⟩
    intro x hx; simp at hx; rcases hx with hx | hx; exact hr x hx; omega
  | down m j q r N h =>
    have := v_le m; have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
    exact ⟨by simp only; omega, hr, by simp only at hN ⊢; omega, .inl (by simp only; omega)⟩
  | below m j e r N h h' =>
    refine ⟨by simp, ?_, by simp only at hN ⊢; omega, .inr (by simp)⟩
    intro x hx; simp at hx; rcases hx with hx | hx; exact hr x hx; omega
  | eat m a r N =>
    have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
    have := hr a (by simp)
    exact ⟨by simp only; omega, fun x hx => hr x (by simp [hx]), by simp only at hN ⊢; omega, .inl (by simp only; omega)⟩
  | bump m a q r N h =>
    have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
    refine ⟨by simp, ?_, by simp only at hN ⊢; omega, .inl (by simp only; omega)⟩
    intro x hx; simp at hx; rcases hx with hx | hx | hx; omega; exact hr x (by simp [hx]); omega

/-- **Every ordinary round, for every level, counter and stack.** -/
theorem Good.run {s t : Nums} (g : Good s) (h : Next s t) : RP s.cfg t.cfg := by
  obtain ⟨hj, hr, hN, hf⟩ := g
  cases h with
  | up m e r N => exact H97509.up m e r N hr hN
  | down m j q r N h => exact H97509.down m j q r N hr (by simp only at hN; omega) h
  | below m j e r N h h' =>
    obtain ⟨e', h1, h2⟩ := H97509.below m j r N hr (by simp only at hN; omega) h
    obtain rfl : e' = e := by omega
    exact h2
  | eat m a r N =>
    exact H97509.eat m a r N (fun x hx => hr x (by simp [hx])) (hr a (by simp)) (by simp only at hN; omega)
  | bump m a q r N h => exact H97509.bump m a q r N (fun x hx => hr x (by simp [hx])) (hr a (by simp)) hN h

/-- the rule covers every round start except the hard ones -/
theorem Good.next_or_hard {s : Nums} (g : Good s) : (∃ t, Next s t) ∨ Hard s := by
  obtain ⟨m, j, r, N⟩ := s
  obtain ⟨hj, hr, hN, hf⟩ := g
  simp only at hj hr hN hf
  by_cases h1 : v m + 2 ≤ j
  · obtain ⟨e, rfl⟩ : ∃ e, j = v m + (e + 2) := ⟨j - v m - 2, by omega⟩
    exact .inl ⟨_, .up m e r N⟩
  obtain ⟨a, r, rfl⟩ : ∃ a r', r = a :: r' := by
    cases r with
    | nil => simp [h1] at hf
    | cons a r => exact ⟨a, r, rfl⟩
  by_cases h2 : j = v m + 1
  · subst h2
    by_cases h3 : v (m+1) < a + 2
    · exact .inr ⟨m, a, r, N, rfl, h3⟩
    · have ha := hr a (by simp)
      cases m with
      | zero => simp [v] at h3
      | succ m => exact .inl ⟨_, .bump m a (v (m+2) - a - 2) r N (by change ¬ v (m+2) < a + 2 at h3; omega)⟩
  by_cases h3 : j = v m
  · subst h3
    cases m with
    | zero => simp [v] at hj
    | succ m => exact .inl ⟨_, .eat m a r N⟩
  match m with
  | 0 => simp [v] at h1 h2 h3; omega
  | 1 => simp [v] at h1 h2 h3; omega
  | m + 2 =>
    by_cases h4 : v (m+2) = j + 1
    · have := v_le m; have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
      exact .inl ⟨_, .below m j (2 * v (m+2) + 1 - v m - 2) (a :: r) N h4 (by omega)⟩
    · exact .inl ⟨_, .down m j (v (m+2) - j - 2) (a :: r) N (by omega)⟩

theorem steps_split {a b : Nat} {c c' c'' : Config} (h : steps a c = some c') (h' : steps (a+b) c = some c'') :
    steps b c' = some c'' := by
  induction a generalizing c with
  | zero => cases h; rwa [Nat.zero_add] at h'
  | succ a ih =>
    rw [show a+1+b = a+b+1 by omega] at h'
    cases hs : TM.step H97509.trans c with
    | none => simp [H97509.steps, TM.steps, hs] at h
    | some d =>
      rw [H97509.steps, steps_succ_of_step _ _ hs] at h h'
      exact ih h h'

/-- any number of ordinary rounds -/
inductive Nexts : Nums → Nums → Prop
  | refl (s : Nums) : Nexts s s
  | step {s t u : Nums} : Next s t → Nexts t u → Nexts s u

/-- **The machine halts from a round start only after it has come to a hard round.** -/
theorem halts_hard {s : Nums} (g : Good s) (h : Halts H97509.trans s.cfg) : ∃ t, Nexts s t ∧ Good t ∧ Hard t := by
  obtain ⟨n, c, h1, h2⟩ := h
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    rcases g.next_or_hard with ⟨t, ht⟩ | hh
    · obtain ⟨k, hk⟩ := g.run ht
      by_cases hn : k + 1 ≤ n
      · obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k+1), by omega⟩
        have h3 : steps d t.cfg = some c := by
          exact steps_split hk h1
        obtain ⟨u, hu, hu2⟩ := ih d (by omega) (g.next ht) h3
        exact ⟨u, .step ht hu, hu2⟩
      · obtain ⟨d, hd⟩ : ∃ d, k + 1 = n + (d + 1) := ⟨k - n, by omega⟩
        rw [hd, H97509.steps, steps_halt H97509.trans h1 h2 d] at hk
        cases hk
    · exact ⟨s, .refl s, g, hh⟩

/-- Without a hard round the machine never halts. -/
theorem not_halts {s : Nums} (g : Good s) (h : ∀ t, Nexts s t → ¬ Hard t) : ¬ Halts H97509.trans s.cfg :=
  fun hh => let ⟨t, a, _, b⟩ := halts_hard g hh; h t a b

end H97509
