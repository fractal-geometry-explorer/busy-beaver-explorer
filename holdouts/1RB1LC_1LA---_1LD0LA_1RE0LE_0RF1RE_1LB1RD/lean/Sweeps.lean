import Machine

/-!
# 1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD: the run is a sequence of sweeps

Every move of this machine belongs to one of two sweeps.

* **Left sweep**, state `C`, head moving left.  Read right to left, the tape is rewritten in chunks:
  `b 1 -> 1 ¬b` (`c_11`, `c_01`), `1 0 1 0 -> 1 1 1 1` (`c_1010`).  It stops at `1 1 0` (`c_110`, a right sweep
  starts) or at `0 0` (`c_00`, the left end of the tape), and it halts at `0 0 1 0` (`c_halt`).
* **Right sweep**, state `E`, head moving right.  Ones are passed (`e_1`); a word `0 1^k 0` with k odd becomes
  `0 (10)^((k-1)/2) 1 1` (`e_odd`); with k even the sweep stops and a left sweep starts (`e_even`, `e_00`).

`run_halts_only_at_pattern` is the consequence for the halting question: the run from blank tape halts only if a left
sweep reaches the pattern `0 0 1 C>0`, that is, a configuration in state `C` reading 0 with the cells `1, 0, 0`
to its left.  The right sweeps can never halt.

Tapes are written as in `TM.Cfg`: `⟨left, right, state⟩`, both streams nearest cell first, the head on `right 0`.
-/

namespace H147121

open TM

/-! ## Left sweep -/

/-- `b 1 C>1  ->  C>b 1 0` -/
theorem c_11 (b : Bool) (L R : Tape) :
    steps 2 ⟨cons true (cons b L), cons true R, .C⟩ = some ⟨L, cons b (cons true (cons false R)), .C⟩ := rfl

/-- `b 0 C>1  ->  C>b 1 1` -/
theorem c_01 (b : Bool) (L R : Tape) :
    steps 4 ⟨cons false (cons b L), cons true R, .C⟩ = some ⟨L, cons b (cons true (cons true R)), .C⟩ := rfl

/-- `b 1 0 1 C>0  ->  C>b 1 1 1 1` -/
theorem c_1010 (b : Bool) (L R : Tape) :
    steps 6 ⟨cons true (cons false (cons true (cons b L))), cons false R, .C⟩ =
      some ⟨L, cons b (cons true (cons true (cons true (cons true R)))), .C⟩ := rfl

/-- `1 1 C>0  ->  1 E>0 1`: the left sweep turns into a right sweep. -/
theorem c_110 (L R : Tape) :
    steps 3 ⟨cons true (cons true L), cons false R, .C⟩ = some ⟨cons true L, cons false (cons true R), .E⟩ := rfl

/-- `0 C>0  ->  1 E>1`: at the left end of the tape the left sweep turns into a right sweep. -/
theorem c_00 (L R : Tape) :
    steps 2 ⟨cons false L, cons false R, .C⟩ = some ⟨cons true L, cons true R, .E⟩ := rfl

/-- `0 0 1 C>0` halts after 6 steps (the only way this machine halts, see `run_halts_only_at_pattern`). -/
theorem c_halt (L R : Tape) :
    steps 7 ⟨cons true (cons false (cons false L)), cons false R, .C⟩ = none := rfl

/-! ## Right sweep -/

/-- `E>1  ->  1 E>` -/
theorem e_1 (L R : Tape) : steps 1 ⟨L, cons true R, .E⟩ = some ⟨cons true L, R, .E⟩ := rfl

/-- Inside a right sweep, `F>1 1  ->  1 0 F>`. -/
theorem f_11 (L R : Tape) :
    steps 4 ⟨app [] L, app [true, true] R, .F⟩ = some ⟨app [] (app [false, true] L), R, .F⟩ := rfl

/-- `E>0 1^(2m+1) 0  ->  0 (10)^m 1 1 E>` -/
theorem e_odd (m : Nat) (L R : Tape) :
    steps (4 * m + 3) ⟨L, cons false (rep m [true, true] (cons true (cons false R))), .E⟩ =
      some ⟨cons true (cons true (rep m [false, true] (cons false L))), R, .E⟩ := by
  have h0 : steps 1 ⟨L, cons false (rep m [true, true] (cons true (cons false R))), .E⟩ =
      some ⟨cons false L, rep m [true, true] (cons true (cons false R)), .F⟩ := rfl
  have h1 := cross_r trans f_11 m (cons false L) (cons true (cons false R))
  have h2 : steps 2 ⟨app [] (rep m [false, true] (cons false L)), cons true (cons false R), .F⟩ =
      some ⟨cons true (cons true (rep m [false, true] (cons false L))), R, .E⟩ := rfl
  have h := steps_seq trans h0 (steps_seq trans h1 h2)
  exact steps_congr trans (by omega) h

/-- `E>0 1^(2m+2) 0  ->  (01)^m C>0 1 1 1`: the right sweep turns into a left sweep. -/
theorem e_even (m : Nat) (L R : Tape) :
    steps (4 * m + 8) ⟨L, cons false (rep (m + 1) [true, true] (cons false R)), .E⟩ =
      some ⟨rep m [true, false] L, cons false (cons true (cons true (cons true R))), .C⟩ := by
  have h0 : steps 1 ⟨L, cons false (rep (m + 1) [true, true] (cons false R)), .E⟩ =
      some ⟨cons false L, rep (m + 1) [true, true] (cons false R), .F⟩ := rfl
  have h1 := cross_r trans f_11 (m + 1) (cons false L) (cons false R)
  have hrot : rep m [false, true] (cons false L) = cons false (rep m [true, false] L) :=
    (rep_rotate m [false] [true, false] [false, true] rfl L).symm
  have h2 : steps 3 ⟨app [] (rep (m + 1) [false, true] (cons false L)), cons false R, .F⟩ =
      some ⟨rep m [true, false] L, cons false (cons true (cons true (cons true R))), .C⟩ := by
    simp only [app_nil, rep_succ, app_cons, hrot]; rfl
  have h := steps_seq trans h0 (steps_seq trans h1 h2)
  exact steps_congr trans (by omega) h

/-- `x 1 E>0 0  ->  C>x 1 1 1`: at the right end of the tape the right sweep turns into a left sweep. -/
theorem e_00 (x : Bool) (L R : Tape) :
    steps 4 ⟨cons true (cons x L), cons false (cons false R), .E⟩ =
      some ⟨L, cons x (cons true (cons true (cons true R))), .C⟩ := rfl

/-! ## Where the run can halt -/

/-- The configurations met at the boundaries of the sweep moves: a left sweep in `C` anywhere, and a right sweep in
`E`, `F` or `D` with the cells it has just written to its left. -/
def Good (c : Config) : Prop :=
  match c.st with
  | .C => True
  | .E => c.l 0 = true
  | .F => c.l 0 = false ∧ c.l 1 = true
  | .D => c.l 0 = true ∧ c.l 1 = false
  | _ => False

/-- The halting pattern `0 0 1 C>0`. -/
def Pat (c : Config) : Prop := c.st = .C ∧ c.r 0 = false ∧ c.l 0 = true ∧ c.l 1 = false ∧ c.l 2 = false

theorem steps_add' (a b : Nat) (c : Config) : steps (a + b) c = (steps a c).bind (steps b) :=
  TM.Sync.steps_add trans a b c

theorem tape_eta (s : Tape) : s = cons (s 0) (tail s) := by
  funext n; cases n <;> rfl

/-- From a `Good` configuration that is not the halting pattern, the machine reaches another `Good` one in 1 to 6
steps. -/
theorem progress (c : Config) (hg : Good c) (hp : ¬ Pat c) : ∃ k c', 0 < k ∧ steps k c = some c' ∧ Good c' := by
  obtain ⟨l, r, s⟩ := c
  rw [tape_eta l, tape_eta (tail l), tape_eta (tail (tail l)), tape_eta r]
  rw [tape_eta l, tape_eta (tail l), tape_eta (tail (tail l)), tape_eta r] at hp hg
  generalize l 0 = l0 at hp hg ⊢
  generalize tail l 0 = l1 at hp hg ⊢
  generalize tail (tail l) 0 = l2 at hp hg ⊢
  generalize tail (tail (tail l)) = L at hp hg ⊢
  generalize r 0 = r0 at hp hg ⊢
  generalize tail r = R at hp hg ⊢
  cases s <;> simp only [Good] at hg
  · -- C
    cases r0 <;> cases l0
    · exact ⟨2, _, by omega, c_00 _ _, rfl⟩
    · cases l1
      · cases l2
        · exact absurd ⟨rfl, rfl, rfl, rfl, rfl⟩ hp
        · exact ⟨6, _, by omega, c_1010 _ _ _, trivial⟩
      · exact ⟨3, _, by omega, c_110 _ _, rfl⟩
    · exact ⟨4, _, by omega, c_01 _ _ _, trivial⟩
    · exact ⟨2, _, by omega, c_11 _ _ _, trivial⟩
  · -- D
    obtain ⟨h0, h1⟩ := hg
    subst h0 h1
    cases r0
    · exact ⟨1, _, by omega, rfl, rfl⟩
    · exact ⟨3, _, by omega, rfl, ⟨rfl, rfl⟩⟩
  · -- E
    subst hg
    cases r0
    · exact ⟨1, _, by omega, rfl, ⟨rfl, rfl⟩⟩
    · exact ⟨1, _, by omega, rfl, rfl⟩
  · -- F
    obtain ⟨h0, h1⟩ := hg
    subst h0 h1
    cases r0
    · exact ⟨3, _, by omega, rfl, trivial⟩
    · exact ⟨1, _, by omega, rfl, ⟨rfl, rfl⟩⟩

/-- From a `Good` configuration, a run that halts within n steps meets the halting pattern first. -/
theorem halts_only_at_pattern : ∀ n (c : Config), Good c → steps n c = none →
    ∃ m c', steps m c = some c' ∧ Pat c' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hg hn
    by_cases hp : Pat c
    · exact ⟨0, c, rfl, hp⟩
    obtain ⟨k, c', hk, hs, hg'⟩ := progress c hg hp
    by_cases hkn : k ≤ n
    · have e : n = k + (n - k) := by omega
      rw [e, steps_add', hs] at hn
      simp only [Option.bind_some] at hn
      obtain ⟨m, c'', hm, hpat⟩ := ih (n - k) (by omega) c' hg' hn
      refine ⟨k + m, c'', ?_, hpat⟩
      rw [steps_add', hs]; simpa using hm
    · have e : k = n + (k - n) := by omega
      rw [e, steps_add', hn] at hs
      simp at hs

/-- **The run from blank tape halts only if a left sweep meets `0 0 1 C>0`.**  (After 3 steps the run is in state `C`;
from then on it is a sequence of sweep moves, and only the left-sweep pattern `c_halt` leads to the halting
transition B1.) -/
theorem run_halts_only_at_pattern (h : HaltsFromBlank) : ∃ m c, steps m init = some c ∧ Pat c := by
  obtain ⟨n, c, hn, hc⟩ := h
  have hnone : steps (n + 1) init = none := by
    have hn' : steps n init = some c := hn
    have h1 : steps 1 c = none := by simp [steps, TM.steps, hc]
    rw [steps_add', hn', Option.bind_some, h1]
  obtain ⟨c3, h3, hc3⟩ : ∃ c3, steps 3 init = some c3 ∧ Good c3 := ⟨_, rfl, trivial⟩
  by_cases hle : 3 ≤ n + 1
  · have e : n + 1 = 3 + (n + 1 - 3) := by omega
    rw [e, steps_add', h3] at hnone
    simp only [Option.bind_some] at hnone
    obtain ⟨m, c', hm, hp⟩ := halts_only_at_pattern _ _ hc3 hnone
    exact ⟨3 + m, c', by rw [steps_add', h3]; simpa using hm, hp⟩
  · have e : 3 = (n + 1) + (3 - (n + 1)) := by omega
    rw [e, steps_add', hnone] at h3
    simp at h3

end H147121
