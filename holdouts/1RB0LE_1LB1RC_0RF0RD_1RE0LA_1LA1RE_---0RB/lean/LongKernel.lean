import Orbit
import TM.KRun

/-!
# No halt in the first 10^4160 steps, by Lean's kernel alone

`ks` is one sweep of the machine in the notation of `Orbit.lean` (`sweep`), written for a long run in the kernel
(`TM/KRun.lean`), and goes on through the starts `P n` of the rounds.  Here 527,022 sweeps are run from `P 5`; the time of the
next one gives the bound.
-/

set_option Elab.async false

namespace H145825.LongKernel

open TM TM.KRun

/-- A state with its counts as numerals. -/
def emit (S : List Nat) (p q r : Nat) : Option (List Nat × Nat × Nat × Nat) :=
  force p fun p => force q fun q => force r fun r => some (S, p, q, r)

/-- One sweep; `none` where the machine halts. -/
def ks : List Nat × Nat × Nat × Nat → Option (List Nat × Nat × Nat × Nat)
  | (S, p, q, r) =>
    bif p == 0 then
      match S with
      | [] => bif r == 1 && Nat.ble 4 q then emit [] 2 (q - 2) 2 else none
      | _ :: _ => none
    else bif r == 0 then none
    else bif Nat.ble 4 q then force ((q - 2) / 2) fun h => emit S (p + 2 * h) ((q - 2) % 2 + 2) (r + h)
    else bif q == 3 then emit S (p + 2) 1 (r + 1)
    else bif q == 2 then
      bif r == 1 then emit S (p + 2) 3 1
      else bif r == 2 then none
      else force (p + 2) fun x => emit (x :: S) 1 (r - 2) 1
    else bif q == 1 then
      match S with
      | [] => emit [] 0 (p + r + 4) 1
      | x :: S => emit S x (p + r + 4) 1
    else none

def Es (s : List Nat × Nat × Nat × Nat) : Config := E s.1 s.2.1 s.2.2.1 s.2.2.2

theorem ks_sound {s t : List Nat × Nat × Nat × Nat} (h : ks s = some t) : ∃ m, steps m (Es s) = some (Es t) := by
  obtain ⟨S, p, q, r⟩ := s
  have hs := sweep_sound S p q r
  simp only [ks, emit, force_eq, cond_eq_ite, beq_iff_eq, Nat.ble_eq, Bool.and_eq_true] at h
  unfold sweep at hs
  by_cases hp : p = 0
  · rw [ite_eq_left hp] at h hs
    cases S with
    | cons _ _ => cases h
    | nil =>
      dsimp only at h
      split at h
      · next hr =>
        cases h
        rw [ite_eq_left ⟨rfl, hr.1, by omega⟩] at hs
        have h1 := from_P (q - 4)
        rw [show q - 4 + 4 = q by omega, show q - 4 + 2 = q - 2 by omega] at h1
        exact ⟨_, steps_seq trans hs h1⟩
      · cases h
  rw [ite_eq_right hp] at h hs
  by_cases hr : r = 0
  · rw [ite_eq_left hr] at h; cases h
  rw [ite_eq_right hr] at h hs
  by_cases h4 : 4 ≤ q
  · rw [ite_eq_left h4] at h hs; cases h; exact ⟨_, hs⟩
  rw [ite_eq_right h4] at h hs
  by_cases h3 : q = 3
  · rw [ite_eq_left h3] at h hs; cases h; exact ⟨_, hs⟩
  rw [ite_eq_right h3] at h hs
  by_cases h2 : q = 2
  · rw [ite_eq_left h2] at h hs
    by_cases r1 : r = 1
    · rw [ite_eq_left r1] at h hs; cases h; exact ⟨_, hs⟩
    rw [ite_eq_right r1] at h hs
    by_cases r2 : r = 2
    · rw [ite_eq_left r2] at h; cases h
    rw [ite_eq_right r2] at h hs
    cases h; exact ⟨_, hs⟩
  rw [ite_eq_right h2] at h hs
  by_cases h1 : q = 1
  · rw [ite_eq_left h1] at h hs
    cases S <;> cases h <;> exact ⟨_, hs⟩
  · rw [ite_eq_right h1] at h; cases h

theorem iter_sound : ∀ n s t, iter ks n s = some t → ∃ m, steps m (Es s) = some (Es t)
  | 0, s, t, h => by cases h; exact ⟨0, rfl⟩
  | n + 1, s, t, h => by
    cases hs : ks s with
    | none => simp only [iter, hs, Option.bind] at h; cases h
    | some r =>
      simp only [iter, hs, Option.bind] at h
      obtain ⟨m₁, h₁⟩ := ks_sound hs
      obtain ⟨m₂, h₂⟩ := iter_sound n r t h
      exact ⟨m₁ + m₂, steps_seq trans h₁ h₂⟩

/-- The next sweep takes `N` steps or more. -/
def far (N : Nat) (s : List Nat × Nat × Nat × Nat) : Bool :=
  match sweep s.1 s.2.1 s.2.2.1 s.2.2.2 with
  | .e _ _ _ _ t => Nat.ble N t
  | _ => false

theorem no_halt_of_iter {n N : Nat} {s : List Nat × Nat × Nat × Nat} (h : iter ks n ([], 2, 3, 2) = some s)
    (hN : far N s = true) : ∃ c, steps N init = some c := by
  obtain ⟨m, hm⟩ := iter_sound n _ _ h
  have h0 := steps_seq trans (steps_seq trans init_P5 (from_P 1)) hm
  have hs := sweep_sound s.1 s.2.1 s.2.2.1 s.2.2.2
  unfold far at hN
  split at hN
  · next t e =>
    rw [e] at hs
    have hN := Nat.ble_eq.mp hN
    have hr := steps_seq trans h0 hs
    generalize hK : 51 + (5 * 1 + 14) + m + t = K at hr
    exact TM.steps_le trans (show steps (N + (K - N)) init = _ by rw [show N + (K - N) = K by omega]; exact hr)
  · cases hN

def s0 : List Nat × Nat × Nat × Nat := ([], 2, 3, 2)
def s1 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s0
def s2 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s1
def s3 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s2
def s4 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s3
def s5 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s4
def s6 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s5
def s7 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s6
def s8 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s7
def s9 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s8
def s10 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s9
def s11 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s10
def s12 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s11
def s13 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s12
def s14 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s13
def s15 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s14
def s16 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s15
def s17 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s16
def s18 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s17
def s19 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s18
def s20 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s19
def s21 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s20
def s22 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s21
def s23 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s22
def s24 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s23
def s25 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s24
def s26 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s25
def s27 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s26
def s28 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s27
def s29 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s28
def s30 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s29
def s31 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s30
def s32 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s31
def s33 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s32
def s34 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s33
def s35 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s34
def s36 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s35
def s37 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s36
def s38 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s37
def s39 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s38
def s40 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s39
def s41 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s40
def s42 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s41
def s43 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s42
def s44 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s43
def s45 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s44
def s46 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s45
def s47 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s46
def s48 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s47
def s49 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s48
def s50 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s49
def s51 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s50
def s52 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s51
def s53 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s52
def s54 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s53
def s55 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s54
def s56 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s55
def s57 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s56
def s58 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s57
def s59 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s58
def s60 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s59
def s61 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s60
def s62 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s61
def s63 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s62
def s64 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 13 s63
def s65 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 11 s64
def s66 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 9 s65
def s67 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 7 s66
def s68 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 5 s67
def s69 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 3 s68
def s70 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 2 s69
def s71 : List Nat × Nat × Nat × Nat := after% KRun.dbl ks 1 s70

theorem h1 : iter ks 8192 s0 = some s1 := stage (it := iter ks) (n := 0) (j := 13) iter_one iter_add rfl (by decide +kernel) rfl
theorem h2 : iter ks 16384 s0 = some s2 := stage (it := iter ks) (n := 8192) (j := 13) iter_one iter_add h1 (by decide +kernel) rfl
theorem h3 : iter ks 24576 s0 = some s3 := stage (it := iter ks) (n := 16384) (j := 13) iter_one iter_add h2 (by decide +kernel) rfl
theorem h4 : iter ks 32768 s0 = some s4 := stage (it := iter ks) (n := 24576) (j := 13) iter_one iter_add h3 (by decide +kernel) rfl
theorem h5 : iter ks 40960 s0 = some s5 := stage (it := iter ks) (n := 32768) (j := 13) iter_one iter_add h4 (by decide +kernel) rfl
theorem h6 : iter ks 49152 s0 = some s6 := stage (it := iter ks) (n := 40960) (j := 13) iter_one iter_add h5 (by decide +kernel) rfl
theorem h7 : iter ks 57344 s0 = some s7 := stage (it := iter ks) (n := 49152) (j := 13) iter_one iter_add h6 (by decide +kernel) rfl
theorem h8 : iter ks 65536 s0 = some s8 := stage (it := iter ks) (n := 57344) (j := 13) iter_one iter_add h7 (by decide +kernel) rfl
theorem h9 : iter ks 73728 s0 = some s9 := stage (it := iter ks) (n := 65536) (j := 13) iter_one iter_add h8 (by decide +kernel) rfl
theorem h10 : iter ks 81920 s0 = some s10 := stage (it := iter ks) (n := 73728) (j := 13) iter_one iter_add h9 (by decide +kernel) rfl
theorem h11 : iter ks 90112 s0 = some s11 := stage (it := iter ks) (n := 81920) (j := 13) iter_one iter_add h10 (by decide +kernel) rfl
theorem h12 : iter ks 98304 s0 = some s12 := stage (it := iter ks) (n := 90112) (j := 13) iter_one iter_add h11 (by decide +kernel) rfl
theorem h13 : iter ks 106496 s0 = some s13 := stage (it := iter ks) (n := 98304) (j := 13) iter_one iter_add h12 (by decide +kernel) rfl
theorem h14 : iter ks 114688 s0 = some s14 := stage (it := iter ks) (n := 106496) (j := 13) iter_one iter_add h13 (by decide +kernel) rfl
theorem h15 : iter ks 122880 s0 = some s15 := stage (it := iter ks) (n := 114688) (j := 13) iter_one iter_add h14 (by decide +kernel) rfl
theorem h16 : iter ks 131072 s0 = some s16 := stage (it := iter ks) (n := 122880) (j := 13) iter_one iter_add h15 (by decide +kernel) rfl
theorem h17 : iter ks 139264 s0 = some s17 := stage (it := iter ks) (n := 131072) (j := 13) iter_one iter_add h16 (by decide +kernel) rfl
theorem h18 : iter ks 147456 s0 = some s18 := stage (it := iter ks) (n := 139264) (j := 13) iter_one iter_add h17 (by decide +kernel) rfl
theorem h19 : iter ks 155648 s0 = some s19 := stage (it := iter ks) (n := 147456) (j := 13) iter_one iter_add h18 (by decide +kernel) rfl
theorem h20 : iter ks 163840 s0 = some s20 := stage (it := iter ks) (n := 155648) (j := 13) iter_one iter_add h19 (by decide +kernel) rfl
theorem h21 : iter ks 172032 s0 = some s21 := stage (it := iter ks) (n := 163840) (j := 13) iter_one iter_add h20 (by decide +kernel) rfl
theorem h22 : iter ks 180224 s0 = some s22 := stage (it := iter ks) (n := 172032) (j := 13) iter_one iter_add h21 (by decide +kernel) rfl
theorem h23 : iter ks 188416 s0 = some s23 := stage (it := iter ks) (n := 180224) (j := 13) iter_one iter_add h22 (by decide +kernel) rfl
theorem h24 : iter ks 196608 s0 = some s24 := stage (it := iter ks) (n := 188416) (j := 13) iter_one iter_add h23 (by decide +kernel) rfl
theorem h25 : iter ks 204800 s0 = some s25 := stage (it := iter ks) (n := 196608) (j := 13) iter_one iter_add h24 (by decide +kernel) rfl
theorem h26 : iter ks 212992 s0 = some s26 := stage (it := iter ks) (n := 204800) (j := 13) iter_one iter_add h25 (by decide +kernel) rfl
theorem h27 : iter ks 221184 s0 = some s27 := stage (it := iter ks) (n := 212992) (j := 13) iter_one iter_add h26 (by decide +kernel) rfl
theorem h28 : iter ks 229376 s0 = some s28 := stage (it := iter ks) (n := 221184) (j := 13) iter_one iter_add h27 (by decide +kernel) rfl
theorem h29 : iter ks 237568 s0 = some s29 := stage (it := iter ks) (n := 229376) (j := 13) iter_one iter_add h28 (by decide +kernel) rfl
theorem h30 : iter ks 245760 s0 = some s30 := stage (it := iter ks) (n := 237568) (j := 13) iter_one iter_add h29 (by decide +kernel) rfl
theorem h31 : iter ks 253952 s0 = some s31 := stage (it := iter ks) (n := 245760) (j := 13) iter_one iter_add h30 (by decide +kernel) rfl
theorem h32 : iter ks 262144 s0 = some s32 := stage (it := iter ks) (n := 253952) (j := 13) iter_one iter_add h31 (by decide +kernel) rfl
theorem h33 : iter ks 270336 s0 = some s33 := stage (it := iter ks) (n := 262144) (j := 13) iter_one iter_add h32 (by decide +kernel) rfl
theorem h34 : iter ks 278528 s0 = some s34 := stage (it := iter ks) (n := 270336) (j := 13) iter_one iter_add h33 (by decide +kernel) rfl
theorem h35 : iter ks 286720 s0 = some s35 := stage (it := iter ks) (n := 278528) (j := 13) iter_one iter_add h34 (by decide +kernel) rfl
theorem h36 : iter ks 294912 s0 = some s36 := stage (it := iter ks) (n := 286720) (j := 13) iter_one iter_add h35 (by decide +kernel) rfl
theorem h37 : iter ks 303104 s0 = some s37 := stage (it := iter ks) (n := 294912) (j := 13) iter_one iter_add h36 (by decide +kernel) rfl
theorem h38 : iter ks 311296 s0 = some s38 := stage (it := iter ks) (n := 303104) (j := 13) iter_one iter_add h37 (by decide +kernel) rfl
theorem h39 : iter ks 319488 s0 = some s39 := stage (it := iter ks) (n := 311296) (j := 13) iter_one iter_add h38 (by decide +kernel) rfl
theorem h40 : iter ks 327680 s0 = some s40 := stage (it := iter ks) (n := 319488) (j := 13) iter_one iter_add h39 (by decide +kernel) rfl
theorem h41 : iter ks 335872 s0 = some s41 := stage (it := iter ks) (n := 327680) (j := 13) iter_one iter_add h40 (by decide +kernel) rfl
theorem h42 : iter ks 344064 s0 = some s42 := stage (it := iter ks) (n := 335872) (j := 13) iter_one iter_add h41 (by decide +kernel) rfl
theorem h43 : iter ks 352256 s0 = some s43 := stage (it := iter ks) (n := 344064) (j := 13) iter_one iter_add h42 (by decide +kernel) rfl
theorem h44 : iter ks 360448 s0 = some s44 := stage (it := iter ks) (n := 352256) (j := 13) iter_one iter_add h43 (by decide +kernel) rfl
theorem h45 : iter ks 368640 s0 = some s45 := stage (it := iter ks) (n := 360448) (j := 13) iter_one iter_add h44 (by decide +kernel) rfl
theorem h46 : iter ks 376832 s0 = some s46 := stage (it := iter ks) (n := 368640) (j := 13) iter_one iter_add h45 (by decide +kernel) rfl
theorem h47 : iter ks 385024 s0 = some s47 := stage (it := iter ks) (n := 376832) (j := 13) iter_one iter_add h46 (by decide +kernel) rfl
theorem h48 : iter ks 393216 s0 = some s48 := stage (it := iter ks) (n := 385024) (j := 13) iter_one iter_add h47 (by decide +kernel) rfl
theorem h49 : iter ks 401408 s0 = some s49 := stage (it := iter ks) (n := 393216) (j := 13) iter_one iter_add h48 (by decide +kernel) rfl
theorem h50 : iter ks 409600 s0 = some s50 := stage (it := iter ks) (n := 401408) (j := 13) iter_one iter_add h49 (by decide +kernel) rfl
theorem h51 : iter ks 417792 s0 = some s51 := stage (it := iter ks) (n := 409600) (j := 13) iter_one iter_add h50 (by decide +kernel) rfl
theorem h52 : iter ks 425984 s0 = some s52 := stage (it := iter ks) (n := 417792) (j := 13) iter_one iter_add h51 (by decide +kernel) rfl
theorem h53 : iter ks 434176 s0 = some s53 := stage (it := iter ks) (n := 425984) (j := 13) iter_one iter_add h52 (by decide +kernel) rfl
theorem h54 : iter ks 442368 s0 = some s54 := stage (it := iter ks) (n := 434176) (j := 13) iter_one iter_add h53 (by decide +kernel) rfl
theorem h55 : iter ks 450560 s0 = some s55 := stage (it := iter ks) (n := 442368) (j := 13) iter_one iter_add h54 (by decide +kernel) rfl
theorem h56 : iter ks 458752 s0 = some s56 := stage (it := iter ks) (n := 450560) (j := 13) iter_one iter_add h55 (by decide +kernel) rfl
theorem h57 : iter ks 466944 s0 = some s57 := stage (it := iter ks) (n := 458752) (j := 13) iter_one iter_add h56 (by decide +kernel) rfl
theorem h58 : iter ks 475136 s0 = some s58 := stage (it := iter ks) (n := 466944) (j := 13) iter_one iter_add h57 (by decide +kernel) rfl
theorem h59 : iter ks 483328 s0 = some s59 := stage (it := iter ks) (n := 475136) (j := 13) iter_one iter_add h58 (by decide +kernel) rfl
theorem h60 : iter ks 491520 s0 = some s60 := stage (it := iter ks) (n := 483328) (j := 13) iter_one iter_add h59 (by decide +kernel) rfl
theorem h61 : iter ks 499712 s0 = some s61 := stage (it := iter ks) (n := 491520) (j := 13) iter_one iter_add h60 (by decide +kernel) rfl
theorem h62 : iter ks 507904 s0 = some s62 := stage (it := iter ks) (n := 499712) (j := 13) iter_one iter_add h61 (by decide +kernel) rfl
theorem h63 : iter ks 516096 s0 = some s63 := stage (it := iter ks) (n := 507904) (j := 13) iter_one iter_add h62 (by decide +kernel) rfl
theorem h64 : iter ks 524288 s0 = some s64 := stage (it := iter ks) (n := 516096) (j := 13) iter_one iter_add h63 (by decide +kernel) rfl
theorem h65 : iter ks 526336 s0 = some s65 := stage (it := iter ks) (n := 524288) (j := 11) iter_one iter_add h64 (by decide +kernel) rfl
theorem h66 : iter ks 526848 s0 = some s66 := stage (it := iter ks) (n := 526336) (j := 9) iter_one iter_add h65 (by decide +kernel) rfl
theorem h67 : iter ks 526976 s0 = some s67 := stage (it := iter ks) (n := 526848) (j := 7) iter_one iter_add h66 (by decide +kernel) rfl
theorem h68 : iter ks 527008 s0 = some s68 := stage (it := iter ks) (n := 526976) (j := 5) iter_one iter_add h67 (by decide +kernel) rfl
theorem h69 : iter ks 527016 s0 = some s69 := stage (it := iter ks) (n := 527008) (j := 3) iter_one iter_add h68 (by decide +kernel) rfl
theorem h70 : iter ks 527020 s0 = some s70 := stage (it := iter ks) (n := 527016) (j := 2) iter_one iter_add h69 (by decide +kernel) rfl
theorem h71 : iter ks 527022 s0 = some s71 := stage (it := iter ks) (n := 527020) (j := 1) iter_one iter_add h70 (by decide +kernel) rfl

/-- **The first 527,022 sweeps from `P 5` do not halt, and the machine does not halt in its first 10^4160 steps** (kernel). -/
theorem long_run : (∃ s, iter ks 527022 ([], 2, 3, 2) = some s) ∧ ∃ c, steps (10 ^ 4160) init = some c :=
  ⟨⟨_, h71⟩, no_halt_of_iter h71 (by decide +kernel)⟩

end H145825.LongKernel
