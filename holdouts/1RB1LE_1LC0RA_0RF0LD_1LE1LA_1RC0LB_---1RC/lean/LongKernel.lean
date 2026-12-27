import LongRun
import TM.KRun

/-!
# No halt in the first 10^229 steps, by Lean's kernel alone

`kadv` is one jump along the map (`advance` in `LongRun.lean`), written for a long run in the kernel (`TM/KRun.lean`).  Here
16,385 jumps are run from the start.  `LongBound.lean` goes much further with compiled code (`native_decide`).
-/

set_option Elab.async false

namespace H113170.LongKernel

open TM DM TM.KRun

deriving instance DecidableEq, Inhabited, Lean.ToExpr for State

/-- The state with its counts as numerals. -/
def emit : State → Option State
  | .A a b => force a fun a => force b fun b => some (.A a b)
  | .B a b c => force a fun a => force b fun b => force c fun c => some (.B a b c)

theorem emit_eq (s : State) : emit s = some s := by cases s <;> simp only [emit, force_eq]

def kguess : State → Nat
  | .A a b => lg (b + a + 2) - lg (a + 2)
  | .B a b _ => lg (b + a + 2) - lg (a + 2)

theorem kguess_eq (s : State) : kguess s = guess s := by cases s <;> simp only [kguess, guess, lg_eq]

def kleapBy (n : Nat) : State → Option State
  | .A a b => force (2 ^ n * (a + 2)) fun P => force (b + n + (a + 2)) fun T =>
    bif Nat.ble P T then emit (.A (P - 2) (T - P)) else none
  | .B a b c => force (2 ^ n * (a + 2)) fun P => force (b + n + (a + 2)) fun T =>
    bif Nat.ble P T then emit (.B (P - 2) (T - P) c) else none

theorem kleapBy_eq (n : Nat) (s : State) : kleapBy n s = leapBy n s := by
  cases s <;> simp only [kleapBy, leapBy, force_eq, emit_eq, cond_eq_ite, Nat.ble_eq]

def kleap (s : State) : State :=
  force (kguess s) fun g => match kleapBy g s with
    | some t => t
    | none => match kleapBy (g - 1) s with
      | some t => t
      | none => s

theorem kleap_eq (s : State) : kleap s = leap s := by
  simp only [kleap, leap, force_eq, kguess_eq, kleapBy_eq]
  cases leapBy (guess s) s with
  | some t => rfl
  | none => cases leapBy (guess s - 1) s <;> rfl

def klevelOf (b : Nat) : Nat :=
  force (lg (b + 4) - 2) fun j => bif Nat.ble (2 ^ (j + 3)) (b + 5 + j) then j + 1 else bif Nat.ble (2 ^ (j + 2)) (b + 4 + j) then j else j - 1

theorem klevelOf_eq (b : Nat) : klevelOf b = levelOf b := by
  simp only [klevelOf, levelOf, force_eq, lg_eq, cond_eq_ite, Nat.ble_eq]

/-- `levelJump`, at the level `i` and the start `v`. -/
def jumpAt (b i v : Nat) : Option State :=
  if 2 ^ (i + 2) + v - 4 - i = b then
    if i % 2 = 0 then (evenJump i v (i.log2 - 2)).or (evenJump i v (i.log2 - 2 + 1))
    else if 3 * v ≤ i then (pairJump i v (i.log2 - 2)).or (pairJump i v (i.log2 - 2 + 1))
    else oddJump i v
  else none

def klevelJump (b : Nat) : Option State :=
  force (klevelOf b) fun i => force (b + 4 + i - 2 ^ (i + 2)) fun v => jumpAt b i v

theorem klevelJump_eq (b : Nat) : klevelJump b = levelJump b := by
  simp only [klevelJump, force_eq, klevelOf_eq]
  rfl

/-- One jump. -/
def kadv (s : State) : Option State :=
  match (match s with | .A 2 b => klevelJump b | _ => none) with
  | some t => emit t
  | none => match next (kleap s) with
    | some t => emit t
    | none => none

theorem kadv_to {s t : State} (h : kadv s = some t) : To s t := by
  unfold kadv at h
  split at h
  · next u e =>
    rw [emit_eq] at h
    cases h
    split at e
    · rw [klevelJump_eq] at e; exact levelJump_to e
    · cases e
  · split at h
    · next e =>
      rw [emit_eq] at h
      cases h
      rw [kleap_eq] at e
      exact (leap_to s).trans (.one e)
    · cases h

theorem iter_to : ∀ n s t, iter kadv n s = some t → To s t
  | 0, s, t, h => by cases h; exact .refl _
  | n + 1, s, t, h => by
    cases hs : kadv s with
    | none => simp only [iter, hs, Option.bind] at h; cases h
    | some r =>
      simp only [iter, hs, Option.bind] at h
      exact (kadv_to hs).trans (iter_to n r t h)

/-- A state `A(a, b)` with `N ≤ b` after `n` jumps: no halt in the first `2N` steps. -/
def big' (N : Nat) : State → Bool
  | .A _ b => Nat.ble N b
  | .B _ _ _ => false

theorem no_halt_of_iter {n N : Nat} {s : State} (h : iter kadv n start = some s) (hN : big' N s = true) :
    ∃ c, steps (2 * N) init = some c := by
  cases s with
  | B => cases hN
  | A a b =>
    have hb := Nat.ble_eq.mp hN
    obtain ⟨m, hm⟩ := steps_of_to (iter_to n _ _ h)
    have h0 : steps 15 init = some (enc start) := by
      rw [show init = ⟨blank, blank, .A⟩ from rfl, blank_A]
      simp only [start, enc]; cfg_rfl
    have h1 : steps (15 + m) init = some (enc (.A a b)) := steps_seq trans h0 hm
    have hN : 2 * N ≤ 15 + m := by
      apply Classical.byContradiction
      intro hlt
      have := far_blank (15 + m) 0 init _ (fun _ _ => rfl) (fun _ _ => rfl) h1 (2 * a + 2 * b + 2) (by omega)
      rw [enc_far] at this
      cases this
    exact TM.steps_le trans (show steps (2 * N + (15 + m - 2 * N)) init = _ by
      rw [show 2 * N + (15 + m - 2 * N) = 15 + m by omega]; exact h1)

def s0 : State := start
def s1 : State := after% KRun.dbl kadv 8 s0
def s2 : State := after% KRun.dbl kadv 8 s1
def s3 : State := after% KRun.dbl kadv 8 s2
def s4 : State := after% KRun.dbl kadv 8 s3
def s5 : State := after% KRun.dbl kadv 8 s4
def s6 : State := after% KRun.dbl kadv 8 s5
def s7 : State := after% KRun.dbl kadv 8 s6
def s8 : State := after% KRun.dbl kadv 8 s7
def s9 : State := after% KRun.dbl kadv 8 s8
def s10 : State := after% KRun.dbl kadv 8 s9
def s11 : State := after% KRun.dbl kadv 8 s10
def s12 : State := after% KRun.dbl kadv 8 s11
def s13 : State := after% KRun.dbl kadv 8 s12
def s14 : State := after% KRun.dbl kadv 8 s13
def s15 : State := after% KRun.dbl kadv 8 s14
def s16 : State := after% KRun.dbl kadv 8 s15
def s17 : State := after% KRun.dbl kadv 8 s16
def s18 : State := after% KRun.dbl kadv 8 s17
def s19 : State := after% KRun.dbl kadv 8 s18
def s20 : State := after% KRun.dbl kadv 8 s19
def s21 : State := after% KRun.dbl kadv 8 s20
def s22 : State := after% KRun.dbl kadv 8 s21
def s23 : State := after% KRun.dbl kadv 8 s22
def s24 : State := after% KRun.dbl kadv 8 s23
def s25 : State := after% KRun.dbl kadv 8 s24
def s26 : State := after% KRun.dbl kadv 8 s25
def s27 : State := after% KRun.dbl kadv 8 s26
def s28 : State := after% KRun.dbl kadv 8 s27
def s29 : State := after% KRun.dbl kadv 8 s28
def s30 : State := after% KRun.dbl kadv 8 s29
def s31 : State := after% KRun.dbl kadv 8 s30
def s32 : State := after% KRun.dbl kadv 8 s31
def s33 : State := after% KRun.dbl kadv 8 s32
def s34 : State := after% KRun.dbl kadv 8 s33
def s35 : State := after% KRun.dbl kadv 8 s34
def s36 : State := after% KRun.dbl kadv 8 s35
def s37 : State := after% KRun.dbl kadv 8 s36
def s38 : State := after% KRun.dbl kadv 8 s37
def s39 : State := after% KRun.dbl kadv 8 s38
def s40 : State := after% KRun.dbl kadv 8 s39
def s41 : State := after% KRun.dbl kadv 8 s40
def s42 : State := after% KRun.dbl kadv 8 s41
def s43 : State := after% KRun.dbl kadv 8 s42
def s44 : State := after% KRun.dbl kadv 8 s43
def s45 : State := after% KRun.dbl kadv 8 s44
def s46 : State := after% KRun.dbl kadv 8 s45
def s47 : State := after% KRun.dbl kadv 8 s46
def s48 : State := after% KRun.dbl kadv 8 s47
def s49 : State := after% KRun.dbl kadv 8 s48
def s50 : State := after% KRun.dbl kadv 8 s49
def s51 : State := after% KRun.dbl kadv 8 s50
def s52 : State := after% KRun.dbl kadv 8 s51
def s53 : State := after% KRun.dbl kadv 8 s52
def s54 : State := after% KRun.dbl kadv 8 s53
def s55 : State := after% KRun.dbl kadv 8 s54
def s56 : State := after% KRun.dbl kadv 8 s55
def s57 : State := after% KRun.dbl kadv 8 s56
def s58 : State := after% KRun.dbl kadv 8 s57
def s59 : State := after% KRun.dbl kadv 8 s58
def s60 : State := after% KRun.dbl kadv 8 s59
def s61 : State := after% KRun.dbl kadv 8 s60
def s62 : State := after% KRun.dbl kadv 8 s61
def s63 : State := after% KRun.dbl kadv 8 s62
def s64 : State := after% KRun.dbl kadv 8 s63
def s65 : State := after% KRun.dbl kadv 0 s64

theorem h1 : iter kadv 256 s0 = some s1 := stage (it := iter kadv) (n := 0) (j := 8) iter_one iter_add rfl (by decide +kernel) rfl
theorem h2 : iter kadv 512 s0 = some s2 := stage (it := iter kadv) (n := 256) (j := 8) iter_one iter_add h1 (by decide +kernel) rfl
theorem h3 : iter kadv 768 s0 = some s3 := stage (it := iter kadv) (n := 512) (j := 8) iter_one iter_add h2 (by decide +kernel) rfl
theorem h4 : iter kadv 1024 s0 = some s4 := stage (it := iter kadv) (n := 768) (j := 8) iter_one iter_add h3 (by decide +kernel) rfl
theorem h5 : iter kadv 1280 s0 = some s5 := stage (it := iter kadv) (n := 1024) (j := 8) iter_one iter_add h4 (by decide +kernel) rfl
theorem h6 : iter kadv 1536 s0 = some s6 := stage (it := iter kadv) (n := 1280) (j := 8) iter_one iter_add h5 (by decide +kernel) rfl
theorem h7 : iter kadv 1792 s0 = some s7 := stage (it := iter kadv) (n := 1536) (j := 8) iter_one iter_add h6 (by decide +kernel) rfl
theorem h8 : iter kadv 2048 s0 = some s8 := stage (it := iter kadv) (n := 1792) (j := 8) iter_one iter_add h7 (by decide +kernel) rfl
theorem h9 : iter kadv 2304 s0 = some s9 := stage (it := iter kadv) (n := 2048) (j := 8) iter_one iter_add h8 (by decide +kernel) rfl
theorem h10 : iter kadv 2560 s0 = some s10 := stage (it := iter kadv) (n := 2304) (j := 8) iter_one iter_add h9 (by decide +kernel) rfl
theorem h11 : iter kadv 2816 s0 = some s11 := stage (it := iter kadv) (n := 2560) (j := 8) iter_one iter_add h10 (by decide +kernel) rfl
theorem h12 : iter kadv 3072 s0 = some s12 := stage (it := iter kadv) (n := 2816) (j := 8) iter_one iter_add h11 (by decide +kernel) rfl
theorem h13 : iter kadv 3328 s0 = some s13 := stage (it := iter kadv) (n := 3072) (j := 8) iter_one iter_add h12 (by decide +kernel) rfl
theorem h14 : iter kadv 3584 s0 = some s14 := stage (it := iter kadv) (n := 3328) (j := 8) iter_one iter_add h13 (by decide +kernel) rfl
theorem h15 : iter kadv 3840 s0 = some s15 := stage (it := iter kadv) (n := 3584) (j := 8) iter_one iter_add h14 (by decide +kernel) rfl
theorem h16 : iter kadv 4096 s0 = some s16 := stage (it := iter kadv) (n := 3840) (j := 8) iter_one iter_add h15 (by decide +kernel) rfl
theorem h17 : iter kadv 4352 s0 = some s17 := stage (it := iter kadv) (n := 4096) (j := 8) iter_one iter_add h16 (by decide +kernel) rfl
theorem h18 : iter kadv 4608 s0 = some s18 := stage (it := iter kadv) (n := 4352) (j := 8) iter_one iter_add h17 (by decide +kernel) rfl
theorem h19 : iter kadv 4864 s0 = some s19 := stage (it := iter kadv) (n := 4608) (j := 8) iter_one iter_add h18 (by decide +kernel) rfl
theorem h20 : iter kadv 5120 s0 = some s20 := stage (it := iter kadv) (n := 4864) (j := 8) iter_one iter_add h19 (by decide +kernel) rfl
theorem h21 : iter kadv 5376 s0 = some s21 := stage (it := iter kadv) (n := 5120) (j := 8) iter_one iter_add h20 (by decide +kernel) rfl
theorem h22 : iter kadv 5632 s0 = some s22 := stage (it := iter kadv) (n := 5376) (j := 8) iter_one iter_add h21 (by decide +kernel) rfl
theorem h23 : iter kadv 5888 s0 = some s23 := stage (it := iter kadv) (n := 5632) (j := 8) iter_one iter_add h22 (by decide +kernel) rfl
theorem h24 : iter kadv 6144 s0 = some s24 := stage (it := iter kadv) (n := 5888) (j := 8) iter_one iter_add h23 (by decide +kernel) rfl
theorem h25 : iter kadv 6400 s0 = some s25 := stage (it := iter kadv) (n := 6144) (j := 8) iter_one iter_add h24 (by decide +kernel) rfl
theorem h26 : iter kadv 6656 s0 = some s26 := stage (it := iter kadv) (n := 6400) (j := 8) iter_one iter_add h25 (by decide +kernel) rfl
theorem h27 : iter kadv 6912 s0 = some s27 := stage (it := iter kadv) (n := 6656) (j := 8) iter_one iter_add h26 (by decide +kernel) rfl
theorem h28 : iter kadv 7168 s0 = some s28 := stage (it := iter kadv) (n := 6912) (j := 8) iter_one iter_add h27 (by decide +kernel) rfl
theorem h29 : iter kadv 7424 s0 = some s29 := stage (it := iter kadv) (n := 7168) (j := 8) iter_one iter_add h28 (by decide +kernel) rfl
theorem h30 : iter kadv 7680 s0 = some s30 := stage (it := iter kadv) (n := 7424) (j := 8) iter_one iter_add h29 (by decide +kernel) rfl
theorem h31 : iter kadv 7936 s0 = some s31 := stage (it := iter kadv) (n := 7680) (j := 8) iter_one iter_add h30 (by decide +kernel) rfl
theorem h32 : iter kadv 8192 s0 = some s32 := stage (it := iter kadv) (n := 7936) (j := 8) iter_one iter_add h31 (by decide +kernel) rfl
theorem h33 : iter kadv 8448 s0 = some s33 := stage (it := iter kadv) (n := 8192) (j := 8) iter_one iter_add h32 (by decide +kernel) rfl
theorem h34 : iter kadv 8704 s0 = some s34 := stage (it := iter kadv) (n := 8448) (j := 8) iter_one iter_add h33 (by decide +kernel) rfl
theorem h35 : iter kadv 8960 s0 = some s35 := stage (it := iter kadv) (n := 8704) (j := 8) iter_one iter_add h34 (by decide +kernel) rfl
theorem h36 : iter kadv 9216 s0 = some s36 := stage (it := iter kadv) (n := 8960) (j := 8) iter_one iter_add h35 (by decide +kernel) rfl
theorem h37 : iter kadv 9472 s0 = some s37 := stage (it := iter kadv) (n := 9216) (j := 8) iter_one iter_add h36 (by decide +kernel) rfl
theorem h38 : iter kadv 9728 s0 = some s38 := stage (it := iter kadv) (n := 9472) (j := 8) iter_one iter_add h37 (by decide +kernel) rfl
theorem h39 : iter kadv 9984 s0 = some s39 := stage (it := iter kadv) (n := 9728) (j := 8) iter_one iter_add h38 (by decide +kernel) rfl
theorem h40 : iter kadv 10240 s0 = some s40 := stage (it := iter kadv) (n := 9984) (j := 8) iter_one iter_add h39 (by decide +kernel) rfl
theorem h41 : iter kadv 10496 s0 = some s41 := stage (it := iter kadv) (n := 10240) (j := 8) iter_one iter_add h40 (by decide +kernel) rfl
theorem h42 : iter kadv 10752 s0 = some s42 := stage (it := iter kadv) (n := 10496) (j := 8) iter_one iter_add h41 (by decide +kernel) rfl
theorem h43 : iter kadv 11008 s0 = some s43 := stage (it := iter kadv) (n := 10752) (j := 8) iter_one iter_add h42 (by decide +kernel) rfl
theorem h44 : iter kadv 11264 s0 = some s44 := stage (it := iter kadv) (n := 11008) (j := 8) iter_one iter_add h43 (by decide +kernel) rfl
theorem h45 : iter kadv 11520 s0 = some s45 := stage (it := iter kadv) (n := 11264) (j := 8) iter_one iter_add h44 (by decide +kernel) rfl
theorem h46 : iter kadv 11776 s0 = some s46 := stage (it := iter kadv) (n := 11520) (j := 8) iter_one iter_add h45 (by decide +kernel) rfl
theorem h47 : iter kadv 12032 s0 = some s47 := stage (it := iter kadv) (n := 11776) (j := 8) iter_one iter_add h46 (by decide +kernel) rfl
theorem h48 : iter kadv 12288 s0 = some s48 := stage (it := iter kadv) (n := 12032) (j := 8) iter_one iter_add h47 (by decide +kernel) rfl
theorem h49 : iter kadv 12544 s0 = some s49 := stage (it := iter kadv) (n := 12288) (j := 8) iter_one iter_add h48 (by decide +kernel) rfl
theorem h50 : iter kadv 12800 s0 = some s50 := stage (it := iter kadv) (n := 12544) (j := 8) iter_one iter_add h49 (by decide +kernel) rfl
theorem h51 : iter kadv 13056 s0 = some s51 := stage (it := iter kadv) (n := 12800) (j := 8) iter_one iter_add h50 (by decide +kernel) rfl
theorem h52 : iter kadv 13312 s0 = some s52 := stage (it := iter kadv) (n := 13056) (j := 8) iter_one iter_add h51 (by decide +kernel) rfl
theorem h53 : iter kadv 13568 s0 = some s53 := stage (it := iter kadv) (n := 13312) (j := 8) iter_one iter_add h52 (by decide +kernel) rfl
theorem h54 : iter kadv 13824 s0 = some s54 := stage (it := iter kadv) (n := 13568) (j := 8) iter_one iter_add h53 (by decide +kernel) rfl
theorem h55 : iter kadv 14080 s0 = some s55 := stage (it := iter kadv) (n := 13824) (j := 8) iter_one iter_add h54 (by decide +kernel) rfl
theorem h56 : iter kadv 14336 s0 = some s56 := stage (it := iter kadv) (n := 14080) (j := 8) iter_one iter_add h55 (by decide +kernel) rfl
theorem h57 : iter kadv 14592 s0 = some s57 := stage (it := iter kadv) (n := 14336) (j := 8) iter_one iter_add h56 (by decide +kernel) rfl
theorem h58 : iter kadv 14848 s0 = some s58 := stage (it := iter kadv) (n := 14592) (j := 8) iter_one iter_add h57 (by decide +kernel) rfl
theorem h59 : iter kadv 15104 s0 = some s59 := stage (it := iter kadv) (n := 14848) (j := 8) iter_one iter_add h58 (by decide +kernel) rfl
theorem h60 : iter kadv 15360 s0 = some s60 := stage (it := iter kadv) (n := 15104) (j := 8) iter_one iter_add h59 (by decide +kernel) rfl
theorem h61 : iter kadv 15616 s0 = some s61 := stage (it := iter kadv) (n := 15360) (j := 8) iter_one iter_add h60 (by decide +kernel) rfl
theorem h62 : iter kadv 15872 s0 = some s62 := stage (it := iter kadv) (n := 15616) (j := 8) iter_one iter_add h61 (by decide +kernel) rfl
theorem h63 : iter kadv 16128 s0 = some s63 := stage (it := iter kadv) (n := 15872) (j := 8) iter_one iter_add h62 (by decide +kernel) rfl
theorem h64 : iter kadv 16384 s0 = some s64 := stage (it := iter kadv) (n := 16128) (j := 8) iter_one iter_add h63 (by decide +kernel) rfl
theorem h65 : iter kadv 16385 s0 = some s65 := stage (it := iter kadv) (n := 16384) (j := 0) iter_one iter_add h64 (by decide +kernel) rfl

/-- **The first 16,385 jumps do not halt, and the machine does not halt in its first 2·10^229 steps** (kernel). -/
theorem long_run : (∃ s, iter kadv 16385 start = some s) ∧ ∃ c, steps (2 * 10 ^ 229) init = some c :=
  ⟨⟨_, h65⟩, no_halt_of_iter h65 (by decide +kernel)⟩

end H113170.LongKernel
