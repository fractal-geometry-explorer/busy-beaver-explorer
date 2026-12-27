import Blank
import DMRules
import TM.MapOrbit

/-!
# DeepMind's halts-iff map, proved here

`DM.State`, `DM.start`, `DM.next` are DeepMind's (google-deepmind/cryptids (`BusyBeaver/BB6/M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA.lean`), commit 3647718), copied unchanged
but for `ℕ` written `Nat`.  Their file proves with Mathlib that the machine halts iff the orbit of `next` from `start`
stops.  Here the same statement is proved on this repository's machine semantics with core Lean (`deepmind_halts_iff`),
so it no longer needs to be cited.

`enc` gives the configuration of each state, transcribed from DeepMind's `cfg_*` templates.  Each clause of `next` is
a rule of `DMRules.lean`, found by the symbolic simulator and written by `tools/deepmind/dmproof.py`: the template of
the left side runs, in at least one step, to the template of the right side, or to a halting configuration.
`TM.halts_iff_orbit` turns that into the halts-iff statement.
-/

set_option autoImplicit false

namespace H133227

namespace DM

inductive State
  | D0 (a b d : Nat)
  | D1 (a b d : Nat)
  | H (a b m : Nat)
  | B (a k b d : Nat)
  | A_pos (a k q m : Nat)
  | A_zero (a q m : Nat)

def start : State := .D0 0 0 4

def next : State → Option State
  | .D1 0 0 d => some (.D1 0 0 (d + 1))
  | .D1 0 (b + 1) d => some (.D1 1 b (d + 2))
  | .D1 (a + 1) b d => some (.B a 0 b d)
  | .D0 a b 0 =>
    Nat.casesOn a
      (Nat.casesOn b (some (.D1 0 0 1)) fun b => some (.D1 1 b 2))
      fun a => some (.B a 0 b 0)
  | .D0 a b 1 =>
    Nat.casesOn b
      (Nat.casesOn a (some (.D0 0 0 4)) fun a => some (.B (a + 1) 0 0 0))
      fun b => some (.D1 (a + 2) b 3)
  | .D0 a b 2 =>
    Nat.casesOn a (some (.D1 1 b 2)) fun a => some (.B a 0 (b + 1) 0)
  | .D0 a b (d + 3) => some (.D0 (a + 2) b (d + 1))
  | .H a b 0 =>
    Nat.casesOn a none fun a =>
    some (.D1 (if a = 0 then 1 else a + 1) (b + 1) 5)
  | .H a b 1 => some (.D1 (a + 2) (b + 1) 2)
  | .H a b (m + 2) =>
    Nat.casesOn a none fun a =>
    Nat.casesOn a
      (Nat.casesOn m (some (.D1 2 (b + 2) 3)) fun m =>
       Nat.casesOn m (some (.D1 1 (b + 3) 2)) fun m =>
       some (.D0 2 (b + 3) (m + 1)))
      fun a => some (.H a (b + 2) m)
  | .B a k (b + 1) d => some (.B a (k + 1) b (d + 2))
  | .B a 0 0 d =>
    Nat.casesOn a (some (.D0 0 0 (d + 4))) fun a =>
    Nat.casesOn a none fun a =>
    Nat.casesOn a
      (Nat.casesOn d (some (.D1 1 2 2)) fun d => some (.D0 2 2 (d + 1)))
      fun a => some (.H a 1 (d + 1))
  | .B a (k + 1) 0 d => some (.A_pos a k 0 (d + 3))
  | .A_zero a q m => some (.D1 (a + 2) q m)
  | .A_pos a 0 q m =>
    Nat.casesOn a none fun a =>
    Nat.casesOn q
      (some (.D1 (if a = 0 then 1 else a + 1) 0 (m + 2)))
      fun q => some (.D1 (if a = 0 then 1 else a + 1) (q + 1) (m + 2))
  | .A_pos a 1 q m =>
    Nat.casesOn a (some (.D1 1 q m)) fun a =>
    some (.A_pos a q 0 (m + 2 * q + 3))
  | .A_pos a 2 q m => some (.A_zero a q m)
  | .A_pos a (k + 3) q m => some (.A_pos a k (q + 1) m)

/-- `n` steps of `next` from `start`: DeepMind's `(Option.bind · next)^[n] (some start)` in `CollatzHalts`. -/
def orbit : Nat → Option State
  | 0 => some start
  | n + 1 => Option.bind (orbit n) next

end DM

open TM DM

/-- The configuration of a state (DeepMind's `encode`). -/
def enc : State → Config
  | .D0 a b d => ⟨blank, rep (a) [true, false] (rep (b) [true, true, false] (rep (d) [true] (blank))), .D⟩
  | .D1 a b d => ⟨blank, rep (a) [true, false] (rep (b) [true, true, false] (cons false (rep (d) [true] (blank)))), .D⟩
  | .H a b m => ⟨cons false (cons true (cons true (cons true (rep (b) [true, true, true] (cons true (rep (a) [false, true] (blank))))))), cons true (rep (m) [true] (blank)), .D⟩
  | .B a k b d => ⟨cons false (rep (k) [true] (cons true (rep (a) [false, true] (blank)))), cons false (rep (b) [true, true, false] (cons false (rep (d) [true] (blank)))), .C⟩
  | .A_pos a k q m => ⟨rep (k) [true] (rep (a) [false, true] (blank)), cons true (rep (q) [true, true, false] (cons false (rep (m) [true] (blank)))), .A⟩
  | .A_zero a q m => ⟨rep (a) [false, true] (blank), cons true (cons true (cons false (rep (q) [true, true, false] (cons false (rep (m) [true] (blank)))))), .C⟩

def Rel (s : State) (c : Config) : Prop := c = enc s

/-- `cfg_rfl` after unfolding `enc`. -/
macro "enc_rfl" : tactic => `(tactic| first | (simp only [enc]; done) | (simp only [enc]; cfg_rfl) | cfg_rfl | (simp only [enc, Nat.mul_succ]; cfg_rfl))

theorem land {c c' d : Config} {n : Nat} {s : State} (h : steps n c = some c') (e₁ : d = c := by enc_rfl)
    (e₂ : c' = enc s := by enc_rfl) (hn : 0 < n := by omega) : TM.Lands trans Rel d (some s) :=
  ⟨_, plus_of h e₁ e₂ hn, rfl⟩

theorem halt {c c' d : Config} {n : Nat} (h : steps n c = some c') (e₁ : d = c := by enc_rfl)
    (hd : step c' = none := by rfl) : TM.Lands trans Rel d none :=
  halts_at h e₁ hd

set_option maxHeartbeats 2000000 in
theorem c0_D1 (d : Nat) : TM.Lands trans Rel (enc (.D1 0 0 d)) (next (.D1 0 0 d)) := by
  have e : next (.D1 0 0 d) = some (.D1 0 0 (d + 1)) := by first | rfl | simp only [next]
  rw [e]
  exact land (r0_D1 d)

set_option maxHeartbeats 2000000 in
theorem c1_D1 (b d : Nat) : TM.Lands trans Rel (enc (.D1 0 (b + 1) d)) (next (.D1 0 (b + 1) d)) := by
  have e : next (.D1 0 (b + 1) d) = some (.D1 1 b (d + 2)) := by first | rfl | simp only [next]
  rw [e]
  exact land (r1_D1 b d)

set_option maxHeartbeats 2000000 in
theorem c2_D1 (a b d : Nat) : TM.Lands trans Rel (enc (.D1 (a + 1) b d)) (next (.D1 (a + 1) b d)) := by
  have e : next (.D1 (a + 1) b d) = some (.B a 0 b d) := by first | rfl | simp only [next]
  rw [e]
  exact land (r2_D1 a b d)

set_option maxHeartbeats 2000000 in
theorem c3_D0 : TM.Lands trans Rel (enc (.D0 0 0 0)) (next (.D0 0 0 0)) := by
  have e : next (.D0 0 0 0) = some (.D1 0 0 1) := by first | rfl | simp only [next]
  rw [e]
  exact land (r3_D0)

set_option maxHeartbeats 2000000 in
theorem c4_D0 (b : Nat) : TM.Lands trans Rel (enc (.D0 0 (b + 1) 0)) (next (.D0 0 (b + 1) 0)) := by
  have e : next (.D0 0 (b + 1) 0) = some (.D1 1 b 2) := by first | rfl | simp only [next]
  rw [e]
  exact land (r4_D0 b)

set_option maxHeartbeats 2000000 in
theorem c5_D0 (a b : Nat) : TM.Lands trans Rel (enc (.D0 (a + 1) b 0)) (next (.D0 (a + 1) b 0)) := by
  have e : next (.D0 (a + 1) b 0) = some (.B a 0 b 0) := by first | rfl | simp only [next]
  rw [e]
  exact land (r5_D0 a b)

set_option maxHeartbeats 2000000 in
theorem c6_D0 : TM.Lands trans Rel (enc (.D0 0 0 1)) (next (.D0 0 0 1)) := by
  have e : next (.D0 0 0 1) = some (.D0 0 0 4) := by first | rfl | simp only [next]
  rw [e]
  exact land (r6_D0)

set_option maxHeartbeats 2000000 in
theorem c7_D0 (a : Nat) : TM.Lands trans Rel (enc (.D0 (a + 1) 0 1)) (next (.D0 (a + 1) 0 1)) := by
  have e : next (.D0 (a + 1) 0 1) = some (.B (a + 1) 0 0 0) := by first | rfl | simp only [next]
  rw [e]
  exact land (r7_D0 a)

set_option maxHeartbeats 2000000 in
theorem c8_D0 (a b : Nat) : TM.Lands trans Rel (enc (.D0 a (b + 1) 1)) (next (.D0 a (b + 1) 1)) := by
  have e : next (.D0 a (b + 1) 1) = some (.D1 (a + 2) b 3) := by first | rfl | simp only [next]
  rw [e]
  exact match a with
    | 0 => land (r8_D0_0 b)
    | a + 1 => land (r8_D0_1 a b)

set_option maxHeartbeats 2000000 in
theorem c9_D0 (b : Nat) : TM.Lands trans Rel (enc (.D0 0 b 2)) (next (.D0 0 b 2)) := by
  have e : next (.D0 0 b 2) = some (.D1 1 b 2) := by first | rfl | simp only [next]
  rw [e]
  exact match b with
    | 0 => land (r9_D0_0)
    | b + 1 => land (r9_D0_1 b)

set_option maxHeartbeats 2000000 in
theorem c10_D0 (a b : Nat) : TM.Lands trans Rel (enc (.D0 (a + 1) b 2)) (next (.D0 (a + 1) b 2)) := by
  have e : next (.D0 (a + 1) b 2) = some (.B a 0 (b + 1) 0) := by first | rfl | simp only [next]
  rw [e]
  exact land (r10_D0 a b)

set_option maxHeartbeats 2000000 in
theorem c11_D0 (a b d : Nat) : TM.Lands trans Rel (enc (.D0 a b (d + 3))) (next (.D0 a b (d + 3))) := by
  have e : next (.D0 a b (d + 3)) = some (.D0 (a + 2) b (d + 1)) := by first | rfl | simp only [next]
  rw [e]
  exact match a with
    | 0 => match b with
      | 0 => land (r11_D0_0_0 d)
      | b + 1 => land (r11_D0_0_1 b d)
    | a + 1 => land (r11_D0_1 a b d)

set_option maxHeartbeats 2000000 in
theorem c12_H (b : Nat) : TM.Lands trans Rel (enc (.H 0 b 0)) (next (.H 0 b 0)) := by
  have e : next (.H 0 b 0) = none := by first | rfl | simp only [next]
  rw [e]
  exact halt (r12_H b)

set_option maxHeartbeats 2000000 in
theorem c13_H (b : Nat) : TM.Lands trans Rel (enc (.H 1 b 0)) (next (.H 1 b 0)) := by
  have e : next (.H 1 b 0) = some (.D1 1 (b + 1) 5) := by first | rfl | simp only [next]
  rw [e]
  exact land (r13_H b)

set_option maxHeartbeats 2000000 in
theorem c14_H (a b : Nat) : TM.Lands trans Rel (enc (.H (a + 2) b 0)) (next (.H (a + 2) b 0)) := by
  have e : next (.H (a + 2) b 0) = some (.D1 (a + 2) (b + 1) 5) := by first | rfl | simp only [next]
  rw [e]
  exact land (r14_H a b)

set_option maxHeartbeats 2000000 in
theorem c15_H (a b : Nat) : TM.Lands trans Rel (enc (.H a b 1)) (next (.H a b 1)) := by
  have e : next (.H a b 1) = some (.D1 (a + 2) (b + 1) 2) := by first | rfl | simp only [next]
  rw [e]
  exact land (r15_H a b)

set_option maxHeartbeats 2000000 in
theorem c16_H (b m : Nat) : TM.Lands trans Rel (enc (.H 0 b (m + 2))) (next (.H 0 b (m + 2))) := by
  have e : next (.H 0 b (m + 2)) = none := by first | rfl | simp only [next]
  rw [e]
  exact halt (r16_H b m)

set_option maxHeartbeats 2000000 in
theorem c17_H (b : Nat) : TM.Lands trans Rel (enc (.H 1 b 2)) (next (.H 1 b 2)) := by
  have e : next (.H 1 b 2) = some (.D1 2 (b + 2) 3) := by first | rfl | simp only [next]
  rw [e]
  exact land (r17_H b)

set_option maxHeartbeats 2000000 in
theorem c18_H (b : Nat) : TM.Lands trans Rel (enc (.H 1 b 3)) (next (.H 1 b 3)) := by
  have e : next (.H 1 b 3) = some (.D1 1 (b + 3) 2) := by first | rfl | simp only [next]
  rw [e]
  exact land (r18_H b)

set_option maxHeartbeats 2000000 in
theorem c19_H (b m : Nat) : TM.Lands trans Rel (enc (.H 1 b (m + 4))) (next (.H 1 b (m + 4))) := by
  have e : next (.H 1 b (m + 4)) = some (.D0 2 (b + 3) (m + 1)) := by first | rfl | simp only [next]
  rw [e]
  exact land (r19_H b m)

set_option maxHeartbeats 2000000 in
theorem c20_H (a b m : Nat) : TM.Lands trans Rel (enc (.H (a + 2) b (m + 2))) (next (.H (a + 2) b (m + 2))) := by
  have e : next (.H (a + 2) b (m + 2)) = some (.H a (b + 2) m) := by first | rfl | simp only [next]
  rw [e]
  exact land (r20_H a b m)

set_option maxHeartbeats 2000000 in
theorem c21_B (a k b d : Nat) : TM.Lands trans Rel (enc (.B a k (b + 1) d)) (next (.B a k (b + 1) d)) := by
  have e : next (.B a k (b + 1) d) = some (.B a (k + 1) b (d + 2)) := by first | rfl | simp only [next]
  rw [e]
  exact land (r21_B a b d k)

set_option maxHeartbeats 2000000 in
theorem c22_B (d : Nat) : TM.Lands trans Rel (enc (.B 0 0 0 d)) (next (.B 0 0 0 d)) := by
  have e : next (.B 0 0 0 d) = some (.D0 0 0 (d + 4)) := by first | rfl | simp only [next]
  rw [e]
  exact land (r22_B d)

set_option maxHeartbeats 2000000 in
theorem c23_B (d : Nat) : TM.Lands trans Rel (enc (.B 1 0 0 d)) (next (.B 1 0 0 d)) := by
  have e : next (.B 1 0 0 d) = none := by first | rfl | simp only [next]
  rw [e]
  exact halt (r23_B d)

set_option maxHeartbeats 2000000 in
theorem c24_B : TM.Lands trans Rel (enc (.B 2 0 0 0)) (next (.B 2 0 0 0)) := by
  have e : next (.B 2 0 0 0) = some (.D1 1 2 2) := by first | rfl | simp only [next]
  rw [e]
  exact land (r24_B)

set_option maxHeartbeats 2000000 in
theorem c25_B (d : Nat) : TM.Lands trans Rel (enc (.B 2 0 0 (d + 1))) (next (.B 2 0 0 (d + 1))) := by
  have e : next (.B 2 0 0 (d + 1)) = some (.D0 2 2 (d + 1)) := by first | rfl | simp only [next]
  rw [e]
  exact land (r25_B d)

set_option maxHeartbeats 2000000 in
theorem c26_B (a d : Nat) : TM.Lands trans Rel (enc (.B (a + 3) 0 0 d)) (next (.B (a + 3) 0 0 d)) := by
  have e : next (.B (a + 3) 0 0 d) = some (.H a 1 (d + 1)) := by first | rfl | simp only [next]
  rw [e]
  exact land (r26_B a d)

set_option maxHeartbeats 2000000 in
theorem c27_B (a k d : Nat) : TM.Lands trans Rel (enc (.B a (k + 1) 0 d)) (next (.B a (k + 1) 0 d)) := by
  have e : next (.B a (k + 1) 0 d) = some (.A_pos a k 0 (d + 3)) := by first | rfl | simp only [next]
  rw [e]
  exact land (r27_B a d k)

set_option maxHeartbeats 2000000 in
theorem c28_A_zero (a q m : Nat) : TM.Lands trans Rel (enc (.A_zero a q m)) (next (.A_zero a q m)) := by
  have e : next (.A_zero a q m) = some (.D1 (a + 2) q m) := by first | rfl | simp only [next]
  rw [e]
  exact land (r28_A_zero a m q)

set_option maxHeartbeats 2000000 in
theorem c29_A_pos (q m : Nat) : TM.Lands trans Rel (enc (.A_pos 0 0 q m)) (next (.A_pos 0 0 q m)) := by
  have e : next (.A_pos 0 0 q m) = none := by first | rfl | simp only [next]
  rw [e]
  exact halt (r29_A_pos m q)

set_option maxHeartbeats 2000000 in
theorem c30_A_pos (m : Nat) : TM.Lands trans Rel (enc (.A_pos 1 0 0 m)) (next (.A_pos 1 0 0 m)) := by
  have e : next (.A_pos 1 0 0 m) = some (.D1 1 0 (m + 2)) := by first | rfl | simp only [next]
  rw [e]
  exact land (r30_A_pos m)

set_option maxHeartbeats 2000000 in
theorem c31_A_pos (q m : Nat) : TM.Lands trans Rel (enc (.A_pos 1 0 (q + 1) m)) (next (.A_pos 1 0 (q + 1) m)) := by
  have e : next (.A_pos 1 0 (q + 1) m) = some (.D1 1 (q + 1) (m + 2)) := by first | rfl | simp only [next]
  rw [e]
  exact land (r31_A_pos m q)

set_option maxHeartbeats 2000000 in
theorem c32_A_pos (a m : Nat) : TM.Lands trans Rel (enc (.A_pos (a + 2) 0 0 m)) (next (.A_pos (a + 2) 0 0 m)) := by
  have e : next (.A_pos (a + 2) 0 0 m) = some (.D1 (a + 2) 0 (m + 2)) := by first | rfl | simp only [next]
  rw [e]
  exact land (r32_A_pos a m)

set_option maxHeartbeats 2000000 in
theorem c33_A_pos (a q m : Nat) : TM.Lands trans Rel (enc (.A_pos (a + 2) 0 (q + 1) m)) (next (.A_pos (a + 2) 0 (q + 1) m)) := by
  have e : next (.A_pos (a + 2) 0 (q + 1) m) = some (.D1 (a + 2) (q + 1) (m + 2)) := by first | rfl | simp only [next]
  rw [e]
  exact land (r33_A_pos a m q)

set_option maxHeartbeats 2000000 in
theorem c34_A_pos (q m : Nat) : TM.Lands trans Rel (enc (.A_pos 0 1 q m)) (next (.A_pos 0 1 q m)) := by
  have e : next (.A_pos 0 1 q m) = some (.D1 1 q m) := by first | rfl | simp only [next]
  rw [e]
  exact land (r34_A_pos m q)

set_option maxHeartbeats 2000000 in
theorem LandsTrans {c : Config} {s : State} {o : Option State} (h : TM.Lands trans Rel c (some s))
    (h' : TM.Lands trans Rel (enc s) o) : TM.Lands trans Rel c o := by
  obtain ⟨c', hp, rfl⟩ := h
  exact TM.Lands.pre hp h'

/-- The `B` loop: each `(110)` becomes a one on the left and two on the right. -/
theorem drain (a : Nat) : ∀ b k d : Nat,
    TM.Lands trans Rel (enc (.B a (k + 1) b d)) (some (.A_pos a (k + b) 0 (d + 2 * b + 3)))
  | 0, k, d => c27_B a k d
  | b + 1, k, d => by
    have h := LandsTrans (c21_B a (k + 1) b d) (drain a b (k + 1) (d + 2))
    rwa [show k + 1 + b = k + (b + 1) by omega, show d + 2 + 2 * b + 3 = d + 2 * (b + 1) + 3 by omega] at h

theorem c35_A_pos (a q m : Nat) : TM.Lands trans Rel (enc (.A_pos (a + 1) 1 q m)) (next (.A_pos (a + 1) 1 q m)) := by
  have h := LandsTrans (s := .B a 1 q m) (land (r35_A_pos a m q)) (drain a q 0 m)
  rwa [Nat.zero_add] at h

set_option maxHeartbeats 2000000 in
theorem c36_A_pos (a q m : Nat) : TM.Lands trans Rel (enc (.A_pos a 2 q m)) (next (.A_pos a 2 q m)) := by
  have e : next (.A_pos a 2 q m) = some (.A_zero a q m) := by first | rfl | simp only [next]
  rw [e]
  exact land (r36_A_pos a m q)

set_option maxHeartbeats 2000000 in
theorem c37_A_pos (a k q m : Nat) : TM.Lands trans Rel (enc (.A_pos a (k + 3) q m)) (next (.A_pos a (k + 3) q m)) := by
  have e : next (.A_pos a (k + 3) q m) = some (.A_pos a k (q + 1) m) := by first | rfl | simp only [next]
  rw [e]
  exact land (r37_A_pos a k m q)

/-- Every state lands where `next` says. -/
theorem step_enc : ∀ s, TM.Lands trans Rel (enc s) (next s)
  | .D1 0 0 d => c0_D1 d
  | .D1 0 (b + 1) d => c1_D1 b d
  | .D1 (a + 1) b d => c2_D1 a b d
  | .D0 0 0 0 => c3_D0
  | .D0 0 (b + 1) 0 => c4_D0 b
  | .D0 (a + 1) b 0 => c5_D0 a b
  | .D0 0 0 1 => c6_D0
  | .D0 (a + 1) 0 1 => c7_D0 a
  | .D0 a (b + 1) 1 => c8_D0 a b
  | .D0 0 b 2 => c9_D0 b
  | .D0 (a + 1) b 2 => c10_D0 a b
  | .D0 a b (d + 3) => c11_D0 a b d
  | .H 0 b 0 => c12_H b
  | .H 1 b 0 => c13_H b
  | .H (a + 2) b 0 => c14_H a b
  | .H a b 1 => c15_H a b
  | .H 0 b (m + 2) => c16_H b m
  | .H 1 b 2 => c17_H b
  | .H 1 b 3 => c18_H b
  | .H 1 b (m + 4) => c19_H b m
  | .H (a + 2) b (m + 2) => c20_H a b m
  | .B a k (b + 1) d => c21_B a k b d
  | .B 0 0 0 d => c22_B d
  | .B 1 0 0 d => c23_B d
  | .B 2 0 0 0 => c24_B
  | .B 2 0 0 (d + 1) => c25_B d
  | .B (a + 3) 0 0 d => c26_B a d
  | .B a (k + 1) 0 d => c27_B a k d
  | .A_zero a q m => c28_A_zero a q m
  | .A_pos 0 0 q m => c29_A_pos q m
  | .A_pos 1 0 0 m => c30_A_pos m
  | .A_pos 1 0 (q + 1) m => c31_A_pos q m
  | .A_pos (a + 2) 0 0 m => c32_A_pos a m
  | .A_pos (a + 2) 0 (q + 1) m => c33_A_pos a q m
  | .A_pos 0 1 q m => c34_A_pos q m
  | .A_pos (a + 1) 1 q m => c35_A_pos a q m
  | .A_pos a 2 q m => c36_A_pos a q m
  | .A_pos a (k + 3) q m => c37_A_pos a k q m

/-- **DeepMind's halts-iff map, proved here.**  The machine halts from blank tape if and only if the orbit of
DeepMind's `next` from `start` stops. -/
theorem deepmind_halts_iff : HaltsFromBlank ↔ ∃ n, (DM.orbit n).isNone = true := by
  have h : HaltsFromBlank ↔ ∃ n, TM.orbit next start n = none :=
    halts_iff_orbit (Rel := Rel) ⟨_, _, blank_start, by simp only [Rel]; enc_rfl⟩ (fun s c h => by subst h; exact step_enc s)
  have e : ∀ n, DM.orbit n = TM.orbit next start n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [DM.orbit, TM.orbit, ih]
  rw [h]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [e, hn]; rfl⟩
  · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩; rw [← e]; cases h' : DM.orbit n <;> simp_all

end H133227
