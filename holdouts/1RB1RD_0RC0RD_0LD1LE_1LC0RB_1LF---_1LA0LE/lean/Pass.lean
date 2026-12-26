import Front
import TM.RLE

/-! # One whole pass of 1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE, in closed form

Written by hand.  An *event* is the head standing on a new blank cell at the right end in state C with
`L (10)^x (00)^q` behind it (`ev`).  From the event (x, q) with x = 4 + 2^j u (u odd) and j ≤ q + 1, put
T = u + q + 2 - j = 2^r w (w odd).  Then the next event is (x', q') with

    2 q' = w + 5      and      x' + q' = x + q + 2 + r,

and the pass uses exactly three 0s to the left of the pairs (`pass`). -/

namespace H161169

open TM

theorem half (c : Nat) : ∃ k, c = 2 * k ∨ c = 2 * k + 1 := ⟨c / 2, by omega⟩

/-- c' is reached from c in at least n steps. -/
abbrev RG (c c' : Config) (n : Nat) : Prop := TM.ReachGe trans c c' n

/-- The front `L (10)^a 1 0 (00)^m D> R`. -/
def fr (L : Tape) (a m : Nat) (R : Tape) : Config :=
  ⟨rep m [false, false] (cons false (cons true (rep a [false, true] L))), R, .D⟩

/-- The event `L (10)^x (00)^q C> 0^inf`. -/
def ev (L : Tape) (x q : Nat) : Config :=
  ⟨rep q [false, false] (rep x [false, true] L), blank, .C⟩

/-- n pairs `10` before R. -/
abbrev prs (n : Nat) (R : Tape) : Tape := rep n [true, false] R

/-- The separator `11`. -/
abbrev sep (R : Tape) : Tape := cons true (cons true R)

theorem RG.go {a b c : Config} {n m : Nat} (h : RG a b n) (g : RG b c m) : RG a c 0 :=
  (ReachGe.trans (δ := trans) h g).mono (δ := trans) (Nat.zero_le _)

theorem RG.of {n : Nat} {c c' : Config} (h : steps n c = some c') : RG c c' 0 :=
  (ReachGe.of_steps (δ := trans) h).mono (δ := trans) (Nat.zero_le _)

/-- k cycles, in terms of `fr`. -/
theorem fr_cycles (k : Nat) (L R : Tape) (a m b : Nat) :
    RG (fr L a m (prs (b + 2 * k) R)) (fr L (a + k) (m + k) (prs b R)) 0 := by
  have h := front_cycles k (rep a [false, true] L) R m b
  unfold front at h
  unfold fr
  rw [Nat.add_comm a k, rep_add k a]
  exact RG.of h

/-- One reset before a separator: b = 3 + 2v pairs become v + 3, and the next block loses a pair. -/
theorem fr_reset (L R : Tape) (a v c : Nat) :
    RG (fr L a 0 (prs (3 + 2 * v) (sep (prs (c + 1) R))))
       (fr L (a + v + 1) 0 (prs (3 + v) (sep (prs c R)))) 0 := by
  have e : 3 + 2 * v = 1 + 2 * (v + 1) := by omega
  rw [e]
  have h1 := fr_cycles (v + 1) L (sep (prs (c + 1) R)) a 0 1
  have h2 := reset v (rep (a + (v + 1)) [false, true] L) (prs c R)
  have e2 : 0 + (v + 1) = v + 1 := by omega
  rw [e2] at h1
  have e3 : 3 + v = v + 1 + 1 + 1 := by omega
  rw [e3]
  exact RG.go h1 (RG.of h2)

/-- All j resets on the left block. -/
theorem fr_resets (u : Nat) (R : Tape) (L : Tape) : ∀ (j a c : Nat),
    ∃ a', a' + u = a + 2 ^ j * u + j ∧
      RG (fr L a 0 (prs (3 + 2 ^ j * u) (sep (prs (c + j) R)))) (fr L a' 0 (prs (3 + u) (sep (prs c R)))) 0 := by
  intro j
  induction j with
  | zero => intro a c; exact ⟨a, by simp, by simpa using ReachGe.refl (δ := trans) _⟩
  | succ j ih =>
    intro a c
    have e : 2 ^ (j + 1) * u = 2 * (2 ^ j * u) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
    obtain ⟨a', h1, h2⟩ := ih (a + 2 ^ j * u + 1) c
    refine ⟨a', by omega, ?_⟩
    have h3 := fr_reset L R a (2 ^ j * u) (c + j)
    rw [e]
    exact RG.go h3 h2

/-- A last block of 2k + 1 pairs: the pass ends in an event. -/
theorem fr_end_odd (L : Tape) (a m k : Nat) :
    RG (fr L a m (prs (2 * k + 1) blank)) (ev L (a + k + 1) (m + k + 1)) 0 := by
  have h1 := fr_cycles k L blank a m 1
  have e : 1 + 2 * k = 2 * k + 1 := by omega
  rw [e] at h1
  have h2 := end_odd (m + k) (rep (a + k) [false, true] L)
  have e2 : prs 1 blank = cons true blank := by
    show cons true (cons false blank) = _
    rw [cons_false_blank]
  rw [e2] at h1
  exact RG.go h1 (RG.of h2)

theorem tail_pairs (n : Nat) : rep n [true, false] (cons true blank) = prs (n + 1) blank := by
  have : cons true blank = app [true, false] blank := by
    show _ = cons true (cons false blank)
    rw [cons_false_blank]
  rw [this, rep_app_comm]

/-- A last block of 2k pairs: the zeros become a new last block of m + k + 2 pairs. -/
theorem fr_end_even (L : Tape) (a m k : Nat) (ha : 1 ≤ a + k) (hm : 1 ≤ m + k) :
    RG (fr L a m (prs (2 * k) blank)) (fr L (a + k - 1) 0 (prs (m + k + 2) blank)) 0 := by
  have h1 := fr_cycles k L blank a m 0
  have e : 0 + 2 * k = 2 * k := by omega
  rw [e] at h1
  obtain ⟨m', hm'⟩ : ∃ m', m + k = m' + 1 := ⟨m + k - 1, by omega⟩
  obtain ⟨a', ha'⟩ : ∃ a', a + k = a' + 1 := ⟨a + k - 1, by omega⟩
  rw [hm', ha'] at h1
  have h2 := end_even m' (rep a' [false, true] L)
  rw [tail_pairs] at h2
  have e3 : a + k - 1 = a' := by omega
  have e4 : m + k + 2 = m' + 1 + 1 + 1 := by omega
  rw [e3, e4]
  exact RG.go h1 (RG.of h2)

/-- All resets at the right end: a last block of 4 + 2^i (2v+1) pairs ends in an event with q = v + 3. -/
theorem fr_ends (L : Tape) (v : Nat) : ∀ (i a : Nat),
    ∃ x, x + 2 * v = a + 2 ^ i * (2 * v + 1) + i + v + 2 ∧
      RG (fr L a 0 (prs (4 + 2 ^ i * (2 * v + 1)) blank)) (ev L x (v + 3)) 0 := by
  intro i
  induction i with
  | zero =>
    intro a
    refine ⟨a + (v + 2) + 1, by simp; omega, ?_⟩
    have h := fr_end_odd L a 0 (v + 2)
    have e : 4 + 2 ^ 0 * (2 * v + 1) = 2 * (v + 2) + 1 := by simp; omega
    have e2 : 0 + (v + 2) + 1 = v + 3 := by omega
    rw [e2] at h
    rw [e]
    exact h
  | succ i ih =>
    intro a
    have e : 2 ^ (i + 1) * (2 * v + 1) = 2 * (2 ^ i * (2 * v + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.mul_assoc]
    generalize hs : 2 ^ i * (2 * v + 1) = s at *
    obtain ⟨x, h1, h2⟩ := ih (a + (2 + s) - 1)
    refine ⟨x, by omega, ?_⟩
    have h3 := fr_end_even L a 0 (2 + s) (by omega) (by omega)
    have e2 : 0 + (2 + s) + 2 = 4 + s := by omega
    have e3 : 2 * (2 + s) = 4 + 2 * s := by omega
    rw [e2, e3] at h3
    rw [e]
    exact RG.go h3 h2

/-- The sweep back, in terms of `ev` and `fr`. -/
theorem ev_sweep (L : Tape) (x q : Nat) :
    RG (ev (cons false (cons false (cons false L))) (x + 3) (q + 1))
       (fr L 0 0 (prs (x + 2) (sep (prs (q + 2) blank)))) 0 := by
  have h := sweep q x L
  have e1 : cons true (rep q [false, true] (cons false blank)) = prs (q + 1) blank := by
    have h1 := rep_rotate q [true] [false, true] [true, false] rfl (cons false blank)
    have h2 : app [true] (cons false blank) = app [true, false] blank := rfl
    show app [true] _ = _
    rw [h1, h2, rep_app_comm]
  have e2 : ∀ X, cons true (rep (x + 1) [false, true] (cons true X)) = rep (x + 1) [true, false] (cons true (cons true X)) := by
    intro X
    exact rep_rotate (x + 1) [true] [false, true] [true, false] rfl (cons true X)
  rw [e2, e1] at h
  exact RG.of h

/-- **One pass, in closed form.**  Here u = 2t + 1, w = 2v + 1 and c = q + 1 - j. -/
theorem pass (L : Tape) (j t q c r v : Nat) (hc : j + c = q + 1) (hq : 1 ≤ q)
    (hT : 2 * t + 2 + c = 2 ^ r * (2 * v + 1)) :
    ∃ x', x' + (v + 3) = 4 + 2 ^ j * (2 * t + 1) + q + 2 + r ∧
      RG (ev (cons false (cons false (cons false L))) (4 + 2 ^ j * (2 * t + 1)) q) (ev L x' (v + 3)) 0 := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  generalize hp : 2 ^ j * (2 * t + 1) = p
  have h1 := ev_sweep L (1 + p) q'
  obtain ⟨a, ha, h2⟩ := fr_resets (2 * t + 1) blank L j 0 c
  rw [hp] at ha h2
  have e1 : 1 + p + 3 = 4 + p := by omega
  have e2 : 1 + p + 2 = 3 + p := by omega
  have e3 : q' + 2 = c + j := by omega
  rw [e1, e2, e3] at h1
  have h3 := fr_cycles (t + 2) L (sep (prs c blank)) a 0 0
  have e4 : 0 + 2 * (t + 2) = 3 + (2 * t + 1) := by omega
  rw [e4] at h3
  have h4 := cross (0 + (t + 2)) (cons false (cons true (rep (a + (t + 2)) [false, true] L))) (prs c blank)
  have h5 : RG (fr L (a + (t + 2)) (0 + (t + 2)) (prs 0 (sep (prs c blank))))
      (fr L (a + (t + 2)) (t + 3) (prs c blank)) 0 := by
    have e5 : 0 + (t + 2) = t + 2 := by omega
    rw [e5] at h4 ⊢
    exact RG.of h4
  have h6 := RG.go (RG.go (RG.go h1 h2) h3) h5
  rcases half c with ⟨k, hk | hk⟩
  · cases r with
    | zero => exfalso; rw [hk] at hT; simp at hT; omega
    | succ i =>
      have e6 : 2 ^ (i + 1) * (2 * v + 1) = 2 * (2 ^ i * (2 * v + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.mul_assoc]
      rw [e6] at hT
      obtain ⟨x, h7, h8⟩ := fr_ends L v i (a + (t + 2) + k - 1)
      generalize 2 ^ i * (2 * v + 1) = s at *
      have h9 := fr_end_even L (a + (t + 2)) (t + 3) k (by omega) (by omega)
      have e7 : t + 3 + k + 2 = 4 + s := by omega
      rw [e7] at h9
      refine ⟨x, by omega, ?_⟩
      rw [hk] at h6
      exact RG.go (RG.go h6 h9) h8
  · have hr : r = 0 := by
      cases r with
      | zero => rfl
      | succ i =>
        exfalso
        have e6 : 2 ^ (i + 1) * (2 * v + 1) = 2 * (2 ^ i * (2 * v + 1)) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.mul_assoc]
        rw [e6] at hT; omega
    subst hr
    simp at hT
    have h7 := fr_end_odd L (a + (t + 2)) (t + 3) k
    have e7 : t + 3 + k + 1 = v + 3 := by omega
    rw [e7] at h7
    refine ⟨a + (t + 2) + k + 1, by omega, ?_⟩
    rw [hk] at h6
    exact RG.go h6 h7

end H161169
