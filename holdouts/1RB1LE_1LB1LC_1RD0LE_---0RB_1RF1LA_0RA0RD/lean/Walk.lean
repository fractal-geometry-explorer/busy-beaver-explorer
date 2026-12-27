import Width
import TM.CommonWalk

/-!
# 1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD: DeepMind's map as a walk on one number

A step of `J` (`Width.lean`) only looks at the last binary digit of a count and at whether counts are small.  So all four counts can be
kept as `m n + b` with one common number `n`, whose digits are read from the end (`TM/CommonWalk.lean`), and many steps are made at once.
`trJ` is `J` on such pairs; it stops where digits are missing.
-/

set_option autoImplicit false

namespace H25239.Walk

open TM TM.CommonWalk DM

inductive Sy where
  | E (q : Bool) (a b c : L)
  | F (d k b c : L)

def up (l : L) (k : Nat) : L := ⟨l.m, l.b + k⟩
def dn (l : L) (k : Nat) : L := ⟨l.m, l.b - k⟩
def half (l : L) : L := ⟨l.m / 2, l.b / 2⟩
def tri (l : L) (k : Nat) : L := ⟨k * l.m, k * l.b⟩

def mkL (m b c : L) : Option Sy := if m.m % 2 = 0 then some (.E (decide (m.b % 2 = 1)) m b c) else none

def c0L (d a b : L) : Option Sy :=
  if a.m % 2 = 0 then
    if a.b % 2 = 0 then some (.F d (half a) b (cst 0))
    else if a = cst 3 then mkL (up (add d b 0) 2) (cst 3) (cst 0)
    else if ge 5 a then mkL (up d 1) (dn a 4) (up b 3)
    else none
  else none

/-- `J` on pairs. -/
def trJ : Sy → Option Sy
  | .E false a b c =>
    if a.m % 2 = 0 then
      if a.b % 2 = 0 then some (.F (cst 0) (half a) b c)
      else if a = cst 3 then mkL (up b 2) (up c 3) (cst 0)
      else none
    else none
  | .E true a b c =>
    if a = cst 0 then
      if b = cst 0 then if ge 1 c then mkL (up c 1) (cst 3) (cst 0) else none
      else if ge 1 b then c0L (cst 2) b c
      else none
    else if a.m % 2 = 0 then
      if a.b % 2 = 0 then if ge 1 a then some (.F (cst 1) (half a) b c) else none
      else if a = cst 3 then mkL (up b 3) (up c 3) (cst 0)
      else if ge 5 a then some (.E true (cst 3) (add b (tri (half (dn a 3)) 6) 0) c)
      else none
    else none
  | .F d k b c =>
    if k = cst 0 then
      if b = cst 0 then
        if c = cst 0 then mkL (up d 1) (cst 3) (cst 0)
        else if ge 1 c then some (.F (up d 1) (cst 0) c (cst 0))
        else none
      else if ge 1 b then c0L (up d 1) b c
      else none
    else if k = cst 1 then
      if d = cst 0 then mkL (up b 2) (up c 3) (cst 0)
      else if d = cst 1 then some (.E true (up b 4) c (cst 0))
      else if ge 2 d then mkL (dn d 1) (up b 4) c
      else none
    else if ge 2 k ∧ k.m % 2 = 0 then some (.F (add d (half k) 0) (cst (k.b % 2)) (add b (tri (half k) 3) 0) c)
    else none

def M : Model Sy where
  tr := trJ
  map g s := match s with
    | .E q a b c => .E q (g a) (g b) (g c)
    | .F d k b c => .F (g d) (g k) (g b) (g c)
  all g s := match s with
    | .E _ a b c => g a && g b && g c
    | .F d k b c => g d && g k && g b && g c
  least s := match s with
    | .E _ a b c => low (low a b) c
    | .F d k b c => low (low (low d k) b) c

/-! ## The pairs follow the map -/

inductive Is (n : Nat) : Sy → State → Prop
  | E {q : Bool} {a b c : L} {x y z : Nat} : V n a x → V n b y → V n c z → Is n (.E q a b c) (.E q x y z)
  | F {d k b c : L} {w x y z : Nat} : V n d w → V n k x → V n b y → V n c z → Is n (.F d k b c) (.F_even w x y z)

variable {n x y z w : Nat} {a b c d : L} {s : Sy}

theorem v_up (v : V n a x) (k : Nat) : V n (up a k) (x + k) := by unfold V up at *; push_cast; omega

theorem mk_ok (va : V n a x) (vb : V n b y) (vc : V n c z) (h : mkL a b c = some s) : Is n s (mkE x y z) := by
  unfold mkL at h
  split at h
  case isFalse => cases h
  next h1 =>
  cases h
  have h2 := (v_two va h1).1
  unfold mkE
  rw [show decide (x % 2 = 1) = decide (a.b % 2 = 1) by congr 1; simp only [eq_iff_iff]; omega]
  exact .E va vb vc

theorem c0_ok (hn : 2 ^ 27 ≤ n) (vd : V n d w) (va : V n a x) (vb : V n b y) (h : c0L d a b = some s) :
    ∃ g, enterF_c0 w x y = some g ∧ Is n s g := by
  unfold c0L at h
  unfold enterF_c0
  split at h
  case isFalse => cases h
  next h1 =>
  have h2 := v_two va h1
  split at h
  · cases h
    rw [ite_eq_left (by omega)]
    exact ⟨_, rfl, .F vd h2.2 vb (v_cst.mpr rfl)⟩
  rw [ite_eq_right (by omega)]
  split at h
  · next h3 =>
    have := v_k (k := 3) va h3
    subst this
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    exact ⟨_, rfl, mk_ok (v_up (v_add vd vb 0) 2) (v_cst.mpr rfl) (v_cst.mpr rfl) h⟩
  split at h
  · next h3 =>
    have := ge_ok hn (by omega) va h3
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨_, rfl, mk_ok (v_up vd 1) (v_sub va 4 (by omega)) (v_up vb 3) h⟩
  · cases h

theorem J_ok (hn : 2 ^ 27 ≤ n) {f : State} {s' : Sy} (hi : Is n s f) (h : trJ s = some s') : ∃ g, J f = some g ∧ Is n s' g := by
  have z0 : V n (cst 0) 0 := v_cst.mpr rfl
  have z1 : V n (cst 1) 1 := v_cst.mpr rfl
  have z2 : V n (cst 2) 2 := v_cst.mpr rfl
  have z3 : V n (cst 3) 3 := v_cst.mpr rfl
  cases hi with
  | @E q a b c x y z va vb vc =>
    cases q with
    | false =>
      simp only [trJ] at h
      simp only [J, next, enterF_d0]
      split at h
      case isFalse => cases h
      next h1 =>
      have h2 := v_two va h1
      split at h
      · cases h
        rw [ite_eq_left (by omega)]
        exact ⟨_, rfl, .F z0 h2.2 vb vc⟩
      split at h
      · next h3 =>
        have := v_k (k := 3) va h3
        subst this
        exact ⟨_, rfl, mk_ok (v_up vb 2) (v_up vc 3) z0 h⟩
      · cases h
    | true =>
      simp only [trJ] at h
      simp only [J]
      split at h
      · next h0 =>
        have := v_k (k := 0) va h0
        subst this
        rw [ite_eq_right (by omega)]
        split at h
        · next h1 =>
          have := v_k (k := 0) vb h1
          subst this
          split at h
          case isFalse => cases h
          next h2 =>
          obtain ⟨k, rfl⟩ : ∃ k, z = k + 1 := ⟨z - 1, by have := ge_ok hn (by omega) vc h2; omega⟩
          exact ⟨_, rfl, mk_ok (v_up vc 1) z3 z0 h⟩
        split at h
        · next h2 =>
          obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by have := ge_ok hn (by omega) vb h2; omega⟩
          exact c0_ok hn z2 vb vc h
        · cases h
      split at h
      case isFalse => cases h
      next h1 =>
      have h2 := v_two va h1
      split at h
      · split at h
        case isFalse => cases h
        next h4 =>
        cases h
        have := ge_ok hn (by omega) va h4
        rw [ite_eq_right (by omega)]
        obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
        simp only [next, enterF_d1]
        rw [ite_eq_left (by omega)]
        exact ⟨_, rfl, .F z1 h2.2 vb vc⟩
      split at h
      · next h3 =>
        have := v_k (k := 3) va h3
        subst this
        exact ⟨_, rfl, mk_ok (v_up vb 3) (v_up vc 3) z0 h⟩
      split at h
      · next h3 =>
        cases h
        have := ge_ok hn (by omega) va h3
        rw [ite_eq_left (by omega)]
        have h5 := (v_two (v_sub va 3 (by omega)) h1).2
        exact ⟨_, rfl, .E z3 (v_add vb (v_mul h5 6) 0) vc⟩
      · cases h
  | @F d k b c w x y z vd vk vb vc =>
    simp only [trJ] at h
    split at h
    · next h0 =>
      have := v_k (k := 0) vk h0
      subst this
      simp only [J]
      split at h
      · next h1 =>
        have := v_k (k := 0) vb h1
        subst this
        split at h
        · next h2 =>
          have := v_k (k := 0) vc h2
          subst this
          exact ⟨_, rfl, mk_ok (v_up vd 1) z3 z0 h⟩
        split at h
        · next h2 =>
          cases h
          obtain ⟨k, rfl⟩ : ∃ k, z = k + 1 := ⟨z - 1, by have := ge_ok hn (by omega) vc h2; omega⟩
          exact ⟨_, rfl, .F (v_up vd 1) z0 vc z0⟩
        · cases h
      split at h
      · next h2 =>
        obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by have := ge_ok hn (by omega) vb h2; omega⟩
        exact c0_ok hn (v_up vd 1) vb vc h
      · cases h
    split at h
    · next h0 =>
      have := v_k (k := 1) vk h0
      subst this
      simp only [J]
      split at h
      · next h1 =>
        have := v_k (k := 0) vd h1
        subst this
        exact ⟨_, rfl, mk_ok (v_up vb 2) (v_up vc 3) z0 h⟩
      split at h
      · next h1 =>
        cases h
        have := v_k (k := 1) vd h1
        subst this
        exact ⟨_, rfl, .E (v_up vb 4) vc z0⟩
      split at h
      · next h1 =>
        obtain ⟨k, rfl⟩ : ∃ k, w = k + 2 := ⟨w - 2, by have := ge_ok hn (by omega) vd h1; omega⟩
        exact ⟨_, rfl, mk_ok (v_sub vd 1 (by omega)) (v_up vb 4) vc h⟩
      · cases h
    split at h
    · next h0 =>
      cases h
      have h2 := v_two vk h0.2
      obtain ⟨k, rfl⟩ : ∃ k, x = k + 2 := ⟨x - 2, by have := ge_ok hn (by omega) vk h0.1; omega⟩
      simp only [J]
      refine ⟨_, rfl, ?_⟩
      rw [show k / 2 + 1 = (k + 2) / 2 by omega, show k % 2 = (k + 2) % 2 by omega]
      exact .F (v_add vd h2.2 0) (v_cst.mpr h2.1) (v_add vb (v_mul h2.2 3) 0) vc
    · cases h

theorem laws : Laws M Is fun f g => Star trans (enc f) (enc g) where
  map_is := by
    intro n n' g k s f hg hi hk
    cases hi <;> simp only [M, Bool.and_eq_true] at hk
    · next h1 h2 h3 => exact .E (hg _ _ hk.1.1 h1) (hg _ _ hk.1.2 h2) (hg _ _ hk.2 h3)
    · next h1 h2 h3 h4 => exact .F (hg _ _ hk.1.1.1 h1) (hg _ _ hk.1.1.2 h2) (hg _ _ hk.1.2 h3) (hg _ _ hk.2 h4)
  all_true s := by cases s <;> rfl
  tr_ok := by
    intro n s s' f hn hi ht
    obtain ⟨g, h1, h2⟩ := J_ok hn hi ht
    exact ⟨g, J_star _ _ h1, h2⟩

/-- The largest count is the number. -/
def lift : State → Sy × Nat
  | .E q a b c => let N := Nat.max (Nat.max a b) c; (.E q (symb N a) (symb N b) (symb N c), N)
  | .F_even d k b c => let N := Nat.max (Nat.max (Nat.max d k) b) c; (.F (symb N d) (symb N k) (symb N b) (symb N c), N)

theorem lift_is (f : State) : Is (lift f).2 (lift f).1 f := by
  cases f
  · exact .E (symb_v _ _) (symb_v _ _) (symb_v _ _)
  · exact .F (symb_v _ _) (symb_v _ _) (symb_v _ _) (symb_v _ _)

/-- The tape right of the head. -/
def right : State → CommonWalk.Side
  | .E false a b c => [(1, a), (1, b), (1, c)]
  | .E true a b c => [(2, a), (1, b), (1, c)]
  | .F_even _ k b c => [(0, 2 * k), (1, b), (1, c)]

def rightL : Sy → SideL
  | .E false a b c => [(1, a), (1, b), (1, c)]
  | .E true a b c => [(2, a), (1, b), (1, c)]
  | .F _ k b c => [(0, ⟨2 * k.m, 2 * k.b⟩), (1, b), (1, c)]

theorem right_dec (f : State) : (enc f).r = dec (right f) := by
  cases f with
  | E q => cases q <;> rfl
  | F_even => rfl

theorem right_is {f : State} (h : Is n s f) : Each n (rightL s) (right f) := by
  cases h with
  | @E q _ _ _ _ _ _ h1 h2 h3 => cases q <;> exact .cons h1 (.cons h2 (.cons h3 .nil))
  | F _ h2 h3 h4 => exact .cons (v_mul h2 2) (.cons h3 (.cons h4 .nil))

/-- `m` steps of `J` one by one, then jumps until the unread number has more than `B` binary digits; some block is then longer than `10^e`. -/
def far (e B m f : Nat) : Bool := match itr m start with
  | none => false
  | some g => match FallWalk.run (walk M) B f (.go (lift g).1) (lift g).2 with
    | none => false
    | some (s, n) => above (10 ^ e) n (rightL s.st)

/-- **Bounded run.** If `far e B m f` evaluates to `true`, the machine does not halt in its first `10^e` steps. -/
theorem far_sound {e B m f : Nat} (h : far e B m f = true) : ∀ t, t ≤ 10 ^ e → ∃ c, steps t init = some c := by
  unfold far at h
  split at h
  · cases h
  next g h0 =>
  split at h
  · cases h
  next s n hw =>
  have h1 : steps 12 init = some (enc start) := by
    have h := blank_E
    rw [show (⟨blank, cons false (cons false (cons true (cons true (cons true blank)))), .E⟩ : Config) = enc start by
      simp only [start]; enc_norm] at h
    exact h
  have hR := rule laws (A := fun f => Star trans init (enc f)) (fun _ _ h1 h2 => star_trans h1 h2)
  obtain ⟨⟨f', hi, t, ht⟩, -⟩ := FallWalk.run_sound mul_pos hR B f _ _ _ _ hw ⟨g, lift_is g, star_trans ⟨12, h1⟩ (reach m _ _ h0)⟩
  obtain ⟨i, h2, h3⟩ := above_far (right_is hi) h
  rw [← right_dec] at h3
  exact TM.PowSieve.runs_to fun _ => ⟨t, _, Nat.le_trans h2 (TM.PowSieve.time_ge ht (.inr h3)), ht⟩

end H25239.Walk

#print axioms H25239.Walk.far_sound
