import Machine
import ReChain
import Ovf
import Room
import Reread

/-!
# 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---: the far end from one overflow to the next

Read from the far end, the chain at an overflow of the run is a top run of `k` digits 1 and then the rows
`0 T 1` or `0 1 T` (`T` the block `110`), README "A budget for the long P2s". This file follows those rows through
`casc` (`Ovf.lean`), a fill of the re-typed chain to its capacity and the re-reader `rr` (`Reread.lean`), for every
chain in front of them:

* `far_0T1`: top run `k` odd, then `0 T 1` and one more digit: the next chain has top run `k`, then `0 1 T`;
* `far_01T`: top run `k` odd, then `0 1 T` and two more digits: the next chain has top run `k + 2`, then `0 T`.

So the top run never shrinks, its length stays odd, and it gains two digits every second overflow. The one
hypothesis on the rest of the chain is `Lip`: one more call at the head passes at most one more call to the far
rows (`lip_of_slope` gives a check that can be computed). Kernel only.
-/

namespace H122751

open TM

/-! ## Binary digit rows -/

def b2 (v : Nat) : Bool := v % 2 == 1

theorem b2_toNat (v : Nat) : (b2 v).toNat = v % 2 := bool_mod v

/-- `K` re-typed digits `t6` holding the number `v`, lowest digit nearest the head. -/
def bits6 : Nat → Nat → List PR
  | 0, _ => []
  | K + 1, v => .r (.t6 (b2 v)) :: bits6 K (v / 2)

/-- The far rows behind the multiplier: a `t16` digit and `K + 1` digits `t6`, holding `v`. -/
def deep (K v : Nat) : List PR := .r (.t16 (b2 v)) :: bits6 (K + 1) (v / 2)

theorem bits6_some : ∀ (K v n : Nat), v + n < 2 ^ K → pabsorb (bits6 K v) n = some (bits6 K (v + n)) := by
  intro K
  induction K with
  | zero =>
    intro v n h
    rw [Nat.pow_zero] at h
    have : n = 0 := by omega
    subst this
    simp [bits6, pabsorb]
  | succ K ih =>
    intro v n h
    rw [Nat.pow_succ] at h
    have e : v / 2 + (v % 2 + n) / 2 = (v + n) / 2 := by omega
    have e2 : (v % 2 + n) % 2 = (v + n) % 2 := by omega
    simp only [bits6, pabsorb, PR.carry, TReg.carry, PR.upd, TReg.upd, b2_toNat]
    rw [ih (v / 2) ((v % 2 + n) / 2) (by omega), e, e2]
    rfl

theorem bits6_none : ∀ (K v n : Nat), v < 2 ^ K → 2 ^ K ≤ v + n → pabsorb (bits6 K v) n = none := by
  intro K
  induction K with
  | zero =>
    intro v n h h2
    rw [Nat.pow_zero] at h h2
    have : n ≠ 0 := by omega
    simp [bits6, pabsorb, this]
  | succ K ih =>
    intro v n h h2
    rw [Nat.pow_succ] at h h2
    simp only [bits6, pabsorb, PR.carry, TReg.carry, PR.upd, TReg.upd, b2_toNat]
    rw [ih (v / 2) ((v % 2 + n) / 2) (by omega) (by omega)]
    rfl

theorem deep_some (K v n : Nat) (h : v + n < 2 ^ (K + 2)) : pabsorb (deep K v) n = some (deep K (v + n)) := by
  rw [Nat.pow_succ] at h
  have e : v / 2 + (v % 2 + n) / 2 = (v + n) / 2 := by omega
  have e2 : (v % 2 + n) % 2 = (v + n) % 2 := by omega
  simp only [deep, pabsorb, PR.carry, TReg.carry, PR.upd, TReg.upd, b2_toNat]
  have := bits6_some (K + 1) (v / 2) ((v % 2 + n) / 2) (by omega)
  rw [this, e, e2]
  rfl

theorem deep_none (K v n : Nat) (h : v < 2 ^ (K + 2)) (h2 : 2 ^ (K + 2) ≤ v + n) : pabsorb (deep K v) n = none := by
  rw [Nat.pow_succ] at h h2
  simp only [deep, pabsorb, PR.carry, TReg.carry, PR.upd, TReg.upd, b2_toNat]
  have := bits6_none (K + 1) (v / 2) ((v % 2 + n) / 2) (by omega) (by omega)
  rw [this]
  rfl

theorem bits6_zero : ∀ K, bits6 K 0 = List.replicate K t6f := by
  intro K
  induction K with
  | zero => rfl
  | succ K ih => simp [bits6, ih, List.replicate_succ, t6f, b2]

theorem deep_zero (K : Nat) : deep K 0 = .r (.t16 false) :: t6f :: List.replicate K t6f := by
  simp [deep, bits6, bits6_zero, b2, t6f]

theorem two_pow_ge (K : Nat) : 4 ≤ 2 ^ (K + 2) := by
  have := Nat.two_pow_pos K
  rw [Nat.pow_succ, Nat.pow_succ]; omega

/-! ## Calls through the rows in front -/

/-- The calls `n` calls at the head pass behind the rows `A`. -/
def thru : List PR → Nat → Nat
  | [], n => n
  | r :: rs, n => thru rs (r.carry n)

def updL : List PR → Nat → List PR
  | [], _ => []
  | r :: rs, n => r.upd n :: updL rs (r.carry n)

theorem updL_length : ∀ (A : List PR) (n : Nat), (updL A n).length = A.length := by
  intro A
  induction A with
  | nil => intro n; rfl
  | cons r A ih => intro n; simp [updL, ih]

theorem pabsorb_append : ∀ (A B : List PR) (n : Nat),
    pabsorb (A ++ B) n = (pabsorb B (thru A n)).map (fun B' => updL A n ++ B') := by
  intro A
  induction A with
  | nil => intro B n; simp [thru, updL]
  | cons r A ih =>
    intro B n
    simp only [List.cons_append, pabsorb, thru, updL, ih, Option.map_map]
    rfl

theorem t7_deep (K v c : Nat) (hv : v < 2 ^ (K + 2)) :
    pabsorb (.r .t7 :: deep K v) c =
      if v + 3 * c < 2 ^ (K + 2) then some (.r .t7 :: deep K (v + 3 * c)) else none := by
  simp only [pabsorb, PR.carry, TReg.carry, PR.upd, TReg.upd]
  split
  · next h => rw [deep_some K v (3 * c) h]; rfl
  · next h => rw [deep_none K v (3 * c) hv (by omega)]; rfl

theorem absorb_some (F : List PR) (K v c : Nat) (r2 : List PR) (hv : v < 2 ^ (K + 2))
    (h : pabsorb (F ++ .r .t7 :: deep K v) c = some r2) :
    v + 3 * thru F c < 2 ^ (K + 2) ∧ r2 = updL F c ++ .r .t7 :: deep K (v + 3 * thru F c) := by
  rw [pabsorb_append, t7_deep K v _ hv] at h
  split at h
  · next hc => simp at h; exact ⟨hc, h.symm⟩
  · simp at h

theorem absorb_none (F : List PR) (K v c : Nat) (hv : v < 2 ^ (K + 2))
    (h : pabsorb (F ++ .r .t7 :: deep K v) c = none) : 2 ^ (K + 2) ≤ v + 3 * thru F c := by
  rw [pabsorb_append, t7_deep K v _ hv] at h
  split at h
  · simp at h
  · omega

/-! ## The invariant of the cascade: a multiplier `t7` in front of the far rows -/

def rowsOf : Res → List PR
  | .brk _ rows => rows
  | .abs rows => rows

/-- `n + 1` rows, the multiplier `t7`, and the far rows holding a number that is 2 mod 3. -/
def FarGood (K n : Nat) (rows : List PR) : Prop :=
  ∃ F v, F.length = n + 1 ∧ rows = F ++ .r .t7 :: deep K v ∧ v % 3 = 2 ∧ v < 2 ^ (K + 2)

theorem fargood_cons (K n : Nat) (r : PR) (rows : List PR) (h : FarGood K n rows) : FarGood K (n + 1) (r :: rows) := by
  obtain ⟨F, v, hl, rfl, h3, hv⟩ := h
  exact ⟨r :: F, v, by simp [hl], rfl, h3, hv⟩

theorem fargood_abs (K n c : Nat) (rows r2 : List PR) (h : FarGood K n rows) (hp : pabsorb rows c = some r2) :
    FarGood K n r2 := by
  obtain ⟨F, v, hl, rfl, h3, hv⟩ := h
  obtain ⟨hc, rfl⟩ := absorb_some F K v c r2 hv hp
  exact ⟨updL F c, v + 3 * thru F c, by rw [updL_length, hl], rfl, by omega, hc⟩

theorem fargood_head (K n : Nat) (f a b : PR) (rest : List PR) (h : FarGood K n (f :: rest)) :
    FarGood K (n + 1) (a :: b :: rest) := by
  obtain ⟨F, v, hl, he, h3, hv⟩ := h
  cases F with
  | nil => simp at hl
  | cons f0 F' =>
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨_, rfl⟩ := he
    exact ⟨a :: b :: F', v, by simpa using hl, rfl, h3, hv⟩

theorem fargood_cstep (K n : Nat) (x : TReg) (m m' : Nat) (o o' : Res) (h : cstep x m o = some (m', o'))
    (hg : FarGood K n (rowsOf o)) : FarGood K (n + 1) (rowsOf o') := by
  unfold cstep at h
  split at h
  all_goals simp only [rowsOf] at hg ⊢
  all_goals repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨_, rfl⟩ := h
       first
         | exact fargood_cons _ _ _ _ hg
         | exact fargood_head _ _ _ _ _ _ hg)
    | (obtain ⟨r2, hp, he⟩ := Option.map_eq_some_iff.mp h
       simp only [Prod.mk.injEq] at he
       obtain ⟨_, rfl⟩ := he
       exact fargood_cons _ _ _ _ (fargood_abs _ _ _ _ _ hg hp))
    | trace_state

/-! ## `casc` row by row -/

theorem casc_nil_inv (k m : Nat) (o : Res) (h : casc [] k = some (m, o)) :
    m = 0 ∧ o = .brk .D (List.replicate k t6f) := by
  simp only [casc] at h
  split at h
  · simp at h; exact ⟨h.1.symm, h.2.symm⟩
  · simp at h

theorem casc_cons_inv (x : TReg) (rs : List TReg) (k m : Nat) (o : Res) (h : casc (x :: rs) k = some (m, o)) :
    ∃ m0 o0, casc rs k = some (m0, o0) ∧ cstep x m0 o0 = some (m, o) := by
  simp only [casc] at h
  split at h
  · simp at h
  · next m0 o0 h0 =>
    split at h
    · simp at h
    · next m1 o1 h1 =>
      split at h
      · simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨m0, o0, h0, h1⟩
      · simp at h

theorem casc_front (K : Nat) (base : List TReg) (k : Nat) : ∀ (front : List TReg) (m : Nat) (o : Res),
    casc (front ++ base) k = some (m, o) →
    ∃ m0 o0, casc base k = some (m0, o0) ∧ (FarGood K 0 (rowsOf o0) → FarGood K front.length (rowsOf o)) := by
  intro front
  induction front with
  | nil => intro m o h; exact ⟨m, o, h, fun g => g⟩
  | cons x front ih =>
    intro m o h
    obtain ⟨m1, o1, h1, hs⟩ := casc_cons_inv x (front ++ base) k m o h
    obtain ⟨m0, o0, h0, hg⟩ := ih m1 o1 h1
    exact ⟨m0, o0, h0, fun g => fargood_cstep K _ x m1 m o1 o hs (hg g)⟩

/-- Top run, then `0 T 1` and a digit: the far rows are `t7` in front of `deep k 2`. -/
theorem base_0T1 (k : Nat) (c : Bool) (m : Nat) (o : Res)
    (h : casc [.t0 c, .t0 true, .t1, .t0 false] k = some (m, o)) : FarGood k 0 (rowsOf o) := by
  obtain ⟨m3, o3, h3, s4⟩ := casc_cons_inv _ _ k m o h
  obtain ⟨m2, o2, h2, s3⟩ := casc_cons_inv _ _ k m3 o3 h3
  obtain ⟨m1, o1, h1, s2⟩ := casc_cons_inv _ _ k m2 o2 h2
  obtain ⟨m0, o0, h0, s1⟩ := casc_cons_inv _ _ k m1 o1 h1
  obtain ⟨rfl, rfl⟩ := casc_nil_inv k m0 o0 h0
  simp [cstep] at s1
  obtain ⟨rfl, rfl⟩ := s1
  simp [cstep] at s2
  obtain ⟨rfl, rfl⟩ := s2
  have hz : PR.r (TReg.t16 false) :: t6f :: List.replicate k t6f = deep k 0 := (deep_zero k).symm
  have h4 := two_pow_ge k
  simp only [cstep, hz, deep_some k 0 2 (by omega), Option.map_some, Option.some.injEq, Prod.mk.injEq] at s3
  obtain ⟨rfl, rfl⟩ := s3
  simp [cstep] at s4
  obtain ⟨_, rfl⟩ := s4
  exact ⟨[t6f], 2, rfl, rfl, rfl, by omega⟩

/-- Top run, then `0 1 T` and two digits: the far rows are `t7` in front of `deep (k + 1) 2`. -/
theorem base_01T (k : Nat) (c c2 : Bool) (m : Nat) (o : Res)
    (h : casc [.t0 c2, .t0 c, .t1, .t0 true, .t0 false] k = some (m, o)) : FarGood (k + 1) 0 (rowsOf o) := by
  obtain ⟨m4, o4, h4, s5⟩ := casc_cons_inv _ _ k m o h
  obtain ⟨m3, o3, h3, s4⟩ := casc_cons_inv _ _ k m4 o4 h4
  obtain ⟨m2, o2, h2, s3⟩ := casc_cons_inv _ _ k m3 o3 h3
  obtain ⟨m1, o1, h1, s2⟩ := casc_cons_inv _ _ k m2 o2 h2
  obtain ⟨m0, o0, h0, s1⟩ := casc_cons_inv _ _ k m1 o1 h1
  obtain ⟨rfl, rfl⟩ := casc_nil_inv k m0 o0 h0
  simp [cstep] at s1
  obtain ⟨rfl, rfl⟩ := s1
  simp [cstep] at s2
  obtain ⟨rfl, rfl⟩ := s2
  simp [cstep] at s3
  obtain ⟨rfl, rfl⟩ := s3
  have hz : PR.r (TReg.t16 false) :: t6f :: t6f :: List.replicate k t6f = deep (k + 1) 0 := by
    rw [deep_zero, List.replicate_succ]
  have hp := two_pow_ge (k + 1)
  simp only [cstep, hz, deep_some (k + 1) 0 2 (by omega), Option.map_some, Option.some.injEq, Prod.mk.injEq] at s4
  obtain ⟨rfl, rfl⟩ := s4
  simp [cstep] at s5
  obtain ⟨_, rfl⟩ := s5
  exact ⟨[t6f], 2, rfl, rfl, rfl, by omega⟩

/-! ## Filling to capacity -/

/-- One more call at the head passes at most one more call behind the rows. -/
def Lip (F : List PR) : Prop := ∀ n, thru F (n + 1) ≤ thru F n + 1

theorem two_pow_mod3 : ∀ n, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ]
    split at ih <;> split <;> omega

/-- The number the far rows hold when the chain is full. -/
def vmax (K : Nat) : Nat := if K % 2 = 1 then 2 ^ (K + 2) - 3 else 2 ^ (K + 2) - 2

theorem max_fill (F : List PR) (K v n : Nat) (full : List PR) (hv : v < 2 ^ (K + 2)) (h3 : v % 3 = 2)
    (hl : Lip F) (hf : pabsorb (F ++ .r .t7 :: deep K v) n = some full)
    (hmax : pabsorb (F ++ .r .t7 :: deep K v) (n + 1) = none) :
    full = updL F n ++ .r .t7 :: deep K (vmax K) := by
  obtain ⟨hc, rfl⟩ := absorb_some F K v n full hv hf
  have hn := absorb_none F K v (n + 1) hv hmax
  have h1 := hl n
  have hm := two_pow_mod3 (K + 2)
  have e : v + 3 * thru F n = vmax K := by
    unfold vmax
    split at hm <;> split <;> omega
  rw [e]

/-! ## Re-reading the far rows -/

theorem rr_append_inv : ∀ (A B : List PR) (W : List TReg) (p : Pd), rr (A ++ B) = some (W, p) →
    ∃ W0 p0 W1, rr B = some (W0, p0) ∧ W = W1 ++ W0 := by
  intro A
  induction A with
  | nil => intro B W p h; exact ⟨W, p, [], h, rfl⟩
  | cons a A ih =>
    intro B W p h
    simp only [List.cons_append, rr] at h
    split at h
    · simp at h
    · next W' p' h' =>
      obtain ⟨W0, p0, W1, hB, rfl⟩ := ih B W' p' h'
      split at h
      · simp at h
      · next w p'' _ =>
        simp at h
        obtain ⟨rfl, _⟩ := h
        cases w with
        | none => exact ⟨W0, p0, W1, hB, rfl⟩
        | some w => exact ⟨W0, p0, w :: W1, hB, rfl⟩

theorem bits6_ones : ∀ K, bits6 K (2 ^ K - 1) = List.replicate K (.r (.t6 true)) := by
  intro K
  induction K with
  | zero => rfl
  | succ K ih =>
    have hp := Nat.two_pow_pos K
    have e1 : (2 ^ (K + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
    have e2 : (2 ^ (K + 1) - 1) / 2 = 2 ^ K - 1 := by rw [Nat.pow_succ]; omega
    simp [bits6, b2, e1, e2, ih, List.replicate_succ]

theorem rr_ones : ∀ K, rr (List.replicate K (.r (.t6 true))) = some (List.replicate K (.t0 true), .onezero) := by
  intro K
  induction K with
  | zero => rfl
  | succ K ih => simp [List.replicate_succ, rr, ih, rrStep, optCons]

theorem rr_far_odd (K : Nat) (h : K % 2 = 1) :
    rr (.r .t7 :: deep K (vmax K)) = some (.t1 :: .t0 true :: .t0 false :: List.replicate K (.t0 true), .onezero) := by
  have hp := Nat.two_pow_pos K
  have e0 : vmax K = 2 ^ K * 4 - 3 := by unfold vmax; rw [Nat.pow_succ, Nat.pow_succ]; split <;> omega
  have e1 : (2 ^ K * 4 - 3) % 2 = 1 := by omega
  have e2 : (2 ^ K * 4 - 3) / 2 % 2 = 0 := by omega
  have e3 : (2 ^ K * 4 - 3) / 2 / 2 = 2 ^ K - 1 := by omega
  simp [deep, bits6, b2, e0, e1, e2, e3, bits6_ones, rr, rr_ones, rrStep, optCons]

theorem rr_far_even (K : Nat) (h : K % 2 = 0) :
    rr (.r .t7 :: deep K (vmax K)) = some (.t1 :: .t0 false :: List.replicate (K + 1) (.t0 true), .onezero) := by
  have hp := Nat.two_pow_pos K
  have e0 : vmax K = 2 ^ (K + 1) * 2 - 2 := by unfold vmax; rw [Nat.pow_succ]; split <;> omega
  have e1 : (2 ^ (K + 1) * 2 - 2) % 2 = 0 := by omega
  have e2 : (2 ^ (K + 1) * 2 - 2) / 2 = 2 ^ (K + 1) - 1 := by have := Nat.two_pow_pos (K + 1); omega
  rw [deep, e0, e2, bits6_ones]
  simp [b2, e1, rr, rr_ones, rrStep, optCons]

/-! ## The far end from one overflow to the next -/

theorem far_next (K : Nat) (base front : List TReg) (k m : Nat) (o : Res)
    (hb : ∀ m0 o0, casc base k = some (m0, o0) → FarGood K 0 (rowsOf o0))
    (hc : casc (front ++ base) k = some (m, o))
    (hl : Lip ((rowsOf o).take (front.length + 1)))
    (n : Nat) (full : List PR) (hf : pabsorb (rowsOf o) n = some full) (hmax : pabsorb (rowsOf o) (n + 1) = none)
    (W : List TReg) (p : Pd) (hr : rr full = some (W, p)) :
    ∃ W1 p0, rr (.r .t7 :: deep K (vmax K)) = some (W.drop W1, p0) ∧ W1 ≤ W.length := by
  obtain ⟨m0, o0, h0, hg⟩ := casc_front K base k front m o hc
  obtain ⟨F, v, hlen, he, h3, hv⟩ := hg (hb m0 o0 h0)
  rw [he] at hf hmax hl
  rw [← hlen, List.take_left'  rfl] at hl
  have := max_fill F K v n full hv h3 hl hf hmax
  rw [this] at hr
  obtain ⟨W0, p0, W1, hB, rfl⟩ := rr_append_inv _ _ W p hr
  exact ⟨W1.length, p0, by simpa using hB, by simp⟩

/-- **Top run `k` odd, then `0 T 1` and a digit**: after the overflow, a fill to capacity and the re-reading, the
chain is again a top run of `k` digits 1, now followed by `0 1 T`. -/
theorem far_0T1 (k : Nat) (hk : k % 2 = 1) (front : List TReg) (c : Bool) (m : Nat) (o : Res)
    (hc : casc (front ++ [.t0 c, .t0 true, .t1, .t0 false]) k = some (m, o))
    (hl : Lip ((rowsOf o).take (front.length + 1)))
    (n : Nat) (full : List PR) (hf : pabsorb (rowsOf o) n = some full) (hmax : pabsorb (rowsOf o) (n + 1) = none)
    (W : List TReg) (p : Pd) (hr : rr full = some (W, p)) :
    ∃ W1, W = W1 ++ .t1 :: .t0 true :: .t0 false :: List.replicate k (.t0 true) := by
  obtain ⟨d, p0, h1, h2⟩ := far_next k _ front k m o (fun m0 o0 h => base_0T1 k c m0 o0 h) hc hl n full hf hmax W p hr
  rw [rr_far_odd k hk] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  exact ⟨W.take d, by rw [h1.1, List.take_append_drop]⟩

/-- **Top run `k` odd, then `0 1 T` and two digits**: the next chain has a top run of `k + 2` digits 1, followed
by `0 T`. -/
theorem far_01T (k : Nat) (hk : k % 2 = 1) (front : List TReg) (c c2 : Bool) (m : Nat) (o : Res)
    (hc : casc (front ++ [.t0 c2, .t0 c, .t1, .t0 true, .t0 false]) k = some (m, o))
    (hl : Lip ((rowsOf o).take (front.length + 1)))
    (n : Nat) (full : List PR) (hf : pabsorb (rowsOf o) n = some full) (hmax : pabsorb (rowsOf o) (n + 1) = none)
    (W : List TReg) (p : Pd) (hr : rr full = some (W, p)) :
    ∃ W1, W = W1 ++ .t1 :: .t0 false :: List.replicate (k + 2) (.t0 true) := by
  obtain ⟨d, p0, h1, h2⟩ := far_next (k + 1) _ front k m o (fun m0 o0 h => base_01T k c c2 m0 o0 h) hc hl n full hf
    hmax W p hr
  rw [rr_far_even (k + 1) (by omega)] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  exact ⟨W.take d, by rw [h1.1, List.take_append_drop]⟩

/-! ## A check for `Lip` that can be computed -/

/-- How many more calls a row passes behind for `d` more calls in front, at most. -/
def PR.slope : PR → Nat → Nat
  | .j, d => (d + 3) / 2
  | .r x, d => if x.carry 1 = 3 then 3 * d else (d + 1) / 2

def slope : List PR → Nat → Nat
  | [], d => d
  | r :: rs, d => slope rs (r.slope d)

theorem carry_slope (r : PR) (n d : Nat) : r.carry (n + d) ≤ r.carry n + r.slope d := by
  cases r with
  | j =>
    cases n with
    | zero =>
      cases d with
      | zero => simp [PR.carry]
      | succ d => simp [PR.carry, PR.slope]; omega
    | succ n =>
      have : n + 1 + d = (n + d) + 1 := by omega
      rw [this]; simp [PR.carry, PR.slope]; omega
  | r x =>
    cases x <;> simp [PR.carry, TReg.carry, PR.slope] <;> (try rename_i b; cases b <;> simp) <;> omega

theorem thru_mono : ∀ (F : List PR) (a b : Nat), a ≤ b → thru F a ≤ thru F b := by
  intro F
  induction F with
  | nil => intro a b h; exact h
  | cons r F ih => intro a b h; exact ih _ _ (pr_carry_mono r h)

theorem thru_slope : ∀ (F : List PR) (n d : Nat), thru F (n + d) ≤ thru F n + slope F d := by
  intro F
  induction F with
  | nil => intro n d; exact Nat.le_refl _
  | cons r F ih =>
    intro n d
    exact Nat.le_trans (thru_mono F _ _ (carry_slope r n d)) (ih _ _)

/-- `slope F 1 ≤ 1` (every multiplier of `F` has two digits behind it, every junction one) gives `Lip F`. -/
theorem lip_of_slope (F : List PR) (h : slope F 1 ≤ 1) : Lip F := fun n =>
  Nat.le_trans (thru_slope F n 1) (by omega)

end H122751
