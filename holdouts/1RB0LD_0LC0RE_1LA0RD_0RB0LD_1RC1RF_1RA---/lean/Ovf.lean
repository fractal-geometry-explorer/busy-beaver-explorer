import Machine
import ChainRules
import Chain
import Overflow
import ReType
import ReTable
import ReChain
import Reset
import Break

/-!
# 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---: the overflow of a whole chain

At an overflow the tape left of the engine is a chain of Q0 rows, digits `1000`/`1010` (`t0`) and multipliers `110`
(`t1`), in front of a top run of `k` digits 1 and the end `1 0` (README, "The overflow resets the top run").
`casc rs k` follows the overflow through such a chain region by region with the break table (`Break.lean`): how many
Q0 calls `m` the chain still takes normally, and what the next call does, either a break script answering `a` in
front of a re-typed table chain (`Res.brk`), or a normal Q0 call after which the break was absorbed on the way
(`Res.abs`). Re-typed chains use the rows of the re-typing table plus one more region, the junction `110` in front
of a Q2 tape (`PR.j`, a Q0 digit holding 3).

`casc` returns `none` when a check fails (a row list that does not fit, or a carry that would leave the re-typed
chain), so `ovf` holds for every chain on which it returns a result: **the reset after an overflow, for every chain
shape, as long as the re-typed chain has room for the calls the cascade makes into it.** The run's 464 overflows
logged to 5.4·10^279 steps all pass it, and it predicts their tapes cell for cell (`py/transient/casc.py`).
Kernel only.
-/

namespace H122751

open TM

/-! ## Re-typed chains with the junction -/

/-- A region of a re-typed chain: a row of the re-typing table, or the junction `110` in front of a Q2 tape. -/
inductive PR where
  | r (x : TReg)
  | j

def PR.ty : PR → Nat
  | .r x => x.ty
  | .j => 0

def PR.nx : PR → Nat
  | .r x => x.nx
  | .j => 2

/-- The junction holds 3: its first call passes two calls behind and leaves the digit `000`. -/
def PR.carry : PR → Nat → Nat
  | .r x, n => x.carry n
  | .j, 0 => 0
  | .j, n + 1 => 2 + (false.toNat + n) / 2

def PR.upd : PR → Nat → PR
  | .r x, n => .r (x.upd n)
  | .j, 0 => .j
  | .j, n + 1 => .r (.t4 ((false.toNat + n) % 2 == 1))

def PR.enc : PR → Tape → Tape
  | .r x, L => x.enc L
  | .j, L => cons false (cons true (cons true L))

def pencs : List PR → Tape → Tape
  | [], L => L
  | r :: rs, L => r.enc (pencs rs L)

def pabsorb : List PR → Nat → Option (List PR)
  | [], n => if n = 0 then some [] else none
  | r :: rs, n => (pabsorb rs (r.carry n)).map (fun rs' => r.upd n :: rs')

def PWF : List PR → Prop
  | [] => True
  | [_] => True
  | r :: r2 :: rs => r2.ty = r.nx ∧ PWF (r2 :: rs)

def pwfb : List PR → Bool
  | [] => true
  | [_] => true
  | r :: r2 :: rs => r2.ty == r.nx && pwfb (r2 :: rs)

def headIs (t : Nat) : List PR → Bool
  | [] => true
  | r :: _ => r.ty == t

theorem pwfb_spec : ∀ rs : List PR, pwfb rs = true → PWF rs
  | [], _ => trivial
  | [_], _ => trivial
  | r :: r2 :: rs, h => by
    simp only [pwfb, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, pwfb_spec (r2 :: rs) h.2⟩

theorem headIs_spec (t : Nat) (rs : List PR) (h : headIs t rs = true) : ∀ r ∈ rs.head?, r.ty = t := by
  cases rs with
  | nil => intro r hr; simp at hr
  | cons r rs =>
    intro r2 hr
    simp only [List.head?, Option.mem_def, Option.some.injEq] at hr
    subst hr
    simpa [headIs] using h

theorem pn_cat {P : Tape → Tape → Prop} : ∀ (a b : Nat) (L L1 L2 : Tape), Pn P a L L1 → Pn P b L1 L2 →
    Pn P (a + b) L L2 := by
  intro a
  induction a with
  | zero =>
    intro b L L1 L2 h1 h2
    have h1' : L = L1 := h1
    subst h1'; rw [Nat.zero_add]; exact h2
  | succ a ih =>
    intro b L L1 L2 h1 h2
    obtain ⟨M, hM, h3⟩ := h1
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact ⟨M, hM, ih b M L1 L2 h3 h2⟩

theorem preg_n (r : PR) (n : Nat) (L L' : Tape) (h : Pn (QT r.nx) (r.carry n) L L') :
    Pn (QT r.ty) n (r.enc L) ((r.upd n).enc L') := by
  cases r with
  | r x => exact treg_n x n L L' h
  | j =>
    cases n with
    | zero =>
      have h' : L = L' := h
      subst h'; rfl
    | succ n =>
      obtain ⟨L2, h2, h3⟩ := pn_add 2 ((false.toNat + n) / 2) L L' h
      have hq : Q0 (cons false (cons true (cons true L))) ((TReg.t4 false).enc L2) := jn_q0 L L2 h2
      have hr := treg_n (TReg.t4 false) n L2 L' h3
      have := pn_cat 1 n _ _ _ ⟨_, hq, rfl⟩ hr
      rw [show 1 + n = n + 1 by omega] at this
      exact this

/-- `n` calls into a fitting re-typed chain do what `pabsorb` computes. -/
theorem pchain_n : ∀ (rs : List PR) (t : Nat), PWF rs → (∀ r ∈ rs.head?, r.ty = t) →
    ∀ (n : Nat) (rs' : List PR) (L : Tape), pabsorb rs n = some rs' →
      Pn (QT t) n (pencs rs L) (pencs rs' L) := by
  intro rs
  induction rs with
  | nil =>
    intro t _ _ n rs' L h
    simp only [pabsorb] at h
    by_cases hn : n = 0
    · subst hn; simp at h; subst h; rfl
    · simp [hn] at h
  | cons r rs ih =>
    intro t hwf hty n rs' L h
    simp only [pabsorb, Option.map_eq_some_iff] at h
    obtain ⟨rs2, h2, h3⟩ := h
    subst h3
    have hwf' : PWF rs := by
      cases rs with
      | nil => trivial
      | cons r2 rs => exact hwf.2
    have hty' : ∀ r2 ∈ rs.head?, r2.ty = r.nx := by
      cases rs with
      | nil => intro r2 hr; simp at hr
      | cons r2 rs => intro r3 hr; simp at hr; subst hr; exact hwf.1
    have := preg_n r n (pencs rs L) (pencs rs2 L) (ih r.nx hwf' hty' (r.carry n) rs2 L h2)
    have ht : r.ty = t := hty r (by simp)
    rw [ht] at this
    exact this

/-! ## The cascade -/

/-- What the next call does after the chain's normal calls: a break script answering `a` in front of a re-typed
chain, or a normal Q0 call that leaves a re-typed chain. -/
inductive Res where
  | brk (a : St) (rows : List PR)
  | abs (rows : List PR)

/-- The re-typed chain fits and answers the protocol the answer stands for. -/
def okOut : Res → Bool
  | .brk .D rows => pwfb rows && headIs 3 rows
  | .brk .F rows => pwfb rows && headIs 2 rows
  | .brk .C rows => pwfb rows && headIs 2 rows
  | .abs rows => pwfb rows && headIs 0 rows
  | _ => false

def t6f : PR := .r (.t6 false)

/-- One region in front: a digit `t0 b` or the multiplier `t1`, given the chain behind it takes `m` normal calls
and then does `o`. -/
def cstep : TReg → Nat → Res → Option (Nat × Res)
  | .t0 b, m, .abs rows => some (2 * m + 1 - b.toNat, .abs (.r (.t0 false) :: rows))
  | .t0 b, m, .brk .D rows => some (2 * m + 1 - b.toNat, .brk .D (t6f :: rows))
  | .t0 b, m, .brk .F rows => (pabsorb rows 2).map fun r2 => (2 * m + 1 - b.toNat, .brk .D (.r .t7 :: r2))
  | .t0 b, m, .brk .C rows => (pabsorb rows 2).map fun r2 => (2 * m + 1 - b.toNat, .brk .D (.r .t7 :: r2))
  | .t1, m, .abs rows => (pabsorb rows (2 - m % 3)).map fun r2 => (m / 3, .abs (.r .t1 :: r2))
  | .t1, m, .brk .D rows =>
    if m % 3 = 0 then
      match rows with
      | .r (.t6 b) :: rs' => some (m / 3, .brk .D (.r .t7 :: .r (.t16 b) :: rs'))
      | .r .t7 :: rs' => some (m / 3, .brk .D (.r .t7 :: .r .t18 :: rs'))
      | _ => none
    else if m % 3 = 1 then some (m / 3, .brk .F (.r (.t16 false) :: rows))
    else some (m / 3, .brk .C (.r (.t16 false) :: rows))
  | .t1, m, .brk .F rows =>
    if m % 3 = 0 then some (m / 3, .abs (.j :: rows))
    else if m % 3 = 1 then (pabsorb rows 2).map fun r2 => (m / 3, .abs (.r (.t4 false) :: r2))
    else (pabsorb rows 2).map fun r2 => (m / 3, .brk .C (.r .t18 :: r2))
  | .t1, m, .brk .C rows =>
    if m % 3 = 0 then (pabsorb rows 1).map fun r2 => (m / 3, .abs (.r (.t4 false) :: r2))
    else if m % 3 = 1 then (pabsorb rows 2).map fun r2 => (m / 3, .abs (.r (.t4 false) :: r2))
    else (pabsorb rows 2).map fun r2 => (m / 3, .brk .C (.r .t18 :: r2))
  | _, _, _ => none

/-- The overflow of the chain `rs` (nearest the head first) in front of `k` digits 1 and the end `1 0`. -/
def casc : List TReg → Nat → Option (Nat × Res)
  | [], k =>
    let o := Res.brk .D (List.replicate k t6f)
    if okOut o then some (0, o) else none
  | x :: rs, k =>
    match casc rs k with
    | none => none
    | some (m, o) =>
      match cstep x m o with
      | none => none
      | some (m', o') => if okOut o' then some (m', o') else none

theorem casc_ok (rs : List TReg) (k m : Nat) (o : Res) (h : casc rs k = some (m, o)) : okOut o = true := by
  cases rs with
  | nil =>
    simp only [casc] at h
    split at h
    · simp at h; obtain ⟨_, rfl⟩ := h; assumption
    · simp at h
  | cons x rs =>
    simp only [casc] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h; obtain ⟨_, rfl⟩ := h; assumption
        · simp at h

/-- What the result says about the tape after the chain's normal calls. -/
def Out : Res → Tape → Tape → Prop
  | .brk a rows, L1, E => Brk a L1 (pencs rows E)
  | .abs rows, L1, E => Q0 L1 (pencs rows E)

theorem pencs_t6f (k : Nat) (L : Tape) : pencs (List.replicate k t6f) L = brks k L := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate, pencs]; rw [ih]; rfl

theorem call_d_zero (L : Tape) : Call (cons false L) .D (cons false L) .B := by
  intro R; exact ⟨1, rfl⟩

theorem ok_chain (o : Res) (t : Nat) (rows : List PR) (h : okOut o = true)
    (ho : (o = .brk .D rows ∧ t = 3) ∨ (o = .brk .F rows ∧ t = 2) ∨ (o = .brk .C rows ∧ t = 2) ∨
      (o = .abs rows ∧ t = 0)) :
    PWF rows ∧ ∀ r ∈ rows.head?, r.ty = t := by
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [okOut, Bool.and_eq_true] at h
    exact ⟨pwfb_spec _ h.1, headIs_spec _ _ h.2⟩

/-- Post-break calls into a fitting chain. -/
theorem post_calls (rows rows2 : List PR) (t c : Nat) (E : Tape) (hw : PWF rows ∧ ∀ r ∈ rows.head?, r.ty = t)
    (h : pabsorb rows c = some rows2) : Pn (QT t) c (pencs rows E) (pencs rows2 E) :=
  pchain_n rows t hw.1 hw.2 c rows2 E h

/-! ## One region in front of the chain -/

theorem t0_front (b : Bool) (m0 : Nat) (L L1 : Tape) (h : Pn Q0 m0 L L1) :
    Pn Q0 (2 * m0 + 1 - b.toNat) ((TReg.t0 b).enc L) ((TReg.t0 true).enc L1) := by
  have hc : (TReg.t0 b).carry (2 * m0 + 1 - b.toNat) = m0 := by
    cases b <;> simp [TReg.carry] <;> omega
  have hu : (TReg.t0 b).upd (2 * m0 + 1 - b.toNat) = .t0 true := by
    have : (b.toNat + (2 * m0 + 1 - b.toNat)) % 2 = 1 := by cases b <;> simp <;> omega
    simp [TReg.upd, this]
  have := treg_n (.t0 b) (2 * m0 + 1 - b.toNat) L L1 (by rw [hc]; exact h)
  rw [hu] at this
  exact this

theorem step_t0 (b : Bool) (m0 m : Nat) (o0 o : Res) (L L1 E : Tape) (hs : cstep (.t0 b) m0 o0 = some (m, o))
    (hok : okOut o0 = true) (hpn : Pn Q0 m0 L L1) (hout : Out o0 L1 E) :
    ∃ L1', Pn Q0 m ((TReg.t0 b).enc L) L1' ∧ Out o L1' E := by
  have hf := t0_front b m0 L L1 hpn
  cases o0 with
  | abs rows =>
    simp only [cstep, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨_, hf, rt0_1 _ _ hout⟩
  | brk a rows =>
    cases a with
    | D =>
      simp only [cstep, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨_, hf, bk_d_one _ _ hout⟩
    | F =>
      simp only [cstep, Option.map_eq_some_iff, Prod.mk.injEq] at hs
      obtain ⟨r2, hr2, rfl, rfl⟩ := hs
      have hp := post_calls rows r2 2 2 E (ok_chain _ 2 rows hok (Or.inr (Or.inl ⟨rfl, rfl⟩))) hr2
      exact ⟨_, hf, bk_f_one _ _ _ hout hp⟩
    | C =>
      simp only [cstep, Option.map_eq_some_iff, Prod.mk.injEq] at hs
      obtain ⟨r2, hr2, rfl, rfl⟩ := hs
      have hp := post_calls rows r2 2 2 E (ok_chain _ 2 rows hok (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hr2
      exact ⟨_, hf, bk_c_one _ _ _ hout hp⟩
    | A => simp [cstep] at hs
    | B => simp [cstep] at hs
    | E => simp [cstep] at hs

theorem step_t1 (m0 m : Nat) (o0 o : Res) (L L1 E : Tape) (hs : cstep .t1 m0 o0 = some (m, o))
    (hok : okOut o0 = true) (hpn : Pn Q0 m0 L L1) (hout : Out o0 L1 E) :
    ∃ L1', Pn Q0 m (TReg.t1.enc L) L1' ∧ Out o L1' E := by
  have h3 : m0 = 3 * (m0 / 3) + m0 % 3 := by omega
  rw [h3] at hpn
  obtain ⟨Lq, hq, hj⟩ := pn_add (3 * (m0 / 3)) (m0 % 3) L L1 hpn
  have hf : Pn Q0 (m0 / 3) (TReg.t1.enc L) (TReg.t1.enc Lq) := treg_n .t1 (m0 / 3) L Lq hq
  rcases (by omega : m0 % 3 = 0 ∨ m0 % 3 = 1 ∨ m0 % 3 = 2) with hj0 | hj0 | hj0 <;> rw [hj0] at hj
  · -- 0 normal calls before the one that breaks
    cases o0 with
    | abs rows =>
      simp only [cstep, hj0, Option.map_eq_some_iff, Prod.mk.injEq] at hs
      obtain ⟨r2, hr2, rfl, rfl⟩ := hs
      have hp := post_calls rows r2 0 _ E (ok_chain _ 0 rows hok (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hr2
      have h3 := pn_cat _ _ _ _ _ (pn_cat _ 1 _ _ _ hj ⟨_, hout, rfl⟩) hp
      exact ⟨_, hf, rt1 _ _ h3⟩
    | brk a rows =>
      cases a with
      | D =>
        have e : Lq = L1 := hj
        subst e
        simp only [cstep, hj0, ite_true] at hs
        rcases rows with _ | ⟨r0, rs'⟩
        · simp at hs
        · cases r0 with
          | r x =>
            cases x with
            | t6 b =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs
              cases b
              · exact ⟨_, hf, bk_d_t1_t6_0 _ _ hout⟩
              · exact ⟨_, hf, bk_d_t1_t6_1 _ _ hout⟩
            | t7 =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs
              exact ⟨_, hf, bk_d_t1_t7 _ _ hout⟩
            | _ => simp at hs
          | j => simp at hs
      | F =>
        have e : Lq = L1 := hj
        subst e
        simp [cstep, hj0] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨_, hf, ab_f_t1_0 _ _ hout⟩
      | C =>
        simp [cstep, hj0] at hs
        obtain ⟨r2, hr2, rfl, rfl⟩ := hs
        have hp := post_calls rows r2 2 1 E (ok_chain _ 2 rows hok (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hr2
        have e : Lq = L1 := hj
        subst e
        exact ⟨_, hf, ab_c_t1_0 _ _ _ hout hp⟩
      | A => simp [cstep] at hs
      | B => simp [cstep] at hs
      | E => simp [cstep] at hs
  · -- 1 normal calls before the one that breaks
    cases o0 with
    | abs rows =>
      simp only [cstep, hj0, Option.map_eq_some_iff, Prod.mk.injEq] at hs
      obtain ⟨r2, hr2, rfl, rfl⟩ := hs
      have hp := post_calls rows r2 0 _ E (ok_chain _ 0 rows hok (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hr2
      have h3 := pn_cat _ _ _ _ _ (pn_cat _ 1 _ _ _ hj ⟨_, hout, rfl⟩) hp
      exact ⟨_, hf, rt1 _ _ h3⟩
    | brk a rows =>
      cases a with
      | D =>
        simp [cstep, hj0] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨_, hf, bk_d_t1_1 _ _ _ hj hout⟩
      | F =>
        simp [cstep, hj0] at hs
        obtain ⟨r2, hr2, rfl, rfl⟩ := hs
        have hp := post_calls rows r2 2 2 E (ok_chain _ 2 rows hok (Or.inr (Or.inl ⟨rfl, rfl⟩))) hr2
        exact ⟨_, hf, ab_f_t1_1 _ _ _ _ hj hout hp⟩
      | C =>
        simp [cstep, hj0] at hs
        obtain ⟨r2, hr2, rfl, rfl⟩ := hs
        have hp := post_calls rows r2 2 2 E (ok_chain _ 2 rows hok (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hr2
        exact ⟨_, hf, ab_c_t1_1 _ _ _ _ hj hout hp⟩
      | A => simp [cstep] at hs
      | B => simp [cstep] at hs
      | E => simp [cstep] at hs
  · -- 2 normal calls before the one that breaks
    cases o0 with
    | abs rows =>
      simp only [cstep, hj0, Option.map_eq_some_iff, Prod.mk.injEq] at hs
      obtain ⟨r2, hr2, rfl, rfl⟩ := hs
      have hp := post_calls rows r2 0 _ E (ok_chain _ 0 rows hok (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hr2
      have h3 := pn_cat _ _ _ _ _ (pn_cat _ 1 _ _ _ hj ⟨_, hout, rfl⟩) hp
      exact ⟨_, hf, rt1 _ _ h3⟩
    | brk a rows =>
      cases a with
      | D =>
        simp [cstep, hj0] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨_, hf, bk_d_t1_2 _ _ _ hj hout⟩
      | F =>
        simp [cstep, hj0] at hs
        obtain ⟨r2, hr2, rfl, rfl⟩ := hs
        have hp := post_calls rows r2 2 2 E (ok_chain _ 2 rows hok (Or.inr (Or.inl ⟨rfl, rfl⟩))) hr2
        exact ⟨_, hf, bk_f_t1_2 _ _ _ _ hj hout hp⟩
      | C =>
        simp [cstep, hj0] at hs
        obtain ⟨r2, hr2, rfl, rfl⟩ := hs
        have hp := post_calls rows r2 2 2 E (ok_chain _ 2 rows hok (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hr2
        exact ⟨_, hf, bk_c_t1_2 _ _ _ _ hj hout hp⟩
      | A => simp [cstep] at hs
      | B => simp [cstep] at hs
      | E => simp [cstep] at hs

/-- **The overflow of a whole chain.** If `casc` follows the overflow of the chain `rs` of Q0 rows in front of
`k` digits 1 and the end `1 0` to a result, the chain takes `m` normal Q0 calls and then does what the result says:
a break script answering `a` with the tape left as the re-typed chain `rows` (in front of the far end `1010` the
top run's break leaves), or one more normal Q0 call after which the tape is the re-typed chain `rows`. -/
theorem ovf (Z : Tape) (k : Nat) : ∀ (rs : List TReg) (m : Nat) (o : Res), casc rs k = some (m, o) →
    ∃ L1, Pn Q0 m (tencs rs (dones k (wo (wz Z)))) L1 ∧ Out o L1 (wd0t Z) := by
  intro rs
  induction rs with
  | nil =>
    intro m o h
    simp only [casc] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨_, rfl, ?_⟩
      show Brk .D (dones k (wo (wz Z))) (pencs (List.replicate k t6f) (wd0t Z))
      rw [pencs_t6f]
      obtain ⟨L0, hL⟩ := dones_wo k (wz Z)
      refine ⟨?_, (reset_d0 Z k).1⟩
      rw [hL]; exact call_d_zero L0
    · simp at h
  | cons x rs ih =>
    intro m o h
    simp only [casc] at h
    split at h
    · simp at h
    · rename_i m0 o0 hc
      split at h
      · simp at h
      · rename_i m' o' hs
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨L1, hpn, hout⟩ := ih m0 o0 hc
          have hok := casc_ok rs k m0 o0 hc
          cases x with
          | t0 b => exact step_t0 b m0 _ o0 _ _ L1 _ hs hok hpn hout
          | t1 => exact step_t1 m0 _ o0 _ _ L1 _ hs hok hpn hout
          | _ => simp [cstep] at hs
        · simp at h

end H122751
