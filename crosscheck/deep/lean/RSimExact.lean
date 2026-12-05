import TM.RSim
/-!
# Exact stops for the checked accelerated simulator

`tools/lean/TM/RSim.lean` runs a machine from blank tape and carries, with every state of the run, a proof
`steps δ n start = some (c.den v0)`.  Its moves are large (a crossing of a whole run, a jump over many periods), so
it passes over most step counts.  This file adds the three cuts needed to stop at a given step count `target`,
each with its proof:

* plain steps are limited to `target - n` (`mPlain` already takes a limit);
* a crossing that would pass `target` is cut: the run is split (`mSplitR`, `mSplitL`: `w^a` = `w^k w^(a-k)`, a
  rewrite of the tape that keeps it the same), the first part is crossed with the same proved rule, then `P` copies
  are unrolled into the buffer and the remaining steps are plain steps;
* a jump that would pass `target` is cut to `J'` of its `J` periods (`jump_part`, the statement of `jump_ok` that
  stops `r` periods before the end).

`runExact` uses the same moves as `RSim.runTo` (`iter`, the sample points and the period search are those of
RSim) and these cuts only when a move would pass `target`.  The result is a run state whose `h` proves the
configuration at exactly `target` steps (or a halt / a stuck move before it).
-/

namespace TM
namespace RS
namespace X

variable {Q : Type} [DecidableEq Q] [Hashable Q] (δ : Q → Bool → Option (Bool × Dir × Q))

/-- `jump_ok`, stopped `r` periods before the end. -/
theorem jump_part {T : SCfg Q} {s : Lin} (hT : OK δ T T.shift s) (hok : T.shiftOK = true) :
    ∀ (y x r : Nat), steps δ (sumS ⟨s.a + s.c * r, s.b, s.c⟩ x y) (T.den (x, y + r)) = some (T.den (x + y, r))
  | 0, x, r => by simp [sumS]
  | y + 1, x, r => by
    have h1 := hT (x, y + r + 1)
    rw [SCfg.den_shift x (y + r) T hok] at h1
    have h2 := jump_part hT hok y (x + 1) r
    rw [show x + 1 + y = x + (y + 1) by omega] at h2
    have e : Lin.ev (x, y + 1) ⟨s.a + s.c * r, s.b, s.c⟩ = s.ev (x, y + r + 1) := by
      simp only [Lin.ev, Nat.mul_add, Nat.mul_one]
      omega
    simp only [sumS]
    rw [e, show y + 1 + r = y + r + 1 by omega]
    exact steps_seq δ h1 h2

/-- Steps of the first `j` of `J` periods. -/
def partSteps (s : Lin) (J j : Nat) : Nat := sumS0 ⟨s.a + s.c * (J - j), s.b, s.c⟩ j

/-- The largest `j ≤ J` with `partSteps s J j ≤ rem` (a guess from the quadratic, then corrected; only a choice,
proved nothing about). -/
def fitJ (s : Lin) (J rem : Nat) : Nat := Id.run do
  let A : Int := (s.b : Int) - s.c
  let B : Int := 2 * (s.a : Int) - s.b + 2 * s.c * J + s.c
  let R : Int := rem
  let x0 : Int :=
    if A == 0 then (if B ≤ 0 then J else (2 * R) / B)
    else
      let D := B * B + 8 * A * R
      if D < 0 then J
      else
        let sq : Int := Nat.sqrt D.toNat
        if A > 0 then (sq - B) / (2 * A) else (B - sq) / (-2 * A)
  let mut x : Nat := min J x0.toNat
  for _ in [0:64] do
    if x < J && partSteps s J (x + 1) ≤ rem then x := x + 1
  for _ in [0:64] do
    if x > 0 && partSteps s J x > rem then x := x - 1
  -- if the guess was far off, a binary search (rare)
  if (x < J && partSteps s J (x + 1) ≤ rem) || (x > 0 && partSteps s J x > rem) then
    let mut lo := 0
    let mut hi := J
    for _ in [0:100000] do
      if lo < hi then
        let mid := (lo + hi + 1) / 2
        if partSteps s J mid ≤ rem then lo := mid else hi := mid - 1
    x := lo
  return x

/-- A proposed jump, as `tryJumpM` of RSim, cut to end at or before `target`. -/
def tryJumpMX {start : Cfg Q} (target : Nat) (st : RunSt δ start) (P : Nat) (d : Array Int) (m : Nat) :
    Option (RunSt δ start) × Nat × Ctx δ :=
  let counts := (shape st.c).2
  let Js := (List.range counts.size).filterMap (fun k =>
    let dk := d.getD k 0
    if dk < 0 then some ((counts.getD k 0 - MARGIN) / (m * dk.natAbs)) else none)
  match Js.min? with
  | none => (none, 0, st.ctx)
  | some J0 =>
    if J0 < 3 then (none, 0, st.ctx) else
    let J := J0 - 1
    let fs : Array Lin := (Array.range counts.size).map (fun k =>
      let ck := counts.getD k 0
      let dk := d.getD k 0
      if dk ≥ 0 then ⟨ck, m * dk.toNat, 0⟩ else ⟨ck - m * dk.natAbs * J, 0, m * dk.natAbs⟩)
    let T := symCfg st.c fs
    if hc : T.inst (0, J) = st.c then
      if hok : T.shiftOK = true then
        let r := symRun δ T.shift T 2000000 (2 * m * P + 4) st.ctx T (Lin.k 0) (OK.refl δ T)
        match r.2.1 with
        | none => (none, if r.2.2 = 0 then 1 else r.2.2 + 2, r.1)
        | some ⟨s, hs⟩ =>
          let j := if st.n + sumS0 s J ≤ target then J else fitJ s J (target - st.n)
          if hj : j ≤ J ∧ 0 < j then
            let rr := J - j
            let h1 := jump_part δ hs hok j 0 rr
            let c' := T.inst (j, rr)
            have h2 : steps δ (st.n + partSteps s J j) start = some (c'.den v0) := by
              unfold partSteps
              rw [sumS0_eq]
              have e1 : st.c.den v0 = T.den (0, j + rr) := by
                rw [show j + rr = J by omega, ← hc, SCfg.den_inst]
              have e2 : c'.den v0 = T.den (0 + j, rr) := by simp [c', SCfg.den_inst]
              rw [e2]
              exact steps_seq δ st.h (e1 ▸ h1)
            let st' : RunSt δ start :=
              { c := c', n := st.n + partSteps s J j, h := h2, ctx := r.1, samples := #[], hist := {},
                njump := st.njump + 1, nsym := st.nsym, jfail := st.jfail, jumped := st.jumped + j * m * P }
            (some st', 1, r.1)
          else (none, 0, r.1)
      else (none, 0, st.ctx)
    else (none, 0, st.ctx)

def tryJumpX {start : Cfg Q} (target : Nat) (st : RunSt δ start) (P : Nat) (d : Array Int) :
    Nat → Nat → Option (RunSt δ start) × RunSt δ start
  | 0, _ => (none, st)
  | f + 1, m =>
    let r := tryJumpMX δ target st P d m
    let st := { st with ctx := r.2.2, nsym := st.nsym + (if r.2.1 = 0 then 0 else 1) }
    match r.1 with
    | some st' => (some { st' with nsym := st.nsym }, st)
    | none =>
      if r.2.1 ≤ 1 then (none, { st with jfail := st.jfail + r.2.1 })
      else
        let P' := r.2.1 - 2
        let m' := m * (P' / Nat.gcd m P')
        if m' = m || m' > 64 then (none, { st with jfail := st.jfail + 1 }) else tryJumpX target st P d f m'

/-- `sampleAndJump` of RSim with the jumps cut at `target`. -/
def sampleAndJumpX {start : Cfg Q} (target : Nat) (st : RunSt δ start) : RunSt δ start := Id.run do
  let st := if st.samples.size ≥ 200000 then { st with samples := #[], hist := {} } else st
  let sh := shape st.c
  let sig := sh.1
  let counts := sh.2
  let idx := st.samples.size
  let samples := st.samples.push ⟨sig, counts, st.n⟩
  let prev := (st.hist.getD sig #[]).push idx
  let mut st := { st with samples := samples, hist := st.hist.insert sig prev }
  let np := prev.size
  let mut tried := 0
  for qq in [0:min (np - 1) 200] do
    let i := prev[np - 2 - qq]!
    let P := idx - i
    if 2 * P > idx then break
    let s2 := samples[idx - 2 * P]!
    let s1 := samples[idx - P]!
    if s2.sig != sig || s1.counts.size != counts.size || s2.counts.size != counts.size then continue
    let d : Array Int := (Array.range counts.size).map (fun k => Int.ofNat counts[k]! - Int.ofNat s1.counts[k]!)
    let d2 : Array Int := (Array.range counts.size).map (fun k => Int.ofNat s1.counts[k]! - Int.ofNat s2.counts[k]!)
    if d != d2 || d.all (· == 0) then continue
    if !((List.range P).all (fun t => samples[idx - t]!.sig == samples[idx - t - P]!.sig)) then continue
    tried := tried + 1
    if tried > 12 then break
    let r := tryJumpX δ target st P d 6 1
    st := r.2
    match r.1 with
    | some st' => return st'
    | none => pure ()
  return st

/-- Apply a move to a run state. -/
def adv {start : Cfg Q} (st : RunSt δ start) (m : Mv δ st.c) : RunSt δ start :=
  { st with c := m.1.1, n := st.n + m.1.2.ev v0, h := steps_seq δ st.h (m.2 v0) }

/-- `stepRun` of RSim with the jumps cut at `target` (plain steps and crossings are not cut here). -/
def stepRunX {start : Cfg Q} (target : Nat) (st : RunSt δ start) : RunSt δ start :=
  let r := iter δ st.ctx st.c
  let h1 : steps δ (st.n + r.2.1.1.2.ev v0) start = some (r.2.1.1.1.den v0) := steps_seq δ st.h (r.2.1.2 v0)
  let st1 : RunSt δ start := { st with c := r.2.1.1.1, n := st.n + r.2.1.1.2.ev v0, h := h1, ctx := r.1 }
  match r.2.2 with
  | .go => st1
  | .sample =>
    let mc := mCanon δ (memoCF st1.ctx.memo) st1.c
    let h2 : steps δ (st1.n + mc.1.2.ev v0) start = some (mc.1.1.den v0) := steps_seq δ st1.h (mc.2 v0)
    let memo := recordSegs (recordSegs st1.ctx.memo 100000 mc.1.1.L) 100000 mc.1.1.R
    sampleAndJumpX δ target { st1 with c := mc.1.1, n := st1.n + mc.1.2.ev v0, h := h2, ctx := { st1.ctx with memo := memo } }
  | .halt => { st1 with halted := true }
  | _ => { st1 with stuck := true }

/-! ## Cutting a crossing -/

/-- Split the first run of the right rope: `w^a` becomes `w^k w^(a-k)` (constant counts, `k ≤ a`). -/
def mSplitR (k : Nat) (c : SCfg Q) : Option (Mv δ c) :=
  match hR : c.R with
  | (w, n) :: R' =>
    if h : n.isK ∧ k ≤ n.a then
      some (Mv.same δ ⟨c.L, c.ll, c.rr, (w, Lin.k k) :: (w, Lin.k (n.a - k)) :: R', c.q⟩ (fun v => by
        simp only [SCfg.den, hR, den_cons, Lin.ev_of_isK v h.1, Lin.ev_k]
        rw [← rep_add, show k + (n.a - k) = n.a by omega]))
    else none
  | [] => none

def mSplitL (k : Nat) (c : SCfg Q) : Option (Mv δ c) :=
  match hL : c.L with
  | (w, n) :: L' =>
    if h : n.isK ∧ k ≤ n.a then
      some (Mv.same δ ⟨(w, Lin.k k) :: (w, Lin.k (n.a - k)) :: L', c.ll, c.rr, c.R, c.q⟩ (fun v => by
        simp only [SCfg.den, hL, den_cons, Lin.ev_of_isK v h.1, Lin.ev_k]
        rw [← rep_add, show k + (n.a - k) = n.a by omega]))
    else none
  | [] => none

/-- Fetch up to `f` times from the right rope (dropping empty runs) until the right buffer has `len` cells. -/
def fetchRTo {start : Cfg Q} (len : Nat) : Nat → (st : RunSt δ start) → RunSt δ start
  | 0, st => st
  | f + 1, st =>
    if len ≤ st.c.rr.length then st else
    match mFetchR δ st.c with
    | some m => fetchRTo len f (adv δ st m)
    | none => st

def fetchLTo {start : Cfg Q} (len : Nat) : Nat → (st : RunSt δ start) → RunSt δ start
  | 0, st => st
  | f + 1, st =>
    if len ≤ st.c.ll.length then st else
    match mFetchL δ st.c with
    | some m => fetchLTo len f (adv δ st m)
    | none => st

/-- The head at an edge, where `iter` (with the rules of `ctx`) would cross past `target`: cross as many whole
periods of the rule as fit, then unroll one period into the buffer and make the remaining steps one by one. -/
def cutCross {start : Cfg Q} (target : Nat) (ctx : Ctx δ) (st : RunSt δ start) : RunSt δ start :=
  let c := st.c
  if c.rr.isEmpty then
    match c.R with
    | (w, n) :: _ =>
      let ds := ctx.rD.getD (c.q, w) #[]
      let need := ds.foldl max 0
      let st1 := adv δ st (mEnsureL δ need 64 c)
      let rs := ds.toList.filterMap (fun D => ctx.rU.get? (c.q, w, st1.c.ll.take D))
      match rs with
      | r :: _ =>
        let rem := target - st1.n
        let k := min (n.a / r.1.P) (rem / r.1.st)
        let st2 := if k = 0 then st1 else
          match mSplitR δ (k * r.1.P) st1.c with
          | none => st1
          | some ms =>
            let s1 := adv δ st1 ms
            match mCrossR δ r s1.c with
            | .ok mc => adv δ s1 mc
            | .error _ => st1
        let st3 := fetchRTo δ (r.1.P * w.length) (r.1.P + 2) st2
        adv δ st3 (mPlain δ (target - st3.n) st3.c)
      | [] => st
    | [] => st
  else
    match c.L with
    | (w, n) :: _ =>
      let ds := ctx.lD.getD (c.q, w) #[]
      let need := ds.foldl max 0
      let st1 := adv δ st (mEnsureR δ need 64 c)
      let rs := ds.toList.filterMap (fun D => ctx.lU.get? (c.q, w, st1.c.rr.take D))
      match rs with
      | r :: _ =>
        let rem := target - st1.n
        let k := min (n.a / r.1.P) (rem / r.1.st)
        let st2 := if k = 0 then st1 else
          match mSplitL δ (k * r.1.P) st1.c with
          | none => st1
          | some ms =>
            let s1 := adv δ st1 ms
            match mCrossL δ r s1.c with
            | .ok mc => adv δ s1 mc
            | .error _ => st1
        let st3 := fetchLTo δ (r.1.P * w.length) (r.1.P + 2) st2
        adv δ st3 (mPlain δ (target - st3.n) st3.c)
      | [] => st
    | [] => st

/-- One step of the run that never passes `target`. -/
def stepExact {start : Cfg Q} (target : Nat) (st : RunSt δ start) : RunSt δ start :=
  let st1 := stepRunX δ target st
  if st1.n ≤ target then st1 else
  -- plain steps up to the target, then the edge move
  let sa := adv δ st (mPlain δ (target - st.n) st.c)
  if sa.n = target then sa else
  let r := iter δ sa.ctx sa.c
  if sa.n + r.2.1.1.2.ev v0 ≤ target then stepRunX δ target sa
  else
    let sb := cutCross δ target r.1 sa
    if sb.n ≤ target && sb.n > sa.n then sb else { sa with stuck := true }

/-- Run until exactly `target` steps (or a halt, a stuck move, or the end of the fuel). -/
def runExact {start : Cfg Q} (target : Nat) : Nat → RunSt δ start → RunSt δ start
  | 0, st => st
  | f + 1, st => if target ≤ st.n || st.halted || st.stuck then st else runExact target f (stepExact δ target st)

end X
end RS
end TM
