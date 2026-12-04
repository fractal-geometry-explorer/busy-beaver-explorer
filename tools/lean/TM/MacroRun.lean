import TM.RLE
import TM.MacroRules

/-!
# A checked run of the block macro machine of `rleaccel_rec.py`, with its rules as jumps

`tools/py/bbtools/rleaccel_rec.py` runs a machine on blocks of `K` cells (optionally carrying the `w` blocks behind
the head), crosses a run of equal blocks in one move when the head comes out of each block unchanged (a chain step),
and jumps cycles with rules it has proved symbolically.  `tools/py/bbtools/rleaccel_lean.py` writes each additive rule
as a Lean theorem (`r<i>_iter`: the cycle `k` times, for all run lengths).  This file turns such a run into a proof
that the machine **halts**, with no trusted code:

* `MC` is the macro machine's configuration: state, direction, the carried cells, and each side as runs (`Side`
  of `TM/RLE.lean`, nearest run first, then blank tape).  `MC.toCfg` is the machine configuration it stands for,
  in the forms `rleaccel_lean` uses (`⟨L, R, q⟩` moving right, `lcfg` moving left).
* `mstep` makes one move: a rule jump if one applies, else a chain step (a whole run crossed, by `cross_r` /
  `cross_ml`), else one block (a bounded simulation `lrun` of the cells of the window).  Every move is proved
  (`mstep_sound`), and a halt inside a block is a halt of the machine.
* A rule is data (`Rule`): the window (state, direction, carried cells, the runs on each side with a constant or a
  variable as count, and whether the window reaches blank tape), and per variable its minimum and its change per
  cycle.  `RuleOK` says that `k` cycles reach the end window, for all `k`, all lengths and all outer tape; the
  generated file proves it for each rule from its `r<i>_iter` theorem.  How `mstep` finds the number of cycles is
  ordinary code: before it jumps it recomputes the start window from `k` and the lengths and checks that it is the
  configuration it has (`decide`), so a wrong guess can only make a jump fail.
* `runC_sound`: if `runC` reports a halt within its fuel, the machine halts from the configuration.  The run itself
  is one evaluation (`decide` or `native_decide`).

A sound jump never passes a halt (it is a run of the machine that does not halt), so the order in which moves are
tried does not matter for soundness, only for speed.
-/

namespace TM
namespace MR

variable {Q : Type}

section
variable (δ : Q → Bool → Option (Bool × Dir × Q))

/-- `c'` is reached from `c`. -/
def Reach (c c' : Cfg Q) : Prop := ∃ n, steps δ n c = some c'

theorem Reach.refl (c : Cfg Q) : Reach δ c c := ⟨0, rfl⟩

theorem Reach.trans {c₁ c₂ c₃ : Cfg Q} (h₁ : Reach δ c₁ c₂) (h₂ : Reach δ c₂ c₃) : Reach δ c₁ c₃ := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact ⟨a + b, steps_seq δ ha hb⟩

theorem Reach.halts {c c' : Cfg Q} (h₁ : Reach δ c c') (h₂ : Halts δ c') : Halts δ c := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, d, hb, hd⟩ := h₂
  exact ⟨a + b, d, steps_seq δ ha hb, hd⟩

end

/-! ## Blocks on a side -/

theorem app_replicate_false_blank (K : Nat) : app (List.replicate K false) blank = blank := by
  induction K with
  | zero => rfl
  | succ K ih => rw [List.replicate_succ, app_cons, ih, cons_false_blank]

/-- Take the nearest block (word `w` of a run) off a side; blank tape gives `K` blank cells. -/
def popB (K : Nat) : Side → List Bool × Side
  | [] => (List.replicate K false, [])
  | (w, 0) :: s => (w, s)              -- not produced by the run; harmless (see `den_popB`)
  | (w, n + 1) :: s => (w, if n = 0 then s else (w, n) :: s)

/-- The bad case `(w, 0)` is never produced; for soundness, `popB` there is only used when it is right. -/
def popOK : Side → Bool
  | (_, 0) :: _ => false
  | _ => true

theorem den_popB (K : Nat) (s : Side) (h : popOK s = true) : den s = app (popB K s).1 (den (popB K s).2) := by
  match s, h with
  | [], _ => exact (app_replicate_false_blank K).symm
  | (w, n + 1) :: s, _ =>
    show rep (n + 1) w (den s) = app w (den (if n = 0 then s else (w, n) :: s))
    split
    · rename_i h; subst h; rfl
    · rfl

def allF (w : List Bool) : Bool := w.all (· == false)

theorem app_allF_blank {w : List Bool} (h : allF w = true) : app w blank = blank :=
  app_zeros_blank w h

theorem rep_allF_blank {w : List Bool} (h : allF w = true) (n : Nat) : rep n w blank = blank :=
  rep_allzero_blank n w h

/-- Put `n` copies of the word `w` on a side, merged with a run of the same word, absorbed by blank tape when the
word is blank (as `rleaccel` merges into its bottom run of zeros). -/
def pushN (w : List Bool) (n : Nat) : Side → Side
  | [] => if allF w then [] else [(w, n)]
  | (w', m) :: s => if w' = w then (w', n + m) :: s else (w, n) :: (w', m) :: s

theorem den_pushN (w : List Bool) (n : Nat) (s : Side) : den (pushN w n s) = rep n w (den s) := by
  cases s with
  | nil =>
    simp only [pushN]
    split
    · rename_i h; exact (rep_allF_blank h n).symm
    · rfl
  | cons p s =>
    obtain ⟨w', m⟩ := p
    simp only [pushN]
    split
    · rename_i h; subst h; simp [rep_add]
    · rfl

/-! ## A bounded run inside the window -/

/-- How a bounded run inside a window ends: out on the right (the cells left behind, nearest first), out on the
left (the cells on the right of the head, the head on the first of them in `lcfg` form), or a halt.  `n` steps. -/
inductive LR (Q : Type) where
  | exR (n : Nat) (l : List Bool) (q : Q)
  | exL (n : Nat) (r : List Bool) (q : Q)
  | halt

section
variable (δ : Q → Bool → Option (Bool × Dir × Q))

/-- Run on the window `l` (left of the head, nearest first) and `r` (from the head) until the head leaves it. -/
def lrun : Nat → Nat → List Bool → List Bool → Q → Option (LR Q)
  | _, acc, l, [], q => some (.exR acc l q)
  | 0, _, _, _ :: _, _ => none
  | fuel + 1, acc, l, a :: r, q =>
    match δ q a with
    | none => some .halt
    | some (w, .R, s) => lrun fuel (acc + 1) (w :: l) r s
    | some (w, .L, s) =>
      match l with
      | [] => some (.exL (acc + 1) (w :: r) s)
      | b :: l' => lrun fuel (acc + 1) l' (b :: w :: r) s

/-- What `lrun` proves, for every outer tape. -/
def LRSpec (acc : Nat) (l r : List Bool) (q : Q) : LR Q → Prop
  | .exR n l' q' => ∀ L R : Tape, steps δ (n - acc) ⟨app l L, app r R, q⟩ = some ⟨app l' L, R, q'⟩
  | .exL n r' q' => ∀ L R : Tape, steps δ (n - acc) ⟨app l L, app r R, q⟩ = some (lcfg L (app r' R) q')
  | .halt => ∀ L R : Tape, Halts δ ⟨app l L, app r R, q⟩

theorem lrun_acc : ∀ (fuel acc : Nat) (l r : List Bool) (q : Q) (n : Nat) (l' : List Bool) (q' : Q),
    (lrun δ fuel acc l r q = some (.exR n l' q') → acc ≤ n) ∧
    (lrun δ fuel acc l r q = some (.exL n l' q') → acc ≤ n)
  | _, acc, l, [], q, n, l', q' => by
    constructor
    · intro h; simp [lrun] at h; omega
    · intro h; simp [lrun] at h
  | 0, acc, l, a :: r, q, n, l', q' => by simp [lrun]
  | fuel + 1, acc, l, a :: r, q, n, l', q' => by
    simp only [lrun]
    cases e : δ q a with
    | none => simp
    | some t =>
      obtain ⟨w, d, s⟩ := t
      cases d with
      | R =>
        simp only
        have := lrun_acc fuel (acc + 1) (w :: l) r s n l' q'
        constructor
        · intro h; have := this.1 h; omega
        · intro h; have := this.2 h; omega
      | L =>
        simp only
        cases l with
        | nil => constructor <;> intro h <;> simp at h; omega
        | cons b l =>
          simp only
          have := lrun_acc fuel (acc + 1) l (b :: w :: r) s n l' q'
          constructor
          · intro h; have := this.1 h; omega
          · intro h; have := this.2 h; omega

theorem lrun_sound : ∀ (fuel acc : Nat) (l r : List Bool) (q : Q) (res : LR Q),
    lrun δ fuel acc l r q = some res → LRSpec δ acc l r q res
  | _, acc, l, [], q, res, h => by
    simp [lrun] at h; subst h; intro L R; simp
  | 0, acc, l, a :: r, q, res, h => by simp [lrun] at h
  | fuel + 1, acc, l, a :: r, q, res, h => by
    simp only [lrun] at h
    cases e : δ q a with
    | none =>
      rw [e] at h; simp at h; subst h
      intro L R
      refine ⟨0, _, rfl, ?_⟩
      simp [step, app_cons, cons_zero, e]
    | some t =>
      obtain ⟨w, d, s⟩ := t
      rw [e] at h
      cases d with
      | R =>
        have hstR : ∀ L R : Tape, step δ ⟨app l L, app (a :: r) R, q⟩ = some ⟨app (w :: l) L, app r R, s⟩ := by
          intro L R; simp [step, app_cons, cons_zero, e] <;> rfl
        simp only at h
        have ih := lrun_sound fuel (acc + 1) (w :: l) r s res h
        cases res with
        | exR n l' q' =>
          have hle := (lrun_acc δ fuel (acc + 1) (w :: l) r s n l' q').1 h
          intro L R
          have e2 : n - acc = (n - (acc + 1)) + 1 := by omega
          rw [e2, steps_succ_of_step δ _ (hstR L R)]
          exact ih L R
        | exL n r' q' =>
          have hle := (lrun_acc δ fuel (acc + 1) (w :: l) r s n r' q').2 h
          intro L R
          have e2 : n - acc = (n - (acc + 1)) + 1 := by omega
          rw [e2, steps_succ_of_step δ _ (hstR L R)]
          exact ih L R
        | halt =>
          intro L R
          obtain ⟨m, c', h1, h2⟩ := ih L R
          exact ⟨m + 1, c', by rw [steps_succ_of_step δ _ (hstR L R)]; exact h1, h2⟩
      | L =>
        cases l with
        | nil =>
          simp at h; subst h
          intro L R
          show steps δ (acc + 1 - acc) _ = _
          rw [show acc + 1 - acc = 0 + 1 by omega]
          apply steps_succ_of_step δ 0
          simp [step, app_cons, cons_zero, e] <;> rfl
        | cons b l =>
          simp only at h
          have ih := lrun_sound fuel (acc + 1) l (b :: w :: r) s res h
          have hst : ∀ L R : Tape, step δ ⟨app (b :: l) L, app (a :: r) R, q⟩ =
              some ⟨app l L, app (b :: w :: r) R, s⟩ := by
            intro L R; simp [step, app_cons, cons_zero, e] <;> rfl
          cases res with
          | exR n l' q' =>
            have hle := (lrun_acc δ fuel (acc + 1) l (b :: w :: r) s n l' q').1 h
            intro L R
            have e2 : n - acc = (n - (acc + 1)) + 1 := by omega
            rw [e2, steps_succ_of_step δ _ (hst L R)]
            exact ih L R
          | exL n r' q' =>
            have hle := (lrun_acc δ fuel (acc + 1) l (b :: w :: r) s n r' q').2 h
            intro L R
            have e2 : n - acc = (n - (acc + 1)) + 1 := by omega
            rw [e2, steps_succ_of_step δ _ (hst L R)]
            exact ih L R
          | halt =>
            intro L R
            obtain ⟨m, c', h1, h2⟩ := ih L R
            exact ⟨m + 1, c', by rw [steps_succ_of_step δ _ (hst L R)]; exact h1, h2⟩

end

/-! ## Macro configurations -/

/-- A macro configuration: the head moving `d` in state `q`, carrying the cells `car` behind it (nearest first),
the sides as runs. -/
structure MC (Q : Type) where
  q : Q
  d : Dir
  car : List Bool
  L : Side
  R : Side

/-- The machine configuration: moving right the head is on the first cell of the right side; moving left it is
on the first cell of the left side (`lcfg`). -/
def MC.toCfg (c : MC Q) : Cfg Q :=
  match c.d with
  | .R => ⟨app c.car (den c.L), den c.R, c.q⟩
  | .L => lcfg (den c.L) (app c.car (den c.R)) c.q

/-! ## Rules -/

/-- A run length in a rule window: a constant, or variable `i`. -/
inductive Cnt where
  | c (n : Nat)
  | v (i : Nat)
  deriving DecidableEq, Repr

def Cnt.ev (xs : List Nat) : Cnt → Nat
  | .c n => n
  | .v i => xs.getD i 0

/-- One variable of a rule: its minimum, and per cycle its decrease `dec` or its increase `inc` (not both). -/
structure Var where
  min : Nat
  dec : Nat
  inc : Nat
  deriving DecidableEq, Repr

/-- A rule (an additive cycle rule of `rleaccel_rec`). -/
structure Rule (Q : Type) where
  q : Q
  d : Dir
  car : List Bool
  lw : List (List Bool × Cnt)
  lb : Bool
  rw : List (List Bool × Cnt)
  rb : Bool
  vars : List Var

/-- The window's runs over a tape. -/
def wden (xs : List Nat) : List (List Bool × Cnt) → Tape → Tape
  | [], T => T
  | (w, n) :: s, T => rep (n.ev xs) w (wden xs s T)

/-- The window's runs as a side. -/
def instS (xs : List Nat) (ws : List (List Bool × Cnt)) : Side := ws.map fun p => (p.1, p.2.ev xs)

theorem den_instS (xs : List Nat) (rest : Side) :
    ∀ ws : List (List Bool × Cnt), den (instS xs ws ++ rest) = wden xs ws (den rest)
  | [] => rfl
  | (w, n) :: ws => by
    show rep (n.ev xs) w (den (instS xs ws ++ rest)) = _
    rw [den_instS xs rest ws]; rfl

/-- The rule's window at the lengths `xs` (blank tape below a side that reaches it). -/
def Rule.cfg (r : Rule Q) (xs : List Nat) (L R : Tape) : Cfg Q :=
  match r.d with
  | .R => ⟨app r.car (wden xs r.lw (if r.lb then blank else L)), wden xs r.rw (if r.rb then blank else R), r.q⟩
  | .L => lcfg (wden xs r.lw (if r.lb then blank else L)) (app r.car (wden xs r.rw (if r.rb then blank else R))) r.q

/-- The lengths before `k` cycles, from the free parts `ns` (the shape of `r<i>_iter`). -/
def Var.start (v : Var) (k n : Nat) : Nat := if v.dec = 0 then n + v.min else n + (v.min - v.dec) + v.dec * k

/-- The lengths after `k` cycles. -/
def Var.fin (v : Var) (k n : Nat) : Nat :=
  if v.dec = 0 then (if v.inc = 0 then n + v.min else n + v.min + v.inc * k) else n + (v.min - v.dec)

def Rule.start (r : Rule Q) (k : Nat) (ns : List Nat) : List Nat :=
  (List.range r.vars.length).map fun i => (r.vars.getD i ⟨0, 0, 0⟩).start k (ns.getD i 0)

def Rule.fin (r : Rule Q) (k : Nat) (ns : List Nat) : List Nat :=
  (List.range r.vars.length).map fun i => (r.vars.getD i ⟨0, 0, 0⟩).fin k (ns.getD i 0)

section
variable (δ : Q → Bool → Option (Bool × Dir × Q))

/-- The rule holds: `k` cycles, for every `k`, every length above the minimums and every outer tape. -/
def RuleOK (r : Rule Q) : Prop :=
  ∀ (k : Nat) (ns : List Nat) (L R : Tape), Reach δ (r.cfg (r.start k ns) L R) (r.cfg (r.fin k ns) L R)

def AllOK : List (Rule Q) → Prop
  | [] => True
  | r :: rs => RuleOK δ r ∧ AllOK rs

theorem AllOK.mem {rs : List (Rule Q)} (h : AllOK δ rs) {r : Rule Q} (hr : r ∈ rs) : RuleOK δ r := by
  induction rs with
  | nil => cases hr
  | cons a rs ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1
    · exact ih h.2 hr

end

/-! ### Affine (multiplying) rules

An affine rule of `rleaccel_rec` maps each length to a linear combination of the lengths each cycle (`x -> 2x + 5`,
or a counter `x -> x - c`).  `rleaccel_lean` defines the lengths after `k` cycles by recursion on `k` (`r<i>_pow`)
and proves `k` cycles when every counter `x = n + min` has `c * k ≤ n`.  As data: the window, the minimums, the
counters `(variable, c)`, and the lengths after `k` cycles as a function `fin` (the generated `r<i>_pow` plus the
minimums). -/

structure ARule (Q : Type) where
  q : Q
  d : Dir
  car : List Bool
  lw : List (List Bool × Cnt)
  lb : Bool
  rw : List (List Bool × Cnt)
  rb : Bool
  mins : List Nat
  ctr : List (Nat × Nat)
  fin : Nat → List Nat → List Nat

def ARule.cfg (r : ARule Q) (xs : List Nat) (L R : Tape) : Cfg Q :=
  match r.d with
  | .R => ⟨app r.car (wden xs r.lw (if r.lb then blank else L)), wden xs r.rw (if r.rb then blank else R), r.q⟩
  | .L => lcfg (wden xs r.lw (if r.lb then blank else L)) (app r.car (wden xs r.rw (if r.rb then blank else R))) r.q

def ARule.start (r : ARule Q) (ns : List Nat) : List Nat :=
  (List.range r.mins.length).map fun i => ns.getD i 0 + r.mins.getD i 0

/-- Every counter allows `k` cycles. -/
def CtrOK (k : Nat) (ns : List Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (v, c) :: cs => c * k ≤ ns.getD v 0 ∧ CtrOK k ns cs

def ctrB (k : Nat) (ns : List Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (v, c) :: cs => decide (c * k ≤ ns.getD v 0) && ctrB k ns cs

theorem ctrOK_of_ctrB (k : Nat) (ns : List Nat) : ∀ cs, ctrB k ns cs = true → CtrOK k ns cs
  | [] , _ => trivial
  | (v, c) :: cs, h => by
    simp only [ctrB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, ctrOK_of_ctrB k ns cs h.2⟩

section
variable (δ : Q → Bool → Option (Bool × Dir × Q))

def ARuleOK (r : ARule Q) : Prop :=
  ∀ (k : Nat) (ns : List Nat) (L R : Tape), CtrOK k ns r.ctr →
    Reach δ (r.cfg (r.start ns) L R) (r.cfg (r.fin k ns) L R)

def AllAOK : List (ARule Q) → Prop
  | [] => True
  | r :: rs => ARuleOK δ r ∧ AllAOK rs

end

/-! ### Finding a jump (ordinary code, checked before it is used) -/

/-- The lengths the window's variables have on a side (first occurrence of each), or `none` if the words differ;
also the rest of the side. -/
def grab : List (List Bool × Cnt) → Side → Option (List (Nat × Nat) × Side)
  | [], s => some ([], s)
  | _ :: _, [] => none
  | (w, n) :: ws, (w', m) :: s =>
    if w = w' then
      match grab ws s with
      | none => none
      | some (acc, rest) => some ((match n with | .v i => [(i, m)] | .c _ => []) ++ acc, rest)
    else none

def lookup (ps : List (Nat × Nat)) (i : Nat) : Nat := ((ps.find? fun p => p.1 == i).map Prod.snd).getD 0

variable [DecidableEq Q]

/-- The number of cycles and the free parts, from the lengths: the most cycles every decreasing length allows. -/
def plan (vs : List Var) (xs : List Nat) : Option (Nat × List Nat) :=
  let ps := vs.zip xs
  if ps.any (fun p => p.2 < p.1.min) then none else
  let ks := (ps.filter fun p => p.1.dec != 0).map fun p => (p.2 - p.1.min) / p.1.dec + 1
  match ks with
  | [] => none
  | k0 :: kr =>
    let k := kr.foldl Nat.min k0
    some (k, ps.map fun p => if p.1.dec = 0 then p.2 - p.1.min else p.2 - (p.1.min - p.1.dec) - p.1.dec * k)

/-- Try one rule on a configuration: the configuration after its jump. -/
def tryRule (r : Rule Q) (c : MC Q) : Option (MC Q) :=
  if c.q = r.q ∧ c.d = r.d ∧ c.car = r.car then
    match grab r.lw c.L, grab r.rw c.R with
    | some (pl, restL), some (pr, restR) =>
      if (r.lb && !restL.isEmpty) || (r.rb && !restR.isEmpty) then none else
      match plan r.vars ((List.range r.vars.length).map (lookup (pl ++ pr))) with
      | none => none
      | some (k, ns) =>
        if c.L = instS (r.start k ns) r.lw ++ restL ∧ c.R = instS (r.start k ns) r.rw ++ restR then
          some ⟨c.q, c.d, c.car, instS (r.fin k ns) r.lw ++ restL, instS (r.fin k ns) r.rw ++ restR⟩
        else none
    | _, _ => none
  else none

def tryRules : List (Rule Q) → MC Q → Option (MC Q)
  | [], _ => none
  | r :: rs, c => match tryRule r c with
    | some c' => some c'
    | none => tryRules rs c

/-- The number of cycles of an affine rule (the most every counter allows) and the lengths above the minimums. -/
def aplan (mins : List Nat) (ctr : List (Nat × Nat)) (xs : List Nat) : Option (Nat × List Nat) :=
  if (mins.zip xs).any (fun p => p.2 < p.1) then none else
  match ctr.map (fun p => (xs.getD p.1 0 - mins.getD p.1 0) / p.2) with
  | [] => none
  | k0 :: kr => some (kr.foldl Nat.min k0, (List.range mins.length).map fun i => xs.getD i 0 - mins.getD i 0)

/-- Try an affine rule: the most cycles every counter allows (at least one). -/
def tryARule (r : ARule Q) (c : MC Q) : Option (MC Q) :=
  if c.q = r.q ∧ c.d = r.d ∧ c.car = r.car then
    match grab r.lw c.L, grab r.rw c.R with
    | some (pl, restL), some (pr, restR) =>
      if (r.lb && !restL.isEmpty) || (r.rb && !restR.isEmpty) then none else
      match aplan r.mins r.ctr ((List.range r.mins.length).map (lookup (pl ++ pr))) with
      | none => none
      | some (k, ns) =>
        if 1 ≤ k ∧ ctrB k ns r.ctr = true ∧ c.L = instS (r.start ns) r.lw ++ restL ∧
            c.R = instS (r.start ns) r.rw ++ restR then
          some ⟨c.q, c.d, c.car, instS (r.fin k ns) r.lw ++ restL, instS (r.fin k ns) r.rw ++ restR⟩
        else none
    | _, _ => none
  else none

def tryARules : List (ARule Q) → MC Q → Option (MC Q)
  | [], _ => none
  | r :: rs, c => match tryARule r c with
    | some c' => some c'
    | none => tryARules rs c

section
variable (δ : Q → Bool → Option (Bool × Dir × Q))

omit [DecidableEq Q] in
theorem rule_cfg_eq (r : Rule Q) (c : MC Q) (xs : List Nat) (restL restR : Side)
    (hq : c.q = r.q) (hd : c.d = r.d) (hc : c.car = r.car)
    (hL : c.L = instS xs r.lw ++ restL) (hR : c.R = instS xs r.rw ++ restR)
    (hlb : r.lb = true → restL = []) (hrb : r.rb = true → restR = []) :
    c.toCfg = r.cfg xs (den restL) (den restR) := by
  have eL : den c.L = wden xs r.lw (if r.lb then blank else den restL) := by
    rw [hL, den_instS]
    cases e : r.lb
    · rfl
    · rw [hlb e]; rfl
  have eR : den c.R = wden xs r.rw (if r.rb then blank else den restR) := by
    rw [hR, den_instS]
    cases e : r.rb
    · rfl
    · rw [hrb e]; rfl
  unfold MC.toCfg Rule.cfg
  rw [hd, ← hq, ← hc, ← eL, ← eR]

theorem tryRule_sound (r : Rule Q) (hr : RuleOK δ r) (c c' : MC Q) (h : tryRule r c = some c') :
    Reach δ c.toCfg c'.toCfg := by
  unfold tryRule at h
  split at h
  · rename_i hm
    obtain ⟨hq, hd, hc⟩ := hm
    split at h
    · rename_i pl restL pr restR _ _
      split at h
      · cases h
      · rename_i hb
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          not_or, not_and, ne_eq] at hb
        have hlb : r.lb = true → restL = [] := fun e => by
          have := hb.1 e; simpa using this
        have hrb : r.rb = true → restR = [] := fun e => by
          have := hb.2 e; simpa using this
        split at h
        · cases h
        · rename_i k ns _
          split at h
          · rename_i hLR
            obtain ⟨hL, hR⟩ := hLR
            simp at h; subst h
            have e1 := rule_cfg_eq r c (r.start k ns) restL restR hq hd hc hL hR hlb hrb
            have e2 := rule_cfg_eq r ⟨c.q, c.d, c.car, instS (r.fin k ns) r.lw ++ restL,
              instS (r.fin k ns) r.rw ++ restR⟩ (r.fin k ns) restL restR hq hd hc rfl rfl hlb hrb
            rw [e1, e2]
            exact hr k ns (den restL) (den restR)
          · cases h
    · cases h
  · cases h

theorem tryRules_sound (rs : List (Rule Q)) (hrs : AllOK δ rs) (c c' : MC Q) (h : tryRules rs c = some c') :
    Reach δ c.toCfg c'.toCfg := by
  induction rs with
  | nil => cases h
  | cons r rs ih =>
    simp only [tryRules] at h
    split at h
    · rename_i c'' e; simp at h; subst h; exact tryRule_sound δ r hrs.1 c c'' e
    · exact ih hrs.2 h

omit [DecidableEq Q] in
theorem arule_cfg_eq (r : ARule Q) (c : MC Q) (xs : List Nat) (restL restR : Side)
    (hq : c.q = r.q) (hd : c.d = r.d) (hc : c.car = r.car)
    (hL : c.L = instS xs r.lw ++ restL) (hR : c.R = instS xs r.rw ++ restR)
    (hlb : r.lb = true → restL = []) (hrb : r.rb = true → restR = []) :
    c.toCfg = r.cfg xs (den restL) (den restR) := by
  have eL : den c.L = wden xs r.lw (if r.lb then blank else den restL) := by
    rw [hL, den_instS]
    cases e : r.lb
    · rfl
    · rw [hlb e]; rfl
  have eR : den c.R = wden xs r.rw (if r.rb then blank else den restR) := by
    rw [hR, den_instS]
    cases e : r.rb
    · rfl
    · rw [hrb e]; rfl
  unfold MC.toCfg ARule.cfg
  rw [hd, ← hq, ← hc, ← eL, ← eR]

theorem tryARule_sound (r : ARule Q) (hr : ARuleOK δ r) (c c' : MC Q) (h : tryARule r c = some c') :
    Reach δ c.toCfg c'.toCfg := by
  unfold tryARule at h
  split at h
  · rename_i hm
    obtain ⟨hq, hd, hc⟩ := hm
    split at h
    · rename_i pl restL pr restR _ _
      split at h
      · cases h
      · rename_i hb
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          not_or, not_and, ne_eq] at hb
        have hlb : r.lb = true → restL = [] := fun e => by
          have := hb.1 e; simpa using this
        have hrb : r.rb = true → restR = [] := fun e => by
          have := hb.2 e; simpa using this
        split at h
        · cases h
        · rename_i k ns _
          split at h
          · rename_i hh
            obtain ⟨_, hct, hL, hR⟩ := hh
            simp only [Option.some.injEq] at h; subst h
            have e1 := arule_cfg_eq r c _ restL restR hq hd hc hL hR hlb hrb
            have e2 := arule_cfg_eq r ⟨c.q, c.d, c.car, instS (r.fin k ns) r.lw ++ restL,
              instS (r.fin k ns) r.rw ++ restR⟩ _ restL restR hq hd hc rfl rfl hlb hrb
            rw [e1, e2]
            exact hr k ns (den restL) (den restR) (ctrOK_of_ctrB _ _ _ hct)
          · cases h
    · cases h
  · cases h

theorem tryARules_sound (rs : List (ARule Q)) (hrs : AllAOK δ rs) (c c' : MC Q) (h : tryARules rs c = some c') :
    Reach δ c.toCfg c'.toCfg := by
  induction rs with
  | nil => cases h
  | cons r rs ih =>
    simp only [tryARules] at h
    split at h
    · rename_i c'' e; simp at h; subst h; exact tryARule_sound δ r hrs.1 c c'' e
    · exact ih hrs.2 h

end

/-! ### One move -/

/-- The result of a move. -/
inductive Res (Q : Type) where
  | mv (c : MC Q)
  | hlt
  | stuck

section
variable (δ : Q → Bool → Option (Bool × Dir × Q))

/-- The window of a block move: the cells left of the head, from the head, and the sides beyond (the side ahead
without its nearest block). -/
def window (K : Nat) (c : MC Q) : Option (List Bool × List Bool × Side × Side) :=
  match c.d with
  | .R => some (c.car, (popB K c.R).1, c.L, (popB K c.R).2)
  | .L => match (popB K c.L).1 with
    | [] => none
    | b :: bt => some (bt, b :: c.car, (popB K c.L).2, c.R)

/-- The block move (no chain): out right or left, the carried cells are the nearest `|car|` ones, the block
farthest from the exit is left on the side behind the exit. -/
def bmove (K fuel : Nat) (c : MC Q) : Res Q :=
  if popOK c.L && popOK c.R then
    match window K c with
    | none => .stuck
    | some (l, r, sL, sR) =>
      match lrun δ fuel 0 l r c.q with
      | none => .stuck
      | some .halt => .hlt
      | some (.exR _ l' q') => .mv ⟨q', .R, l'.take c.car.length, pushN (l'.drop c.car.length) 1 sL, sR⟩
      | some (.exL _ r' q') => .mv ⟨q', .L, r'.take c.car.length, sL, pushN (r'.drop c.car.length) 1 sR⟩
  else .stuck

/-- A chain move: the head crosses the whole nearest run ahead and comes out in the same state and direction,
carrying the same cells, leaving `n` copies of one word behind. -/
def chain (K fuel : Nat) (c : MC Q) : Option (MC Q) :=
  match c.d with
  | .R =>
    match c.R with
    | (w, n) :: s =>
      if 1 ≤ n ∧ w.length = K then
        match lrun δ fuel 0 c.car w c.q with
        | some (.exR _ l' q') =>
          if q' = c.q ∧ l'.take c.car.length = c.car then
            some ⟨c.q, .R, c.car, pushN (l'.drop c.car.length) n c.L, s⟩
          else none
        | _ => none
      else none
    | [] => none
  | .L =>
    match c.L with
    | (b :: bt, n) :: s =>
      if 1 ≤ n ∧ (b :: bt).length = K then
        match lrun δ fuel 0 bt (b :: c.car) c.q with
        | some (.exL _ r' q') =>
          if q' = c.q ∧ r'.take c.car.length = c.car then
            some ⟨c.q, .L, c.car, s, pushN (r'.drop c.car.length) n c.R⟩
          else none
        | _ => none
      else none
    | _ => none

/-- One move: a rule jump, else a chain step, else a block. -/
def mstep (K fuel : Nat) (rules : List (Rule Q)) (arules : List (ARule Q)) (c : MC Q) : Res Q :=
  match tryRules rules c with
  | some c' => .mv c'
  | none =>
    match tryARules arules c with
    | some c' => .mv c'
    | none =>
      match chain δ K fuel c with
      | some c' => .mv c'
      | none => bmove δ K fuel c

omit [DecidableEq Q] in
theorem app_take_drop (l : List Bool) (m : Nat) (T : Tape) : app (l.take m) (app (l.drop m) T) = app l T := by
  rw [app_app, List.take_append_drop]

omit [DecidableEq Q] in
theorem bmove_sound (K fuel : Nat) (c : MC Q) :
    (∀ c', bmove δ K fuel c = .mv c' → Reach δ c.toCfg c'.toCfg) ∧
    (bmove δ K fuel c = .hlt → Halts δ c.toCfg) := by
  unfold bmove
  split
  · rename_i hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hokL, hokR⟩ := hok
    split
    · exact ⟨fun _ h => (nomatch h), fun h => (nomatch h)⟩
    · rename_i l r sL sR hw
      -- the configuration is the window over the sides beyond
      have hc : c.toCfg = ⟨app l (den sL), app r (den sR), c.q⟩ := by
        unfold window at hw
        unfold MC.toCfg
        cases hd : c.d with
        | R =>
          rw [hd] at hw; simp at hw
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
          simp only
          rw [← den_popB K c.R hokR]
        | L =>
          rw [hd] at hw; simp only at hw
          split at hw
          · cases hw
          · rename_i b bt hb
            simp at hw
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
            simp only
            rw [den_popB K c.L hokL, hb]
            rfl
      split
      · exact ⟨fun _ h => (nomatch h), fun h => (nomatch h)⟩
      · rename_i e
        have := lrun_sound δ fuel 0 l r c.q _ e
        constructor
        · intro c' h; cases h
        · intro _; rw [hc]; exact this (den sL) (den sR)
      · rename_i n l' q' e
        have hs := lrun_sound δ fuel 0 l r c.q _ e (den sL) (den sR)
        constructor
        · intro c' h
          simp at h; subst h
          rw [hc]
          refine ⟨n - 0, ?_⟩
          rw [hs]
          unfold MC.toCfg
          simp only
          rw [den_pushN, rep_one, app_take_drop]
        · intro h; cases h
      · rename_i n r' q' e
        have hs := lrun_sound δ fuel 0 l r c.q _ e (den sL) (den sR)
        constructor
        · intro c' h
          simp at h; subst h
          rw [hc]
          refine ⟨n - 0, ?_⟩
          rw [hs]
          unfold MC.toCfg
          simp only
          rw [den_pushN, rep_one, app_take_drop]
        · intro h; cases h
  · exact ⟨fun _ h => (nomatch h), fun h => (nomatch h)⟩

theorem chain_sound (K fuel : Nat) (c c' : MC Q) (h : chain δ K fuel c = some c') : Reach δ c.toCfg c'.toCfg := by
  unfold chain at h
  cases hd : c.d with
  | R =>
    rw [hd] at h
    simp only at h
    split at h
    · rename_i w n s hR
      split at h
      · split at h
        · rename_i _ m l' q' e
          split at h
          · rename_i hh
            obtain ⟨hq, ht⟩ := hh
            simp at h; subst h
            have hs := lrun_sound δ fuel 0 c.car w c.q _ e
            have blk : ∀ L R : Tape, steps δ (m - 0) ⟨app c.car L, app w R, c.q⟩ =
                some ⟨app c.car (app (l'.drop c.car.length) L), R, c.q⟩ := by
              intro L R
              rw [hs L R, hq]
              conv => lhs; rw [← app_take_drop l' c.car.length L]
              rw [ht]
            have := cross_r δ blk n (den c.L) (den s)
            refine ⟨n * (m - 0), ?_⟩
            unfold MC.toCfg
            rw [hd, hR]
            simp only [den_cons]
            rw [this, den_pushN]
          · cases h
        · cases h
      · cases h
    · cases h
  | L =>
    rw [hd] at h
    simp only at h
    split at h
    · rename_i b bt n s hL
      split at h
      · split at h
        · rename_i _ m r' q' e
          split at h
          · rename_i hh
            obtain ⟨hq, ht⟩ := hh
            simp at h; subst h
            have hs := lrun_sound δ fuel 0 bt (b :: c.car) c.q _ e
            have blk : ∀ L R : Tape, steps δ (m - 0) (lcfg (app (b :: bt) L) (app c.car R) c.q) =
                some (lcfg L (app c.car (app (r'.drop c.car.length) R)) c.q) := by
              intro L R
              show steps δ (m - 0) ⟨app bt L, app (b :: c.car) R, c.q⟩ = _
              rw [hs L R, hq]
              conv => lhs; rw [← app_take_drop r' c.car.length R]
              rw [ht]
            have := cross_ml δ blk n (den s) (den c.R)
            refine ⟨n * (m - 0), ?_⟩
            unfold MC.toCfg
            rw [hd, hL]
            simp only [den_cons]
            rw [this, den_pushN]
          · cases h
        · cases h
      · cases h
    · cases h

theorem mstep_sound (K fuel : Nat) (rules : List (Rule Q)) (arules : List (ARule Q)) (hr : AllOK δ rules)
    (ha : AllAOK δ arules) (c : MC Q) :
    (∀ c', mstep δ K fuel rules arules c = .mv c' → Reach δ c.toCfg c'.toCfg) ∧
    (mstep δ K fuel rules arules c = .hlt → Halts δ c.toCfg) := by
  unfold mstep
  split
  · rename_i c'' e
    constructor
    · intro c' h; simp at h; subst h; exact tryRules_sound δ rules hr c c'' e
    · intro h; cases h
  · split
    · rename_i c'' e
      constructor
      · intro c' h; simp at h; subst h; exact tryARules_sound δ arules ha c c'' e
      · intro h; cases h
    · split
      · rename_i c'' e
        constructor
        · intro c' h; simp at h; subst h; exact chain_sound δ K fuel c c'' e
        · intro h; cases h
      · exact bmove_sound δ K fuel c

/-! ## The run -/

/-- Moves until a halt (`true`) or the end of the fuel or a stuck move (`false`). -/
def runC (K fuel : Nat) (rules : List (Rule Q)) (arules : List (ARule Q)) : Nat → MC Q → Bool
  | 0, _ => false
  | n + 1, c =>
    match mstep δ K fuel rules arules c with
    | .hlt => true
    | .stuck => false
    | .mv c' => runC K fuel rules arules n c'

/-- **Halting by a checked macro run.** -/
theorem runC_sound (K fuel : Nat) (rules : List (Rule Q)) (arules : List (ARule Q)) (hr : AllOK δ rules)
    (ha : AllAOK δ arules) :
    ∀ (n : Nat) (c : MC Q), runC δ K fuel rules arules n c = true → Halts δ c.toCfg
  | 0, c, h => by simp [runC] at h
  | n + 1, c, h => by
    simp only [runC] at h
    have hs := mstep_sound δ K fuel rules arules hr ha c
    split at h
    · rename_i e; exact hs.2 e
    · cases h
    · rename_i c' e
      exact (hs.1 c' e).halts δ (runC_sound K fuel rules arules hr ha n c' h)

/-- The start: blank tape, moving right, carrying `m` blank cells. -/
def start (q : Q) (m : Nat) : MC Q := ⟨q, .R, List.replicate m false, [], []⟩

omit [DecidableEq Q] in
theorem start_toCfg (q : Q) (m : Nat) : (start q m).toCfg = blankCfg q := by
  show (⟨app (List.replicate m false) blank, blank, q⟩ : Cfg Q) = ⟨blank, blank, q⟩
  rw [app_replicate_false_blank]

end

end MR
end TM
