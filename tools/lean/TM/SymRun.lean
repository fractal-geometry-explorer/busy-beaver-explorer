import TM.SymFact
import TM.Insert
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.DHashMap

/-!
# A run by facts with unknown lengths, for a long bound on when a machine can halt

The search that puts the facts of `TM/SymFact.lean` together. Nothing here needs a proof beyond the types: every fact that the
search makes is a true one (`VF`), so a wrong guess can only make it stop early.

A trip of the head into the tape on its left, up to the moment it comes out again, is a `call`. Its fact is kept (`memo`) under the runs
it saw, where the runs of `long` blocks or more count as unknowns, so that it serves for all lengths that meet its conditions. When the
same head stands before the same runs up to such lengths, the way between the two times is followed once more with every long run as an
unknown (`period`), and if it only changes the lengths by fixed amounts it is taken as many times as possible at once (`iter`).

`far δ K N rounds`: the run accounts for `N` steps or more. `far_ok`: then the machine makes `N` steps from blank tape without halting.
-/

namespace TM.Sym
open TM TM.MR TM.CarryRun

abbrev Q6 := Fin 6
deriving instance Hashable for CarryRun.Node

/-- Runs of so many blocks have an unknown as their length. -/
def long : Int := 6

/-- Moves in one go without a call. -/
def stretch : Nat := 1000
/-- Calls inside one call. -/
def calls : Nat := 300
/-- Calls inside calls, at most. -/
def depth : Nat := 3000
/-- Moves inside one call of the outermost loop, at most. A call that needs more comes to nothing, and the run goes on move by move. -/
def budget : Nat := 1000000

variable (δ : Q6 → Bool → Option (Bool × Dir × Q6)) (K : Nat)

structure Cell where
  /-- There are facts that see more runs. -/
  more : Bool := false
  facts : List (VF δ K) := []

instance : Inhabited (Cell δ K) := ⟨{}⟩

structure S where
  ents : Std.DHashMap (Node Q6 × Nat) (fun p => Option {e : Ent Q6 // e.OK δ K p.1 p.2}) := {}
  memo : Std.HashMap UInt64 (Cell δ K) := {}
  nf : Nat := 0
  jumps : Nat := 0
  /-- Places where a call came to nothing. -/
  bad : Std.HashSet UInt64 := {}
  /-- Moves left for the present call of the outermost loop. -/
  left : Nat := 0

abbrev M := StateM (S δ K)

variable {δ K}

def getEnt (x : Node Q6) (b : Nat) : M δ K (Option {e : Ent Q6 // e.OK δ K x b}) := do
  match (← get).ents.get? (x, b) with
  | some e => return e
  | none =>
    let e := entry δ K x b
    modify fun s => {s with ents := s.ents.insert (x, b) e}
    return e

inductive R (δ : Q6 → Bool → Option (Bool × Dir × Q6)) (K : Nat) where
  | ok (g : VF δ K)
  /-- The head is at the end of the known runs on the left (right). -/
  | need (left : Bool)
  | stop

/-- One move of the head. -/
def step (g : VF δ K) : M δ K (R δ K) := do
  match hf : g.1.front with
  | [] =>
    if hz : g.1.fz = true then
      match ← getEnt g.1.cn 0 with
      | none => return .stop
      | some e => return .ok (adv0 g hf hz e)
    else return .need g.1.cn.left
  | t :: rest =>
    match ← getEnt g.1.cn t.b with
    | none => return .stop
    | some e =>
      if t.v ≤ 1 && !t.f.t.isEmpty && !decide (e.1.node = g.1.cn) then
        match conc g with
        | some g => return .ok g
        | none => return .stop
      else match adv g t rest hf e with
        | some g => return .ok g
        | none => return .stop

/-- One more run at the far end, with an unknown as its length from `from_` blocks on. -/
def ext (g : VF δ K) (left : Bool) (dirty : Bool) (b : Nat) (v : Int) (from_ : Int := long) : VF δ K :=
  let (f, rho) := if dirty || v < from_ then (F.c v, g.1.rho) else (F.x g.1.rho.size, g.1.rho.push v)
  if left then if h : g.1.lz = false then ⟨_, extL_valid g.2 h ⟨b, f, v⟩ rho⟩ else g
  else if h : g.1.rz = false then ⟨_, extR_valid g.2 h ⟨b, f, v⟩ rho⟩ else g

def setL (g : VF δ K) : VF δ K := ⟨_, blank_valid g.2⟩
def setR (g : VF δ K) : VF δ K := ⟨_, blankR_valid g.2⟩
def init' (x : Node Q6) (lz rz : Bool) : VF δ K := ⟨_, init_valid x lz rz⟩

/-! ## The store -/

def sg (h : UInt64) (b : Nat) (v : Int) : UInt64 := mixHash (mixHash h (hash b)) (if v < long then hash v else 7777)
def sig (g : Fact Q6) : UInt64 :=
  let f := fun (h : UInt64) (l : List Tok) => l.foldl (fun h t => sg h t.b t.v) h
  f (mixHash 12345 (f (hash g.cn) g.cl)) g.cr

def fitsGo : List Tok → List (Nat × Int) → Array Int → Option (Bool × Array Int)
  | [], l, ρ => some (l.isEmpty, ρ)
  | _, [], _ => none
  | t :: s, (b, v) :: l, ρ => if t.b ≠ b then none else
    match t.f.t with
    | [] => if t.f.k = v then fitsGo s l ρ else none
    | [(i, _)] => fitsGo s l (ρ.set! i v)
    | _ => none

/-- Does the fact serve for these runs? -/
def fits (g : Fact Q6) (toks : List (Nat × Int)) : Bool :=
  match fitsGo g.sl.reverse toks (Array.replicate g.rho.size 0) with
  | none => false
  | some (e, ρ) => (!g.lz || e) && g.cons.all fun c => decide (0 ≤ c.ev fun i => ρ.getD i 0)

def lookupGo (toks : List (Nat × Int)) (m : Std.HashMap UInt64 (Cell δ K)) : UInt64 → List (Nat × Int) → Option (VF δ K)
  | h, l =>
    match m[h]? with
    | none => none
    | some c => match c.facts.find? (fits ·.1 toks) with
      | some g => some g
      | none => if c.more then match l with
          | [] => none
          | (b, v) :: l => lookupGo toks m (sg h b v) l
        else none
termination_by _ l => l.length

def lookup (x : Node Q6) (toks : List (Nat × Int)) : M δ K (Option (VF δ K)) := do
  return lookupGo toks (← get).memo (hash x) toks

def insertGo (g : VF δ K) : UInt64 → List Tok → List (Nat × Int) → Std.HashMap UInt64 (Cell δ K) → Std.HashMap UInt64 (Cell δ K)
  | h, _ :: s, (b, v) :: l, m => insertGo g (sg h b v) s l (m.alter h fun
      | none => some ⟨true, []⟩
      | some c => some {c with more := true})
  | h, _, _, m => m.alter h fun
      | none => some ⟨false, [g]⟩
      | some c => some {c with facts := g :: c.facts.take 5}

def insert (g : VF δ K) (toks : List (Nat × Int)) : M δ K Unit := do
  let s ← get
  let s := if s.nf > 2000000 then {s with memo := {}, nf := 0} else s
  let m := s.memo
  set {s with memo := {}}
  let m := insertGo g (hash g.1.sn) g.1.sl toks m
  modify fun s => {s with memo := m, nf := s.nf + 1}

/-! ## Repeats -/

/-- By how much the unknowns change from the runs `a` to the runs `b`. -/
def diff : List Tok → List Tok → Array Int → Option (Array Int)
  | [], [], σ => some σ
  | x :: a, y :: b, σ => if x.b ≠ y.b then none else
     match x.f.t with
     | [] => if y.f = x.f then diff a b σ else none
     | [(i, _)] => if y.f.t = [(i, 1)] then diff a b (σ.set! i y.f.k) else none
     | _ => none
  | _, _, _ => none

/-- As many rounds of `g` as its conditions allow for the numbers at hand: with a form for the number of rounds if there is one, and
else with the number. -/
def rounds (g : VF δ K) (d : Array Int) : Option (VF δ K) := do
  let best := g.1.cons.foldl (fun (best : Option (Int × F × Int)) c =>
    let e := slope d c.t
    if 0 ≤ e then best else
      let q := (c.ev fun i => g.1.rho.getD i 0) / (-e) + 1
      match best with
      | some (q', _, _) => if q < q' then some (q, c, -e) else best
      | none => some (q, c, -e)) none
  let (q, c, a) ← best
  if q < 3 then none else
  let sym := if c.t.all fun p => p.2 % a = 0 then iter g d ⟨c.k / a + 1, c.t.map fun p => (p.1, p.2 / a)⟩ q else none
  match sym with
  | some h => if h.1.cons.all fun c => decide (0 ≤ c.ev fun i => g.1.rho.getD i 0) then some h else iter g d (F.c q) q
  | none => iter g d (F.c q) q

/-! ## The search -/

/-- The fact so far; the runs further left that it has not seen; does the fact hold for the numbers at hand only? -/
structure Fr (δ : Q6 → Bool → Option (Bool × Dir × Q6)) (K : Nat) where
  g : VF δ K
  pend : List (Nat × Int)
  dirty : Bool

def extN (g : VF δ K) (dirty : Bool) : Nat → List (Nat × Int) → VF δ K × List (Nat × Int)
  | 0, p => (g, p)
  | _, [] => (g, [])
  | n + 1, (b, v) :: p => extN (ext g true dirty b v) dirty n p

/-- Fact `h` after the present one, if need be with numbers for the unknowns. -/
def Fr.andThen (f : Fr δ K) (h : VF δ K) : Option (Fr δ K) :=
  let (g, p) := extN f.g f.dirty (h.1.sl.length - f.g.1.cl.length) f.pend
  let g := if h.1.lz && !g.1.lz && p.isEmpty then setL g else g
  match comp g h with
  | some g => some {f with g, pend := p}
  | none => do
    let g ← conc g
    match comp g h with
    | some g => some {f with g, pend := p, dirty := true}
    | none => do
      let h ← conc h
      let g ← comp g h
      some {f with g, pend := p, dirty := true}

inductive O (δ : Q6 → Bool → Option (Bool × Dir × Q6)) (K : Nat) where
  | exit (f : Fr δ K)
  | call (f : Fr δ K)
  /-- Neither of these after so many moves. -/
  | more (f : Fr δ K)
  | stop

/-- Moves until the head comes out on the right or stands before a long run on its left. -/
def walk : Nat → Bool → Fr δ K → M δ K (O δ K)
  | 0, _, f => return .more f
  | n + 1, fresh, f => do
    if !fresh && f.g.1.cn.left && (match f.g.1.cl with | t :: _ => decide (long ≤ t.v) | [] => false) then return .call f
    modify fun s => {s with left := s.left - 1}
    let was := f.g.1.rho.size
    match ← step f.g with
    | .stop => return .stop
    | .ok g => walk n (fresh && g.1.rho.size != was && was != 0) {f with g, dirty := f.dirty || (was != 0 && g.1.rho.size = 0)}
    | .need true =>
      match f.pend with
      | (b, v) :: p => walk n fresh {f with g := ext f.g true f.dirty b v, pend := p}
      | [] => walk n fresh {f with g := setL f.g}
    | .need false => return .exit f

mutual
/-- The trip of head `x` into the runs `toks` on its left. -/
def call : Nat → Node Q6 → List (Nat × Int) → M δ K (Option (VF δ K))
  | 0, _, _ => return none
  | n + 1, x, toks => do
    match ← lookup x toks with
    | some g => return some g
    | none =>
      match ← loop n calls true ⟨init' x false false, toks, false⟩ {} 0 with
      | some f =>
        if !f.dirty then insert f.g toks
        return some f.g
      | none => return none
termination_by n => (n, 0)

def docall : Nat → Fr δ K → M δ K (Option (Fr δ K))
  | 0, _ => return none
  | n + 1, f => do
    match ← call n f.g.1.cn (f.g.1.cl.map (fun t => (t.b, t.v)) ++ f.pend) with
    | none => return none
    | some h => return f.andThen h
termination_by n => (n, 0)

/-- Until the head comes out on the right, or for so many calls. -/
def loop : Nat → Nat → Bool → Fr δ K → Std.HashMap UInt64 Nat → Nat → M δ K (Option (Fr δ K))
  | 0, _, _, _, _, _ => return none
  | _, 0, _, f, _, _ => return some f
  | n + 1, m + 1, fresh, f, seen, i => do
    if n + 1 = depth then modify fun s => {s with left := budget}
    else if (← get).left = 0 then return none
    match ← walk stretch fresh f with
    | .stop => return none
    | .exit f => return some f
    | .more f => loop (n + 1) m false f seen (i + 1)
    | .call f =>
      let h := sig f.g.1
      if (← get).bad.contains h then loop (n + 1) m true f seen (i + 1) else
      let (f, seen) ← match seen[h]? with
        | none => pure (f, seen.insert h i)
        | some j => match ← jump n f (i - j) with
          | some f => pure (f, {})
          | none => pure (f, seen.insert h i)
      match ← docall n f with
      | none =>
        modify fun s => {s with bad := s.bad.insert h}
        loop (n + 1) m true f seen (i + 1)
      | some f => loop (n + 1) m false f seen (i + 1)
termination_by n m => (n, m)

/-- A period of `per` calls as many times as possible. A run that is only just long can become short on the way, which stops the first
try; so there are more, with unknowns only for longer runs. -/
def jump : Nat → Fr δ K → Nat → M δ K (Option (Fr δ K))
  | 0, _, _ => return none
  | n + 1, f, per => do
    match ← tryJump n f per long with
    | some f => return some f
    | none => match ← tryJump n f per (2 * long) with
      | some f => return some f
      | none => tryJump n f per (5 * long)
termination_by n => (n, 0)

def tryJump : Nat → Fr δ K → Nat → Int → M δ K (Option (Fr δ K))
  | 0, _, _, _ => return none
  | n + 1, f, per, from_ => do
    let g₀ : VF δ K := init' f.g.1.cn false false
    let g₀ := f.g.1.cl.foldl (fun g t => ext g true false t.b t.v from_) g₀
    let g₀ := f.g.1.cr.foldl (fun g t => ext g false false t.b t.v from_) g₀
    let g₀ := if f.g.1.lz then setL g₀ else g₀
    let g₀ := if f.g.1.rz then setR g₀ else g₀
    match ← period n per ⟨g₀, f.pend, false⟩ with
    | none => return none
    | some h =>
      if h.dirty || h.g.1.cn ≠ h.g.1.sn then return none
      match (do
        let d ← diff h.g.1.sl.reverse h.g.1.cl (Array.replicate h.g.1.rho.size 0)
        let d ← diff h.g.1.sr.reverse h.g.1.cr d
        let h ← rounds h.g d
        f.andThen h) with
      | none => return none
      | some f =>
        modify fun s => {s with jumps := s.jumps + 1}
        return some f
termination_by n => (n, 0)

def period : Nat → Nat → Fr δ K → M δ K (Option (Fr δ K))
  | 0, _, _ => return none
  | _, 0, f => return some f
  | n + 1, k + 1, f => do
    match ← docall n f with
    | none => return none
    | some f => match ← walk stretch false f with
      | .call f => period n k f
      | _ => return none
termination_by n => (n, 0)
end

variable (δ K)

/-- The run from blank tape, for so many calls of the outermost loop. -/
def top (rounds : Nat) : Option (VF δ K) :=
  match (loop depth rounds true ⟨init' ⟨false, 0, 0⟩ true true, [], true⟩ {} 0 : M δ K _).run' {} with
  | some f => conc f.g
  | none => none

/-- A fact of `N` steps from blank tape. -/
def enough (N : Nat) (g : Fact Q6) : Bool :=
  decide (g.sn = ⟨false, 0, 0⟩) && g.sl.isEmpty && g.sr.isEmpty && g.cons.isEmpty && g.s.t.isEmpty && decide ((N : Int) ≤ g.s.k)

def far (N rounds : Nat) : Bool :=
  match top δ K rounds with
  | some g => enough N g.1
  | none => false

variable {δ K}

theorem enough_ok {N : Nat} {g : Fact Q6} (hg : g.Valid δ K) (h : enough N g = true) : ∃ c, steps δ N (blankCfg 0) = some c := by
  simp only [enough, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩ := h
  obtain ⟨_, _, h⟩ := hg (fun _ => 0) (by rw [h₄]; intro c h; cases h) (by rw [h₂]; exact NN.nil) (by rw [h₃]; exact NN.nil)
  obtain ⟨n, hn, e⟩ := h blank blank (fun _ => rfl) (fun _ => rfl)
  have hN : N ≤ n := by simp only [F.ev, h₅, evT] at hn; omega
  have start : g.sn.cfg K (den K true (fun _ => 0) g.sl.reverse blank) (den K false (fun _ => 0) g.sr.reverse blank) = blankCfg 0 := by
    rw [h₁, h₂, h₃]
    show (⟨app (near K true 0) blank, blank, 0⟩ : Cfg Q6) = _
    rw [← blank_block K]; rfl
  rw [start] at e
  exact CarryRun.enough hN e

/-- **If the check passes, the machine makes `N` steps from blank tape without halting.** -/
theorem far_ok {N rounds : Nat} (h : far δ K N rounds = true) : ∃ c, steps δ N (blankCfg 0) = some c := by
  unfold far at h
  split at h
  · rename_i g _; exact enough_ok g.2 h
  · cases h

/-! ## The same with left and right exchanged

A trip into the left side is remembered and one into the right side is not, so for some machines the mirror image is much faster. -/

def mir (δ : Q6 → Bool → Option (Bool × Dir × Q6)) : Q6 → Bool → Option (Bool × Dir × Q6) :=
  fun q b => (δ q b).map fun r => (r.1, r.2.1.flip, r.2.2)

theorem steps_mir (n : Nat) : ∀ c : Cfg Q6, steps (mir δ) n (mirrorCfg id c) = (steps δ n c).map (mirrorCfg id) := by
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c
    have h := step_mirrorCfg δ (mir δ) id (fun q b => by simp [mir]) c
    simp only [steps, h]
    cases TM.step δ c with
    | none => rfl
    | some c' => exact ih c'

theorem far_mir_ok {N rounds : Nat} (h : far (mir δ) K N rounds = true) : ∃ c, steps δ N (blankCfg 0) = some c := by
  obtain ⟨c, hc⟩ := far_ok h
  have e := steps_mir (δ := δ) N (blankCfg 0)
  rw [mirrorCfg_blank, show (id (0 : Q6)) = 0 from rfl, hc] at e
  cases h' : steps δ N (blankCfg 0) with
  | none => rw [h'] at e; cases e
  | some c' => exact ⟨c', rfl⟩

end TM.Sym
