import TM.CarryRun

/-!
# Facts about a machine with run lengths as unknowns

The tape is cut into blocks of `K` cells, with one block carried behind the head, as in `TM/CarryRun.lean`. A `Fact` says: from this
head and these runs on both sides, with any tape beyond them, the machine comes to that head and those runs, after at least so many
steps. The lengths of the runs are linear forms in unknown whole numbers (`F`), and the fact holds whenever the forms in `cons` are not
negative. Every operation on facts that is defined here gives a true fact again (`Fact.Valid`):

* `init_valid`: nothing has happened yet;
* `ext_valid`, `blank_valid`: a further run at the far end of a side, or blank tape there;
* `adv_valid`: the head crosses one block, or a whole run of equal blocks;
* `conc_valid`: the unknowns are replaced by numbers;
* `comp_valid`: one fact after another;
* `iter_valid`: a fact that ends in its own start with every length changed by a fixed amount, `m` times, where `m` is again a linear form.

`TM/SymRun.lean` has the search that puts them together.
-/

namespace TM.Sym
open TM TM.MR TM.CarryRun

/-! ## Linear forms -/

/-- The linear form `k + Σ a xᵢ` over the pairs `(i, a)` in `t`. -/
structure F where
  k : Int
  t : List (Nat × Int)
  deriving DecidableEq, Repr, Inhabited

def evT (ρ : Nat → Int) : List (Nat × Int) → Int
  | [] => 0
  | (i, a) :: t => a * ρ i + evT ρ t

/-- The value of a form. -/
def F.ev (f : F) (ρ : Nat → Int) : Int := f.k + evT ρ f.t

def addT : List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | [], g => g
  | f, [] => f
  | (i, a) :: f, (j, b) :: g =>
    if i < j then (i, a) :: addT f ((j, b) :: g)
    else if j < i then (j, b) :: addT ((i, a) :: f) g
    else if a + b = 0 then addT f g else (i, a + b) :: addT f g
termination_by f g => f.length + g.length

def F.c (k : Int) : F := ⟨k, []⟩
def F.x (i : Nat) : F := ⟨0, [(i, 1)]⟩
def F.add (f g : F) : F := ⟨f.k + g.k, addT f.t g.t⟩
def F.smul (c : Int) (f : F) : F := if c = 0 then ⟨0, []⟩ else ⟨c * f.k, f.t.map fun p => (p.1, c * p.2)⟩
def subT (σ : Array F) : List (Nat × Int) → F → F
  | [], g => g
  | (i, a) :: t, g => subT σ t (g.add ((σ.getD i (F.c 0)).smul a))
/-- Unknown `i` replaced by the form `σ[i]`. -/
def F.sub (f : F) (σ : Array F) : F := subT σ f.t (F.c f.k)
/-- The change of a form when every unknown `i` grows by `d[i]`. -/
def slope (d : Array Int) : List (Nat × Int) → Int
  | [] => 0
  | (i, a) :: t => a * d.getD i 0 + slope d t

theorem evT_addT (ρ : Nat → Int) (f g : List (Nat × Int)) : evT ρ (addT f g) = evT ρ f + evT ρ g := by
  fun_induction addT f g with
  | case1 g => simp [evT]
  | case2 f => simp [evT]
  | case3 i a f j b g h ih => simp only [evT, ih]; omega
  | case4 i a f j b g h h' ih => simp only [evT, ih]; omega
  | case5 i a f j b g h h' e ih =>
    have : i = j := by omega
    subst this
    simp only [evT, ih]
    have : a * ρ i + b * ρ i = 0 := by rw [← Int.add_mul, e, Int.zero_mul]
    omega
  | case6 i a f j b g h h' e ih =>
    have : i = j := by omega
    subst this
    simp only [evT, ih, Int.add_mul]; omega

@[simp] theorem F.ev_c (k : Int) (ρ : Nat → Int) : (F.c k).ev ρ = k := by simp [F.ev, F.c, evT]
@[simp] theorem F.ev_x (i : Nat) (ρ : Nat → Int) : (F.x i).ev ρ = ρ i := by simp [F.ev, F.x, evT]
@[simp] theorem F.ev_add (f g : F) (ρ : Nat → Int) : (f.add g).ev ρ = f.ev ρ + g.ev ρ := by
  simp only [F.ev, F.add, evT_addT]; omega
theorem evT_smul (c : Int) (ρ : Nat → Int) (t : List (Nat × Int)) : evT ρ (t.map fun p => (p.1, c * p.2)) = c * evT ρ t := by
  induction t with
  | nil => simp [evT]
  | cons p t ih => simp only [List.map_cons, evT, ih, Int.mul_add, Int.mul_assoc]
@[simp] theorem F.ev_smul (c : Int) (f : F) (ρ : Nat → Int) : (f.smul c).ev ρ = c * f.ev ρ := by
  unfold F.smul; split
  · rename_i h; subst h; simp [F.ev, evT]
  · simp only [F.ev, evT_smul, Int.mul_add]

/-- The unknowns as `σ` gives them. -/
def under (σ : Array F) (ρ : Nat → Int) : Nat → Int := fun i => (σ.getD i (F.c 0)).ev ρ

theorem ev_subT (σ : Array F) (ρ : Nat → Int) (t : List (Nat × Int)) (g : F) :
    (subT σ t g).ev ρ = g.ev ρ + evT (under σ ρ) t := by
  induction t generalizing g with
  | nil => simp [subT, evT]
  | cons p t ih => simp only [subT, ih, F.ev_add, F.ev_smul, evT, under]; omega
@[simp] theorem F.ev_sub (f : F) (σ : Array F) (ρ : Nat → Int) : (f.sub σ).ev ρ = f.ev (under σ ρ) := by
  rw [F.sub, ev_subT, F.ev_c]; rfl

theorem ev_shift (f : F) (d : Array Int) (ρ : Nat → Int) (m : Int) :
    f.ev (fun i => ρ i + m * d.getD i 0) = f.ev ρ + m * slope d f.t := by
  have : ∀ t : List (Nat × Int), evT (fun i => ρ i + m * d.getD i 0) t = evT ρ t + m * slope d t := by
    intro t
    induction t with
    | nil => simp [evT, slope]
    | cons p t ih =>
      simp only [evT, slope, ih, Int.mul_add, ← Int.mul_assoc, Int.mul_comm p.2 m]; omega
  simp only [F.ev, this]; omega

/-! ## Runs on a side -/

/-- `f` blocks `b`; `v` is the number this stands for in the run at hand, a hint for the search only. -/
structure Tok where
  b : Nat
  f : F
  v : Int
  deriving Repr, Inhabited

def den (K : Nat) (left : Bool) (ρ : Nat → Int) : List Tok → Tape → Tape
  | [], X => X
  | t :: l, X => rep (t.f.ev ρ).toNat (near K left t.b) (den K left ρ l X)

/-- No length is negative. -/
def NN (ρ : Nat → Int) (l : List Tok) : Prop := ∀ t ∈ l, 0 ≤ t.f.ev ρ

theorem NN.nil {ρ : Nat → Int} : NN ρ [] := by intro t h; cases h
theorem NN.cons {ρ : Nat → Int} {t : Tok} {l : List Tok} (h : 0 ≤ t.f.ev ρ) (hl : NN ρ l) : NN ρ (t :: l) := by
  intro u hu; rcases List.mem_cons.1 hu with rfl | hu
  · exact h
  · exact hl u hu
theorem NN.head {ρ : Nat → Int} {t : Tok} {l : List Tok} (h : NN ρ (t :: l)) : 0 ≤ t.f.ev ρ := h t (List.mem_cons_self ..)
theorem NN.tail {ρ : Nat → Int} {t : Tok} {l : List Tok} (h : NN ρ (t :: l)) : NN ρ l := fun u hu => h u (List.mem_cons_of_mem _ hu)
theorem NN.app {ρ : Nat → Int} {l l' : List Tok} (h : NN ρ l) (h' : NN ρ l') : NN ρ (l ++ l') := by
  intro u hu; rcases List.mem_append.1 hu with hu | hu
  · exact h u hu
  · exact h' u hu

theorem den_append (K : Nat) (left : Bool) (ρ : Nat → Int) (l l' : List Tok) (X : Tape) :
    den K left ρ (l ++ l') X = den K left ρ l (den K left ρ l' X) := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [List.cons_append, den, ih]

/-- A run put on a side; `z` says that the tape beyond is blank. -/
def push (z : Bool) (b : Nat) (f : F) (v : Int) (l : List Tok) : List Tok :=
  if f = F.c 0 then l else match l with
  | [] => if z && b == 0 then [] else [⟨b, f, v⟩]
  | t :: l => if t.b = b then ⟨b, f.add t.f, t.v + v⟩ :: l else ⟨b, f, v⟩ :: t :: l

theorem push_spec (K : Nat) (left z : Bool) (b : Nat) (f : F) (v : Int) (l : List Tok) (ρ : Nat → Int) (hf : 0 ≤ f.ev ρ)
    (hl : NN ρ l) : NN ρ (push z b f v l) ∧ ∀ X : Tape, (z = true → X = blank) →
      den K left ρ (push z b f v l) X = rep (f.ev ρ).toNat (near K left b) (den K left ρ l X) := by
  unfold push
  split
  · rename_i h; subst h; exact ⟨hl, fun X _ => by simp⟩
  · split
    · split
      · rename_i h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hz, rfl⟩ := h
        refine ⟨NN.nil, fun X hX => ?_⟩
        rw [hX hz]; exact (near_zero K left _).symm
      · exact ⟨NN.cons hf NN.nil, fun X _ => rfl⟩
    · rename_i t l
      split
      · rename_i h; subst h
        have ht := hl.head
        refine ⟨NN.cons (by simp only [F.ev_add]; omega) hl.tail, fun X _ => ?_⟩
        simp only [den, F.ev_add]
        rw [show (f.ev ρ + t.f.ev ρ).toNat = (f.ev ρ).toNat + (t.f.ev ρ).toNat by omega]
        exact rep_add _ _ _ _
      · exact ⟨NN.cons hf hl, fun X _ => rfl⟩

/-! ## Conditions -/

/-- A condition put with the others; of two that differ in the constant only the stronger one stays. -/
def addCons (c : F) (l : List F) : Option (List F) :=
  match c.t with
  | [] => if 0 ≤ c.k then some l else none
  | _ => some (go l)
where go : List F → List F
  | [] => [c]
  | d :: l => if d.t = c.t then (if c.k < d.k then c :: l else d :: l) else d :: go l

def addConss : List F → List F → Option (List F)
  | [], l => some l
  | c :: cs, l => match addCons c l with
    | none => none
    | some l => addConss cs l

def Pos (ρ : Nat → Int) (l : List F) : Prop := ∀ c ∈ l, 0 ≤ c.ev ρ

theorem Pos.cons_iff {ρ : Nat → Int} {c : F} {l : List F} : Pos ρ (c :: l) ↔ 0 ≤ c.ev ρ ∧ Pos ρ l := by
  simp [Pos]

theorem addCons_go {ρ : Nat → Int} {c : F} : ∀ {l : List F}, Pos ρ (addCons.go c l) → 0 ≤ c.ev ρ ∧ Pos ρ l
  | [], h => ⟨(Pos.cons_iff.1 h).1, by intro c h; cases h⟩
  | d :: l, h => by
    unfold addCons.go at h
    split at h
    · rename_i e
      split at h
      · obtain ⟨h₁, h₂⟩ := Pos.cons_iff.1 h
        exact ⟨h₁, Pos.cons_iff.2 ⟨by simp only [F.ev, e] at h₁ ⊢; omega, h₂⟩⟩
      · obtain ⟨h₁, h₂⟩ := Pos.cons_iff.1 h
        exact ⟨by simp only [F.ev, e] at h₁ ⊢; omega, h⟩
    · obtain ⟨h₁, h₂⟩ := Pos.cons_iff.1 h
      obtain ⟨h₃, h₄⟩ := addCons_go h₂
      exact ⟨h₃, Pos.cons_iff.2 ⟨h₁, h₄⟩⟩

theorem addCons_spec {ρ : Nat → Int} {c : F} {l l' : List F} (h : addCons c l = some l') (hp : Pos ρ l') :
    0 ≤ c.ev ρ ∧ Pos ρ l := by
  unfold addCons at h
  split at h
  · rename_i e
    split at h
    · cases h; exact ⟨by simp only [F.ev, e, evT]; omega, hp⟩
    · cases h
  · cases h; exact addCons_go hp

theorem addConss_spec {ρ : Nat → Int} : ∀ {cs l l' : List F}, addConss cs l = some l' → Pos ρ l' → Pos ρ cs ∧ Pos ρ l
  | [], l, l', h, hp => by cases h; exact ⟨(by intro c h; cases h), hp⟩
  | c :: cs, l, l', h, hp => by
    unfold addConss at h
    split at h
    · cases h
    · rename_i l₁ e
      obtain ⟨h₁, h₂⟩ := addConss_spec h hp
      obtain ⟨h₃, h₄⟩ := addCons_spec e h₂
      exact ⟨Pos.cons_iff.2 ⟨h₃, h₁⟩, h₄⟩

/-! ## Facts -/

/-- From head `sn` between the runs `sl` and `sr` to head `cn` between `cl` and `cr`, in at least `s` steps, if no form in `cons` is
negative. `sl` and `sr` have the run farthest from the head first. `lz` (`rz`): only for blank tape beyond the runs on the left (right).
`rho` holds the numbers that the unknowns stand for in the run at hand, a hint. -/
structure Fact (Q : Type) where
  sn : Node Q
  sl : List Tok
  sr : List Tok
  cn : Node Q
  cl : List Tok
  cr : List Tok
  cons : List F
  lz : Bool
  rz : Bool
  s : F
  rho : Array Int

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) (K : Nat)

def Fact.Valid (g : Fact Q) : Prop :=
  ∀ ρ, Pos ρ g.cons → NN ρ g.sl → NN ρ g.sr → NN ρ g.cl ∧ NN ρ g.cr ∧
    ∀ X Y : Tape, (g.lz = true → X = blank) → (g.rz = true → Y = blank) → ∃ n : Nat, g.s.ev ρ ≤ n ∧
      steps δ n (g.sn.cfg K (den K true ρ g.sl.reverse X) (den K false ρ g.sr.reverse Y)) =
        some (g.cn.cfg K (den K true ρ g.cl X) (den K false ρ g.cr Y))

/-- A true fact. -/
abbrev VF := {g : Fact Q // g.Valid δ K}

variable {δ K}

def init (x : Node Q) (lz rz : Bool) : Fact Q := ⟨x, [], [], x, [], [], [], lz, rz, F.c 0, #[]⟩

theorem init_valid (x : Node Q) (lz rz : Bool) : (init x lz rz).Valid δ K :=
  fun _ _ _ _ => ⟨NN.nil, NN.nil, fun _ _ _ _ => ⟨0, by simp [init], rfl⟩⟩

def extL (g : Fact Q) (t : Tok) (rho : Array Int) : Fact Q := {g with sl := t :: g.sl, cl := g.cl ++ [t], rho}
def extR (g : Fact Q) (t : Tok) (rho : Array Int) : Fact Q := {g with sr := t :: g.sr, cr := g.cr ++ [t], rho}

theorem extL_valid {g : Fact Q} (h : g.Valid δ K) (hz : g.lz = false) (t : Tok) (rho : Array Int) : (extL g t rho).Valid δ K := by
  intro ρ hc hl hr
  obtain ⟨h₁, h₂, h₃⟩ := h ρ hc hl.tail hr
  refine ⟨h₁.app (NN.cons hl.head NN.nil), h₂, fun X Y _ hY => ?_⟩
  obtain ⟨n, hn, e⟩ := h₃ (den K true ρ [t] X) Y (by rw [hz]; intro h; cases h) hY
  exact ⟨n, hn, by simpa only [extL, List.reverse_cons, den_append] using e⟩

theorem extR_valid {g : Fact Q} (h : g.Valid δ K) (hz : g.rz = false) (t : Tok) (rho : Array Int) : (extR g t rho).Valid δ K := by
  intro ρ hc hl hr
  obtain ⟨h₁, h₂, h₃⟩ := h ρ hc hl hr.tail
  refine ⟨h₁, h₂.app (NN.cons hr.head NN.nil), fun X Y hX _ => ?_⟩
  obtain ⟨n, hn, e⟩ := h₃ X (den K false ρ [t] Y) hX (by rw [hz]; intro h; cases h)
  exact ⟨n, hn, by simpa only [extR, List.reverse_cons, den_append] using e⟩

theorem blank_valid {g : Fact Q} (h : g.Valid δ K) : ({g with lz := true} : Fact Q).Valid δ K := by
  intro ρ hc hl hr
  obtain ⟨h₁, h₂, h₃⟩ := h ρ hc hl hr
  exact ⟨h₁, h₂, fun X Y hX hY => h₃ X Y (fun _ => hX rfl) hY⟩

theorem blankR_valid {g : Fact Q} (h : g.Valid δ K) : ({g with rz := true} : Fact Q).Valid δ K := by
  intro ρ hc hl hr
  obtain ⟨h₁, h₂, h₃⟩ := h ρ hc hl hr
  exact ⟨h₁, h₂, fun X Y hX hY => h₃ X Y hX (fun _ => hY rfl)⟩

/-! ## One step after another -/

/-- What follows a fact. -/
theorem then_valid {g g' : Fact Q} (h : g.Valid δ K) (hs : g'.sn = g.sn ∧ g'.sl = g.sl ∧ g'.sr = g.sr)
    (hz : (g.lz = true → g'.lz = true) ∧ (g.rz = true → g'.rz = true)) (sf : F) (hsf : g'.s = g.s.add sf)
    (hc : ∀ ρ, Pos ρ g'.cons → Pos ρ g.cons)
    (H : ∀ ρ, Pos ρ g'.cons → NN ρ g.cl → NN ρ g.cr → NN ρ g'.cl ∧ NN ρ g'.cr ∧
      ∀ X Y : Tape, (g'.lz = true → X = blank) → (g'.rz = true → Y = blank) → ∃ n : Nat, sf.ev ρ ≤ n ∧
        steps δ n (g.cn.cfg K (den K true ρ g.cl X) (den K false ρ g.cr Y)) =
          some (g'.cn.cfg K (den K true ρ g'.cl X) (den K false ρ g'.cr Y))) : g'.Valid δ K := by
  intro ρ hp hl hr
  obtain ⟨e₁, e₂, e₃⟩ := hs
  rw [e₂] at hl; rw [e₃] at hr
  obtain ⟨h₁, h₂, h₃⟩ := h ρ (hc ρ hp) hl hr
  obtain ⟨h₄, h₅, h₆⟩ := H ρ hp h₁ h₂
  refine ⟨h₄, h₅, fun X Y hX hY => ?_⟩
  obtain ⟨n, hn, e⟩ := h₃ X Y (fun h => hX (hz.1 h)) (fun h => hY (hz.2 h))
  obtain ⟨m, hm, e'⟩ := h₆ X Y hX hY
  refine ⟨n + m, by rw [hsf, F.ev_add]; omega, ?_⟩
  rw [e₁, e₂, e₃]; exact steps_seq δ e e'

section moves
variable [DecidableEq Q]

/-- A move into a block: the block left behind, the next head, the steps. -/
structure Ent (Q : Type) where
  out : Nat
  node : Node Q
  n : Nat

variable (δ K) in
def Ent.OK (x : Node Q) (b : Nat) (e : Ent Q) : Prop := ∀ L R : Tape,
  steps δ e.n (if x.left then x.cfg K (app (near K true b) L) R else x.cfg K L (app (near K false b) R)) =
    some (if e.node.left then e.node.cfg K L (app (near K false e.out) R) else e.node.cfg K (app (near K true e.out) L) R)

variable (δ K) in
/-- The move of head `x` into block `b`, worked out cell by cell and checked. -/
def entry (x : Node Q) (b : Nat) : Option {e : Ent Q // e.OK δ K x b} :=
  match h : inside δ K x b with
  | none => none
  | some r =>
    let mk := fun (left : Bool) (n : Nat) (w : List Bool) (q : Q) =>
      let v := fun (u : List Bool) => num (if left then u else u.reverse)
      ((⟨left == x.left, v (w.drop K), 0, n⟩, ⟨left, q, v (w.take K)⟩) : Entry × Node Q)
    let p := match r with
      | .exR n l q => mk false n l q
      | .exL n r q => mk true n r q
      | .halt => (default, x)
    if hf : p.1.fits K x p.2 r = true then some ⟨⟨p.1.out, p.2, p.1.n⟩, fun L R => (entry_sound h hf L R).2⟩ else none

/-- The present place of `g` changed to head `y`, with `f` blocks `out` behind it and `rest` in front, seen from the head `g.cn`. -/
def put (g : Fact Q) (y : Node Q) (out : Nat) (f : F) (v : Int) (rest : List Tok) (cons : List F) (sf : F) : Fact Q :=
  if g.cn.left then
    if y.left then {g with cn := y, cl := rest, cr := push g.rz out f v g.cr, cons, s := g.s.add sf}
    else {g with cn := y, cl := push g.lz out f v rest, cons, s := g.s.add sf}
  else
    if y.left then {g with cn := y, cr := push g.rz out f v rest, cons, s := g.s.add sf}
    else {g with cn := y, cr := rest, cl := push g.lz out f v g.cl, cons, s := g.s.add sf}

/-- The runs in front of the head. -/
def Fact.front (g : Fact Q) : List Tok := if g.cn.left then g.cl else g.cr
/-- The tape beyond them is blank. -/
def Fact.fz (g : Fact Q) : Bool := if g.cn.left then g.lz else g.rz

omit [DecidableEq Q] in
/-- The head crosses one block `b`. -/
theorem put_one {g : Fact Q} (h : g.Valid δ K) {b : Nat} {e : Ent Q} (he : e.OK δ K g.cn b) {rest : List Tok} {cons : List F}
    (hc : ∀ ρ, Pos ρ cons → Pos ρ g.cons)
    (hr : ∀ ρ, Pos ρ cons → NN ρ g.front → NN ρ rest ∧ ∀ X : Tape, (g.fz = true → X = blank) →
      den K g.cn.left ρ g.front X = app (near K g.cn.left b) (den K g.cn.left ρ rest X)) :
    (put g e.node e.out (F.c 1) 1 rest cons (F.c e.n)).Valid δ K := by
  have one : ∀ ρ, 0 ≤ (F.c 1).ev ρ := by intro ρ; simp
  unfold put
  unfold Fact.front Fact.fz at hr
  unfold Ent.OK at he
  cases hx : g.cn.left <;> cases hy : e.node.left <;>
    simp only [hx, hy, ite_true, ite_false, Bool.false_eq_true] at hr he ⊢ <;>
    refine then_valid h ⟨rfl, rfl, rfl⟩ ⟨id, id⟩ (F.c e.n) rfl hc ?_ <;> intro ρ hp hl hr' <;> simp only at hp ⊢
  · obtain ⟨h₁, h₂⟩ := hr ρ hp hr'
    obtain ⟨h₃, h₄⟩ := push_spec K true g.lz e.out (F.c 1) 1 g.cl ρ (one ρ) hl
    refine ⟨h₃, h₁, fun X Y hX hY => ⟨e.n, by simp, ?_⟩⟩
    rw [h₂ Y hY, h₄ X hX, F.ev_c]; exact he _ _
  · obtain ⟨h₁, h₂⟩ := hr ρ hp hr'
    obtain ⟨h₃, h₄⟩ := push_spec K false g.rz e.out (F.c 1) 1 rest ρ (one ρ) h₁
    refine ⟨hl, h₃, fun X Y hX hY => ⟨e.n, by simp, ?_⟩⟩
    rw [h₂ Y hY, h₄ Y hY, F.ev_c]; exact he _ _
  · obtain ⟨h₁, h₂⟩ := hr ρ hp hl
    obtain ⟨h₃, h₄⟩ := push_spec K true g.lz e.out (F.c 1) 1 rest ρ (one ρ) h₁
    refine ⟨h₃, hr', fun X Y hX hY => ⟨e.n, by simp, ?_⟩⟩
    rw [h₂ X hX, h₄ X hX, F.ev_c]; exact he _ _
  · obtain ⟨h₁, h₂⟩ := hr ρ hp hl
    obtain ⟨h₃, h₄⟩ := push_spec K false g.rz e.out (F.c 1) 1 g.cr ρ (one ρ) hr'
    refine ⟨h₁, h₃, fun X Y hX hY => ⟨e.n, by simp, ?_⟩⟩
    rw [h₂ X hX, h₄ Y hY, F.ev_c]; exact he _ _

omit [DecidableEq Q] in
/-- The head crosses a whole run and comes out as it went in. -/
theorem put_all {g : Fact Q} (h : g.Valid δ K) {t : Tok} {e : Ent Q} (he : e.OK δ K g.cn t.b) (hn : e.node = g.cn) {rest : List Tok}
    (hf : g.front = t :: rest) : (put g e.node e.out t.f t.v rest g.cons (t.f.smul e.n)).Valid δ K := by
  have cnt : ∀ ρ, 0 ≤ t.f.ev ρ → (t.f.smul e.n).ev ρ ≤ (((t.f.ev ρ).toNat * e.n : Nat) : Int) := by
    intro ρ h
    rw [F.ev_smul, Int.natCast_mul, Int.toNat_of_nonneg h, Int.mul_comm]; exact Int.le_refl _
  unfold put
  unfold Fact.front at hf
  unfold Ent.OK at he
  rw [hn] at he ⊢
  cases hx : g.cn.left <;> simp only [hx, ite_true, ite_false, Bool.false_eq_true] at hf he ⊢ <;>
    refine then_valid h ⟨rfl, rfl, rfl⟩ ⟨id, id⟩ (t.f.smul e.n) rfl (fun _ => id) ?_ <;> intro ρ hp hl hr' <;> simp only at hp ⊢ <;>
    rw [hf] at *
  · obtain ⟨h₃, h₄⟩ := push_spec K true g.lz e.out t.f t.v g.cl ρ hr'.head hl
    refine ⟨h₃, hr'.tail, fun X Y hX hY => ⟨_, cnt ρ hr'.head, ?_⟩⟩
    rw [h₄ X hX]; exact chain_right he _ _ _
  · obtain ⟨h₃, h₄⟩ := push_spec K false g.rz e.out t.f t.v g.cr ρ hl.head hr'
    refine ⟨hl.tail, h₃, fun X Y hX hY => ⟨_, cnt ρ hl.head, ?_⟩⟩
    rw [h₄ Y hY]; exact chain_left he _ _ _

/-- One block taken off a run, if there is one for sure or it can be asked for. -/
def takeOne (t : Tok) (rest : List Tok) (cons : List F) : Option (List Tok × List F) :=
  if t.f = F.c 1 then some (rest, cons) else
    let f := t.f.add (F.c (-1))
    match addCons f cons with
    | none => none
    | some c => some (⟨t.b, f, t.v - 1⟩ :: rest, c)

theorem takeOne_spec {t : Tok} {rest rest' : List Tok} {cons cons' : List F} (h : takeOne t rest cons = some (rest', cons'))
    {ρ : Nat → Int} (hp : Pos ρ cons') : Pos ρ cons ∧ (NN ρ (t :: rest) → NN ρ rest' ∧ ∀ (left : Bool) (X : Tape),
      den K left ρ (t :: rest) X = app (near K left t.b) (den K left ρ rest' X)) := by
  unfold takeOne at h
  split at h
  · rename_i e; cases h
    refine ⟨hp, fun hn => ⟨hn.tail, fun left X => ?_⟩⟩
    simp only [den, e, F.ev_c]; rfl
  · simp only at h
    split at h
    · cases h
    · rename_i c e; cases h
      obtain ⟨h₁, h₂⟩ := addCons_spec e hp
      refine ⟨h₂, fun hn => ⟨NN.cons h₁ hn.tail, fun left X => ?_⟩⟩
      simp only [F.ev_add, F.ev_c] at h₁
      simp only [den, F.ev_add, F.ev_c]
      rw [show (t.f.ev ρ).toNat = (t.f.ev ρ + -1).toNat + 1 by omega]; rfl

/-- A move of the head by the entry `e` for the block in front. -/
def adv (g : VF δ K) (t : Tok) (rest : List Tok) (hf : g.1.front = t :: rest) (e : {e : Ent Q // e.OK δ K g.1.cn t.b}) :
    Option (VF δ K) :=
  if hn : e.1.node = g.1.cn then some ⟨_, put_all g.2 e.2 hn hf⟩ else
    match h : takeOne t rest g.1.cons with
    | none => none
    | some (_, _) => some ⟨_, put_one g.2 e.2 (fun _ hp => (takeOne_spec (K := K) h hp).1) (fun ρ hp hq => by
        rw [hf] at hq ⊢
        have := (takeOne_spec (K := K) h hp).2 hq
        exact ⟨this.1, fun X _ => this.2 _ X⟩)⟩

/-- The same on blank tape. -/
def adv0 (g : VF δ K) (hf : g.1.front = []) (hz : g.1.fz = true) (e : {e : Ent Q // e.OK δ K g.1.cn 0}) : VF δ K :=
  ⟨_, put_one g.2 e.2 (rest := []) (cons := g.1.cons) (fun _ => id) (fun ρ hp hq => ⟨NN.nil, fun X hX => by
    rw [hf, hX hz]; exact blank_block K _⟩)⟩

/-! ## Numbers for the unknowns, and one fact after another -/

/-- The runs `s` with `σ` for the unknowns, on top of `l`. -/
def pushAll (z : Bool) (σ : Array F) (ρ : Array Int) : List Tok → List Tok → List Tok
  | [], l => l
  | t :: s, l => let f := t.f.sub σ; push z t.b f (f.ev fun i => ρ.getD i 0) (pushAll z σ ρ s l)

omit [DecidableEq Q] in
theorem pushAll_spec (left z : Bool) (σ : Array F) (ρ' : Array Int) (ρ : Nat → Int) {l : List Tok} (hl : NN ρ l) :
    ∀ s : List Tok, NN (under σ ρ) s → NN ρ (pushAll z σ ρ' s l) ∧ ∀ X : Tape, (z = true → X = blank) →
      den K left ρ (pushAll z σ ρ' s l) X = den K left (under σ ρ) s (den K left ρ l X)
  | [], _ => ⟨hl, fun _ _ => rfl⟩
  | t :: s, h => by
    obtain ⟨h₁, h₂⟩ := pushAll_spec left z σ ρ' ρ hl s h.tail
    obtain ⟨h₃, h₄⟩ := push_spec K left z t.b (t.f.sub σ) ((t.f.sub σ).ev fun i => ρ'.getD i 0) _ ρ (by rw [F.ev_sub]; exact h.head) h₁
    refine ⟨h₃, fun X hX => ?_⟩
    simp only [pushAll]
    rw [h₄ X hX, h₂ X hX, F.ev_sub]; rfl

def subTok (σ : Array F) (t : Tok) : Tok := {t with f := t.f.sub σ}

omit [DecidableEq Q] in
theorem den_sub (left : Bool) (σ : Array F) (ρ : Nat → Int) (l : List Tok) (X : Tape) :
    den K left ρ (l.map (subTok σ)) X = den K left (under σ ρ) l X := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [List.map_cons, den, ih, subTok, F.ev_sub]

theorem NN_sub {σ : Array F} {ρ : Nat → Int} {l : List Tok} : NN ρ (l.map (subTok σ)) ↔ NN (under σ ρ) l := by
  simp only [NN, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, subTok, F.ev_sub]

/-- The unknowns replaced by the numbers they stand for. -/
def concF (g : Fact Q) : Fact Q :=
  let σ := g.rho.map F.c
  {g with sl := g.sl.map (subTok σ), sr := g.sr.map (subTok σ), cl := pushAll g.lz σ #[] g.cl [], cr := pushAll g.rz σ #[] g.cr [],
          cons := [], s := g.s.sub σ, rho := #[]}

omit [DecidableEq Q] in
theorem conc_valid {g : Fact Q} (h : g.Valid δ K)
    (hc : (g.cons.all fun c => let e := c.sub (g.rho.map F.c); e.t.isEmpty && decide (0 ≤ e.k)) = true) : (concF g).Valid δ K := by
  intro ρ _ hl hr
  simp only [concF, NN_sub] at hl hr ⊢
  obtain ⟨h₁, h₂, h₃⟩ := h (under (g.rho.map F.c) ρ) (by
    intro c hm
    have := List.all_eq_true.1 hc c hm
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at this
    rw [← F.ev_sub]; simp only [F.ev, this.1, evT]; omega) hl hr
  obtain ⟨h₄, h₅⟩ := pushAll_spec (K := K) true g.lz (g.rho.map F.c) #[] ρ NN.nil g.cl h₁
  obtain ⟨h₆, h₇⟩ := pushAll_spec (K := K) false g.rz (g.rho.map F.c) #[] ρ NN.nil g.cr h₂
  refine ⟨h₄, h₆, fun X Y hX hY => ?_⟩
  obtain ⟨n, hn, e⟩ := h₃ X Y hX hY
  refine ⟨n, by rw [F.ev_sub]; exact hn, ?_⟩
  rw [h₅ X hX, h₇ Y hY, ← List.map_reverse, ← List.map_reverse, den_sub, den_sub]; exact e

def conc (g : VF δ K) : Option (VF δ K) :=
  if g.1.rho.size = 0 then some g else
    if h : _ then some ⟨concF g.1, conc_valid g.2 h⟩ else none

/-- What the unknowns in the runs `s` must be for these runs to be the first of the present ones. Unverified. -/
def mtch : List Tok → List Tok → Array F → Option (Array F)
  | [], _, σ => some σ
  | _, [], _ => none
  | t :: s, u :: l, σ =>
    if t.b ≠ u.b then none else
    match t.f.t with
    | [] => if u.f = t.f then mtch s l σ else none
    | [(i, _)] => mtch s l (σ.set! i u.f)
    | _ => none

/-- The present runs beyond `s`, if they start with `s` under `σ`. -/
def strip (σ : Array F) : List Tok → List Tok → Option (List Tok)
  | [], l => some l
  | _, [] => none
  | t :: s, u :: l => if t.b = u.b ∧ t.f.sub σ = u.f then strip σ s l else none

omit [DecidableEq Q] in
theorem strip_spec {σ : Array F} {ρ : Nat → Int} : ∀ {s l r : List Tok}, strip σ s l = some r → NN ρ l →
    NN (under σ ρ) s ∧ NN ρ r ∧ ∀ (left : Bool) (X : Tape), den K left ρ l X = den K left (under σ ρ) s (den K left ρ r X)
  | [], l, r, h, hl => by simp only [strip] at h; cases h; exact ⟨NN.nil, hl, fun _ _ => rfl⟩
  | t :: s, [], r, h, hl => by simp only [strip] at h; cases h
  | t :: s, u :: l, r, h, hl => by
    simp only [strip] at h
    split at h
    · rename_i e
      obtain ⟨e₁, e₂⟩ := e
      obtain ⟨h₁, h₂, h₃⟩ := strip_spec h hl.tail
      refine ⟨NN.cons (by rw [← F.ev_sub, e₂]; exact hl.head) h₁, h₂, fun left X => ?_⟩
      simp only [den, h₃, e₁, ← e₂, F.ev_sub]
    · cases h

/-- Fact `h` with `σ` for its unknowns after fact `g`, with the runs `l`, `r` of `g` that `h` does not see. -/
def compF (g h : Fact Q) (σ : Array F) (l r : List Tok) (cons : List F) : Fact Q :=
  {g with cn := h.cn, cl := pushAll g.lz σ g.rho h.cl l, cr := pushAll g.rz σ g.rho h.cr r, cons, s := g.s.add (h.s.sub σ)}

omit [DecidableEq Q] in
theorem comp_valid {g h : Fact Q} (hg : g.Valid δ K) (hh : h.Valid δ K) {σ : Array F} {l r : List Tok} {cons : List F}
    (hl : strip σ h.sl.reverse g.cl = some l) (hr : strip σ h.sr.reverse g.cr = some r) (hn : h.sn = g.cn)
    (hlz : h.lz = true → g.lz = true ∧ l = []) (hrz : h.rz = true → g.rz = true ∧ r = [])
    (hc : addConss (h.cons.map (·.sub σ)) g.cons = some cons) : (compF g h σ l r cons).Valid δ K := by
  refine then_valid hg ⟨rfl, rfl, rfl⟩ ⟨id, id⟩ (h.s.sub σ) rfl (fun ρ hp => (addConss_spec hc hp).2) ?_
  intro ρ hp h₁ h₂
  have rev : ∀ {s : List Tok}, NN (under σ ρ) s.reverse → NN (under σ ρ) s := fun h t ht => h t (List.mem_reverse.2 ht)
  obtain ⟨a₁, a₂, a₃⟩ := strip_spec (K := K) hl h₁
  obtain ⟨b₁, b₂, b₃⟩ := strip_spec (K := K) hr h₂
  obtain ⟨c₁, c₂, c₃⟩ := hh (under σ ρ) (by
    intro c hm
    rw [← F.ev_sub]; exact (addConss_spec hc hp).1 _ (List.mem_map_of_mem hm)) (rev a₁) (rev b₁)
  obtain ⟨d₁, d₂⟩ := pushAll_spec (K := K) true g.lz σ g.rho ρ a₂ h.cl c₁
  obtain ⟨e₁, e₂⟩ := pushAll_spec (K := K) false g.rz σ g.rho ρ b₂ h.cr c₂
  refine ⟨d₁, e₁, fun X Y hX hY => ?_⟩
  obtain ⟨n, hn', e⟩ := c₃ (den K true ρ l X) (den K false ρ r Y)
    (fun h => by obtain ⟨h₁, h₂⟩ := hlz h; rw [h₂]; exact hX h₁) (fun h => by obtain ⟨h₁, h₂⟩ := hrz h; rw [h₂]; exact hY h₁)
  refine ⟨n, by rw [F.ev_sub]; exact hn', ?_⟩
  simp only [compF]
  rw [d₂ X hX, e₂ Y hY, a₃, b₃, ← hn]; exact e

def comp (g h : VF δ K) : Option (VF δ K) :=
  match (mtch h.1.sl.reverse g.1.cl (Array.replicate h.1.rho.size (F.c 0))).bind (mtch h.1.sr.reverse g.1.cr) with
  | none => none
  | some σ =>
    match hl : strip σ h.1.sl.reverse g.1.cl, hr : strip σ h.1.sr.reverse g.1.cr, hc : addConss (h.1.cons.map (·.sub σ)) g.1.cons with
    | some l, some r, some _ =>
      if H : h.1.sn = g.1.cn ∧ (h.1.lz = true → g.1.lz = true ∧ l.isEmpty = true) ∧ (h.1.rz = true → g.1.rz = true ∧ r.isEmpty = true)
      then some ⟨_, comp_valid g.2 h.2 hl hr H.1 (fun e => ⟨(H.2.1 e).1, List.isEmpty_iff.1 (H.2.1 e).2⟩)
        (fun e => ⟨(H.2.2 e).1, List.isEmpty_iff.1 (H.2.2 e).2⟩) hc⟩
      else none
    | _, _, _ => none

/-! ## A fact many times -/

/-- The unknowns after `m` rounds. -/
def after (d : Array Int) (ρ : Nat → Int) (m : Int) : Nat → Int := fun i => ρ i + m * d.getD i 0

/-- The runs `l` are the runs `s` with every unknown `i` changed by `d[i]`. -/
def shifted (d : Array Int) : List Tok → List Tok → Bool
  | [], [] => true
  | t :: s, u :: l => decide (t.b = u.b) && decide (u.f = ⟨t.f.k + slope d t.f.t, t.f.t⟩) && shifted d s l
  | _, _ => false

theorem shifted_ev {d : Array Int} {t u : F} (h : u = ⟨t.k + slope d t.t, t.t⟩) (ρ : Nat → Int) : u.ev ρ = t.ev (after d ρ 1) := by
  unfold after; rw [ev_shift, h]; simp only [F.ev]; omega

omit [DecidableEq Q] in
theorem shifted_spec {d : Array Int} {ρ : Nat → Int} : ∀ {s l : List Tok}, shifted d s l = true → (NN ρ l → NN (after d ρ 1) s) ∧
    ∀ (left : Bool) (X : Tape), den K left ρ l X = den K left (after d ρ 1) s X
  | [], [], _ => ⟨fun _ => NN.nil, fun _ _ => rfl⟩
  | t :: s, u :: l, h => by
    simp only [shifted, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    obtain ⟨h₄, h₅⟩ := shifted_spec h₃
    exact ⟨fun hn => NN.cons (by rw [← shifted_ev h₂]; exact hn.head) (h₄ hn.tail),
      fun left X => by simp only [den, h₅, h₁, shifted_ev h₂ ρ]⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- The steps of `m` rounds: from below, `m` times `lo` if `m` is not a number. -/
def roundsS (s : F) (es : Int) (m : F) (lo : Int) : F :=
  if m.t = [] then (s.smul m.k).add (F.c (es * (m.k * (m.k - 1) / 2))) else m.smul lo

/-- The unknown is the length of one of these runs, so it is not negative. -/
def isLen (l : List Tok) (i : Nat) : Bool := l.any fun t => decide (t.f = F.x i)

/-- The constant part of the steps is a lower bound, for all rounds. -/
def lowOK (g : Fact Q) (es : Int) : Bool :=
  decide (0 ≤ es) && g.s.t.all fun p => decide (0 ≤ p.2) && (isLen g.sl p.1 || isLen g.sr p.1)

omit [DecidableEq Q] in
theorem low_spec {g : Fact Q} {es : Int} (h : lowOK g es = true) {ρ : Nat → Int} (hl : NN ρ g.sl) (hr : NN ρ g.sr) :
    g.s.k ≤ g.s.ev ρ := by
  simp only [lowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have key : ∀ t : List (Nat × Int), (∀ p ∈ t, (decide (0 ≤ p.2) && (isLen g.sl p.1 || isLen g.sr p.1)) = true) → 0 ≤ evT ρ t := by
    intro t
    induction t with
    | nil => intro _; exact Int.le_refl _
    | cons p t ih =>
      intro hp
      have h₁ := hp p (List.mem_cons_self ..)
      have h₂ := ih fun q hq => hp q (List.mem_cons_of_mem _ hq)
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, isLen, List.any_eq_true] at h₁
      have h₃ : 0 ≤ ρ p.1 := by
        rcases h₁.2 with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
        · have := hl u hu; rwa [e, F.ev_x] at this
        · have := hr u hu; rwa [e, F.ev_x] at this
      have := Int.mul_nonneg h₁.1 h₃
      simp only [evT]; omega
  have := key g.s.t (fun p hp => List.all_eq_true.1 h.2 p hp)
  simp only [F.ev]; omega

/-- The conditions of `m` rounds: at the first and at the last. -/
def iterCons (d : Array Int) (m : F) : List F → List F → Option (List F)
  | [], l => some l
  | c :: cs, l =>
    let e := slope d c.t
    if 0 ≤ e then iterCons d m cs l else
      match addCons (c.add ((m.add (F.c (-1))).smul e)) l with
      | none => none
      | some l => iterCons d m cs l

theorem iterCons_spec {d : Array Int} {m : F} {ρ : Nat → Int} : ∀ {cs l l' : List F}, iterCons d m cs l = some l' → Pos ρ l' →
    Pos ρ l ∧ ∀ c ∈ cs, 0 ≤ slope d c.t ∨ 0 ≤ c.ev ρ + slope d c.t * (m.ev ρ - 1)
  | [], l, l', h, hp => by simp only [iterCons] at h; cases h; exact ⟨hp, by intro c h; cases h⟩
  | c :: cs, l, l', h, hp => by
    simp only [iterCons] at h
    split at h
    · rename_i he
      obtain ⟨h₁, h₂⟩ := iterCons_spec h hp
      refine ⟨h₁, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inl he
      · exact h₂ x hx
    · split at h
      · cases h
      · rename_i l₁ e
        obtain ⟨h₁, h₂⟩ := iterCons_spec h hp
        obtain ⟨h₃, h₄⟩ := addCons_spec e h₁
        refine ⟨h₄, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · right; simpa [Int.sub_eq_add_neg] using h₃
        · exact h₂ x hx

def upTok (d : Array Int) (m : F) (mv : Int) (t : Tok) : Tok :=
  let e := slope d t.f.t
  if e = 0 then t else {t with f := t.f.add (m.smul e), v := t.v + mv * e}

theorem upTok_ev (d : Array Int) (m : F) (mv : Int) (t : Tok) (ρ : Nat → Int) :
    (upTok d m mv t).f.ev ρ = t.f.ev (after d ρ (m.ev ρ)) := by
  unfold after; rw [ev_shift]; unfold upTok; simp only
  split
  · rename_i h; rw [h]; simp
  · simp only [F.ev_add, F.ev_smul]; rw [Int.mul_comm]

omit [DecidableEq Q] in
theorem den_up (left : Bool) (d : Array Int) (m : F) (mv : Int) (ρ : Nat → Int) (l : List Tok) (X : Tape) :
    den K left ρ (l.map (upTok d m mv)) X = den K left (after d ρ (m.ev ρ)) l X := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have : (upTok d m mv t).b = t.b := by unfold upTok; simp only; split <;> rfl
    simp only [List.map_cons, den, ih, upTok_ev, this]

/-- `m` rounds of `g`; `mv` is the number that `m` stands for (a hint). -/
def iterF (g : Fact Q) (d : Array Int) (m : F) (mv : Int) (cons : List F) (es lo : Int) : Fact Q :=
  {g with cn := g.sn, cl := g.sl.reverse.map (upTok d m mv), cr := g.sr.reverse.map (upTok d m mv), cons, s := roundsS g.s es m lo}

theorem after_add (d : Array Int) (ρ : Nat → Int) (a b : Int) : after d (after d ρ a) b = after d ρ (a + b) := by
  funext i; simp only [after, Int.add_mul]; omega

theorem after_zero (d : Array Int) (ρ : Nat → Int) : after d ρ 0 = ρ := by funext i; simp [after]

/-- Twice the steps of rounds that take `a`, `a + e`, `a + 2e`, … steps. -/
theorem tri (j : Nat) : ((j : Int) + 1) * j = j * (j - 1) + 2 * j := by
  rw [Int.add_mul, Int.mul_sub]; omega

omit [DecidableEq Q] in
theorem iter_valid {g : Fact Q} (h : g.Valid δ K) {d : Array Int} (hn : g.cn = g.sn) (hl : shifted d g.sl.reverse g.cl = true)
    (hr : shifted d g.sr.reverse g.cr = true) {m : F} (mv : Int) {cons₁ cons : List F}
    (hc : iterCons d m g.cons g.cons = some cons₁) (hm : ∀ ρ, Pos ρ cons → 1 ≤ m.ev ρ ∧ Pos ρ cons₁) {lo : Int}
    (hlo : m.t = [] ∨ lo = 0 ∨ (lo = g.s.k ∧ lowOK g (slope d g.s.t) = true)) :
    (iterF g d m mv cons (slope d g.s.t) lo).Valid δ K := by
  intro ρ hp h₁ h₂
  simp only [iterF] at hp h₁ h₂ ⊢
  obtain ⟨p₁, p₂⟩ := iterCons_spec hc (hm ρ hp).2
  have rev : ∀ {ρ : Nat → Int} {s : List Tok}, NN ρ s.reverse → NN ρ s := fun h t ht => h t (List.mem_reverse.2 ht)
  have rev' : ∀ {ρ : Nat → Int} {s : List Tok}, NN ρ s → NN ρ s.reverse := fun h t ht => h t (List.mem_reverse.1 ht)
  have key : ∀ j : Nat, (j : Int) ≤ m.ev ρ → NN (after d ρ j) g.sl ∧ NN (after d ρ j) g.sr ∧
      ∀ X Y : Tape, (g.lz = true → X = blank) → (g.rz = true → Y = blank) → ∃ n : Nat,
        2 * (j * g.s.ev ρ) + slope d g.s.t * (j * (j - 1)) ≤ 2 * (n : Int) ∧
        (lowOK g (slope d g.s.t) = true → j * g.s.k ≤ (n : Int)) ∧
        steps δ n (g.sn.cfg K (den K true ρ g.sl.reverse X) (den K false ρ g.sr.reverse Y)) =
          some (g.sn.cfg K (den K true (after d ρ j) g.sl.reverse X) (den K false (after d ρ j) g.sr.reverse Y)) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [show ((0 : Nat) : Int) = 0 from rfl, after_zero]
      exact ⟨h₁, h₂, fun X Y _ _ => ⟨0, by simp, by simp, rfl⟩⟩
    | succ j ih =>
      intro hj
      obtain ⟨i₁, i₂, i₃⟩ := ih (by omega)
      have hcj : Pos (after d ρ j) g.cons := by
        intro c hm'
        unfold after; rw [ev_shift]
        have hc₀ := p₁ c hm'
        rcases p₂ c hm' with he | he
        · have := Int.mul_nonneg (Int.natCast_nonneg j) he; omega
        · by_cases h0 : 0 ≤ slope d c.t
          · have := Int.mul_nonneg (Int.natCast_nonneg j) h0; omega
          · have h1 : 0 ≤ (-slope d c.t) * (m.ev ρ - 1 - j) := Int.mul_nonneg (by omega) (by omega)
            rw [Int.neg_mul, Int.mul_sub, Int.mul_comm _ (j : Int)] at h1; omega
      obtain ⟨a₁, a₂, a₃⟩ := h (after d ρ j) hcj i₁ i₂
      obtain ⟨b₁, b₂⟩ := shifted_spec (K := K) (ρ := after d ρ j) hl
      obtain ⟨c₁, c₂⟩ := shifted_spec (K := K) (ρ := after d ρ j) hr
      have e : after d (after d ρ j) 1 = after d ρ ((j + 1 : Nat) : Int) := by rw [after_add]; rfl
      rw [e] at b₁ b₂ c₁ c₂
      refine ⟨rev (b₁ a₁), rev (c₁ a₂), fun X Y hX hY => ?_⟩
      obtain ⟨n, n₁, n₂, n₃⟩ := i₃ X Y hX hY
      obtain ⟨k, k₁, k₂⟩ := a₃ X Y hX hY
      rw [b₂, c₂, hn] at k₂
      refine ⟨n + k, ?_, fun hlow => ?_, steps_seq δ n₃ k₂⟩
      · unfold after at k₁; rw [ev_shift] at k₁
        have t1 := tri j
        rw [Int.natCast_add, Int.natCast_add, show (((1 : Nat)) : Int) = 1 from rfl, show ((j : Int) + 1 - 1) = j by omega, t1,
          Int.mul_add, Int.add_mul, Int.mul_left_comm (slope d g.s.t) 2 (j : Int), Int.mul_comm (slope d g.s.t) (j : Int)]
        omega
      · have := n₂ hlow
        have := low_spec hlow i₁ i₂
        rw [Int.natCast_add, Int.natCast_add, show (((1 : Nat)) : Int) = 1 from rfl, Int.add_mul]; omega
  have h1 := (hm ρ hp).1
  have hM : (((m.ev ρ).toNat : Nat) : Int) = m.ev ρ := Int.toNat_of_nonneg (by omega)
  obtain ⟨a₁, a₂, a₃⟩ := key (m.ev ρ).toNat (by omega)
  rw [hM] at a₁ a₂ a₃
  refine ⟨?_, ?_, fun X Y hX hY => ?_⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    rw [upTok_ev]; exact rev' a₁ u hu
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    rw [upTok_ev]; exact rev' a₂ u hu
  · obtain ⟨n, n₁, n₂, n₃⟩ := a₃ X Y hX hY
    refine ⟨n, ?_, by rw [den_up, den_up]; exact n₃⟩
    unfold roundsS
    split
    · rename_i ht
      have em : m.ev ρ = m.k := by simp only [F.ev, ht, evT]; omega
      rw [em] at n₁
      simp only [F.ev_add, F.ev_smul, F.ev_c]
      have hd : 2 * (m.k * (m.k - 1) / 2) = m.k * (m.k - 1) := by
        have h2 : m.k * (m.k - 1) % 2 = 0 := by
          rw [Int.mul_emod]
          rcases (by omega : m.k % 2 = 0 ∨ m.k % 2 = 1) with h | h
          · rw [h]; simp
          · rw [show (m.k - 1) % 2 = 0 by omega]; simp
        omega
      rw [← hd, Int.mul_left_comm (slope d g.s.t) 2] at n₁
      omega
    · rename_i ht
      rw [F.ev_smul]
      rcases hlo with h | rfl | ⟨rfl, h⟩
      · exact absurd h ht
      · simp
      · rw [Int.mul_comm]; exact n₂ h

/-- `m` rounds of `g`, whose unknowns change by `d` in each. -/
def iter (g : VF δ K) (d : Array Int) (m : F) (mv : Int) : Option (VF δ K) :=
  match hc : iterCons d m g.1.cons g.1.cons with
  | none => none
  | some c₁ =>
    match hc' : addCons (m.add (F.c (-1))) c₁ with
    | none => none
    | some c₂ =>
      if H : g.1.cn = g.1.sn ∧ shifted d g.1.sl.reverse g.1.cl = true ∧ shifted d g.1.sr.reverse g.1.cr = true then
        some ⟨iterF g.1 d m mv c₂ (slope d g.1.s.t) (if lowOK g.1 (slope d g.1.s.t) = true then g.1.s.k else 0),
          iter_valid g.2 H.1 H.2.1 H.2.2 mv hc (fun ρ hp => by
            obtain ⟨h₁, h₂⟩ := addCons_spec hc' hp
            simp only [F.ev_add, F.ev_c] at h₁; exact ⟨by omega, h₂⟩) (by
            split
            · rename_i h; exact Or.inr (Or.inr ⟨rfl, h⟩)
            · exact Or.inr (Or.inl rfl))⟩
      else none
end moves
end TM.Sym
