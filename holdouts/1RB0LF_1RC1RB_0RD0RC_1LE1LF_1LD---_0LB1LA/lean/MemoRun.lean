import Blocks
import TM.RLE
import Std.Data.DHashMap

/-!
# 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA: a fast proved run of the program on block lengths

`Blocks.lean` proves that the machine is a program on a list of blocks and gaps. A phase has about `K / 2` rounds, so
rounds one by one get nowhere. Here a group of blocks next to the long block (`Near`) is run as a whole up to the first
round that reads the block behind it. What happens until then depends on the group and on `K % 4` only, so it is
computed once and kept (`Memo`). A group of `d + 1` blocks is run by means of the group of its nearest `d` blocks.

Each kept result carries its proof (`Part.ok`, `Full.aft_ok`), for every list behind the group and every long enough
`K`. `n` rounds from a sample take at least `n * n` steps (`ops_reach`), which gives the step count.
-/

namespace H116372.Memo

open TM

/-- `n` rounds of `op`, each at a long block of at least 3 cells. -/
def Ops : Nat → Blocks × Nat → Blocks × Nat → Prop
  | 0, p, q => p = q
  | n + 1, p, q => 3 ≤ p.2 ∧ Ops n (op p.1 p.2) q

theorem Ops.trans : ∀ {m n : Nat} {p q r : Blocks × Nat}, Ops m p q → Ops n q r → Ops (m + n) p r
  | 0, n, p, q, r, h, h' => by rw [Nat.zero_add]; cases h; exact h'
  | m + 1, n, p, q, r, h, h' => by
    rw [show m + 1 + n = (m + n) + 1 by omega]; exact ⟨h.1, Ops.trans h.2 h'⟩

theorem Ops.one {p q : Blocks × Nat} (h : 3 ≤ p.2) (e : op p.1 p.2 = q) : Ops 1 p q := ⟨h, e⟩

/-! ## Groups of blocks -/

/-- The blocks next to the long block, the farthest one outermost; `h` is a hash and means nothing. -/
inductive Near where
  | nil
  | snoc (h : UInt64) (n : Near) (o z : Nat)

namespace Near

@[inline] def hsh : Near → UInt64
  | nil => 7
  | snoc h _ _ _ => h

@[inline] def add (n : Near) (o z : Nat) : Near := snoc (mixHash n.hsh (mixHash (hash o) (hash z))) n o z

/-- The blocks, nearest first, in front of `M`. -/
def on : Near → Blocks → Blocks
  | nil, M => M
  | snoc _ n o z, M => n.on ((o, z) :: M)

@[simp] theorem on_nil (M : Blocks) : nil.on M = M := rfl
@[simp] theorem on_add (n : Near) (o z : Nat) (M : Blocks) : (n.add o z).on M = n.on ((o, z) :: M) := rfl

def decEq : (a b : Near) → Decidable (a = b)
  | nil, nil => isTrue rfl
  | nil, snoc .. => isFalse (by intro h; cases h)
  | snoc .., nil => isFalse (by intro h; cases h)
  | snoc h n o z, snoc h' n' o' z' =>
    if e : h = h' ∧ o = o' ∧ z = z' then
      match withPtrEqDecEq n n' (fun _ => decEq n n') with
      | isTrue e' => isTrue (by obtain ⟨rfl, rfl, rfl⟩ := e; rw [e'])
      | isFalse e' => isFalse (by intro q; cases q; exact e' rfl)
    else isFalse (by intro q; cases q; exact e ⟨rfl, rfl, rfl⟩)

instance : DecidableEq Near := fun a b => withPtrEqDecEq a b (fun _ => decEq a b)
instance : Hashable Near := ⟨hsh⟩

def ofList (n : Near) : Blocks → Near
  | [] => n
  | (o, z) :: L => ofList (n.add o z) L

theorem ofList_on : ∀ (L : Blocks) (n : Near), (ofList n L).on [] = n.on L
  | [], _ => rfl
  | (o, z) :: L, n => by rw [ofList, ofList_on L]; rfl

end Near

/-! ## Results that carry their proof -/

/-- A run from the group `T` at `K % 4 = k`, whatever is behind the group: `n` rounds, then the group is `T'` and the
long block has changed by `dl`; `K` must be at least `need`. -/
structure Part (T : Near) (k : Nat) where
  T' : Near
  n : Nat
  dl : Int
  need : Int
  ok : ∀ (M : Blocks) (K : Nat), K % 4 = k → need ≤ (K : Int) →
    ∃ K' : Nat, (K' : Int) = K + dl ∧ Ops n (T.on M, K) (T'.on M, K')

/-- `k` after a run. -/
abbrev Part.k' {T : Near} {k : Nat} (p : Part T k) : Nat := (((k : Int) + p.dl) % 4).toNat

/-- The block behind a carry through a whole group: `r.2` cells are left of it, in front of a gap `4 + e`. -/
def glue (e : Nat) : Blocks × Nat → Blocks
  | ([], 0) => []
  | ((o, z) :: M, 0) => (o, z + 4 + e) :: M
  | (M, r + 1) => (r + 1, 4 + e) :: M

/-- What the next round does with a group: it reads the block behind it directly (`base`, no group left), or by a carry
through all of the group (`thru`), which leaves the group `A`. -/
inductive After where
  | base
  | thru (A : Near) (e c : Nat)

def After.Ok (T : Near) (k : Nat) : After → Prop
  | base => T = .nil
  | thru A e c => ∀ (M : Blocks) (K : Nat), K % 4 = k → op (T.on M) K = (A.on (glue e (op M c)), K - 3)

/-- A run up to the first round that reads the block behind the group. -/
structure Full (T : Near) (k : Nat) extends Part T k where
  aft : After
  aft_ok : aft.Ok T' toPart.k'

def Part.refl (T : Near) (k : Nat) : Part T k :=
  ⟨T, 0, 0, 0, fun _ K _ _ => ⟨K, by omega, rfl⟩⟩

/-- Then a run of the inner group `X`, with the block `o` and gap `z` behind it at rest. -/
@[inline] def Part.inner {T : Near} {k : Nat} (p : Part T k) {X : Near} {o z : Nat}
    (h : ∀ M, p.T'.on M = X.on ((o, z) :: M)) (q : Part X p.k') : Part T k :=
  ⟨q.T'.add o z, p.n + q.n, p.dl + q.dl, max p.need (q.need - p.dl), fun M K hk hn => by
    obtain ⟨K1, e1, h1⟩ := p.ok M K hk (by omega)
    obtain ⟨K2, e2, h2⟩ := q.ok ((o, z) :: M) K1 (by unfold Part.k'; omega) (by omega)
    rw [← h] at h2
    exact ⟨K2, by omega, h1.trans h2⟩⟩

/-- Then one round. -/
@[inline] def Part.round {T : Near} {k : Nat} (p : Part T k) (T' : Near) (dl : Int)
    (h : ∀ (M : Blocks) (K : Nat), K % 4 = p.k' → 8 ≤ K →
      ∃ K' : Nat, (K' : Int) = K + dl ∧ op (p.T'.on M) K = (T'.on M, K')) : Part T k :=
  ⟨T', p.n + 1, p.dl + dl, max p.need (8 - p.dl), fun M K hk hn => by
    obtain ⟨K1, e1, h1⟩ := p.ok M K hk (by omega)
    obtain ⟨K2, e2, h2⟩ := h M K1 (by unfold Part.k'; omega) (by omega)
    exact ⟨K2, by omega, h1.trans (Ops.one (by show 3 ≤ K1; omega) h2)⟩⟩

/-! ## One round that reads the block behind a group -/

/-- What the round makes of the block `o` and gap `z` behind the group. -/
inductive Res where
  | go (X : Near) (o z : Nat) (dl : Int)
  | gone (dl : Int)
  | stop (a : After)
  | fail

/-- `r` cells are left of the last block of the group `A`, in front of `4 + e` zeros. -/
@[inline] def gl (A : Near) (e r o z : Nat) : Res :=
  if r = 0 then .go A o (z + 4 + e) (-3) else .go (A.add r (4 + e)) o z (-3)

def rnd (k : Nat) : After → Nat → Nat → Res
  | .base, o, z =>
    if z = 1 then .gone ((o : Int) - 1)
    else if k % 2 = 0 then .go .nil o (z - 1) (-1)
    else if z = 2 then .stop (.thru .nil 0 (o + 1))
    else if z = 3 then .go .nil (o + 1) 3 (-3)
    else if z = 4 then .go .nil (o + 2) 3 (-3)
    else .go (Near.nil.add 2 3) o (z - 4) (-3)
  | .thru A e c, o, z =>
    if z = 1 then if c + o - 1 = 0 then .fail else .go A (c + o - 1) (4 + e) (-3)
    else if c % 2 = 0 then gl A e (c - 1) o (z - 1)
    else if z = 2 then
      if c - 3 = 0 then .stop (.thru A (e + 4) (o + 1)) else .stop (.thru (A.add (c - 3) (4 + e)) 0 (o + 1))
    else if z = 3 then gl A e (c - 3) (o + 1) 3
    else if z = 4 then gl A e (c - 3) (o + 2) 3
    else if c - 3 = 0 then .go (A.add 2 (3 + 4 + e)) o (z - 4) (-3)
    else .go ((A.add (c - 3) (4 + e)).add 2 3) o (z - 4) (-3)

/-- `rnd` is right for the group `T` with the block `o` and gap `z` behind it. -/
def Res.Ok (T : Near) (k o z : Nat) : Res → Prop
  | go X o' z' dl => ∀ (M : Blocks) (K : Nat), K % 4 = k → 8 ≤ K →
      ∃ K' : Nat, (K' : Int) = K + dl ∧ op (T.on ((o, z) :: M)) K = (X.on ((o', z') :: M), K')
  | gone dl => ∀ (M : Blocks) (K : Nat), K % 4 = k → 8 ≤ K →
      ∃ K' : Nat, (K' : Int) = K + dl ∧ op (T.on ((o, z) :: M)) K = (M, K')
  | stop a => After.Ok (T.add o z) k a
  | fail => True

theorem glue_pos {r : Nat} (h : r ≠ 0) (e : Nat) (M : Blocks) : glue e (M, r) = (r, 4 + e) :: M := by
  obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  cases M <;> rfl

theorem gl_ok (T A : Near) (k e c o z r o' z' : Nat) (h : After.Ok T k (.thru A e c))
    (hr : ∀ M, op ((o, z) :: M) c = ((o', z') :: M, r)) : (gl A e r o' z').Ok T k o z := by
  unfold gl
  split
  · rename_i r0; subst r0
    intro M K hk hK
    exact ⟨K - 3, by omega, by rw [h _ _ hk, hr]; rfl⟩
  · rename_i r0
    intro M K hk hK
    exact ⟨K - 3, by omega, by rw [h _ _ hk, hr, glue_pos r0]; rfl⟩

theorem glue_push (R : Blocks × Nat) (e : Nat) : glue e (push R.1 R.2, 0) = glue (e + 4) R := by
  obtain ⟨M, r⟩ := R
  cases r with
  | zero =>
    cases M with
    | nil => rfl
    | cons p M => obtain ⟨a, b⟩ := p; simp only [push, glue]; congr 2; omega
  | succ r => cases M <;> (simp only [push, glue]; congr 2; omega)

theorem push_glue (R : Blocks × Nat) : push R.1 R.2 = glue 0 R := by
  obtain ⟨M, r⟩ := R
  cases r <;> cases M <;> rfl

theorem rnd_ok (T : Near) (k o z : Nat) (a : After) (h : a.Ok T k) : (rnd k a o z).Ok T k o z := by
  cases a with
  | base =>
    cases (show T = .nil from h)
    simp only [rnd]
    split
    · subst z; intro M K _ hK
      exact ⟨K + o - 1, by omega, by simp only [Near.on_nil, op_cons, ite_true]⟩
    rename_i z1
    split
    · intro M K _ hK
      exact ⟨K - 1, by omega, by simp only [Near.on_nil, op_cons]; rw [ite_eq_right z1, ite_eq_left (by omega)]⟩
    split
    · subst z; intro M K _
      show op ((o, 2) :: M) K = (glue 0 (op M (o + 1)), K - 3)
      rw [op_cons, ite_eq_right z1, ite_eq_right (by omega), ite_eq_left rfl, push_glue]
    split
    · subst z; intro M K _ hK
      exact ⟨K - 3, by omega, by simp only [Near.on_nil, op_cons]; rw [ite_eq_right z1, ite_eq_right (by omega)]; simp⟩
    split
    · subst z; intro M K _ hK
      exact ⟨K - 3, by omega, by simp only [Near.on_nil, op_cons]; rw [ite_eq_right z1, ite_eq_right (by omega)]; simp⟩
    · rename_i z2 z3 z4; intro M K _ hK
      exact ⟨K - 3, by omega, by
        simp only [Near.on_nil, Near.on_add, op_cons]
        rw [ite_eq_right z1, ite_eq_right (by omega), ite_eq_right z2, ite_eq_right z3, ite_eq_right z4]⟩
  | thru A e c =>
    simp only [rnd]
    split
    · split
      · trivial
      · rename_i z1 r0; subst z; intro M K hk hK
        exact ⟨K - 3, by omega, by rw [h _ _ hk, op_cons, ite_eq_left rfl, glue_pos r0]⟩
    rename_i z1
    split
    · rename_i c0
      exact gl_ok T A k e c o z _ _ _ h (fun M => by rw [op_cons, ite_eq_right z1, ite_eq_left c0])
    rename_i c1
    split
    · subst z
      split
      · rename_i c3; intro M K hk
        show op (T.on ((o, 2) :: M)) K = _
        rw [h _ _ hk, op_cons, ite_eq_right z1, ite_eq_right c1, ite_eq_left rfl, c3, glue_push]
      · rename_i c3; intro M K hk
        show op (T.on ((o, 2) :: M)) K = _
        rw [h _ _ hk, op_cons, ite_eq_right z1, ite_eq_right c1, ite_eq_left rfl, glue_pos c3, push_glue]; rfl
    split
    · subst z
      exact gl_ok T A k e c o 3 _ _ _ h (fun M => by rw [op_cons, ite_eq_right z1, ite_eq_right c1]; simp)
    split
    · subst z
      exact gl_ok T A k e c o 4 _ _ _ h (fun M => by rw [op_cons, ite_eq_right z1, ite_eq_right c1]; simp)
    rename_i z2 z3 z4
    split
    · rename_i c3; intro M K hk hK
      exact ⟨K - 3, by omega, by
        rw [h _ _ hk, op_cons, ite_eq_right z1, ite_eq_right c1, ite_eq_right z2, ite_eq_right z3, ite_eq_right z4, c3]; rfl⟩
    · rename_i c3; intro M K hk hK
      exact ⟨K - 3, by omega, by
        rw [h _ _ hk, op_cons, ite_eq_right z1, ite_eq_right c1, ite_eq_right z2, ite_eq_right z3, ite_eq_right z4, glue_pos c3]; rfl⟩

/-! ## The run -/

/-- The results kept so far. -/
abbrev Memo := Std.DHashMap (Near × Nat) (fun q => Full q.1 q.2)

inductive Out (T : Near) (k : Nat) where
  | full (r : Full T k)
  | part (p : Part T k)

/-- The type of `go fuel`. -/
abbrev Go := (T : Near) → (k : Nat) → (p : Part T k) → (X : Near) → (o z : Nat) →
  (∀ M, p.T'.on M = X.on ((o, z) :: M)) → Nat → Memo → Out T k × Memo

/-- The run of a group at a long block `K` with `K % 4 = k`: a kept result, or a new one, which is kept. -/
@[inline] def look (g : Go) (X : Near) (k K : Nat) (m : Memo) : Out X k × Memo :=
  match X with
  | .nil => (.full ⟨Part.refl .nil k, .base, rfl⟩, m)
  | .snoc hs Y o z =>
    let again (m : Memo) : Out (.snoc hs Y o z) k × Memo :=
      match g (.snoc hs Y o z) k (Part.refl _ k) Y o z (fun _ => rfl) K m with
      | (.full r, m) => (.full r, m.insert (.snoc hs Y o z, k) r)
      | r => r
    match m.get? (.snoc hs Y o z, k) with
    | some r => if r.need ≤ K then (.full r, m) else again m
    | none => again m

/-- Goes on from `p`, whose group is `X` with the block `o` and gap `z` behind it, until a round reads behind that, or
the long block (now `K`) gets short, or the fuel is used up. -/
def go : Nat → Go
  | 0, _, _, p, _, _, _, _, _, m => (.part p, m)
  | f + 1, T, k, p, X, o, z, h, K, m =>
    let k1 := p.k'
    match look (go f) X k1 K m with
    | (.part q, m) => (.part (p.inner h q), m)
    | (.full q, m) =>
      let p2 := p.inner h q.toPart
      let K := (K + q.dl).toNat
      if K < 8 then (.part p2, m) else
      have hk : p2.k' = q.toPart.k' := by simp only [p2, Part.inner, Part.k', k1]; omega
      have hr := rnd_ok q.T' q.toPart.k' o z q.aft q.aft_ok
      match e : rnd q.toPart.k' q.aft o z with
      | .go X' o' z' dl =>
        go f T k (p2.round (X'.add o' z') dl (by rw [e] at hr; rw [hk]; exact hr)) X' o' z' (fun _ => rfl)
          (K + dl).toNat m
      | .gone dl =>
        (.full ⟨p2.round .nil dl (by rw [e] at hr; rw [hk]; exact hr), .base, rfl⟩, m)
      | .stop a => (.full ⟨p2, a, by rw [e] at hr; rw [hk]; exact hr⟩, m)
      | .fail => (.part p2, m)

/-- A run from `s` with nothing behind the group. -/
structure Whole (s : Blocks × Nat) where
  T : Near
  K : Nat
  n : Nat
  ok : Ops n s (T.on [], K)

/-- The group after a round that carries through all of the list. -/
def last (A : Near) (e c : Nat) : Near :=
  if c % 2 = 0 then if c = 0 then A else A.add (c - 1) (4 + e)
  else if c - 3 = 0 then A.add 2 (3 + 4 + e)
  else (A.add (c - 3) (4 + e)).add 2 3

theorem last_ok (A : Near) (e c : Nat) : A.on (glue e (op [] c)) = (last A e c).on [] := by
  unfold last op
  split
  · split
    · subst c; rfl
    · rw [glue_pos (by omega)]; rfl
  · split
    · rename_i h; rw [h]; rfl
    · rename_i h; rw [glue_pos h]; rfl

/-- Runs the whole list until the long block gets short. -/
def whole {s : Blocks × Nat} : Nat → Whole s → Memo → Whole s
  | 0, w, _ => w
  | f + 1, w, m =>
    match look (go 1000000000) w.T (w.K % 4) w.K m with
    | (.part p, _) =>
      if h : p.need ≤ w.K then ⟨p.T', (w.K + p.dl).toNat, w.n + p.n, by
        obtain ⟨K', e, h⟩ := p.ok [] w.K rfl h
        rw [show ((w.K : Int) + p.dl).toNat = K' by omega]; exact w.ok.trans h⟩
      else w
    | (.full r, m) =>
      if h : r.need ≤ w.K then
        have h1 : Ops (w.n + r.n) s (r.T'.on [], (w.K + r.dl).toNat) := by
          obtain ⟨K', e, h⟩ := r.ok [] w.K rfl h
          rw [show ((w.K : Int) + r.dl).toNat = K' by omega]; exact w.ok.trans h
        have hk : 0 ≤ (w.K : Int) + r.dl := by obtain ⟨K', e, _⟩ := r.ok [] w.K rfl h; omega
        have ha := r.aft_ok
        let K := (w.K + r.dl).toNat
        if h8 : K < 8 then ⟨r.T', K, w.n + r.n, h1⟩ else
        match e : r.aft with
        | .base => ⟨r.T', K, w.n + r.n, h1⟩
        | .thru A e' c => whole f ⟨last A e' c, K - 3, w.n + r.n + 1, h1.trans (Ops.one (by show 3 ≤ K; omega) (by
            rw [e] at ha
            show op (r.T'.on []) K = _
            rw [← last_ok]
            exact ha [] K (by simp only [Part.k', K]; omega)))⟩ m
      else w

/-! ## Steps -/

theorem Rch.ge {a b : Config} (h : Rch a b) : ReachGe trans a b 0 := by
  obtain ⟨n, h⟩ := h; exact ⟨n, by omega, h⟩

/-- A round at `Z` zeros takes at least `Z` steps. -/
theorem sweep_ge (L : Blocks) (K Z : Nat) (hg : Good L) (hK : 3 ≤ K) (hz : Z % 2 = 1) :
    ReachGe trans (S.cfg ⟨L, K, Z⟩) (S.cfg ⟨(op L K).1, (op L K).2, Z + 4⟩) Z := by
  obtain ⟨i, rfl⟩ : ∃ i, Z = 2 * i + 1 := ⟨Z / 2, by omega⟩
  have h1 : steps 1 ⟨zeros (2 * i) (ones K (enc L)), blank, .C⟩
      = some ⟨cons false (zeros (2 * i) (ones K (enc L))), blank, .D⟩ := rfl
  have h2 := d_run i (cons false (ones K (enc L))) blank
  rw [zeros_two, zeros_cons, cons_false_blank, ones_two] at h2
  have h3 : Rch ⟨cons false (cons true (cons true (ones (K - 2) (enc L)))), cons false (ones (2 * i) blank), .D⟩
      ⟨ones (K - 2) (enc L), cons true (cons true (cons true (cons true (ones (2 * i) blank)))), .F⟩ := ⟨3, rfl⟩
  rw [← ones_pred2 (by omega)] at h3
  have h4 := h3.trans ((visit_op L K hg hK _).trans (c_ones (2 * i + 4) _ blank))
  exact ((ReachGe.of_steps trans (steps_seq trans h1 h2)).trans trans (Rch.ge h4)).mono trans (by omega)

/-- `n` rounds take at least `n * n` steps. -/
theorem ops_reach : ∀ (n : Nat) (L : Blocks) (K Z : Nat) (q : Blocks × Nat), Ops n (L, K) q → Ok ⟨L, K, Z⟩ → Z % 2 = 1 →
    Ok ⟨q.1, q.2, Z + 4 * n⟩ ∧
      ∃ b, n * n + n * Z ≤ b + n ∧ ReachGe trans (S.cfg ⟨L, K, Z⟩) (S.cfg ⟨q.1, q.2, Z + 4 * n⟩) b
  | 0, L, K, Z, q, h, ho, _ => by
    cases (show (L, K) = q from h); exact ⟨ho, 0, by omega, ReachGe.refl trans _⟩
  | n + 1, L, K, Z, q, h, ho, hz => by
    obtain ⟨hK, h⟩ := h
    obtain ⟨g, g1, g0⟩ := op_good L K ho.1 hK
    obtain ⟨o', b, hb, hr⟩ := ops_reach n (op L K).1 (op L K).2 (Z + 4) q h ⟨g, g1, g0, by show 1 ≤ Z + 4; omega⟩ (by omega)
    have e : Z + 4 + 4 * n = Z + 4 * (n + 1) := by omega
    rw [e] at o' hr
    refine ⟨o', Z + b, ?_, (sweep_ge L K Z ho.1 hK hz).trans trans hr⟩
    have e1 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
    have e2 : (n + 1) * Z = n * Z + Z := by rw [Nat.add_mul]; omega
    rw [Nat.mul_add] at hb
    omega

/-! ## The simulator -/

/-- Many rounds as one move. -/
def fast (s : S) : S × Nat :=
  let w := whole (s := (s.L, s.K)) 1000000000 ⟨Near.ofList .nil s.L, s.K, 0, by rw [Near.ofList_on]; rfl⟩ {}
  (⟨w.T.on [], w.K, s.Z + 4 * w.n⟩, w.n * w.n)

theorem fast_sound (s : S) (h : Ok s) (hz : s.Z % 2 = 1) :
    Ok (fast s).1 ∧ (fast s).1.Z % 2 = 1 ∧ ReachGe trans s.cfg (fast s).1.cfg (fast s).2 := by
  unfold fast
  simp only
  generalize whole _ _ _ = w
  obtain ⟨a, b, hb, hr⟩ := ops_reach w.n s.L s.K s.Z _ w.ok h hz
  have : w.n ≤ w.n * s.Z := Nat.le_mul_of_pos_right _ h.2.2.2
  exact ⟨a, by show (s.Z + 4 * _) % 2 = 1; omega, hr.mono trans (by omega)⟩

/-- `fuel` rounds, with a fast run before each round at a long block above 60; `a` counts steps. -/
def run : Nat → S → Nat → Nat
  | 0, _, a => a
  | f + 1, s, a =>
    let r := if 60 < s.K then fast s else (s, 0)
    match next r.1 with
    | none => a
    | some t => run f t (a + r.2)

theorem run_sound (c : Config) : ∀ (f : Nat) (s : S) (a : Nat), Ok s → s.Z % 2 = 1 → ReachGe trans c s.cfg a →
    ∃ d, steps (run f s a) c = some d
  | 0, _, _, _, _, h => h.runs trans
  | f + 1, s, a, ho, hz, h => by
    unfold run
    simp only
    have hr : Ok (if 60 < s.K then fast s else (s, 0)).1 ∧ (if 60 < s.K then fast s else (s, 0)).1.Z % 2 = 1 ∧
        ReachGe trans s.cfg (if 60 < s.K then fast s else (s, 0)).1.cfg (if 60 < s.K then fast s else (s, 0)).2 := by
      split
      · exact fast_sound s ho hz
      · exact ⟨ho, hz, ReachGe.refl trans _⟩
    generalize (if 60 < s.K then fast s else (s, 0)) = r at hr
    obtain ⟨o1, z1, h1⟩ := hr
    split
    · exact h.runs trans
    · rename_i t e
      obtain ⟨n, hn⟩ := next_run o1 e
      exact run_sound c f t _ (next_ok o1 e) (odd_kept e)
        (((h.trans trans h1).trans trans (Rch.ge ⟨n + 1, hn⟩)).mono trans (by omega))

/-- What the simulator counts from blank tape. -/
def count (fuel : Nat) : Nat := run fuel start 0

theorem count_sound (fuel : Nat) {N : Nat} (H : N ≤ count fuel) : ∃ c, steps N init = some c := by
  obtain ⟨c, hc⟩ := run_sound init fuel start 0 start_ok rfl ((ReachGe.of_steps trans start_run).mono trans (by omega))
  have e : count fuel = N + (count fuel - N) := by omega
  unfold count at e
  rw [e] at hc
  exact steps_le trans hc

end H116372.Memo
