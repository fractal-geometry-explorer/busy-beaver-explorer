import TM.BlockTable

/-!
# A checked run on a tape of shared trees that remembers every crossing

The tape is cut into blocks of `K` cells at fixed places, and blocks are joined in pairs, pairs of pairs and so on.  Equal trees are stored
once, as an entry of an array of nodes, so a tree is a number.  When the head has crossed a tree (entered at one side in some state and left
again at one side), the result is remembered, and the next time the same tree is entered in the same state costs one lookup.  A machine that
passes many times over tape that it hardly changes gets faster and faster in this way.

`TM/Memo.lean` does the same with trees whose shape follows the run, and proofs kept in the entries; that is right for counters inside
counters on a short tape.  Here the shape is fixed and everything is a number in an array, which is about a hundred times faster on machines
with a long tape.

What is proved is one statement about the arrays (`St.Ok`: every remembered crossing is true).  The hash tables that find an entry are not
trusted: an entry carries its key, and the key is compared.  When the arrays are full, the trees in use are copied and the rest is
forgotten (`St.copy`).
-/

namespace TM.SharedTape

open TM.Memo (edge ent exi)
open TM.BlockTable (left bl)

variable {Q : Type} [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q)) (K : Nat) (dec : Nat → Q)

/-! ## Trees -/

/-- A node holds the numbers of its two parts. -/
@[inline] def pack (a b : Nat) : Nat := a + 2147483648 * b
@[inline] def fstOf (p : Nat) : Nat := p % 2147483648
@[inline] def sndOf (p : Nat) : Nat := p / 2147483648

/-- `Den nd i w`: the tree number `i` has the cells `w`.  Numbers below `2 ^ K` are blocks, the others are places in `nd`. -/
inductive Den (nd : Array Nat) : Nat → List Bool → Prop
  | block {i : Nat} (h : i < 2 ^ K) : Den nd i (bl K i)
  | node {i p : Nat} {u v : List Bool} (h : 2 ^ K ≤ i) (hp : nd[i - 2 ^ K]? = some p) (hu : Den nd (fstOf p) u) (hv : Den nd (sndOf p) v) :
      Den nd i (u ++ v)

variable {K}

theorem Den.unique {nd : Array Nat} {i : Nat} {w : List Bool} (h : Den K nd i w) : ∀ {w' : List Bool}, Den K nd i w' → w = w' := by
  induction h with
  | block h => intro w' h'; cases h' with
    | block => rfl
    | node h₁ => omega
  | node h hp _ _ iu iv => intro w' h'; cases h' with
    | block => omega
    | node _ hp' hu' hv' => rw [hp] at hp'; cases hp'; rw [iu hu', iv hv']

/-- Everything that `a` describes, `b` describes too. -/
def Ext (K : Nat) (a b : Array Nat) : Prop := ∀ i w, Den K a i w → Den K b i w

theorem Ext.refl (a : Array Nat) : Ext K a a := fun _ _ h => h
theorem Ext.trans {a b c : Array Nat} (h : Ext K a b) (h' : Ext K b c) : Ext K a c := fun i w x => h' i w (h i w x)

theorem Ext.push (a : Array Nat) (p : Nat) : Ext K a (a.push p) := by
  intro i w h
  induction h with
  | block h => exact .block h
  | @node i q _ _ h hp _ _ iu iv =>
    refine .node h ?_ iu iv
    have : i - 2 ^ K < a.size := by
      rcases Nat.lt_or_ge (i - 2 ^ K) a.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hp; cases hp
    rw [Array.getElem?_push_lt this, ← hp, Array.getElem?_eq_getElem this]

/-! ## The tables -/

/-- A remembered crossing.  A key is `16 i + c`: tree `i`, entered with code `c` (see `TM/BlockTable.lean`); `val` has the same form and says
how the head leaves, `n` is the number of steps. -/
structure Ent where
  key : Nat
  val : Nat
  n : Nat
  deriving Inhabited

/-- Nodes and crossings, each with a hash table of places plus one (0: free). -/
structure St where
  nd : Array Nat
  nh : Array Nat
  es : Array Ent
  eh : Array Nat

@[inline] def look (T : Array Nat) (i : Nat) : Nat := if h : i < T.size then T[i] else 0

theorem look_eq {T : Array Nat} {i : Nat} (h : i < T.size) : look T i = T[i] := by simp [look, h]

/-- Where to look first for `x` in a table of `m` places, `m` a power of two. -/
@[inline] def hash (x m : Nat) : Nat := ((x.toUInt64 * 0x9E3779B97F4A7C15) >>> 30).toNat &&& (m - 1)

@[inline] def next (i m : Nat) : Nat := if i + 1 < m then i + 1 else 0

/-- `val` is what comes out of `key`. -/
def Fact (nd : Array Nat) (key val n : Nat) : Prop :=
  ∃ w w', Den K nd (key / 16) w ∧ Den K nd (val / 16) w' ∧
    ∀ L R, steps δ n (ent w (left (key % 16)) (dec (key % 16 / 2)) L R) = some (exi w' (left (val % 16)) (dec (val % 16 / 2)) L R)

variable (K) in
/-- **The invariant**: every remembered crossing is true. -/
def St.Ok (s : St) : Prop := ∀ i (h : i < s.es.size), Fact (K := K) δ dec s.nd s.es[i].key s.es[i].val s.es[i].n

variable {δ dec}

omit [DecidableEq Q] in
theorem Fact.ext {a b : Array Nat} (h : Ext K a b) {key val n : Nat} : Fact (K := K) δ dec a key val n → Fact (K := K) δ dec b key val n
  | ⟨w, w', h₁, h₂, h₃⟩ => ⟨w, w', h _ _ h₁, h _ _ h₂, h₃⟩

omit [DecidableEq Q] in
theorem St.Ok.congr {s t : St} (h : s.Ok δ K dec) (e : Ext K s.nd t.nd) (h' : t.es = s.es) : t.Ok δ K dec := by
  intro i hi; simp only [h'] at hi ⊢; exact (h i hi).ext e

/-- How many entries a hash table with `m` places may hold.  When it is full in the middle of a long crossing, it is emptied (and equal
nodes may be stored twice from then on). -/
@[inline] def room (m : Nat) : Nat := m / 8 * 7

/-- The node with the parts `a` and `b`, found or made; 0 when the number does not fit. -/
def mkGo (k : Nat) (a b p : Nat) : Nat → Nat → St → St × Nat
  | 0, _, s => (s, 0)
  | f + 1, i, s =>
    let j := look s.nh i
    if j = 0 then
      if fstOf p = a ∧ sndOf p = b then
        let ⟨nd, nh, es, eh⟩ := s
        let z := nd.size
        if z % room nh.size = 0 then (⟨nd.push p, Array.replicate nh.size 0, es, eh⟩, z + k)
        else (⟨nd.push p, nh.setIfInBounds i (z + 1), es, eh⟩, z + k)
      else (s, 0)
    else if look s.nd (j - 1) = p ∧ j - 1 < s.nd.size ∧ fstOf p = a ∧ sndOf p = b then (s, j - 1 + k)
    else mkGo k a b p f (next i s.nh.size) s

/-- `k` is `2 ^ K`, and `F` bounds all loops (it is only there for termination). -/
@[inline] def mk (k F : Nat) (s : St) (a b : Nat) : St × Nat :=
  let p := pack a b
  mkGo k a b p F (hash p s.nh.size) s

/-- What a change of the state may do. -/
def Next (δ : Q → Bool → Option (Bool × Dir × Q)) (K : Nat) (dec : Nat → Q) (s t : St) : Prop :=
  Ext K s.nd t.nd ∧ (s.Ok δ K dec → t.Ok δ K dec)

omit [DecidableEq Q] in
theorem Next.refl (s : St) : Next δ K dec s s := ⟨.refl _, id⟩
omit [DecidableEq Q] in
theorem Next.trans {s t u : St} (h : Next δ K dec s t) (h' : Next δ K dec t u) : Next δ K dec s u := ⟨h.1.trans h'.1, h'.2 ∘ h.2⟩

omit [DecidableEq Q] in
theorem mkGo_ok {a b p : Nat} (f : Nat) : ∀ (i : Nat) (s : St),
    Next δ K dec s (mkGo (2 ^ K) a b p f i s).1 ∧ ((mkGo (2 ^ K) a b p f i s).2 ≠ 0 → ∀ u v, Den K s.nd a u → Den K s.nd b v →
      Den K (mkGo (2 ^ K) a b p f i s).1.nd (mkGo (2 ^ K) a b p f i s).2 (u ++ v)) := by
  induction f with
  | zero => exact fun _ s => ⟨.refl s, fun h => absurd rfl h⟩
  | succ f ih =>
    intro i s
    unfold mkGo
    dsimp only
    split
    · split
      · next h =>
        have e := Ext.push (K := K) s.nd p
        split <;>
        · refine ⟨⟨e, fun o => o.congr e rfl⟩, fun _ u v hu hv => ?_⟩
          refine .node (p := p) (by omega) ?_ (by rw [h.1]; exact e _ _ hu) (by rw [h.2]; exact e _ _ hv)
          simp
      · exact ⟨.refl s, fun h => absurd rfl h⟩
    · split
      · next h =>
        refine ⟨.refl s, fun _ u v hu hv => ?_⟩
        refine .node (p := p) (by omega) ?_ (by rw [h.2.2.1]; exact hu) (by rw [h.2.2.2]; exact hv)
        have e := h.1
        rw [look_eq h.2.1] at e
        rw [show look s.nh i - 1 + 2 ^ K - 2 ^ K = look s.nh i - 1 by omega, Array.getElem?_eq_getElem h.2.1, e]
      · exact ih _ s

omit [DecidableEq Q] in
theorem mk_ok (F : Nat) (s : St) (a b : Nat) : Next δ K dec s (mk (2 ^ K) F s a b).1 ∧ ((mk (2 ^ K) F s a b).2 ≠ 0 → ∀ u v, Den K s.nd a u →
    Den K s.nd b v → Den K (mk (2 ^ K) F s a b).1.nd (mk (2 ^ K) F s a b).2 (u ++ v)) := mkGo_ok ..

/-! ## Remembered crossings -/

/-- The place of the entry with this key, plus one. -/
def findGo (s : St) (key : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, i =>
    let j := look s.eh i
    if j = 0 then 0
    else if h : j - 1 < s.es.size then
      if s.es[j - 1].key = key then j else findGo s key f (next i s.eh.size)
    else 0

/-- The first free place from `i` on. -/
def free (T : Array Nat) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i => if look T i = 0 then i else free T f (next i T.size)

/-- Remembers a crossing.  All others are forgotten when the table is full. -/
def add (F : Nat) (s : St) (key val n : Nat) : St :=
  let ⟨nd, nh, es, eh⟩ := s
  if room eh.size ≤ es.size then ⟨nd, nh, Array.emptyWithCapacity es.size, Array.replicate eh.size 0⟩
  else
    let i := free eh F (hash key eh.size)
    let z := es.size
    ⟨nd, nh, es.push ⟨key, val, n⟩, eh.setIfInBounds i (z + 1)⟩

omit [DecidableEq Q] in
theorem add_ok (F : Nat) {s : St} {key val n : Nat} (h : Fact (K := K) δ dec s.nd key val n) : Next δ K dec s (add F s key val n) := by
  unfold add
  dsimp only
  split
  · exact ⟨.refl _, fun _ i hi => absurd hi (by simp)⟩
  · refine ⟨.refl _, fun o i hi => ?_⟩
    simp only [Array.size_push] at hi ⊢
    rw [Array.getElem_push]
    split
    · next h' => exact o i h'
    · exact h

/-- The result of a crossing: `val` and the number of steps, 0 when the crossing failed. -/
structure Res where
  s : St
  val : Nat
  n : Nat

variable (δ K dec) in
/-- What a crossing of tree `i` with code `c` from the state `s` has to give. -/
def Res.Good (s : St) (i c : Nat) (r : Res) : Prop :=
  Next δ K dec s r.s ∧ (r.n ≠ 0 → Fact (K := K) δ dec r.s.nd (i * 16 + c) r.val r.n)

/-- The head inside a node with the parts `a` and `b`, about to enter `b` (if `at`) or `a` with code `c`, after `n` steps. -/
def loop (k F : Nat) (rec : St → Nat → Nat → Res) : Nat → St → (a b : Nat) → (at_ : Bool) → (c n : Nat) → Res
  | 0, s, _, _, _, _, _ => ⟨s, 0, 0⟩
  | f + 1, s, a, b, true, c, n =>
    let ⟨s, v, m⟩ := rec s b c
    if m = 0 then ⟨s, 0, 0⟩
    else
      let c := v % 16
      let b := v / 16
      if left c then loop k F rec f s a b false c (n + m)
      else
        let (s, j) := mk k F s a b
        if j = 0 then ⟨s, 0, 0⟩ else ⟨s, j * 16 + c, n + m⟩
  | f + 1, s, a, b, false, c, n =>
    let ⟨s, v, m⟩ := rec s a c
    if m = 0 then ⟨s, 0, 0⟩
    else
      let c := v % 16
      let a := v / 16
      if left c then
        let (s, j) := mk k F s a b
        if j = 0 then ⟨s, 0, 0⟩ else ⟨s, j * 16 + c, n + m⟩
      else loop k F rec f s a b true c (n + m)

variable (δ K dec) in
/-- The head enters tree `i` with code `c`.  `S` is the number of states, `k` is `2 ^ K`. -/
def cross (S k F : Nat) : Nat → St → Nat → Nat → Res
  | 0, s, _, _ => ⟨s, 0, 0⟩
  | f + 1, s, i, c =>
    let key := i * 16 + c
    let j := findGo s key F (hash key s.eh.size)
    if h : j - 1 < s.es.size ∧ j ≠ 0 then
      let e := s.es[j - 1]
      if e.key = key then ⟨s, e.val, e.n⟩ else ⟨s, 0, 0⟩
    else if i < k then
      let p := BlockTable.entry δ K dec S key
      if p = 0 ∨ k ≤ BlockTable.blockOf p then ⟨s, 0, 0⟩
      else
        let v := BlockTable.blockOf p * 16 + BlockTable.codeOf p
        let n := BlockTable.stepsOf p
        ⟨add F s key v n, v, n⟩
    else if h : i - k < s.nd.size then
      let p := s.nd[i - k]
      let ⟨s, v, n⟩ := loop k F (cross S k F f) F s (fstOf p) (sndOf p) (left c) c 0
      if n = 0 then ⟨s, 0, 0⟩ else ⟨add F s key v n, v, n⟩
    else ⟨s, 0, 0⟩

/-- The induction hypothesis on crossings of the parts. -/
def RecOk (δ : Q → Bool → Option (Bool × Dir × Q)) (K : Nat) (dec : Nat → Q) (rec : St → Nat → Nat → Res) : Prop :=
  ∀ s i c, s.Ok δ K dec → c < 16 → (∃ w, Den K s.nd i w) → (rec s i c).Good δ K dec s i c

omit [DecidableEq Q] in
theorem loop_ok (F₀ : Nat) {rec : St → Nat → Nat → Res} (hr : RecOk δ K dec rec) {S : Tape → Tape → Cfg Q} (f : Nat) :
    ∀ (s : St) (a b : Nat) (at_ : Bool) (c n : Nat) (u v : List Bool), s.Ok δ K dec → c < 16 → Den K s.nd a u → Den K s.nd b v →
      (∀ L R, steps δ n (S L R) = some (Memo.ins u v at_ (left c) (dec (c / 2)) L R)) →
      let r := loop (2 ^ K) F₀ rec f s a b at_ c n
      Next δ K dec s r.s ∧ (r.n ≠ 0 → ∃ w, Den K r.s.nd (r.val / 16) w ∧
        ∀ L R, steps δ r.n (S L R) = some (exi w (left (r.val % 16)) (dec (r.val % 16 / 2)) L R)) := by
  induction f with
  | zero => exact fun s _ _ _ _ _ _ _ _ _ _ _ _ => ⟨.refl s, fun h => absurd rfl h⟩
  | succ f ih =>
    intro s a b at_ c n u v ok hc hu hv hs
    cases at_ with
    | true =>
      have g := hr s b c ok hc ⟨_, hv⟩
      simp only [loop]
      generalize rec s b c = r at g ⊢
      obtain ⟨t, x, m⟩ := r
      obtain ⟨nx, g⟩ := g
      dsimp only at nx g ⊢
      split
      · exact ⟨nx, fun h => absurd rfl h⟩
      · next hm =>
        obtain ⟨w, w', h₁, h₂, h₃⟩ := g hm
        rw [show (b * 16 + c) / 16 = b by omega] at h₁
        rw [show (b * 16 + c) % 16 = c by omega] at h₃
        cases h₁.unique (nx.1 _ _ hv)
        have st : ∀ L R, steps δ (n + m) (S L R) = some (exi w' (left (x % 16)) (dec (x % 16 / 2)) (app u.reverse L) R) :=
          fun L R => steps_seq δ (hs L R) (h₃ _ _)
        split
        · next e =>
          have := ih t a (x / 16) false (x % 16) (n + m) u w' (nx.2 ok) (Nat.mod_lt _ (by decide)) (nx.1 _ _ hu) h₂ fun L R => by
            rw [st, e]; exact congrArg some (Memo.exi_r_true ..)
          exact ⟨nx.trans this.1, this.2⟩
        · next e =>
          rw [Bool.not_eq_true] at e
          have q := mk_ok (K := K) (δ := δ) (dec := dec) F₀ t a (x / 16)
          generalize mk (2 ^ K) F₀ t a (x / 16) = z at q ⊢
          obtain ⟨t', j⟩ := z
          dsimp only at q ⊢
          split
          · exact ⟨nx.trans q.1, fun h => absurd rfl h⟩
          · next hj =>
            refine ⟨nx.trans q.1, fun _ => ⟨u ++ w', ?_, fun L R => ?_⟩⟩
            · dsimp only; rw [show (j * 16 + x % 16) / 16 = j by omega]; exact q.2 hj _ _ (nx.1 _ _ hu) h₂
            · dsimp only; rw [show (j * 16 + x % 16) % 16 = x % 16 by omega, st, e]; exact congrArg some (Memo.exi_r_false ..)
    | false =>
      have g := hr s a c ok hc ⟨_, hu⟩
      simp only [loop]
      generalize rec s a c = r at g ⊢
      obtain ⟨t, x, m⟩ := r
      obtain ⟨nx, g⟩ := g
      dsimp only at nx g ⊢
      split
      · exact ⟨nx, fun h => absurd rfl h⟩
      · next hm =>
        obtain ⟨w, w', h₁, h₂, h₃⟩ := g hm
        rw [show (a * 16 + c) / 16 = a by omega] at h₁
        rw [show (a * 16 + c) % 16 = c by omega] at h₃
        cases h₁.unique (nx.1 _ _ hu)
        have st : ∀ L R, steps δ (n + m) (S L R) = some (exi w' (left (x % 16)) (dec (x % 16 / 2)) L (app v R)) :=
          fun L R => steps_seq δ (hs L R) (h₃ _ _)
        split
        · next e =>
          have q := mk_ok (K := K) (δ := δ) (dec := dec) F₀ t (x / 16) b
          generalize mk (2 ^ K) F₀ t (x / 16) b = z at q ⊢
          obtain ⟨t', j⟩ := z
          dsimp only at q ⊢
          split
          · exact ⟨nx.trans q.1, fun h => absurd rfl h⟩
          · next hj =>
            refine ⟨nx.trans q.1, fun _ => ⟨w' ++ v, ?_, fun L R => ?_⟩⟩
            · dsimp only; rw [show (j * 16 + x % 16) / 16 = j by omega]; exact q.2 hj _ _ h₂ (nx.1 _ _ hv)
            · dsimp only; rw [show (j * 16 + x % 16) % 16 = x % 16 by omega, st, e]; exact congrArg some (Memo.exi_l_true ..)
        · next e =>
          rw [Bool.not_eq_true] at e
          have := ih t (x / 16) b true (x % 16) (n + m) w' v (nx.2 ok) (Nat.mod_lt _ (by decide)) h₂ (nx.1 _ _ hv) fun L R => by
            rw [st, e]; exact congrArg some (Memo.exi_l_false ..)
          exact ⟨nx.trans this.1, this.2⟩

theorem cross_ok (S F₀ f : Nat) : RecOk δ K dec (cross δ K dec S (2 ^ K) F₀ f) := by
  induction f with
  | zero => exact fun s _ _ _ _ _ => ⟨.refl s, fun h => absurd rfl h⟩
  | succ f ih =>
    intro s i c ok hc hd
    unfold cross
    dsimp only
    split
    · next hj =>
      split
      · next hk => exact ⟨.refl s, fun _ => by have := ok _ hj.1; rw [hk] at this; exact this⟩
      · exact ⟨.refl s, fun h => absurd rfl h⟩
    · split
      · next hi =>
        split
        · exact ⟨.refl s, fun h => absurd rfl h⟩
        · next hp =>
          have g := BlockTable.entry_good δ K dec S (i * 16 + c)
          generalize BlockTable.entry δ K dec S (i * 16 + c) = p at hp g ⊢
          have c16 : BlockTable.codeOf p < 16 := Nat.mod_lt _ (by decide)
          have F : Fact (K := K) δ dec s.nd (i * 16 + c) (BlockTable.blockOf p * 16 + BlockTable.codeOf p) (BlockTable.stepsOf p) := by
            refine ⟨bl K i, bl K (BlockTable.blockOf p), ?_, ?_, ?_⟩
            · rw [show (i * 16 + c) / 16 = i by omega]; exact .block hi
            · rw [show (BlockTable.blockOf p * 16 + BlockTable.codeOf p) / 16 = BlockTable.blockOf p by omega]; exact .block (by omega)
            · rw [show (BlockTable.blockOf p * 16 + BlockTable.codeOf p) % 16 = BlockTable.codeOf p by omega]
              have := g (by omega)
              rw [show (i * 16 + c) / 16 = i by omega] at this
              exact this
          have a := add_ok F₀ F
          exact ⟨a, fun _ => F.ext a.1⟩
      · split
        · next hi hn =>
          obtain ⟨w, hd⟩ := hd
          cases hd with
          | block h => exact absurd h hi
          | @node _ p u v h hp hu hv =>
          rw [Array.getElem?_eq_getElem hn] at hp
          cases hp
          have g := loop_ok F₀ ih (S := ent (u ++ v) (left c) (dec (c / 2))) F₀ s _ _ (left c) c 0 u v ok hc hu hv fun L R => by
            cases left c <;> simp [ent, Memo.ins, app_app]
          have hw := Den.node h (Array.getElem?_eq_getElem hn) hu hv
          generalize loop (2 ^ K) F₀ (cross δ K dec S (2 ^ K) F₀ f) F₀ s (fstOf s.nd[i - 2 ^ K]) (sndOf s.nd[i - 2 ^ K]) (left c) c 0 = r at g ⊢
          obtain ⟨t, x, m⟩ := r
          obtain ⟨nx, g⟩ := g
          dsimp only at nx g ⊢
          split
          · exact ⟨nx, fun h => absurd rfl h⟩
          · next hm =>
            obtain ⟨w', h₂, h₃⟩ := g hm
            have F : Fact (K := K) δ dec t.nd (i * 16 + c) x m := by
              refine ⟨u ++ v, w', ?_, h₂, ?_⟩
              · rw [show (i * 16 + c) / 16 = i by omega]; exact nx.1 _ _ hw
              · rw [show (i * 16 + c) % 16 = c by omega]; exact h₃
            have a := add_ok F₀ F
            exact ⟨nx.trans a, fun _ => F.ext a.1⟩
        · exact ⟨.refl s, fun h => absurd rfl h⟩

/-! ## The whole tape -/

/-- The trees on one side of the head, nearest first, each with its height.  On the left (`rev`) the nearest cell is the last one of a tree. -/
inductive Side (K : Nat) (nd : Array Nat) (rev : Bool) : List (Nat × Nat) → Tape → Prop
  | nil : Side K nd rev [] blank
  | cons {i m : Nat} {w : List Bool} {l : List (Nat × Nat)} {t : Tape} (h : Den K nd i w) (ht : Side K nd rev l t) :
      Side K nd rev ((i, m) :: l) (app (if rev then w.reverse else w) t)

theorem Side.ext {a b : Array Nat} (e : Ext K a b) {rev : Bool} {l : List (Nat × Nat)} {t : Tape} (h : Side K a rev l t) : Side K b rev l t := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (e _ _ h) ih

/-- A blank tree of height `m`. -/
def zero (k F : Nat) : Nat → St → St × Nat
  | 0, s => (s, 0)
  | m + 1, s =>
    let (s, x) := zero k F m s
    mk k F s x x

omit [DecidableEq Q] in
theorem zero_ok (F : Nat) (m : Nat) (s : St) : Next δ K dec s (zero (2 ^ K) F m s).1 ∧
    ∃ w, Den K (zero (2 ^ K) F m s).1.nd (zero (2 ^ K) F m s).2 w ∧ app w blank = blank ∧ app w.reverse blank = blank := by
  have z : ∀ nd, ∃ w, Den K nd 0 w ∧ app w blank = blank ∧ app w.reverse blank = blank := fun _ =>
    ⟨_, .block (Nat.two_pow_pos K), BlockTable.bl_zero_blank K, BlockTable.bl_zero_reverse K⟩
  induction m with
  | zero => exact ⟨.refl s, z _⟩
  | succ m ih =>
    unfold zero
    generalize zero (2 ^ K) F m s = r at ih ⊢
    obtain ⟨t, x⟩ := r
    obtain ⟨nx, w, hw, e, e'⟩ := ih
    have q := mk_ok (K := K) (δ := δ) (dec := dec) F t x x
    dsimp only at nx hw ⊢
    refine ⟨nx.trans q.1, ?_⟩
    by_cases h : (mk (2 ^ K) F t x x).2 = 0
    · rw [h]; exact z _
    · exact ⟨_, q.2 h _ _ hw hw, by rw [← app_app, e, e], by rw [List.reverse_append, ← app_app, e', e']⟩

/-- Puts tree `i` of height `m` next to the head, which stands at the place `pos` (counted in blocks), and joins trees that are the two
halves of a larger one, up to the height `M`. -/
def push (k F M : Nat) (rev : Bool) (pos : Nat) : List (Nat × Nat) → St → Nat → Nat → St × List (Nat × Nat)
  | [], s, i, m => (s, [(i, m)])
  | (j, m') :: l, s, i, m =>
    if m' = m ∧ m < M ∧ pos % (2 <<< m) = 0 then
      let (s, x) := if rev then mk k F s j i else mk k F s i j
      if x = 0 then (s, (i, m) :: (j, m') :: l) else push k F M rev pos l s x (m + 1)
    else (s, (i, m) :: (j, m') :: l)

omit [DecidableEq Q] in
theorem push_ok (F M : Nat) (rev : Bool) (pos : Nat) (l : List (Nat × Nat)) : ∀ (s : St) (i m : Nat) (w : List Bool) (t : Tape),
    Den K s.nd i w → Side K s.nd rev l t →
      Next δ K dec s (push (2 ^ K) F M rev pos l s i m).1 ∧
      Side K (push (2 ^ K) F M rev pos l s i m).1.nd rev (push (2 ^ K) F M rev pos l s i m).2 (app (if rev then w.reverse else w) t) := by
  induction l with
  | nil => exact fun s _ _ _ _ h h' => ⟨.refl s, .cons h h'⟩
  | cons x l ih =>
    intro s i m w t h h'
    obtain ⟨j, m'⟩ := x
    unfold push
    split
    · cases h' with
      | @cons _ _ u _ t hu ht =>
      cases rev with
      | true =>
        have q := mk_ok (K := K) (δ := δ) (dec := dec) F s j i
        simp only [ite_true]
        generalize mk (2 ^ K) F s j i = z at q ⊢
        obtain ⟨s', y⟩ := z
        dsimp only at q ⊢
        split
        · exact ⟨q.1, .cons (q.1.1 _ _ h) (.cons (q.1.1 _ _ hu) (ht.ext q.1.1))⟩
        · next hy =>
          have := ih s' y (m + 1) _ t (q.2 hy _ _ hu h) (ht.ext q.1.1)
          refine ⟨q.1.trans this.1, ?_⟩
          simpa [app_app] using this.2
      | false =>
        have q := mk_ok (K := K) (δ := δ) (dec := dec) F s i j
        simp only [Bool.false_eq_true, ite_false]
        generalize mk (2 ^ K) F s i j = z at q ⊢
        obtain ⟨s', y⟩ := z
        dsimp only at q ⊢
        split
        · exact ⟨q.1, .cons (rev := false) (q.1.1 _ _ h) (.cons (rev := false) (q.1.1 _ _ hu) (ht.ext q.1.1))⟩
        · next hy =>
          have := ih s' y (m + 1) _ t (q.2 hy _ _ h hu) (ht.ext q.1.1)
          refine ⟨q.1.trans this.1, ?_⟩
          simpa [app_app] using this.2
    · exact ⟨.refl s, .cons h h'⟩

/-! ## Forgetting -/

/-- Copies tree `i` of the nodes `old` to `s`; `mp` holds the new number plus one of every tree copied before.  The result has the same
form, 0 for a failure. -/
def copy (k F : Nat) (old : Array Nat) : Nat → St → Array Nat → Nat → St × Array Nat × Nat
  | 0, s, mp, _ => (s, mp, 0)
  | f + 1, s, mp, i =>
    if i < k then (s, mp, i + 1)
    else
      let j := look mp (i - k)
      if j ≠ 0 then (s, mp, j)
      else if h : i - k < old.size then
        let p := old[i - k]
        let (s, mp, a) := copy k F old f s mp (fstOf p)
        if a = 0 then (s, mp, 0)
        else
          let (s, mp, b) := copy k F old f s mp (sndOf p)
          if b = 0 then (s, mp, 0)
          else
            let (s, x) := mk k F s (a - 1) (b - 1)
            if x = 0 then (s, mp, 0) else (s, mp.setIfInBounds (i - k) (x + 1), x + 1)
      else (s, mp, 0)

/-- What `mp` claims. -/
def Map (K : Nat) (old nd mp : Array Nat) : Prop := ∀ i, look mp i ≠ 0 → ∀ w, Den K old (i + 2 ^ K) w → Den K nd (look mp i - 1) w

omit [DecidableEq Q] in
theorem copy_ok (F : Nat) (old : Array Nat) (f : Nat) : ∀ (s : St) (mp : Array Nat) (i : Nat), Map K old s.nd mp →
    let r := copy (2 ^ K) F old f s mp i
    Next δ K dec s r.1 ∧ Map K old r.1.nd r.2.1 ∧ (r.2.2 ≠ 0 → ∀ w, Den K old i w → Den K r.1.nd (r.2.2 - 1) w) := by
  induction f with
  | zero => exact fun s _ _ h => ⟨.refl s, h, fun h => absurd rfl h⟩
  | succ f ih =>
    intro s mp i hm
    unfold copy
    dsimp only
    split
    · next hi =>
      refine ⟨.refl s, hm, fun _ w h => ?_⟩
      cases h with
      | block => exact .block hi
      | node h => omega
    · next hi =>
      split
      · next hj =>
        refine ⟨.refl s, hm, fun h w hw => ?_⟩
        exact hm _ hj w (by rw [show i - 2 ^ K + 2 ^ K = i by omega]; exact hw)
      · split
        · next hn =>
          have ha := ih s mp (fstOf old[i - 2 ^ K]) hm
          generalize copy (2 ^ K) F old f s mp (fstOf old[i - 2 ^ K]) = r at ha ⊢
          obtain ⟨s₁, mp₁, a⟩ := r
          obtain ⟨n₁, m₁, ha⟩ := ha
          dsimp only at n₁ m₁ ha ⊢
          split
          · exact ⟨n₁, m₁, fun h => absurd rfl h⟩
          · next ha0 =>
            have hb := ih s₁ mp₁ (sndOf old[i - 2 ^ K]) m₁
            generalize copy (2 ^ K) F old f s₁ mp₁ (sndOf old[i - 2 ^ K]) = r at hb ⊢
            obtain ⟨s₂, mp₂, b⟩ := r
            obtain ⟨n₂, m₂, hb⟩ := hb
            dsimp only at n₂ m₂ hb ⊢
            split
            · exact ⟨n₁.trans n₂, m₂, fun h => absurd rfl h⟩
            · next hb0 =>
              have q := mk_ok (K := K) (δ := δ) (dec := dec) F s₂ (a - 1) (b - 1)
              generalize mk (2 ^ K) F s₂ (a - 1) (b - 1) = r at q ⊢
              obtain ⟨s₃, x⟩ := r
              obtain ⟨n₃, q⟩ := q
              dsimp only at n₃ q ⊢
              split
              · exact ⟨n₁.trans (n₂.trans n₃), fun j hj w hw => n₃.1 _ _ (m₂ j hj w hw), fun h => absurd rfl h⟩
              · next hx =>
                have key : ∀ w, Den K old i w → Den K s₃.nd x w := by
                  intro w hw
                  cases hw with
                  | block => omega
                  | node _ hp hu hv =>
                    rw [Array.getElem?_eq_getElem hn] at hp
                    cases hp
                    exact q hx _ _ (n₂.1 _ _ (ha ha0 _ hu)) (hb hb0 _ hv)
                refine ⟨n₁.trans (n₂.trans n₃), fun j hj w hw => ?_, fun _ => key⟩
                by_cases e : i - 2 ^ K = j
                · by_cases hz : j < mp₂.size
                  · have l : look (mp₂.setIfInBounds (i - 2 ^ K) (x + 1)) j = x + 1 := by
                      rw [look_eq (by simpa using hz)]; simp [e]
                    rw [l]
                    exact key w (by rw [show i = j + 2 ^ K by omega]; exact hw)
                  · simp [look, hz] at hj
                · have l : look (mp₂.setIfInBounds (i - 2 ^ K) (x + 1)) j = look mp₂ j := by
                    simp only [look, Array.size_setIfInBounds]
                    split
                    · rw [Array.getElem_setIfInBounds_ne _ e]
                    · rfl
                  rw [l] at hj ⊢
                  exact n₃.1 _ _ (m₂ j hj w hw)
        · exact ⟨.refl s, hm, fun h => absurd rfl h⟩

/-- Copies a list of trees. -/
def copyAll (k F : Nat) (old : Array Nat) : List (Nat × Nat) → St → Array Nat → St × Array Nat × Option (List (Nat × Nat))
  | [], s, mp => (s, mp, some [])
  | (i, m) :: l, s, mp =>
    let (s, mp, j) := copy k F old 1000 s mp i
    if j = 0 then (s, mp, none)
    else
      match copyAll k F old l s mp with
      | (s, mp, some l) => (s, mp, some ((j - 1, m) :: l))
      | (s, mp, none) => (s, mp, none)

omit [DecidableEq Q] in
theorem copyAll_ok (F : Nat) (old : Array Nat) (rev : Bool) (l : List (Nat × Nat)) : ∀ (s : St) (mp : Array Nat), Map K old s.nd mp →
    let r := copyAll (2 ^ K) F old l s mp
    Next δ K dec s r.1 ∧ Map K old r.1.nd r.2.1 ∧ ∀ l', r.2.2 = some l' → ∀ t, Side K old rev l t → Side K r.1.nd rev l' t := by
  induction l with
  | nil => exact fun s _ h => ⟨.refl s, h, fun l' e t ht => by cases e; cases ht; exact .nil⟩
  | cons x l ih =>
    intro s mp hm
    obtain ⟨i, m⟩ := x
    have c := copy_ok (δ := δ) (dec := dec) F old 1000 s mp i hm
    unfold copyAll
    generalize copy (2 ^ K) F old 1000 s mp i = r at c ⊢
    obtain ⟨s₁, mp₁, j⟩ := r
    obtain ⟨n₁, m₁, c⟩ := c
    dsimp only at n₁ m₁ c ⊢
    split
    · exact ⟨n₁, m₁, fun _ e => by cases e⟩
    · next hj =>
      have := ih s₁ mp₁ m₁
      generalize copyAll (2 ^ K) F old l s₁ mp₁ = r at this ⊢
      obtain ⟨s₂, mp₂, o⟩ := r
      obtain ⟨n₂, m₂, d⟩ := this
      dsimp only at n₂ m₂ d ⊢
      cases o with
      | none => exact ⟨n₁.trans n₂, m₂, fun _ e => by cases e⟩
      | some l₂ =>
        refine ⟨n₁.trans n₂, m₂, fun l' e t ht => ?_⟩
        cases e
        cases ht with
        | cons h ht => exact .cons (n₂.1 _ _ (c hj _ h)) (d _ rfl _ ht)

/-- Empty tables with `m` places in each hash table. -/
def empty (m : Nat) : St := ⟨Array.emptyWithCapacity m, Array.replicate m 0, Array.emptyWithCapacity m, Array.replicate m 0⟩

/-! ## The run -/

/-- Where the run is: the tables, the trees on both sides, the code of the head, the steps so far, and the place of the head. -/
structure Y where
  s : St
  l : List (Nat × Nat)
  r : List (Nat × Nat)
  c : Nat
  n : Nat
  pos : Nat

variable (δ K dec) in
/-- The run from blank tape in state `q₀` is at `y` after `y.n` steps. -/
def Y.Ok (q₀ : Q) (y : Y) : Prop :=
  y.s.Ok δ K dec ∧ y.c < 16 ∧ ∃ L R, Side K y.s.nd true y.l L ∧ Side K y.s.nd false y.r R ∧
    steps δ y.n (blankCfg q₀) = some (edge (left y.c) L R (dec (y.c / 2)))

/-- The settings: the number of states, the height of the trees put on blank tape, the largest height, the number of places in a hash
table, and the number of entries at which the tables are emptied. -/
structure Cfg where
  S : Nat := 6
  B : Nat := 4
  M : Nat := 40
  size : Nat := 16777216
  lim : Nat := 10000000

/-- The nearest tree, or a blank one. -/
@[inline] def pop (k F B : Nat) (s : St) : List (Nat × Nat) → St × (Nat × Nat) × List (Nat × Nat)
  | [] => let (s, x) := zero k F B s; (s, (x, B), [])
  | x :: l => (s, x, l)

omit [DecidableEq Q] in
theorem pop_ok (F B : Nat) (rev : Bool) (s : St) (l : List (Nat × Nat)) (t : Tape) (h : Side K s.nd rev l t) :
    let r := pop (2 ^ K) F B s l
    Next δ K dec s r.1 ∧ ∃ w t', Den K r.1.nd r.2.1.1 w ∧ Side K r.1.nd rev r.2.2 t' ∧ t = app (if rev then w.reverse else w) t' := by
  cases h with
  | nil =>
    have z := zero_ok (K := K) (δ := δ) (dec := dec) F B s
    refine ⟨z.1, ?_⟩
    obtain ⟨w, hw, e, e'⟩ := z.2
    exact ⟨w, blank, hw, .nil, by cases rev <;> simp [e, e']⟩
  | cons h ht => exact ⟨.refl s, _, _, h, ht, rfl⟩

variable (δ K dec) in
/-- One move of the head over the nearest tree; `none` when that fails. -/
@[inline] def visit (g : Cfg) (k F : Nat) (y : Y) : Option Y :=
  let ⟨s, l, r, c, n, pos⟩ := y
  if left c then
    let (s, (i, m), l) := pop k F g.B s l
    let ⟨s, v, d⟩ := cross δ K dec g.S k F 1000 s i c
    if d = 0 then none
    else if left (v % 16) then
      let pos := pos - 1 <<< m
      let (s, r) := push k F g.M false pos r s (v / 16) m
      some ⟨s, l, r, v % 16, n + d, pos⟩
    else
      let (s, l) := push k F g.M true pos l s (v / 16) m
      some ⟨s, l, r, v % 16, n + d, pos⟩
  else
    let (s, (i, m), r) := pop k F g.B s r
    let ⟨s, v, d⟩ := cross δ K dec g.S k F 1000 s i c
    if d = 0 then none
    else if left (v % 16) then
      let (s, r) := push k F g.M false pos r s (v / 16) m
      some ⟨s, l, r, v % 16, n + d, pos⟩
    else
      let pos := pos + 1 <<< m
      let (s, l) := push k F g.M true pos l s (v / 16) m
      some ⟨s, l, r, v % 16, n + d, pos⟩

theorem visit_ok (g : Cfg) (F : Nat) {q₀ : Q} {y z : Y} (h : y.Ok δ K dec q₀) (e : visit δ K dec g (2 ^ K) F y = some z) : z.Ok δ K dec q₀ := by
  obtain ⟨s, l, r, c, n, pos⟩ := y
  obtain ⟨ok, hc, L, R, hL, hR, hs⟩ := h
  dsimp only at ok hc hL hR hs
  unfold visit at e
  dsimp only at e
  split at e
  · next hl =>
    have p := pop_ok (δ := δ) (dec := dec) F g.B true s l L hL
    generalize pop (2 ^ K) F g.B s l = x at p e
    obtain ⟨s₁, ⟨i, m⟩, l₁⟩ := x
    obtain ⟨n₁, w, L₁, hw, hL₁, eL⟩ := p
    have g₁ := cross_ok g.S F 1000 s₁ i c (n₁.2 ok) hc ⟨w, hw⟩
    dsimp only at n₁ hw hL₁ e
    generalize cross δ K dec g.S (2 ^ K) F 1000 s₁ i c = x at g₁ e
    obtain ⟨s₂, v, d⟩ := x
    obtain ⟨n₂, g₁⟩ := g₁
    dsimp only at n₂ g₁ e
    split at e
    · cases e
    · next hd =>
      obtain ⟨u, w', h₁, h₂, h₃⟩ := g₁ hd
      rw [show (i * 16 + c) / 16 = i by omega] at h₁
      rw [show (i * 16 + c) % 16 = c by omega] at h₃
      cases h₁.unique (n₂.1 _ _ hw)
      have st : steps δ (n + d) (blankCfg q₀) = some (exi w' (left (v % 16)) (dec (v % 16 / 2)) L₁ R) := by
        refine steps_seq δ hs ?_
        rw [← h₃ L₁ R, eL, hl]; rfl
      have hR' := hR.ext (n₁.1.trans n₂.1)
      have hL' := hL₁.ext n₂.1
      have ok' := n₂.2 (n₁.2 ok)
      split at e
      · next hv =>
        have q := push_ok (δ := δ) (dec := dec) F g.M false (pos - 1 <<< m) r s₂ (v / 16) m w' R h₂ hR'
        cases e
        exact ⟨q.1.2 ok', Nat.mod_lt _ (by decide), _, _, hL'.ext q.1.1, q.2, by rw [st, hv]; rfl⟩
      · next hv =>
        rw [Bool.not_eq_true] at hv
        have q := push_ok (δ := δ) (dec := dec) F g.M true pos l₁ s₂ (v / 16) m w' L₁ h₂ hL'
        cases e
        exact ⟨q.1.2 ok', Nat.mod_lt _ (by decide), _, _, q.2, hR'.ext q.1.1, by rw [st, hv]; rfl⟩
  · next hl =>
    rw [Bool.not_eq_true] at hl
    have p := pop_ok (δ := δ) (dec := dec) F g.B false s r R hR
    generalize pop (2 ^ K) F g.B s r = x at p e
    obtain ⟨s₁, ⟨i, m⟩, r₁⟩ := x
    obtain ⟨n₁, w, R₁, hw, hR₁, eR⟩ := p
    have g₁ := cross_ok g.S F 1000 s₁ i c (n₁.2 ok) hc ⟨w, hw⟩
    dsimp only at n₁ hw hR₁ e
    generalize cross δ K dec g.S (2 ^ K) F 1000 s₁ i c = x at g₁ e
    obtain ⟨s₂, v, d⟩ := x
    obtain ⟨n₂, g₁⟩ := g₁
    dsimp only at n₂ g₁ e
    split at e
    · cases e
    · next hd =>
      obtain ⟨u, w', h₁, h₂, h₃⟩ := g₁ hd
      rw [show (i * 16 + c) / 16 = i by omega] at h₁
      rw [show (i * 16 + c) % 16 = c by omega] at h₃
      cases h₁.unique (n₂.1 _ _ hw)
      have st : steps δ (n + d) (blankCfg q₀) = some (exi w' (left (v % 16)) (dec (v % 16 / 2)) L R₁) := by
        refine steps_seq δ hs ?_
        rw [← h₃ L R₁, eR, hl]; rfl
      have hL' := hL.ext (n₁.1.trans n₂.1)
      have hR' := hR₁.ext n₂.1
      have ok' := n₂.2 (n₁.2 ok)
      split at e
      · next hv =>
        have q := push_ok (δ := δ) (dec := dec) F g.M false pos r₁ s₂ (v / 16) m w' R₁ h₂ hR'
        cases e
        exact ⟨q.1.2 ok', Nat.mod_lt _ (by decide), _, _, hL'.ext q.1.1, q.2, by rw [st, hv]; rfl⟩
      · next hv =>
        rw [Bool.not_eq_true] at hv
        have q := push_ok (δ := δ) (dec := dec) F g.M true (pos + 1 <<< m) l s₂ (v / 16) m w' L h₂ hL'
        cases e
        exact ⟨q.1.2 ok', Nat.mod_lt _ (by decide), _, _, q.2, hR'.ext q.1.1, by rw [st, hv]; rfl⟩

/-- Empties the tables, keeping the trees in use. -/
def forget (g : Cfg) (k F : Nat) (y : Y) : Option Y :=
  let old := y.s.nd
  match copyAll k F old y.l (empty g.size) (Array.replicate old.size 0) with
  | (s, mp, some l) =>
    match copyAll k F old y.r s mp with
    | (s, _, some r) => some ⟨s, l, r, y.c, y.n, y.pos⟩
    | _ => none
  | _ => none

omit [DecidableEq Q] in
theorem forget_ok (g : Cfg) (F : Nat) {q₀ : Q} {y z : Y} (h : y.Ok δ K dec q₀) (e : forget g (2 ^ K) F y = some z) : z.Ok δ K dec q₀ := by
  obtain ⟨_, hc, L, R, hL, hR, hs⟩ := h
  have ok₀ : (empty g.size).Ok δ K dec := fun i hi => absurd hi (by simp [empty])
  have m₀ : Map K y.s.nd (empty g.size).nd (Array.replicate y.s.nd.size 0) := by
    intro i hi
    refine absurd ?_ hi
    simp only [look]; split <;> simp
  unfold forget at e
  dsimp only at e
  have a := copyAll_ok (δ := δ) (dec := dec) F y.s.nd true y.l _ _ m₀
  generalize copyAll (2 ^ K) F y.s.nd y.l (empty g.size) (Array.replicate y.s.nd.size 0) = x at a e
  obtain ⟨s₁, mp₁, o⟩ := x
  obtain ⟨n₁, m₁, a⟩ := a
  dsimp only at n₁ m₁ a
  cases o with
  | none => cases e
  | some l' =>
    dsimp only at e
    have b := copyAll_ok (δ := δ) (dec := dec) F y.s.nd false y.r _ _ m₁
    generalize copyAll (2 ^ K) F y.s.nd y.r s₁ mp₁ = x at b e
    obtain ⟨s₂, mp₂, o⟩ := x
    obtain ⟨n₂, m₂, b⟩ := b
    dsimp only at n₂ m₂ b
    cases o with
    | none => cases e
    | some r' =>
      cases e
      exact ⟨n₂.2 (n₁.2 ok₀), hc, L, R, (a _ rfl _ hL).ext n₂.1, b _ rfl _ hR, hs⟩

variable (δ K dec) in
/-- At most `f` moves, towards `N` steps. -/
def go (g : Cfg) (N k F : Nat) : Nat → Y → Nat
  | 0, y => y.n
  | f + 1, y =>
    if N ≤ y.n then y.n
    else if g.lim ≤ y.s.nd.size ∨ g.lim ≤ y.s.es.size then
      let n := y.n
      match forget g k F y with
      | none => n
      | some y => go g N k F f y
    else
      let n := y.n
      match visit δ K dec g k F y with
      | none => n
      | some y => go g N k F f y

theorem go_ok (g : Cfg) (N F : Nat) {q₀ : Q} (f : Nat) : ∀ {y : Y}, y.Ok δ K dec q₀ →
    ∃ c, steps δ (go δ K dec g N (2 ^ K) F f y) (blankCfg q₀) = some c := by
  have fin : ∀ {y : Y}, y.Ok δ K dec q₀ → ∃ c, steps δ y.n (blankCfg q₀) = some c := fun h => ⟨_, h.2.2.choose_spec.choose_spec.2.2⟩
  induction f with
  | zero => exact fin
  | succ f ih =>
    intro y h
    unfold go
    split
    · exact fin h
    · split
      · dsimp only
        split
        · exact fin h
        · next e => exact ih (forget_ok g F h e)
      · dsimp only
        split
        · exact fin h
        · next e => exact ih (visit_ok g F h e)

variable (δ K dec) in
/-- The number of steps from blank tape in state number `q` that the run accounts for, on the way to `N`. -/
def reach (g : Cfg) (q N F : Nat) : Nat := go δ K dec g N (2 ^ K) F F ⟨empty g.size, [], [], 2 * q, 0, 1 <<< 50⟩

/-- **Bounded run**, for any machine.  `F` bounds all loops; 10^12 is enough. -/
theorem run_ok (g : Cfg) (q N F : Nat) (hq : q < 8) (h : N ≤ reach δ K dec g q N F) : ∃ c, steps δ N (blankCfg (dec q)) = some c := by
  obtain ⟨c, hh⟩ := go_ok (δ := δ) (K := K) (dec := dec) g N F (q₀ := dec q) F (y := ⟨empty g.size, [], [], 2 * q, 0, 1 <<< 50⟩)
    ⟨fun i hi => absurd hi (by simp [empty]), by show 2 * q < 16; omega, blank, blank, .nil, .nil, by
      simp [left, edge, blankCfg]⟩
  rw [show go δ K dec g N (2 ^ K) F F ⟨empty g.size, [], [], 2 * q, 0, 1 <<< 50⟩ = N + (reach δ K dec g q N F - N) by
    unfold reach at *; omega] at hh
  exact steps_le δ hh

end TM.SharedTape
