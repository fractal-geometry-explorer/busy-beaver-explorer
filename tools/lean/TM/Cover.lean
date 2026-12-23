/-!
# A verified coverage checker

"These rules cover every configuration of this regular set" as one checked computation.  Configurations are finite
words over any alphabet `α` with decidable equality (cells, blocks, a head marker: the caller's encoding).  The
regular set and the left sides of the rules are regular expressions (`Rx`), or the simpler patterns of
`Item`s: a literal word, a word repeated any number of times, a gap of any length over listed symbols.  `PMatch p w`
unfolds to plain existentials (`∃ n v, w = pow u n ++ v ∧ …`), which is the shape rule theorems are stated in.

    theorem pat_cover (h : coversPat src rules fuel = true) {w} (hw : ∃ p ∈ src, PMatch p w) : ∃ p ∈ rules, PMatch p w

The check walks the set and the rules together.  A node is a state `q` of the set with a list `S` of expressions,
meaning: a word the set accepts from `q` matches one of `S`.  From a node, each symbol the set can read next leads
to the node of the next state with the partial derivatives (Antimirov) of `S`, and where the set may stop, some
expression of `S` must match the empty word.  `check` tests that a list of nodes is closed in this sense (a later
node may carry any sublist of the derivatives, so no normal form of expressions is needed for soundness);
`build` finds such a list by a worklist with fuel, and `covers` runs both, so `decide +kernel` proves a coverage
statement with no certificate file.  `check_sound` is the one induction over the word.

The set can be anything with finitely many labelled moves (`Src`): a regular expression (`rxSrc`, by its own
partial derivatives) or an automaton with numbered states (`nfaSrc`).

A failed check is no proof of anything; `uncovered` returns a word of the set that no rule matches, when there is
one within the fuel, to show what is missing.

Rules with two sides (`RItem`, `RMatch`) and the check that a rule takes one set into another (`closes`,
`closes_sound`, `cover_closes`) are in the last section.

Kernel only: nothing here uses `native_decide`.
-/

namespace TM.Cover

/-- Regular expressions.  `cls s` is one symbol out of the list `s` (so `cls []` matches nothing). -/
inductive Rx (α : Type) where
  | one : Rx α
  | cls : List α → Rx α
  | cat : Rx α → Rx α → Rx α
  | alt : Rx α → Rx α → Rx α
  | star : Rx α → Rx α
  deriving Repr

variable {α : Type}

/-- The words an expression matches. -/
inductive Matches : Rx α → List α → Prop
  | one : Matches .one []
  | cls {s : List α} {a : α} : a ∈ s → Matches (.cls s) [a]
  | cat {r s : Rx α} {u v : List α} : Matches r u → Matches s v → Matches (.cat r s) (u ++ v)
  | altL {r s : Rx α} {u : List α} : Matches r u → Matches (.alt r s) u
  | altR {r s : Rx α} {u : List α} : Matches s u → Matches (.alt r s) u
  | starNil {r : Rx α} : Matches (.star r) []
  | starCons {r : Rx α} {u v : List α} : Matches r u → Matches (.star r) v → Matches (.star r) (u ++ v)

/-- Does the expression match the empty word? -/
def Rx.nullable : Rx α → Bool
  | .one => true
  | .cls _ => false
  | .cat r s => r.nullable && s.nullable
  | .alt r s => r.nullable || s.nullable
  | .star _ => true

theorem nullable_sound : ∀ {r : Rx α}, r.nullable = true → Matches r []
  | .one, _ => .one
  | .cls _, h => by simp [Rx.nullable] at h
  | .cat r s, h => by
    simp only [Rx.nullable, Bool.and_eq_true] at h
    exact Matches.cat (u := []) (nullable_sound h.1) (nullable_sound h.2)
  | .alt r s, h => by
    simp only [Rx.nullable, Bool.or_eq_true] at h
    cases h with
    | inl h => exact .altL (nullable_sound h)
    | inr h => exact .altR (nullable_sound h)
  | .star _, _ => .starNil

theorem nullable_complete {r : Rx α} {w : List α} (h : Matches r w) : w = [] → r.nullable = true := by
  induction h with
  | one => intro _; rfl
  | cls _ => intro h; cases h
  | cat _ _ ih1 ih2 =>
    intro h
    have h' := List.append_eq_nil_iff.mp h
    simp [Rx.nullable, ih1 h'.1, ih2 h'.2]
  | altL _ ih => intro h; simp [Rx.nullable, ih h]
  | altR _ ih => intro h; simp [Rx.nullable, ih h]
  | starNil => intro _; rfl
  | starCons _ _ _ _ => intro _; rfl

/-- `cat`, dropping a leading `one`. -/
def Rx.mk : Rx α → Rx α → Rx α
  | .one, s => s
  | r, s => .cat r s

theorem mk_sound {r s : Rx α} {w : List α} (h : Matches (r.mk s) w) : Matches (.cat r s) w := by
  cases r with
  | one => exact Matches.cat (u := []) .one h
  | cls _ => exact h
  | cat _ _ => exact h
  | alt _ _ => exact h
  | star _ => exact h

theorem mk_complete {r s : Rx α} {u v : List α} (hr : Matches r u) (hs : Matches s v) :
    Matches (r.mk s) (u ++ v) := by
  cases r with
  | one => cases hr; exact hs
  | cls _ => exact .cat hr hs
  | cat _ _ => exact .cat hr hs
  | alt _ _ => exact .cat hr hs
  | star _ => exact .cat hr hs

section dec
variable [DecidableEq α]

/-- Partial derivatives: expressions that together match what `r` matches after a leading `a`. -/
def Rx.pd (a : α) : Rx α → List (Rx α)
  | .one => []
  | .cls s => if a ∈ s then [.one] else []
  | .cat r s => (r.pd a).map (fun r' => r'.mk s) ++ (if r.nullable then s.pd a else [])
  | .alt r s => r.pd a ++ s.pd a
  | .star r => (r.pd a).map (fun r' => r'.mk (.star r))

theorem pd_sound {a : α} : ∀ {r r' : Rx α} {v : List α}, r' ∈ r.pd a → Matches r' v → Matches r (a :: v)
  | .one, _, _, h, _ => by simp [Rx.pd] at h
  | .cls s, r', v, h, hm => by
    simp only [Rx.pd] at h
    split at h
    · rename_i ha
      cases List.mem_singleton.mp h
      cases hm
      exact .cls ha
    · cases h
  | .cat r s, r', v, h, hm => by
    simp only [Rx.pd, List.mem_append, List.mem_map] at h
    cases h with
    | inl h =>
      obtain ⟨r1, h1, rfl⟩ := h
      cases mk_sound hm with
      | cat hu hv => exact Matches.cat (pd_sound h1 hu) hv
    | inr h =>
      split at h
      · rename_i hn
        exact Matches.cat (u := []) (nullable_sound hn) (pd_sound h hm)
      · cases h
  | .alt r s, r', v, h, hm => by
    simp only [Rx.pd, List.mem_append] at h
    cases h with
    | inl h => exact .altL (pd_sound h hm)
    | inr h => exact .altR (pd_sound h hm)
  | .star r, r', v, h, hm => by
    simp only [Rx.pd, List.mem_map] at h
    obtain ⟨r1, h1, rfl⟩ := h
    cases mk_sound hm with
    | cat hu hv => exact Matches.starCons (pd_sound h1 hu) hv

theorem pd_complete {r : Rx α} {w : List α} (h : Matches r w) :
    ∀ {a : α} {v : List α}, w = a :: v → ∃ r', r' ∈ r.pd a ∧ Matches r' v := by
  induction h with
  | one => intro _ _ h; cases h
  | @cls s b hb =>
    intro a v h
    cases h
    exact ⟨.one, by simp [Rx.pd, hb], .one⟩
  | @cat r s u v' hr hs ih1 ih2 =>
    intro a v h
    cases u with
    | nil =>
      obtain ⟨r', h', hm⟩ := ih2 (by simpa using h)
      refine ⟨r', ?_, hm⟩
      simp only [Rx.pd, List.mem_append]
      right
      rw [nullable_complete hr rfl]
      exact h'
    | cons b u' =>
      cases h
      obtain ⟨r', h', hm⟩ := ih1 rfl
      refine ⟨r'.mk s, ?_, mk_complete hm hs⟩
      simp only [Rx.pd, List.mem_append, List.mem_map]
      exact Or.inl ⟨r', h', rfl⟩
  | altL _ ih =>
    intro a v h
    obtain ⟨r', h', hm⟩ := ih h
    exact ⟨r', by simp only [Rx.pd, List.mem_append]; exact Or.inl h', hm⟩
  | altR _ ih =>
    intro a v h
    obtain ⟨r', h', hm⟩ := ih h
    exact ⟨r', by simp only [Rx.pd, List.mem_append]; exact Or.inr h', hm⟩
  | starNil => intro _ _ h; cases h
  | @starCons r u v' hr hs ih1 ih2 =>
    intro a v h
    cases u with
    | nil => exact ih2 (by simpa using h)
    | cons b u' =>
      cases h
      obtain ⟨r', h', hm⟩ := ih1 rfl
      refine ⟨r'.mk (.star r), ?_, mk_complete hm hs⟩
      simp only [Rx.pd, List.mem_map]
      exact ⟨r', h', rfl⟩

/-- Equality test on expressions. -/
def Rx.beq : Rx α → Rx α → Bool
  | .one, .one => true
  | .cls s, .cls t => decide (s = t)
  | .cat r s, .cat r' s' => r.beq r' && s.beq s'
  | .alt r s, .alt r' s' => r.beq r' && s.beq s'
  | .star r, .star r' => r.beq r'
  | _, _ => false

theorem beq_sound : ∀ {r s : Rx α}, r.beq s = true → r = s
  | .one, .one, _ => rfl
  | .cls s, .cls t, h => by simp only [Rx.beq, decide_eq_true_eq] at h; rw [h]
  | .cat r s, .cat r' s', h => by
    simp only [Rx.beq, Bool.and_eq_true] at h; rw [beq_sound h.1, beq_sound h.2]
  | .alt r s, .alt r' s', h => by
    simp only [Rx.beq, Bool.and_eq_true] at h; rw [beq_sound h.1, beq_sound h.2]
  | .star r, .star r', h => by simp only [Rx.beq] at h; rw [beq_sound h]
  | .one, .cls _, h | .one, .cat _ _, h | .one, .alt _ _, h | .one, .star _, h
  | .cls _, .one, h | .cls _, .cat _ _, h | .cls _, .alt _ _, h | .cls _, .star _, h
  | .cat _ _, .one, h | .cat _ _, .cls _, h | .cat _ _, .alt _ _, h | .cat _ _, .star _, h
  | .alt _ _, .one, h | .alt _ _, .cls _, h | .alt _ _, .cat _ _, h | .alt _ _, .star _, h
  | .star _, .one, h | .star _, .cls _, h | .star _, .cat _ _, h | .star _, .alt _ _, h => by
    simp [Rx.beq] at h

/-- Is `x` in the list? -/
def memB (x : Rx α) (P : List (Rx α)) : Bool := P.any (fun y => x.beq y)

theorem memB_sound {x : Rx α} {P : List (Rx α)} (h : memB x P = true) : x ∈ P := by
  simp only [memB, List.any_eq_true] at h
  obtain ⟨y, hy, he⟩ := h
  rw [beq_sound he]; exact hy

/-- Is every member of `S` in `P`? -/
def subB (S P : List (Rx α)) : Bool := S.all (fun x => memB x P)

theorem subB_sound {S P : List (Rx α)} (h : subB S P = true) {x : Rx α} (hx : x ∈ S) : x ∈ P :=
  memB_sound (List.all_eq_true.mp h x hx)

/-- The list without repeats (first occurrences kept). -/
def dedup : List (Rx α) → List (Rx α) → List (Rx α)
  | [], acc => acc.reverse
  | x :: xs, acc => if memB x acc then dedup xs acc else dedup xs (x :: acc)

/-- All partial derivatives of a list of expressions. -/
def pdAll (a : α) (S : List (Rx α)) : List (Rx α) := S.flatMap (fun r => r.pd a)

theorem pdAll_sound {a : α} {S : List (Rx α)} {r' : Rx α} {v : List α} (h : r' ∈ pdAll a S)
    (hm : Matches r' v) : ∃ r, r ∈ S ∧ Matches r (a :: v) := by
  simp only [pdAll, List.mem_flatMap] at h
  obtain ⟨r, hr, h'⟩ := h
  exact ⟨r, hr, pd_sound h' hm⟩

/-! ## The regular set -/

/-- A set of words given by states with finitely many labelled moves.  `acc q w`: the set accepts `w` from `q`.
`fin` and `out` may over-approximate (`fin_of`, `out_of` are the only laws), so the check is sound for any source
that can be walked symbol by symbol. -/
structure Src (α : Type) (σ : Type) where
  acc : σ → List α → Prop
  fin : σ → Bool
  out : σ → List (α × σ)
  eq : σ → σ → Bool
  eq_sound : ∀ {p q : σ}, eq p q = true → p = q
  fin_of : ∀ {q : σ}, acc q [] → fin q = true
  out_of : ∀ {q : σ} {a : α} {v : List α}, acc q (a :: v) → ∃ q', (a, q') ∈ out q ∧ acc q' v

variable {σ : Type}

/-- A node: a state of the set and the expressions still in play. -/
abbrev Node (α σ : Type) := σ × List (Rx α)

/-- `c` stands in for the node `(q, P)`: same state, and its expressions are among `P`. -/
def Src.fits (M : Src α σ) (q : σ) (P : List (Rx α)) (c : Node α σ) : Bool := M.eq c.1 q && subB c.2 P

/-- One node is fine: where the set may stop an expression matches the empty word, and every move leads to a
node of the list. -/
def Src.okNode (M : Src α σ) (C : List (Node α σ)) (p : Node α σ) : Bool :=
  (!M.fin p.1 || p.2.any Rx.nullable) &&
  (M.out p.1).all (fun e => C.any (M.fits e.2 (pdAll e.1 p.2)))

/-- The list of nodes is closed and holds the start. -/
def Src.check (M : Src α σ) (C : List (Node α σ)) (q0 : σ) (rs : List (Rx α)) : Bool :=
  C.any (M.fits q0 rs) && C.all (M.okNode C)

theorem Src.node_sound (M : Src α σ) {C : List (Node α σ)} (hC : C.all (M.okNode C) = true) :
    ∀ (w : List α) (p : Node α σ), p ∈ C → M.acc p.1 w → ∃ r, r ∈ p.2 ∧ Matches r w
  | [], p, hp, hw => by
    have h := List.all_eq_true.mp hC p hp
    simp only [Src.okNode, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    cases h.1 with
    | inl hf => rw [M.fin_of hw] at hf; cases hf
    | inr hn =>
      obtain ⟨r, hr, hn⟩ := List.any_eq_true.mp hn
      exact ⟨r, hr, nullable_sound hn⟩
  | a :: v, p, hp, hw => by
    have h := List.all_eq_true.mp hC p hp
    simp only [Src.okNode, Bool.and_eq_true] at h
    obtain ⟨q', he, hv⟩ := M.out_of hw
    obtain ⟨c, hc, hf⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2 _ he)
    simp only [Src.fits, Bool.and_eq_true] at hf
    have hq : c.1 = q' := M.eq_sound hf.1
    obtain ⟨r', hr', hm⟩ := M.node_sound hC v c hc (by rw [hq]; exact hv)
    exact pdAll_sound (subB_sound hf.2 hr') hm

/-- **Soundness of the check.**  Every word the set accepts from `q0` matches one of `rs`. -/
theorem Src.check_sound (M : Src α σ) {C : List (Node α σ)} {q0 : σ} {rs : List (Rx α)}
    (h : M.check C q0 rs = true) {w : List α} (hw : M.acc q0 w) : ∃ r, r ∈ rs ∧ Matches r w := by
  simp only [Src.check, Bool.and_eq_true] at h
  obtain ⟨c, hc, hf⟩ := List.any_eq_true.mp h.1
  simp only [Src.fits, Bool.and_eq_true] at hf
  obtain ⟨r, hr, hm⟩ := M.node_sound h.2 w c hc (by rw [M.eq_sound hf.1]; exact hw)
  exact ⟨r, subB_sound hf.2 hr, hm⟩

/-- Find a closed list of nodes by a worklist.  Nothing is proved about it: `check` tests the result. -/
def Src.build (M : Src α σ) : Nat → List (Node α σ) → List (Node α σ) → List (Node α σ)
  | 0, _, C => C
  | _, [], C => C
  | fuel + 1, p :: todo, C =>
    if C.any (M.fits p.1 p.2) then M.build fuel todo C
    else M.build fuel ((M.out p.1).map (fun e => (e.2, dedup (pdAll e.1 p.2) [])) ++ todo) (p :: C)

/-- Build a list of nodes and check it. -/
def Src.covers (M : Src α σ) (q0 : σ) (rs : List (Rx α)) (fuel : Nat) : Bool :=
  M.check (M.build fuel [(q0, rs)] []) q0 rs

theorem Src.covers_sound (M : Src α σ) {q0 : σ} {rs : List (Rx α)} {fuel : Nat}
    (h : M.covers q0 rs fuel = true) {w : List α} (hw : M.acc q0 w) : ∃ r, r ∈ rs ∧ Matches r w :=
  M.check_sound h hw

/-- A word of the set that no expression matches, found breadth first: for looking at a failed check.
(Exact when `fin` and `out` are exact, as for `rxSrc` and `nfaSrc`.) -/
def Src.uncovered (M : Src α σ) : Nat → List (List α × Node α σ) → List (Node α σ) → Option (List α)
  | 0, _, _ => none
  | _, [], _ => none
  | fuel + 1, (w, p) :: todo, C =>
    if M.fin p.1 && !p.2.any Rx.nullable then some w.reverse
    else if C.any (M.fits p.1 p.2) then M.uncovered fuel todo C
    else M.uncovered fuel
      (todo ++ (M.out p.1).map (fun e => (e.1 :: w, (e.2, dedup (pdAll e.1 p.2) [])))) (p :: C)

/-! ## A regular expression as the set -/

/-- The symbols of an expression. -/
def Rx.syms : Rx α → List α
  | .one => []
  | .cls s => s
  | .cat r s => r.syms ++ s.syms
  | .alt r s => r.syms ++ s.syms
  | .star r => r.syms

omit [DecidableEq α] in
theorem mem_syms {r : Rx α} {w : List α} (h : Matches r w) : ∀ c, c ∈ w → c ∈ r.syms := by
  induction h with
  | one => intro c hc; cases hc
  | cls ha => intro c hc; cases List.mem_singleton.mp hc; exact ha
  | cat _ _ ih1 ih2 =>
    intro c hc
    simp only [Rx.syms, List.mem_append]
    cases List.mem_append.mp hc with
    | inl h => exact Or.inl (ih1 c h)
    | inr h => exact Or.inr (ih2 c h)
  | altL _ ih => intro c hc; simp only [Rx.syms, List.mem_append]; exact Or.inl (ih c hc)
  | altR _ ih => intro c hc; simp only [Rx.syms, List.mem_append]; exact Or.inr (ih c hc)
  | starNil => intro c hc; cases hc
  | starCons _ _ ih1 ih2 =>
    intro c hc
    cases List.mem_append.mp hc with
    | inl h => exact ih1 c h
    | inr h => exact ih2 c h

/-- The moves of an expression: each of its symbols, to each partial derivative. -/
def Rx.moves (r : Rx α) : List (α × Rx α) :=
  r.syms.eraseDups.flatMap (fun a => (dedup (r.pd a) []).map (fun r' => (a, r')))

theorem mem_dedup_aux : ∀ (xs acc : List (Rx α)) (x : Rx α), x ∈ xs ∨ x ∈ acc → x ∈ dedup xs acc
  | [], acc, x, h => by
    cases h with
    | inl h => cases h
    | inr h => simpa [dedup] using h
  | y :: xs, acc, x, h => by
    simp only [dedup]
    split
    · rename_i hy
      refine mem_dedup_aux xs acc x ?_
      cases h with
      | inl h =>
        cases List.mem_cons.mp h with
        | inl h => rw [h]; exact Or.inr (memB_sound hy)
        | inr h => exact Or.inl h
      | inr h => exact Or.inr h
    · refine mem_dedup_aux xs (y :: acc) x ?_
      cases h with
      | inl h =>
        cases List.mem_cons.mp h with
        | inl h => rw [h]; exact Or.inr List.mem_cons_self
        | inr h => exact Or.inl h
      | inr h => exact Or.inr (List.mem_cons_of_mem _ h)

/-- An expression as the set: the states are expressions, the moves partial derivatives. -/
def rxSrc : Src α (Rx α) where
  acc := Matches
  fin := Rx.nullable
  out := Rx.moves
  eq := Rx.beq
  eq_sound := beq_sound
  fin_of := fun h => nullable_complete h rfl
  out_of := by
    intro q a v h
    obtain ⟨r', h', hm⟩ := pd_complete h rfl
    refine ⟨r', ?_, hm⟩
    simp only [Rx.moves, List.mem_flatMap, List.mem_map]
    exact ⟨a, List.mem_eraseDups.mpr (mem_syms h a List.mem_cons_self), r',
      mem_dedup_aux _ _ _ (Or.inl h'), rfl⟩

/-- Every word matching `l` matches one of `rs` (checked with the given fuel). -/
def coversRx (l : Rx α) (rs : List (Rx α)) (fuel : Nat) : Bool := rxSrc.covers l rs fuel

theorem rx_cover {l : Rx α} {rs : List (Rx α)} {fuel : Nat} (h : coversRx l rs fuel = true) {w : List α}
    (hw : Matches l w) : ∃ r, r ∈ rs ∧ Matches r w :=
  rxSrc.covers_sound h hw

/-! ## An automaton as the set -/

/-- A finite automaton on words: edges `(q, a, q')` and accepting states. -/
structure NFA (α : Type) where
  edges : List (Nat × α × Nat)
  acc : List Nat

/-- The words the automaton accepts from a state. -/
inductive NFA.Acc (A : NFA α) : Nat → List α → Prop
  | nil {q : Nat} : q ∈ A.acc → A.Acc q []
  | cons {q q' : Nat} {a : α} {v : List α} : (q, a, q') ∈ A.edges → A.Acc q' v → A.Acc q (a :: v)

/-- An automaton as the set. -/
def nfaSrc (A : NFA α) : Src α Nat where
  acc := A.Acc
  fin := fun q => decide (q ∈ A.acc)
  out := fun q => (A.edges.filter (fun e => e.1 == q)).map (fun e => e.2)
  eq := Nat.beq
  eq_sound := Nat.eq_of_beq_eq_true
  fin_of := by
    intro q h
    cases h with
    | nil hq => exact decide_eq_true hq
  out_of := by
    intro q a v h
    cases h with
    | @cons _ q' _ _ he hv =>
      refine ⟨q', ?_, hv⟩
      simp only [List.mem_map, List.mem_filter, beq_iff_eq]
      exact ⟨_, ⟨he, rfl⟩, rfl⟩

/-- Every word the automaton accepts from `q0` matches one of `rs` (checked with the given fuel). -/
def coversNFA (A : NFA α) (q0 : Nat) (rs : List (Rx α)) (fuel : Nat) : Bool := (nfaSrc A).covers q0 rs fuel

theorem nfa_cover {A : NFA α} {q0 : Nat} {rs : List (Rx α)} {fuel : Nat} (h : coversNFA A q0 rs fuel = true)
    {w : List α} (hw : A.Acc q0 w) : ∃ r, r ∈ rs ∧ Matches r w :=
  (nfaSrc A).covers_sound h hw

end dec

/-! ## Patterns -/

/-- A word repeated. -/
def pow (u : List α) : Nat → List α
  | 0 => []
  | n + 1 => u ++ pow u n

/-- The pieces of a pattern: a literal word, a word repeated any number of times (0 included), any word over the
listed symbols. -/
inductive Item (α : Type) where
  | lit : List α → Item α
  | rep : List α → Item α
  | gap : List α → Item α
  deriving Repr

/-- A pattern is a list of pieces; a word matches if it splits into matching parts, in order. -/
def PMatch : List (Item α) → List α → Prop
  | [], w => w = []
  | .lit u :: p, w => ∃ v, w = u ++ v ∧ PMatch p v
  | .rep u :: p, w => ∃ n v, w = pow u n ++ v ∧ PMatch p v
  | .gap s :: p, w => ∃ x v, w = x ++ v ∧ (∀ c, c ∈ x → c ∈ s) ∧ PMatch p v

/-- The expression of a literal word. -/
def Rx.word : List α → Rx α
  | [] => .one
  | a :: u => .cat (.cls [a]) (Rx.word u)

theorem word_sound : ∀ {u w : List α}, Matches (Rx.word u) w → w = u
  | [], _, h => by cases h; rfl
  | a :: u, _, h => by
    cases h with
    | cat h1 h2 =>
      cases h1 with
      | cls ha => cases List.mem_singleton.mp ha; rw [word_sound h2]; rfl

theorem word_complete : ∀ (u : List α), Matches (Rx.word u) u
  | [] => .one
  | a :: u => Matches.cat (u := [a]) (.cls List.mem_cons_self) (word_complete u)

theorem star_word_sound {u w : List α} {R : Rx α} (h : Matches R w) : R = .star (Rx.word u) → ∃ n, w = pow u n := by
  induction h with
  | one => intro h; cases h
  | cls _ => intro h; cases h
  | cat _ _ _ _ => intro h; cases h
  | altL _ _ => intro h; cases h
  | altR _ _ => intro h; cases h
  | starNil => intro _; exact ⟨0, rfl⟩
  | starCons h1 _ _ ih2 =>
    intro h
    cases h
    obtain ⟨n, hn⟩ := ih2 rfl
    exact ⟨n + 1, by rw [word_sound h1, hn]; rfl⟩

theorem star_word_complete (u : List α) : ∀ n, Matches (.star (Rx.word u)) (pow u n)
  | 0 => .starNil
  | n + 1 => .starCons (word_complete u) (star_word_complete u n)

theorem star_cls_sound {s w : List α} {R : Rx α} (h : Matches R w) : R = .star (.cls s) → ∀ c, c ∈ w → c ∈ s := by
  induction h with
  | one => intro h; cases h
  | cls _ => intro h; cases h
  | cat _ _ _ _ => intro h; cases h
  | altL _ _ => intro h; cases h
  | altR _ _ => intro h; cases h
  | starNil => intro _ c hc; cases hc
  | starCons h1 _ _ ih2 =>
    intro h c hc
    cases h
    cases List.mem_append.mp hc with
    | inl hc =>
      cases h1 with
      | cls ha => cases List.mem_singleton.mp hc; exact ha
    | inr hc => exact ih2 rfl c hc

theorem star_cls_complete {s : List α} : ∀ (x : List α), (∀ c, c ∈ x → c ∈ s) → Matches (.star (.cls s)) x
  | [], _ => .starNil
  | a :: x, h =>
    Matches.starCons (u := [a]) (.cls (h a List.mem_cons_self))
      (star_cls_complete x (fun c hc => h c (List.mem_cons_of_mem _ hc)))

/-- The expression of one piece. -/
def Item.rx : Item α → Rx α
  | .lit u => Rx.word u
  | .rep u => .star (Rx.word u)
  | .gap s => .star (.cls s)

/-- The expression of a pattern. -/
def toRx : List (Item α) → Rx α
  | [] => .one
  | i :: p => .cat i.rx (toRx p)

theorem toRx_sound : ∀ {p : List (Item α)} {w : List α}, Matches (toRx p) w → PMatch p w
  | [], _, h => by cases h; rfl
  | .lit u :: p, _, h => by
    cases h with
    | cat h1 h2 => exact ⟨_, by rw [word_sound h1], toRx_sound h2⟩
  | .rep u :: p, _, h => by
    cases h with
    | cat h1 h2 =>
      obtain ⟨n, hn⟩ := star_word_sound h1 rfl
      exact ⟨n, _, by rw [hn], toRx_sound h2⟩
  | .gap s :: p, _, h => by
    cases h with
    | cat h1 h2 => exact ⟨_, _, rfl, star_cls_sound h1 rfl, toRx_sound h2⟩

theorem toRx_complete : ∀ {p : List (Item α)} {w : List α}, PMatch p w → Matches (toRx p) w
  | [], _, h => by cases h; exact .one
  | .lit u :: p, _, h => by
    obtain ⟨v, rfl, hv⟩ := h
    exact .cat (word_complete u) (toRx_complete hv)
  | .rep u :: p, _, h => by
    obtain ⟨n, v, rfl, hv⟩ := h
    exact .cat (star_word_complete u n) (toRx_complete hv)
  | .gap s :: p, _, h => by
    obtain ⟨x, v, rfl, hx, hv⟩ := h
    exact .cat (star_cls_complete x hx) (toRx_complete hv)

/-- The union of a list of expressions. -/
def Rx.any : List (Rx α) → Rx α
  | [] => .cls []
  | r :: rs => .alt r (Rx.any rs)

theorem any_complete : ∀ {rs : List (Rx α)} {r : Rx α} {w : List α}, r ∈ rs → Matches r w → Matches (Rx.any rs) w
  | r' :: rs, r, _, hr, hm => by
    cases List.mem_cons.mp hr with
    | inl h => cases h; exact .altL hm
    | inr h => exact .altR (any_complete h hm)

/-- Every word of one of the patterns `src` matches one of the patterns `rules` (checked with the given fuel). -/
def coversPat [DecidableEq α] (src rules : List (List (Item α))) (fuel : Nat) : Bool :=
  coversRx (Rx.any (src.map toRx)) (rules.map toRx) fuel

/-- **Coverage for patterns.**  If the check succeeds, every word of the set matches a rule's pattern. -/
theorem pat_cover [DecidableEq α] {src rules : List (List (Item α))} {fuel : Nat}
    (h : coversPat src rules fuel = true) {w : List α} (hw : ∃ p, p ∈ src ∧ PMatch p w) :
    ∃ p, p ∈ rules ∧ PMatch p w := by
  obtain ⟨p, hp, hm⟩ := hw
  obtain ⟨r, hr, hm'⟩ := rx_cover h (any_complete (List.mem_map_of_mem hp) (toRx_complete hm))
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hr
  exact ⟨p', hp', toRx_sound hm'⟩

/-- Coverage of an expression's words by patterns. -/
theorem rx_pat_cover [DecidableEq α] {l : Rx α} {rules : List (List (Item α))} {fuel : Nat}
    (h : coversRx l (rules.map toRx) fuel = true) {w : List α} (hw : Matches l w) :
    ∃ p, p ∈ rules ∧ PMatch p w := by
  obtain ⟨r, hr, hm'⟩ := rx_cover h hw
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hr
  exact ⟨p', hp', toRx_sound hm'⟩

/-- Coverage of an automaton's words by patterns. -/
theorem nfa_pat_cover [DecidableEq α] {A : NFA α} {q0 : Nat} {rules : List (List (Item α))} {fuel : Nat}
    (h : coversNFA A q0 (rules.map toRx) fuel = true) {w : List α} (hw : A.Acc q0 w) :
    ∃ p, p ∈ rules ∧ PMatch p w := by
  obtain ⟨r, hr, hm'⟩ := nfa_cover h hw
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hr
  exact ⟨p', hp', toRx_sound hm'⟩

/-- A word of the patterns `src` that no pattern of `rules` matches, if one is found within the fuel. -/
def uncoveredPat [DecidableEq α] (src rules : List (List (Item α))) (fuel : Nat) : Option (List α) :=
  rxSrc.uncovered fuel [([], (Rx.any (src.map toRx), rules.map toRx))] []

/-! ## Closure: a rule's result is in a set again

A rule with both sides: pieces in the same order, a literal word becoming a literal word, a repeated word a
repeated word with the same exponent, a gap staying as it is.  `RMatch p w w'` says `w` is an instance of the left
side and `w'` the same instance of the right side.  `closedR fuel p [l] [l']` checks that whenever the left
instance matches `l`, the right instance matches `l'` (`closes_sound`).  The check carries a pair `(A, B)` of
lists of expressions along the pieces: what is left of `w` matches one of `A` (all partial derivatives, so nothing
is lost), and it is enough that what is left of `w'` matches one of `B`.  A repeated word or a gap needs the
pairs for every exponent or gap word; `grow` collects them, and the check tests that the collection is closed
(a pair is covered by one with a larger `A` and a smaller `B`). -/

section closure
variable [DecidableEq α]

theorem dedup_sub : ∀ (xs acc : List (Rx α)) (x : Rx α), x ∈ dedup xs acc → x ∈ xs ∨ x ∈ acc
  | [], acc, x, h => by simp only [dedup, List.mem_reverse] at h; exact Or.inr h
  | y :: xs, acc, x, h => by
    simp only [dedup] at h
    split at h
    · cases dedup_sub xs acc x h with
      | inl h => exact Or.inl (List.mem_cons_of_mem _ h)
      | inr h => exact Or.inr h
    · cases dedup_sub xs (y :: acc) x h with
      | inl h => exact Or.inl (List.mem_cons_of_mem _ h)
      | inr h =>
        cases List.mem_cons.mp h with
        | inl h => rw [h]; exact Or.inl List.mem_cons_self
        | inr h => exact Or.inr h

/-- All partial derivatives of a list by one symbol, without repeats. -/
def stepS (c : α) (A : List (Rx α)) : List (Rx α) := dedup (pdAll c A) []

theorem stepS_complete {c : α} {A : List (Rx α)} {v : List α} (h : ∃ a, a ∈ A ∧ Matches a (c :: v)) :
    ∃ a, a ∈ stepS c A ∧ Matches a v := by
  obtain ⟨a, ha, hm⟩ := h
  obtain ⟨a', ha', hm'⟩ := pd_complete hm rfl
  exact ⟨a', mem_dedup_aux _ _ _ (Or.inl (List.mem_flatMap.mpr ⟨a, ha, ha'⟩)), hm'⟩

theorem stepS_sound {c : α} {B : List (Rx α)} {v : List α} (h : ∃ b, b ∈ stepS c B ∧ Matches b v) :
    ∃ b, b ∈ B ∧ Matches b (c :: v) := by
  obtain ⟨b, hb, hm⟩ := h
  cases dedup_sub _ _ _ hb with
  | inl hb => exact pdAll_sound hb hm
  | inr hb => cases hb

/-- Derivatives by a word. -/
def dW : List α → List (Rx α) → List (Rx α)
  | [], A => A
  | c :: u, A => dW u (stepS c A)

theorem dW_complete : ∀ (u : List α) {A : List (Rx α)} {v : List α}, (∃ a, a ∈ A ∧ Matches a (u ++ v)) →
    ∃ a, a ∈ dW u A ∧ Matches a v
  | [], _, _, h => h
  | _ :: u, _, _, h => dW_complete u (stepS_complete h)

theorem dW_sound : ∀ (u : List α) {B : List (Rx α)} {v : List α}, (∃ b, b ∈ dW u B ∧ Matches b v) →
    ∃ b, b ∈ B ∧ Matches b (u ++ v)
  | [], _, _, h => h
  | _ :: u, _, _, h => stepS_sound (dW_sound u h)

/-- The pieces of a two-sided rule. -/
inductive RItem (α : Type) where
  | lit : List α → List α → RItem α
  | rep : List α → List α → RItem α
  | gap : List α → RItem α
  deriving Repr

/-- `w` is an instance of the left side and `w'` the same instance of the right side. -/
def RMatch : List (RItem α) → List α → List α → Prop
  | [], w, w' => w = [] ∧ w' = []
  | .lit u u' :: p, w, w' => ∃ v v', w = u ++ v ∧ w' = u' ++ v' ∧ RMatch p v v'
  | .rep u u' :: p, w, w' => ∃ n v v', w = pow u n ++ v ∧ w' = pow u' n ++ v' ∧ RMatch p v v'
  | .gap s :: p, w, w' => ∃ x v v', w = x ++ v ∧ w' = x ++ v' ∧ (∀ c, c ∈ x → c ∈ s) ∧ RMatch p v v'

/-- The left side as a pattern. -/
def lhsOf : List (RItem α) → List (Item α)
  | [] => []
  | .lit u _ :: p => .lit u :: lhsOf p
  | .rep u _ :: p => .rep u :: lhsOf p
  | .gap s :: p => .gap s :: lhsOf p

omit [DecidableEq α] in
/-- A word matching the left side has its right-side instance. -/
theorem exists_rmatch : ∀ {p : List (RItem α)} {w : List α}, PMatch (lhsOf p) w → ∃ w', RMatch p w w'
  | [], _, h => ⟨[], h, rfl⟩
  | .lit u u' :: p, _, h => by
    obtain ⟨v, rfl, hv⟩ := h
    obtain ⟨v', hv'⟩ := exists_rmatch hv
    exact ⟨u' ++ v', v, v', rfl, rfl, hv'⟩
  | .rep u u' :: p, _, h => by
    obtain ⟨n, v, rfl, hv⟩ := h
    obtain ⟨v', hv'⟩ := exists_rmatch hv
    exact ⟨pow u' n ++ v', n, v, v', rfl, rfl, hv'⟩
  | .gap s :: p, _, h => by
    obtain ⟨x, v, rfl, hx, hv⟩ := h
    obtain ⟨v', hv'⟩ := exists_rmatch hv
    exact ⟨x ++ v', x, v, v', rfl, rfl, hx, hv'⟩

/-- A pair `(A, B)`: the rest of the left word matches one of `A`; the rest of the right word should match one
of `B`. -/
abbrev Pair (α : Type) := List (Rx α) × List (Rx α)

/-- `q` asks no more than `q'`: fewer left expressions, more right ones. -/
def subP (q q' : Pair α) : Bool := subB q.1 q'.1 && subB q'.2 q.2

/-- Collect the pairs reachable by `next` (a worklist; nothing is proved about it). -/
def grow (next : Pair α → List (Pair α)) : Nat → List (Pair α) → List (Pair α) → List (Pair α)
  | 0, _, I => I
  | _, [], I => I
  | fuel + 1, q :: todo, I =>
    if I.any (subP q) then grow next fuel todo I else grow next fuel (next q ++ todo) (q :: I)

/-- The collection of pairs from `q`, tested: it holds `q`, is closed under `next`, and `ok` holds on it. -/
def inv (fuel : Nat) (next : Pair α → List (Pair α)) (ok : Pair α → Bool) (q : Pair α) : Bool :=
  let I := grow next fuel [q] []
  I.any (subP q) && I.all (fun r => (next r).all (fun r' => I.any (subP r'))) && I.all ok

/-- The check for one rule, from the pair `(A, B)`. -/
def closedR (fuel : Nat) : List (RItem α) → List (Rx α) → List (Rx α) → Bool
  | [], A, B => !A.any Rx.nullable || B.any Rx.nullable
  | .lit u u' :: p, A, B => closedR fuel p (dW u A) (dW u' B)
  | .rep u u' :: p, A, B =>
    inv fuel (fun q => [(dW u q.1, dW u' q.2)]) (fun q => closedR fuel p q.1 q.2) (A, B)
  | .gap s :: p, A, B =>
    inv fuel (fun q => s.map (fun c => (stepS c q.1, stepS c q.2))) (fun q => closedR fuel p q.1 q.2) (A, B)

/-- What a pair promises for the rest `p` of a rule. -/
def Good (p : List (RItem α)) (A B : List (Rx α)) : Prop :=
  ∀ w w', RMatch p w w' → (∃ a, a ∈ A ∧ Matches a w) → ∃ b, b ∈ B ∧ Matches b w'

theorem closedR_sound (fuel : Nat) : ∀ (p : List (RItem α)) (A B : List (Rx α)),
    closedR fuel p A B = true → Good p A B
  | [], A, B, h => by
    intro w w' hm ha
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨a, ha, hma⟩ := ha
    simp only [closedR, Bool.or_eq_true, Bool.not_eq_true'] at h
    cases h with
    | inl h =>
      have : A.any Rx.nullable = true := List.any_eq_true.mpr ⟨a, ha, nullable_complete hma rfl⟩
      rw [this] at h; cases h
    | inr h =>
      obtain ⟨b, hb, hn⟩ := List.any_eq_true.mp h
      exact ⟨b, hb, nullable_sound hn⟩
  | .lit u u' :: p, A, B, h => by
    intro w w' hm ha
    obtain ⟨v, v', rfl, rfl, hv⟩ := hm
    exact dW_sound u' (closedR_sound fuel p _ _ h v v' hv (dW_complete u ha))
  | .rep u u' :: p, A, B, h => by
    simp only [closedR, inv, Bool.and_eq_true] at h
    obtain ⟨⟨h0, hstep⟩, hok⟩ := h
    generalize grow _ fuel [(A, B)] [] = I at h0 hstep hok
    have key : ∀ (n : Nat) (q : Pair α), q ∈ I → ∀ v v', RMatch p v v' →
        (∃ a, a ∈ q.1 ∧ Matches a (pow u n ++ v)) → ∃ b, b ∈ q.2 ∧ Matches b (pow u' n ++ v') := by
      intro n
      induction n with
      | zero =>
        intro q hq v v' hv ha
        exact closedR_sound fuel p _ _ (List.all_eq_true.mp hok q hq) v v' hv ha
      | succ n ih =>
        intro q hq v v' hv ha
        have ha' := dW_complete u (A := q.1) (v := pow u n ++ v) (by simpa [pow, List.append_assoc] using ha)
        have hs := List.all_eq_true.mp (List.all_eq_true.mp hstep q hq) (dW u q.1, dW u' q.2) (by simp)
        obtain ⟨q2, hq2, hsub⟩ := List.any_eq_true.mp hs
        simp only [subP, Bool.and_eq_true] at hsub
        obtain ⟨a, ha2, hma⟩ := ha'
        obtain ⟨b, hb, hmb⟩ := ih q2 hq2 v v' hv ⟨a, subB_sound hsub.1 ha2, hma⟩
        have := dW_sound u' (B := q.2) ⟨b, subB_sound hsub.2 hb, hmb⟩
        simpa [pow, List.append_assoc] using this
    intro w w' hm ha
    obtain ⟨n, v, v', rfl, rfl, hv⟩ := hm
    obtain ⟨q, hq, hsub⟩ := List.any_eq_true.mp h0
    simp only [subP, Bool.and_eq_true] at hsub
    obtain ⟨a, ha, hma⟩ := ha
    obtain ⟨b, hb, hmb⟩ := key n q hq v v' hv ⟨a, subB_sound hsub.1 ha, hma⟩
    exact ⟨b, subB_sound hsub.2 hb, hmb⟩
  | .gap s :: p, A, B, h => by
    simp only [closedR, inv, Bool.and_eq_true] at h
    obtain ⟨⟨h0, hstep⟩, hok⟩ := h
    generalize grow _ fuel [(A, B)] [] = I at h0 hstep hok
    have key : ∀ (x : List α), (∀ c, c ∈ x → c ∈ s) → ∀ (q : Pair α), q ∈ I → ∀ v v', RMatch p v v' →
        (∃ a, a ∈ q.1 ∧ Matches a (x ++ v)) → ∃ b, b ∈ q.2 ∧ Matches b (x ++ v') := by
      intro x
      induction x with
      | nil =>
        intro _ q hq v v' hv ha
        exact closedR_sound fuel p _ _ (List.all_eq_true.mp hok q hq) v v' hv ha
      | cons c x ih =>
        intro hx q hq v v' hv ha
        have hc : c ∈ s := hx c List.mem_cons_self
        have ha' := stepS_complete (A := q.1) (v := x ++ v) (by simpa using ha)
        have hs := List.all_eq_true.mp (List.all_eq_true.mp hstep q hq) (stepS c q.1, stepS c q.2)
          (List.mem_map.mpr ⟨c, hc, rfl⟩)
        obtain ⟨q2, hq2, hsub⟩ := List.any_eq_true.mp hs
        simp only [subP, Bool.and_eq_true] at hsub
        obtain ⟨a, ha2, hma⟩ := ha'
        obtain ⟨b, hb, hmb⟩ := ih (fun d hd => hx d (List.mem_cons_of_mem _ hd)) q2 hq2 v v' hv
          ⟨a, subB_sound hsub.1 ha2, hma⟩
        have := stepS_sound (B := q.2) ⟨b, subB_sound hsub.2 hb, hmb⟩
        simpa using this
    intro w w' hm ha
    obtain ⟨x, v, v', rfl, rfl, hx, hv⟩ := hm
    obtain ⟨q, hq, hsub⟩ := List.any_eq_true.mp h0
    simp only [subP, Bool.and_eq_true] at hsub
    obtain ⟨a, ha, hma⟩ := ha
    obtain ⟨b, hb, hmb⟩ := key x hx q hq v v' hv ⟨a, subB_sound hsub.1 ha, hma⟩
    exact ⟨b, subB_sound hsub.2 hb, hmb⟩

/-- The rule `p` takes words of `l` to words of `l'` (checked with the given fuel). -/
def closes (l l' : Rx α) (p : List (RItem α)) (fuel : Nat) : Bool := closedR fuel p [l] [l']

/-- **Closure.**  If the check succeeds, a left instance in `l` has its right instance in `l'`. -/
theorem closes_sound {l l' : Rx α} {p : List (RItem α)} {fuel : Nat} (h : closes l l' p fuel = true)
    {w w' : List α} (hm : RMatch p w w') (hw : Matches l w) : Matches l' w' := by
  obtain ⟨b, hb, hmb⟩ := closedR_sound fuel p _ _ h w w' hm ⟨l, List.mem_cons_self, hw⟩
  cases List.mem_singleton.mp hb
  exact hmb

/-- **Coverage and closure together.**  Every word of `l` is the left instance of one of the rules, and the
right instance is in `l'`. -/
theorem cover_closes {l l' : Rx α} {rules : List (List (RItem α))} {fuel fuel' : Nat}
    (hc : coversRx l ((rules.map lhsOf).map toRx) fuel = true)
    (hr : rules.all (fun p => closes l l' p fuel') = true) {w : List α} (hw : Matches l w) :
    ∃ p w', p ∈ rules ∧ RMatch p w w' ∧ Matches l' w' := by
  obtain ⟨p0, hp0, hm⟩ := rx_pat_cover hc hw
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp0
  obtain ⟨w', hw'⟩ := exists_rmatch hm
  exact ⟨p, w', hp, hw', closes_sound (List.all_eq_true.mp hr p hp) hw' hw⟩

end closure

end TM.Cover
