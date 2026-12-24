import Mirror

/-! # What can come back from a tape about which nothing, or only its first cells, is known

`Ret n s g R s' R'`: from state s on the first cell of R, with a cell g to the left, the head leaves to the left of g
for the first time after n steps, in state s' with R' from its new cell (g's) on.  `RetL` chains this over a list of
cells.  `dich`: either the head gets past the list, or as long as the machine runs it stays to the right.

A `Tbl` lists claims: for a state s, a known beginning w of the tape and a cell g, all the pairs (s', beginning of R')
with which the head can come back past g.  `chk` checks one claim by exact running, using the table itself for the
parts where the head walks out of the known cells; `sound` says that a table whose claims all pass is right for every
tape. -/

namespace H144929m

open TM

/-- First passage to the left past the cell g, in n steps. -/
inductive Ret : Nat → St → Bool → Tape → St → Tape → Prop
  | left {s : St} {g a w : Bool} {R : Tape} {s' : St} (h : trans s a = some (w, .L, s')) :
      Ret 1 s g (cons a R) s' (cons g (cons w R))
  | right {n m : Nat} {s s1 s2 s3 : St} {g a w : Bool} {R R2 R3 : Tape} (h : trans s a = some (w, .R, s1))
      (h1 : Ret n s1 w R s2 R2) (h2 : Ret m s2 g R2 s3 R3) : Ret (n + m + 1) s g (cons a R) s3 R3

/-- First passage to the left past all the cells of a list. -/
inductive RetL : Nat → List Bool → St → Tape → St → Tape → Prop
  | nil {s : St} {R : Tape} : RetL 0 [] s R s R
  | cons {n m : Nat} {g : Bool} {l : List Bool} {s s1 s2 : St} {R R1 R2 : Tape} (h : Ret n s g R s1 R1)
      (hl : RetL m l s1 R1 s2 R2) : RetL (n + m) (g :: l) s R s2 R2

theorem steps_cons {n : Nat} {s s1 : St} {a w : Bool} {L R : Tape} {c : Option Config}
    (h : trans s a = some (w, .R, s1)) :
    steps (n + 1) ⟨L, cons a R, s⟩ = c ↔ steps n ⟨cons w L, R, s1⟩ = c := by
  have : step ⟨L, cons a R, s⟩ = some ⟨cons w L, R, s1⟩ := by simp [step, TM.step, h]
  show TM.steps trans (n + 1) _ = c ↔ _
  rw [steps_succ_of_step trans n this]

theorem steps_consL {n : Nat} {s s1 : St} {a g w : Bool} {L R : Tape} {c : Option Config}
    (h : trans s a = some (w, .L, s1)) :
    steps (n + 1) ⟨cons g L, cons a R, s⟩ = c ↔ steps n ⟨L, cons g (cons w R), s1⟩ = c := by
  have : step ⟨cons g L, cons a R, s⟩ = some ⟨L, cons g (cons w R), s1⟩ := by simp [step, TM.step, h]
  show TM.steps trans (n + 1) _ = c ↔ _
  rw [steps_succ_of_step trans n this]

theorem Ret.steps {n : Nat} {s s' : St} {g : Bool} {R R' : Tape} (h : Ret n s g R s' R') :
    ∀ L : Tape, steps n ⟨cons g L, R, s⟩ = some ⟨L, R', s'⟩ := by
  induction h with
  | left h => intro L; exact (steps_consL (n := 0) h).2 rfl
  | right h _ _ ih1 ih2 =>
    intro L
    exact (steps_cons h).2 (steps_seq trans (ih1 _) (ih2 L))

theorem RetL.steps {n : Nat} {l : List Bool} {s s' : St} {R R' : Tape} (h : RetL n l s R s' R') :
    ∀ L : Tape, steps n ⟨app l L, R, s⟩ = some ⟨L, R', s'⟩ := by
  induction h with
  | nil => intro L; rfl
  | cons h _ ih => intro L; exact steps_seq trans (h.steps _) (ih L)

theorem eq_cons (R : Tape) : R = cons (R 0) (tail R) := by
  funext n; cases n <;> rfl

/-- The head is right of L, with at least one cell between. -/
def Right (L : Tape) (c : Config) : Prop := ∃ (l : List Bool) (R : Tape) (s : St), l ≠ [] ∧ c = ⟨app l L, R, s⟩

/-- For n steps: the head gets past the list l, or it stays right of it. -/
theorem dich_n (n : Nat) : ∀ (l : List Bool) (s : St) (R : Tape),
    (∃ m s' R', RetL m l s R s' R') ∨
    (∀ (L : Tape) (m : Nat), m ≤ n → ∀ c, steps m ⟨app l L, R, s⟩ = some c → Right L c) := by
  induction n with
  | zero =>
    intro l s R
    cases l with
    | nil => exact .inl ⟨0, s, R, .nil⟩
    | cons g l =>
      refine .inr fun L m hm c hc => ?_
      obtain rfl : m = 0 := by omega
      cases hc
      exact ⟨g :: l, R, s, by simp, rfl⟩
  | succ n ih =>
    intro l s R
    cases l with
    | nil => exact .inl ⟨0, s, R, .nil⟩
    | cons g l =>
      generalize ha : R 0 = a
      have hR : R = cons a (tail R) := by rw [← ha]; exact eq_cons R
      generalize tail R = R1 at hR
      subst hR
      clear ha
      cases ht : trans s a with
      | none =>
        refine .inr fun L m hm c hc => ?_
        cases m with
        | zero => cases hc; exact ⟨g :: l, _, s, by simp, rfl⟩
        | succ m =>
          have : step ⟨app (g :: l) L, cons a R1, s⟩ = none := by simp [step, TM.step, ht]
          simp only [steps, TM.steps] at hc
          rw [show TM.step trans _ = none from this] at hc
          cases hc
      | some t =>
        obtain ⟨w, d, s1⟩ := t
        cases d with
        | L =>
          rcases ih l s1 (cons g (cons w R1)) with ⟨m, s', R', h⟩ | h
          · exact .inl ⟨_, s', R', .cons (.left ht) h⟩
          · refine .inr fun L m hm c hc => ?_
            cases m with
            | zero => cases hc; exact ⟨g :: l, _, s, by simp, rfl⟩
            | succ m => exact h L m (by omega) c ((steps_consL ht).1 hc)
        | R =>
          rcases ih (w :: g :: l) s1 R1 with ⟨m, s', R', h⟩ | h
          · cases h with
            | cons h1 h2 => cases h2 with
              | cons h2 h3 => exact .inl ⟨_, s', R', .cons (.right ht h1 h2) h3⟩
          · refine .inr fun L m hm c hc => ?_
            cases m with
            | zero => cases hc; exact ⟨g :: l, _, s, by simp, rfl⟩
            | succ m => exact h L m (by omega) c ((steps_cons ht).1 hc)

/-- The head never gets past the list l, whatever lies left of it: the machine halts right of it or runs there for
ever. -/
def Stays (l : List Bool) (s : St) (R : Tape) : Prop :=
  ∀ (L : Tape) (m : Nat) (c : Config), steps m ⟨app l L, R, s⟩ = some c → Right L c

theorem dich (l : List Bool) (s : St) (R : Tape) : (∃ m s' R', RetL m l s R s' R') ∨ Stays l s R := by
  by_cases h : ∃ m s' R', RetL m l s R s' R'
  · exact .inl h
  · exact .inr fun L m c hc => ((dich_n m l s R).resolve_left h) L m (Nat.le_refl _) c hc

/-! ## Claims -/

/-- The tape begins with the cells w. -/
def Pre (w : List Bool) (R : Tape) : Prop := ∃ R0, R = app w R0

/-- Known cells of a tape written as a number: a leading 1, then the cells, the first one lowest. -/
def bits : Nat → Nat → List Bool
  | 0, _ => []
  | f + 1, n => if n ≤ 1 then [] else (n % 2 == 1) :: bits f (n / 2)

abbrev Rs := List (St × Nat)

/-- Claims by the known cells w: the node reached along w holds the list of possible returns. -/
inductive Trie (α : Type) where
  | nil
  | node (v : Option α) (f t : Trie α)

def Trie.get {α : Type} : Trie α → List Bool → Option α
  | .nil, _ => none
  | .node v _ _, [] => v
  | .node _ f t, b :: w => if b then t.get w else f.get w

abbrev Tbl := St → Bool → Trie Rs

/-- Is v a beginning of w? -/
def pre : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: v, b :: w => (a == b) && pre v w

theorem pre_sound {v w : List Bool} (h : pre v w = true) {R : Tape} (hw : Pre w R) : Pre v R := by
  induction v generalizing w R with
  | nil => exact ⟨R, rfl⟩
  | cons a v ih =>
    cases w with
    | nil => cases h
    | cons b w =>
      simp only [pre, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨R0, rfl⟩ := hw
      obtain ⟨R1, h1⟩ := ih h.2 ⟨R0, rfl⟩
      exact ⟨R1, by rw [app_cons, app_cons, h1, h.1]⟩

/-- State s with known cells w is covered by the list. -/
def cov (r : Rs) (s : St) (w : List Bool) : Bool := r.any fun p => (p.1 == s) && pre (bits 40 p.2) w

def Mem (r : Rs) (s : St) (R : Tape) : Prop := ∃ p ∈ r, p.1 = s ∧ Pre (bits 40 p.2) R

theorem cov_sound {r : Rs} {s : St} {w : List Bool} (h : cov r s w = true) {R : Tape} (hw : Pre w R) : Mem r s R := by
  simp only [cov, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨p, hp, h1, h2⟩ := h
  exact ⟨p, hp, h1, pre_sound h2 hw⟩

def ins (p : St × Nat) (l : Rs) : Rs := if l.any (fun q => (q.1 == p.1) && Nat.beq q.2 p.2) then l else p :: l

theorem mem_ins {p q : St × Nat} {l : Rs} (h : q = p ∨ q ∈ l) : q ∈ ins p l := by
  unfold ins
  split
  · rename_i h1
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨x, hx, e1, e2⟩ := h1
    rcases h with rfl | h
    · obtain ⟨x1, x2⟩ := x
      obtain ⟨q1, q2⟩ := q
      cases e1
      cases Nat.eq_of_beq_eq_true e2
      exact hx
    · exact h
  · rcases h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ h

def uni (a b : Rs) : Rs := a.foldr ins b

theorem mem_uni {a b : Rs} {q : St × Nat} (h : q ∈ a ∨ q ∈ b) : q ∈ uni a b := by
  induction a with
  | nil => exact h.resolve_left (by simp)
  | cons p a ih =>
    refine mem_ins ?_
    rcases h with h | h
    · rcases List.mem_cons.1 h with h | h
      · exact .inl h
      · exact .inr (ih (.inl h))
    · exact .inr (ih (.inr h))

/-- All returns past g from the pairs of a list. -/
def next (T : Tbl) (g : Bool) : Rs → Option Rs
  | [] => some []
  | p :: r => match (T p.1 g).get (bits 40 p.2), next T g r with
    | some a, some b => some (uni a b)
    | _, _ => none

/-- All returns past the cells of l. -/
def chain (T : Tbl) : List Bool → Rs → Option Rs
  | [], r => some r
  | g :: l, r => match next T g r with
    | some r' => chain T l r'
    | none => none

/-- The claims hold for passages of fewer than N steps. -/
def Ok (T : Tbl) (N : Nat) : Prop :=
  ∀ s g w r, (T s g).get w = some r → ∀ n R s' R', n < N → Pre w R → Ret n s g R s' R' → Mem r s' R'

theorem next_sound {T : Tbl} {N : Nat} (hT : Ok T N) {g : Bool} : ∀ {r r' : Rs}, next T g r = some r' →
    ∀ {n s R s' R'}, n < N → Mem r s R → Ret n s g R s' R' → Mem r' s' R'
  | [], r', _, n, s, R, s', R', _, hm, _ => by obtain ⟨p, hp, _⟩ := hm; cases hp
  | p :: r, r', h, n, s, R, s', R', hn, hm, hr => by
    simp only [next] at h
    split at h
    · rename_i a b ha hb
      cases h
      obtain ⟨q, hq, e, hw⟩ := hm
      rcases List.mem_cons.1 hq with rfl | hq
      · obtain ⟨x, hx, hx'⟩ := hT _ _ _ _ ha n R s' R' hn hw (e ▸ hr)
        exact ⟨x, mem_uni (.inl hx), hx'⟩
      · obtain ⟨x, hx, hx'⟩ := next_sound hT hb hn ⟨q, hq, e, hw⟩ hr
        exact ⟨x, mem_uni (.inr hx), hx'⟩
    · cases h

theorem chain_sound {T : Tbl} {N : Nat} (hT : Ok T N) : ∀ {l : List Bool} {r r' : Rs}, chain T l r = some r' →
    ∀ {n s R s' R'}, n < N → Mem r s R → RetL n l s R s' R' → Mem r' s' R'
  | [], r, r', h, n, s, R, s', R', _, hm, hr => by
    cases hr; simp only [chain, Option.some.injEq] at h; exact h ▸ hm
  | g :: l, r, r', h, n, s, R, s', R', hn, hm, hr => by
    simp only [chain] at h
    split at h
    · rename_i r1 h1
      cases hr with
      | cons ha hb =>
        exact chain_sound hT h (by omega) (next_sound hT h1 (by omega) hm ha) hb
    · cases h

/-- Exact running from the known cells w with the cells l to the left; r must cover every return past l. -/
def run (T : Tbl) (r : Rs) : Nat → List Bool → List Bool → St → Bool
  | _, [], w, s => cov r s w
  | _, g :: l, [], s => match chain T (g :: l) [(s, 1)] with
    | some r' => r'.all fun p => cov r p.1 (bits 40 p.2)
    | none => false
  | 0, _ :: _, _ :: _, _ => false
  | f + 1, g :: l, a :: w, s => match trans s a with
    | none => true
    | some (b, .L, t) => run T r f l (g :: b :: w) t
    | some (b, .R, t) => run T r f (b :: g :: l) w t

theorem run_sound {T : Tbl} {r : Rs} {N : Nat} (hT : Ok T N) : ∀ {f : Nat} {l w : List Bool} {s : St},
    run T r f l w s = true → ∀ {n R s' R'}, n < N → Pre w R → RetL n l s R s' R' → Mem r s' R'
  | f, [], w, s, h, n, R, s', R', _, hw, hr => by
    cases hr; unfold run at h; exact cov_sound h hw
  | f, g :: l, [], s, h, n, R, s', R', hn, _, hr => by
    unfold run at h
    split at h
    · rename_i r1 h1
      obtain ⟨p, hp, e, hw⟩ := chain_sound hT h1 hn ⟨(s, 1), List.mem_cons_self .., rfl, R, rfl⟩ hr
      rw [List.all_eq_true] at h
      exact e ▸ cov_sound (h p hp) hw
    · cases h
  | 0, g :: l, a :: w, s, h, _, _, _, _, _, _, _ => by simp [run] at h
  | f + 1, g :: l, a :: w, s, h, n, R, s', R', hn, hw, hr => by
    obtain ⟨R0, rfl⟩ := hw
    rw [app_cons] at hr
    generalize hR : cons a (app w R0) = R1 at hr
    cases hr with
    | cons h1 h2 =>
      unfold run at h
      cases h1 with
      | @left _ _ a' b' R2 _ ht =>
        have e1 : a = a' := congrFun hR 0
        have e2 : app w R0 = R2 := congrArg tail hR
        subst e1 e2
        rw [ht] at h
        exact run_sound hT h (by omega) ⟨R0, rfl⟩ h2
      | @right _ _ _ _ _ _ _ a' b' R2 _ _ ht h3 h4 =>
        have e1 : a = a' := congrFun hR 0
        have e2 : app w R0 = R2 := congrArg tail hR
        subst e1 e2
        rw [ht] at h
        exact run_sound hT h (by omega) ⟨R0, rfl⟩ (.cons h3 (.cons h4 h2))

/-- Check of one claim. -/
def chk (T : Tbl) (s : St) (g : Bool) (w : List Bool) (r : Rs) : Bool :=
  match w with
  | [] => [false, true].all fun a => first T s g a [] r
  | a :: w => first T s g a w r
where
  /-- One step, then `run`: the step makes the passages used from the table shorter. -/
  first (T : Tbl) (s : St) (g a : Bool) (w : List Bool) (r : Rs) : Bool :=
    match trans s a with
    | none => true
    | some (b, .L, t) => cov r t (g :: b :: w)
    | some (b, .R, t) => run T r 200 [b, g] w t

theorem first_sound {T : Tbl} {s : St} {g a : Bool} {w : List Bool} {r : Rs} {N : Nat} (hT : Ok T N)
    (h : chk.first T s g a w r = true) {R s' R'} (hw : Pre (a :: w) R) (hr : Ret N s g R s' R') : Mem r s' R' := by
  obtain ⟨R0, rfl⟩ := hw
  rw [app_cons] at hr
  generalize hR : cons a (app w R0) = R1 at hr
  unfold chk.first at h
  cases hr with
  | @left _ _ a' b' R2 _ ht =>
    have e1 : a = a' := congrFun hR 0
    have e2 : app w R0 = R2 := congrArg tail hR
    subst e1 e2
    rw [ht] at h
    exact cov_sound h ⟨R0, rfl⟩
  | @right n m _ _ _ _ _ a' b' R2 _ _ ht h3 h4 =>
    have e1 : a = a' := congrFun hR 0
    have e2 : app w R0 = R2 := congrArg tail hR
    subst e1 e2
    rw [ht] at h
    exact run_sound hT h (n := n + (m + 0)) (by omega) ⟨R0, rfl⟩ (.cons h3 (.cons h4 .nil))

/-- All claims of a trie, whose nodes are at the end of the cells in `acc` (nearest last). -/
def Trie.all {α : Type} (p : List Bool → α → Bool) : List Bool → Trie α → Bool
  | _, .nil => true
  | acc, .node v f t => (match v with | some x => p acc.reverse x | none => true) &&
      f.all p (false :: acc) && t.all p (true :: acc)

theorem Trie.all_sound {α : Type} {p : List Bool → α → Bool} : ∀ {t : Trie α} {acc : List Bool}, t.all p acc = true →
    ∀ {w x}, t.get w = some x → p (acc.reverse ++ w) x = true
  | .nil, _, _, w, _, h => by simp [Trie.get] at h
  | .node v f t, acc, h, [], x, hx => by
    simp only [Trie.get] at hx; subst hx
    simp only [Trie.all, Bool.and_eq_true] at h
    simpa using h.1.1
  | .node v f t, acc, h, b :: w, x, hx => by
    simp only [Trie.all, Bool.and_eq_true] at h
    simp only [Trie.get] at hx
    cases b
    · have := Trie.all_sound h.1.2 (by simpa using hx)
      simpa using this
    · have := Trie.all_sound h.2 (by simpa using hx)
      simpa using this

/-- A table whose claims all pass is right for every tape. -/
theorem sound {T : Tbl} (h : ∀ s g, (T s g).all (chk T s g) [] = true) : ∀ N, Ok T N := by
  intro N
  induction N with
  | zero => intro _ _ _ _ _ n _ _ _ hn; omega
  | succ N ih =>
    intro s g w r hg n R s' R' hn hw hr
    by_cases hN : n < N
    · exact ih s g w r hg n R s' R' hN hw hr
    obtain rfl : n = N := by omega
    have hc := Trie.all_sound (h s g) hg
    simp only [List.reverse_nil, List.nil_append] at hc
    cases w with
    | nil =>
      simp only [chk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hc
      have e := eq_cons R
      cases h0 : R 0
      · rw [h0] at e; exact first_sound ih hc.1 ⟨tail R, e⟩ hr
      · rw [h0] at e; exact first_sound ih hc.2 ⟨tail R, e⟩ hr
    | cons a w => exact first_sound ih hc hw hr

end H144929m
