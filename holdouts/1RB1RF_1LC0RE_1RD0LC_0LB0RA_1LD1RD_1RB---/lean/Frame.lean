import Charge

/-! # The groups right of a block evolve on their own

Split the list as `L ++ (d, x) :: S` with `x ≥ 1`.  A bounce either stops at or before the block `(d, x)` (then
`S` is untouched: `norm_append`, `term_append`), or the borrow passes the block and arrives at `S`.  In the second
case what happens to `S` is what happens to `S` on its own, as a list with a front block of its own
(`norm_lin`, `term_frame`): the block before `S` only receives what `S` on its own would merge into its front
block.  So `S` follows its own orbit `sstep`, one step per arrival, whatever lies to its left. -/

set_option linter.unusedSimpArgs false

namespace H40361

/-! ## `norm` -/

/-- `norm` stops at this list: it matches none of the patterns of `norm`. -/
def stops : List (Nat × Nat) → Bool
  | (0, _ + 1) :: _ => false
  | (0, 0) :: (1, _) :: _ => false
  | (0, 0) :: (0, 0) :: (1, _) :: _ => false
  | _ => true

theorem norm_stop (n0 : Nat) (racc : List Nat) (G : List (Nat × Nat)) (h : stops G = true) :
    norm n0 racc G = (n0, racc.reverse, G) := by
  unfold norm
  split <;> simp_all [stops]

theorem stops_false {G : List (Nat × Nat)} (h : stops G = false) :
    (∃ m G', G = (0, m + 1) :: G') ∨ (∃ n G', G = (0, 0) :: (1, n) :: G') ∨
      (∃ n G', G = (0, 0) :: (0, 0) :: (1, n) :: G') := by
  unfold stops at h
  split at h
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, _, rfl⟩)
  · cases h

theorem stops3 (a b c : Nat × Nat) (T T' : List (Nat × Nat)) : stops (a :: b :: c :: T) = stops (a :: b :: c :: T') := by
  obtain ⟨_ | _ | d1, _ | n1⟩ := a <;> obtain ⟨_ | _ | d2, _ | n2⟩ := b <;> obtain ⟨_ | _ | d3, _ | n3⟩ := c <;> rfl

/-- Appending to a list whose last group is not empty does not change where `norm` stops. -/
theorem stops_append (A B : List (Nat × Nat)) (x : Nat × Nat) (hx : x.2 ≠ 0) :
    stops (A ++ x :: B) = stops (A ++ [x]) := by
  rcases A with _ | ⟨a, _ | ⟨b, _ | ⟨c, A⟩⟩⟩
  · obtain ⟨_ | _ | d, _ | n⟩ := x <;> simp_all [stops]
  · obtain ⟨_ | _ | d, _ | n⟩ := x <;> obtain ⟨_ | _ | d1, _ | n1⟩ := a <;> simp_all [stops]
  · exact stops3 _ _ _ _ _
  · exact stops3 _ _ _ _ _

/-- **`norm` on a concatenation**, when the first part ends with a nonempty group. -/
theorem norm_append (B : List (Nat × Nat)) (x : Nat × Nat) (hx : x.2 ≠ 0) :
    ∀ (k : Nat) (A : List (Nat × Nat)), A.length ≤ k → ∀ n0 racc,
      norm n0 racc (A ++ x :: B) =
        (if (norm n0 racc (A ++ [x])).2.2 = [] then
          norm (norm n0 racc (A ++ [x])).1 (norm n0 racc (A ++ [x])).2.1.reverse B
        else ((norm n0 racc (A ++ [x])).1, (norm n0 racc (A ++ [x])).2.1, (norm n0 racc (A ++ [x])).2.2 ++ B)) := by
  intro k
  induction k with
  | zero =>
    intro A hA n0 racc
    have : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp only [List.nil_append]
    cases hs : stops [x] with
    | true =>
      rw [norm_stop _ _ _ hs, norm_stop _ _ _ (by rw [show x :: B = [] ++ x :: B from rfl, stops_append [] B x hx]; simpa using hs)]
      simp
    | false =>
      rcases stops_false hs with ⟨m, G', h⟩ | ⟨n, G', h⟩ | ⟨n, G', h⟩
      · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp h
        rw [show norm n0 racc ((0, m + 1) :: B) = norm n0 (m :: racc) B by simp [norm],
          show norm n0 racc [(0, m + 1)] = norm n0 (m :: racc) [] by simp [norm],
          norm_stop _ _ [] rfl]
        simp
      · simp at h
      · simp at h
  | succ k ih =>
    intro A hA n0 racc
    cases hs : stops (A ++ [x]) with
    | true =>
      rw [norm_stop _ _ _ hs, norm_stop _ _ _ (by rw [stops_append A B x hx]; exact hs)]
      have : A ++ [x] ≠ [] := by simp
      simp [this]
    | false =>
      rcases stops_false hs with ⟨m, G', h⟩ | ⟨n, G', h⟩ | ⟨n, G', h⟩
      · rcases A with _ | ⟨a, A⟩
        · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp (by simpa using h)
          simp only [List.cons_append, List.nil_append]
          rw [show norm n0 racc ((0, m + 1) :: B) = norm n0 (m :: racc) B by simp [norm],
            show norm n0 racc [(0, m + 1)] = norm n0 (m :: racc) [] by simp [norm],
            norm_stop _ _ [] rfl]
          simp
        · obtain ⟨rfl, -⟩ := List.cons_eq_cons.mp (by simpa using h)
          simp only [List.cons_append, List.nil_append]
          rw [show norm n0 racc ((0, m + 1) :: (A ++ x :: B)) = norm n0 (m :: racc) (A ++ x :: B) by simp [norm],
            show norm n0 racc ((0, m + 1) :: (A ++ [x])) = norm n0 (m :: racc) (A ++ [x]) by simp [norm]]
          exact ih A (by simp at hA; omega) n0 (m :: racc)
      · rcases A with _ | ⟨a, _ | ⟨b, A⟩⟩
        · simp at h
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          cases racc with
          | nil =>
            simp only [List.cons_append, List.nil_append]
            rw [show norm n0 [] ((0, 0) :: (1, n) :: B) = norm (n0 + 1 + n) [] B by simp [norm],
              show norm n0 [] [(0, 0), (1, n)] = norm (n0 + 1 + n) [] [] by simp [norm],
              norm_stop _ _ [] rfl]
            simp
          | cons r racc =>
            simp only [List.cons_append, List.nil_append]
            rw [show norm n0 (r :: racc) ((0, 0) :: (1, n) :: B) = norm n0 ((r + 1 + n) :: racc) B by simp [norm],
              show norm n0 (r :: racc) [(0, 0), (1, n)] = norm n0 ((r + 1 + n) :: racc) [] by simp [norm],
              norm_stop _ _ [] rfl]
            simp
        · simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          have hl : A.length ≤ k := by simp at hA; omega
          cases racc with
          | nil =>
            simp only [List.cons_append, List.nil_append]
            rw [show norm n0 [] ((0, 0) :: (1, n) :: (A ++ x :: B)) = norm (n0 + 1 + n) [] (A ++ x :: B) by
                simp [norm],
              show norm n0 [] ((0, 0) :: (1, n) :: (A ++ [x])) = norm (n0 + 1 + n) [] (A ++ [x]) by simp [norm]]
            exact ih A hl _ _
          | cons r racc =>
            simp only [List.cons_append, List.nil_append]
            rw [show norm n0 (r :: racc) ((0, 0) :: (1, n) :: (A ++ x :: B)) =
                  norm n0 ((r + 1 + n) :: racc) (A ++ x :: B) by simp [norm],
              show norm n0 (r :: racc) ((0, 0) :: (1, n) :: (A ++ [x])) =
                  norm n0 ((r + 1 + n) :: racc) (A ++ [x]) by simp [norm]]
            exact ih A hl _ _
      · rcases A with _ | ⟨a, _ | ⟨b, _ | ⟨c, A⟩⟩⟩
        · simp at h
        · simp at h
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl, rfl, -⟩ := h
          simp only [List.cons_append, List.nil_append]
          rw [show norm n0 racc ((0, 0) :: (0, 0) :: (1, n) :: B) = norm n0 (n :: racc) B by simp [norm],
            show norm n0 racc [(0, 0), (0, 0), (1, n)] = norm n0 (n :: racc) [] by simp [norm],
            norm_stop _ _ [] rfl]
          simp
        · simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl, rfl, -⟩ := h
          have hl : A.length ≤ k := by simp at hA; omega
          simp only [List.cons_append, List.nil_append]
          rw [show norm n0 racc ((0, 0) :: (0, 0) :: (1, n) :: (A ++ x :: B)) = norm n0 (n :: racc) (A ++ x :: B) by
              simp [norm],
            show norm n0 racc ((0, 0) :: (0, 0) :: (1, n) :: (A ++ [x])) = norm n0 (n :: racc) (A ++ [x]) by
              simp [norm]]
          exact ih A hl _ _

/-- **`norm` is linear in what it carries.**  On its own (`racc = []`) the list merges `δ` into the front block,
passes the groups `M` and leaves `r`; behind a passed group `b` it merges the same `δ` into `b`. -/
theorem norm_lin : ∀ (k : Nat) (S : List (Nat × Nat)), S.length ≤ k → ∃ δ M r,
    (∀ z, norm z [] S = (z + δ, M, r)) ∧ (∀ n0 b U, norm n0 (b :: U) S = (n0, U.reverse ++ (b + δ) :: M, r)) := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have : S = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨0, [], [], fun z => by simp [norm], fun n0 b U => by simp [norm]⟩
  | succ k ih =>
    intro S hS
    cases hs : stops S with
    | true =>
      refine ⟨0, [], S, fun z => ?_, fun n0 b U => ?_⟩
      · rw [norm_stop _ _ _ hs]; simp
      · rw [norm_stop _ _ _ hs]; simp
    | false =>
      rcases stops_false hs with ⟨m, G, rfl⟩ | ⟨n, G, rfl⟩ | ⟨n, G, rfl⟩
      · obtain ⟨δ, M, r, h1, h2⟩ := ih G (by simp at hS; omega)
        refine ⟨0, (m + δ) :: M, r, fun z => ?_, fun n0 b U => ?_⟩
        · rw [show norm z [] ((0, m + 1) :: G) = norm z [m] G by simp [norm], h2]; simp
        · rw [show norm n0 (b :: U) ((0, m + 1) :: G) = norm n0 (m :: b :: U) G by simp [norm], h2]; simp
      · obtain ⟨δ, M, r, h1, h2⟩ := ih G (by simp at hS; omega)
        refine ⟨1 + n + δ, M, r, fun z => ?_, fun n0 b U => ?_⟩
        · rw [show norm z [] ((0, 0) :: (1, n) :: G) = norm (z + 1 + n) [] G by simp [norm], h1]
          simp; omega
        · rw [show norm n0 (b :: U) ((0, 0) :: (1, n) :: G) = norm n0 ((b + 1 + n) :: U) G by simp [norm], h2]
          simp; omega
      · obtain ⟨δ, M, r, h1, h2⟩ := ih G (by simp at hS; omega)
        refine ⟨0, (n + δ) :: M, r, fun z => ?_, fun n0 b U => ?_⟩
        · rw [show norm z [] ((0, 0) :: (0, 0) :: (1, n) :: G) = norm z [n] G by simp [norm], h2]; simp
        · rw [show norm n0 (b :: U) ((0, 0) :: (0, 0) :: (1, n) :: G) = norm n0 (n :: b :: U) G by simp [norm], h2]
          simp

/-! ## `term` -/

/-- Append `S` to the list of a result. -/
def appendRes (S : List (Nat × Nat)) : Res → Res
  | .next a G => .next a (G ++ S)
  | r => r

/-- `term` only looks at the start of the list: behind a nonempty group, more groups are carried along. -/
theorem term_append (n0 : Nat) (ms : List Nat) (r : List (Nat × Nat)) (x : Nat × Nat) (hx : x.2 ≠ 0)
    (S : List (Nat × Nat)) : term n0 ms (r ++ x :: S) = appendRes S (term n0 ms (r ++ [x])) := by
  -- (`rcases` patterns that take pairs apart inside list patterns lose goals here, so the cases are split in steps)
  obtain ⟨dx, nx⟩ := x
  simp only at hx
  obtain ⟨nx, rfl⟩ : ∃ k, nx = k + 1 := ⟨nx - 1, by omega⟩
  clear hx
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  all_goals ((try obtain ⟨d1, n1⟩ := a); (try obtain ⟨d2, n2⟩ := b); (try obtain ⟨d3, n3⟩ := c))
  all_goals (try rcases dx with _ | _ | dx)
  all_goals (try rcases d1 with _ | _ | d1)
  all_goals (try rcases d2 with _ | _ | d2)
  all_goals (try rcases d3 with _ | _ | d3)
  all_goals (try rcases n1 with _ | n1)
  all_goals (try rcases n2 with _ | n2)
  all_goals (try rcases n3 with _ | n3)
  all_goals first
    | rfl
    | (simp [term, afterDec, appendRes]; done)
    | (simp [term, afterDec, appendRes]; generalize ms.reverse = l; cases l <;> first | rfl | (simp; done))
    | (rcases r with _ | ⟨e, r⟩ <;> (try obtain ⟨de, ne⟩ := e) <;> (try rcases de with _ | _ | de) <;>
        (try rcases ne with _ | ne) <;> first | rfl | (simp [term, afterDec, appendRes]; done))

/-- What the right part becomes in a bounce of the list on its own: the new front group of a round end or a turn
(the results with front block 0) is the block before the right part, not part of it. -/
def strip (n2 : Nat) (G2 : List (Nat × Nat)) : List (Nat × Nat) := if n2 = 0 then G2.tail else G2

theorem term_frame_halt (n1 n0s b : Nat) (P mss : List Nat) (rs : List (Nat × Nat))
    (h : term n0s mss rs = .halt) : term n1 (P ++ b :: mss) rs = .halt := by
  rcases rs with _ | ⟨⟨_ | e, n⟩, rest⟩
  · simp only [term] at h; split at h <;> cases h
  · rcases n with _ | n
    · simp only [term] at h ⊢
      split at h <;> (try cases h) <;> rfl
    · cases h
  · cases h

theorem term_frame_next (n1 n0s b : Nat) (P mss : List Nat) (rs : List (Nat × Nat)) (n2 : Nat)
    (G2 : List (Nat × Nat)) (h : term n0s mss rs = .next n2 G2) :
    ∃ n3 L' d' x', term n1 (P ++ b :: mss) rs = .next n3 (L' ++ (d', x') :: strip n2 G2) ∧ b ≤ x' := by
  rcases rs with _ | ⟨⟨_ | e, n⟩, rest⟩
  · -- the round ends
    simp only [term] at h ⊢
    cases hm : mss.reverse with
    | nil =>
      rw [hm] at h
      obtain ⟨rfl, rfl⟩ := Res.next.inj h
      have : mss = [] := List.reverse_eq_nil_iff.mp hm
      subst this
      refine ⟨0, (1, n1 + 1) :: P.map (fun m => (0, m + 1)), 0, b, ?_, Nat.le_refl _⟩
      simp [strip]
    | cons k rinit =>
      rw [hm] at h
      obtain ⟨rfl, rfl⟩ := Res.next.inj h
      have hr : (P ++ b :: mss).reverse = k :: (rinit ++ b :: P.reverse) := by
        simp [List.reverse_append, hm]
      rw [hr]
      refine ⟨0, (1, n1 + 1) :: P.map (fun m => (0, m + 1)), 0, b + 1, ?_, by omega⟩
      simp [strip]
  · rcases n with _ | n
    · -- an empty group: the end of the list, a turn, or a halt
      simp only [term] at h ⊢
      split at h
      all_goals first | (cases h; done) | skip
      all_goals obtain ⟨rfl, rfl⟩ := Res.next.inj h
      · exact ⟨n1 + 1, P.map (fun m => (2, m)), 2, b, by simp [strip], Nat.le_refl _⟩
      · exact ⟨n1 + 1, P.map (fun m => (2, m)), 2, b, by simp [strip], Nat.le_refl _⟩
      · exact ⟨n1 + 1, P.map (fun m => (2, m)), 2, b, by simp [strip], Nat.le_refl _⟩
      · exact ⟨0, (1, n1 + 1) :: P.map (fun m => (0, m + 1)), 0, b + 1, by simp [strip], by omega⟩
      · exact ⟨0, (1, n1 + 1) :: P.map (fun m => (0, m + 1)), 0, b + 1, by simp [strip], by omega⟩
    · cases h
  · -- a decrement
    simp only [term] at h ⊢
    obtain ⟨rfl, rfl⟩ := Res.next.inj h
    have hnz : ∀ G, strip (afterDec (n0s + 1) mss (e, n) rest).1 G = G := by
      intro G; simp [strip, afterDec]; split <;> (try split) <;> simp
    rw [hnz]
    by_cases hmg : ∃ n' rest', e = 0 ∧ n = 0 ∧ rest = (1, n') :: rest'
    · obtain ⟨n', rest', rfl, rfl, rfl⟩ := hmg
      simp only [afterDec]
      cases hm : mss.reverse with
      | nil =>
        have : mss = [] := List.reverse_eq_nil_iff.mp hm
        subst this
        have hr : (P ++ [b]).reverse = b :: P.reverse := by simp
        rw [hr]
        refine ⟨n1 + 1, P.map (fun m => (2, m)), 2, b + 1 + n', ?_, by omega⟩
        simp
      | cons k rinit =>
        have hr : (P ++ b :: mss).reverse = k :: (rinit ++ b :: P.reverse) := by
          simp [List.reverse_append, hm]
        rw [hr]
        refine ⟨n1 + 1, P.map (fun m => (2, m)), 2, b, ?_, Nat.le_refl _⟩
        simp
    · have e1 : ∀ n0 ms, afterDec n0 ms (e, n) rest = (n0, ms.map (fun m => (2, m)) ++ (e, n) :: rest) := by
        intro n0 ms
        unfold afterDec
        split
        · rename_i h2
          simp only [Prod.mk.injEq] at h2
          exact absurd ⟨_, _, h2.1, h2.2, rfl⟩ hmg
        · rfl
      rw [e1, e1]
      refine ⟨n1 + 1, P.map (fun m => (2, m)), 2, b, ?_, Nat.le_refl _⟩
      simp

/-- The last group of `G` is at least `x` long (or `G` is empty). -/
def lastOK (x : Nat) (G : List (Nat × Nat)) : Prop := G = [] ∨ ∃ g, G.getLast? = some g ∧ x ≤ g.2

theorem term_last (n0 : Nat) (ms : List Nat) (r : List (Nat × Nat)) (dx nx : Nat) (hx : nx ≠ 0) (n1 : Nat)
    (G : List (Nat × Nat)) (h : term n0 ms (r ++ [(dx, nx)]) = .next n1 G) : lastOK nx G := by
  obtain ⟨nx, rfl⟩ : ∃ k, nx = k + 1 := ⟨nx - 1, by omega⟩
  clear hx
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  all_goals ((try obtain ⟨d1, n1⟩ := a); (try obtain ⟨d2, n2⟩ := b); (try obtain ⟨d3, n3⟩ := c))
  all_goals (try rcases dx with _ | _ | dx)
  all_goals (try rcases d1 with _ | _ | d1)
  all_goals (try rcases d2 with _ | _ | d2)
  all_goals (try rcases d3 with _ | _ | d3)
  all_goals (try rcases n1 with _ | n1)
  all_goals (try rcases n2 with _ | n2)
  all_goals (try rcases n3 with _ | n3)
  all_goals first
    | (simp [term, afterDec] at h; done)
    | (simp [term, afterDec] at h; obtain ⟨-, rfl⟩ := h; simp [lastOK, List.getLast?_cons, List.getLast?_append]; done)
    | (simp [term, afterDec] at h; generalize ms.reverse = l at h; cases l <;> simp at h <;>
        obtain ⟨-, rfl⟩ := h <;> simp [lastOK, List.getLast?_cons, List.getLast?_append] <;> omega)
    | (rcases r with _ | ⟨e, r⟩ <;> (try obtain ⟨de, ne⟩ := e) <;> (try rcases de with _ | _ | de) <;>
        (try rcases ne with _ | ne) <;>
        first | (simp [term, afterDec] at h; done) | (simp [term, afterDec] at h; obtain ⟨-, rfl⟩ := h; simp [lastOK, List.getLast?_cons, List.getLast?_append]; done))

/-- A halt does not depend on the front block. -/
theorem term_halt_indep (a b : Nat) (ms : List Nat) (r : List (Nat × Nat)) (h : term a ms r = .halt) :
    term b ms r = .halt := by
  rcases r with _ | ⟨⟨_ | e, n⟩, rest⟩
  · simp only [term] at h; split at h <;> cases h
  · rcases n with _ | n
    · simp only [term] at h ⊢
      split at h <;> (try cases h) <;> rfl
    · cases h
  · cases h

/-- When `norm` uses up a list that ends with the group `(d, x)`, the last passed group is at least `x - 1` long,
or everything went into the front block. -/
theorem norm_used_last (d x : Nat) (hx : x ≠ 0) : ∀ (k : Nat) (L : List (Nat × Nat)), L.length ≤ k →
    ∀ n0 racc, (norm n0 racc (L ++ [(d, x)])).2.2 = [] →
      (norm n0 racc (L ++ [(d, x)])).2.1.reverse = [] ∨
      ∃ a T, (norm n0 racc (L ++ [(d, x)])).2.1.reverse = a :: T ∧ x ≤ a + 1 := by
  intro k
  induction k with
  | zero =>
    intro L hL n0 racc h
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rcases d with _ | d
    · obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
      right
      rw [show norm n0 racc ([] ++ [(0, m + 1)]) = norm n0 (m :: racc) [] by simp [norm], norm_stop _ _ [] rfl]
      exact ⟨m, racc, by simp, by omega⟩
    · rw [norm_stop _ _ _ (by simp [stops])] at h; simp at h
  | succ k ih =>
    intro L hL n0 racc h
    cases hs : stops (L ++ [(d, x)]) with
    | true => rw [norm_stop _ _ _ hs] at h; simp at h
    | false =>
      rcases stops_false hs with ⟨m, G', h'⟩ | ⟨n, G', h'⟩ | ⟨n, G', h'⟩
      · rcases L with _ | ⟨a, L⟩
        · exact ih [] (by simp) n0 racc h
        · obtain ⟨rfl, -⟩ := List.cons_eq_cons.mp (by simpa using h')
          have e : ∀ T, norm n0 racc ((0, m + 1) :: T) = norm n0 (m :: racc) T := fun T => by simp [norm]
          simp only [List.cons_append, e] at h ⊢
          exact ih L (by simp at hL; omega) n0 (m :: racc) h
      · rcases L with _ | ⟨a, _ | ⟨b, L⟩⟩
        · simp at h' <;> omega
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h'
          obtain ⟨rfl, ⟨rfl, rfl⟩, -⟩ := h'
          cases racc with
          | nil =>
            left
            rw [show norm n0 [] ([(0, 0)] ++ [(1, x)]) = norm (n0 + 1 + x) [] [] by simp [norm],
              norm_stop _ _ [] rfl]
            simp
          | cons r racc =>
            right
            rw [show norm n0 (r :: racc) ([(0, 0)] ++ [(1, x)]) = norm n0 ((r + 1 + x) :: racc) [] by simp [norm],
              norm_stop _ _ [] rfl]
            exact ⟨r + 1 + x, racc, by simp, by omega⟩
        · simp only [List.cons_append, List.cons.injEq] at h'
          obtain ⟨rfl, rfl, -⟩ := h'
          have hl : L.length ≤ k := by simp at hL; omega
          cases racc with
          | nil =>
            have e : ∀ T, norm n0 [] ((0, 0) :: (1, n) :: T) = norm (n0 + 1 + n) [] T := fun T => by simp [norm]
            simp only [List.cons_append, e] at h ⊢
            exact ih L hl _ _ h
          | cons r racc =>
            have e : ∀ T, norm n0 (r :: racc) ((0, 0) :: (1, n) :: T) = norm n0 ((r + 1 + n) :: racc) T :=
              fun T => by simp [norm]
            simp only [List.cons_append, e] at h ⊢
            exact ih L hl _ _ h
      · rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, L⟩⟩⟩
        · simp at h' <;> omega
        · simp at h' <;> omega
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h'
          obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, -⟩ := h'
          right
          rw [show norm n0 racc ([(0, 0), (0, 0)] ++ [(1, x)]) = norm n0 (x :: racc) [] by simp [norm],
            norm_stop _ _ [] rfl]
          exact ⟨x, racc, by simp, by omega⟩
        · simp only [List.cons_append, List.cons.injEq] at h'
          obtain ⟨rfl, rfl, rfl, -⟩ := h'
          have e : ∀ T, norm n0 racc ((0, 0) :: (0, 0) :: (1, n) :: T) = norm n0 (n :: racc) T :=
            fun T => by simp [norm]
          simp only [List.cons_append, e] at h ⊢
          exact ih L (by simp at hL; omega) _ _ h

/-- One arrival at the right part `S`: the bounce of `S` on its own (`none` if it halts). -/
def sstep (S : List (Nat × Nat)) : Option (List (Nat × Nat)) :=
  match bounceM 0 S with
  | .next n2 G2 => some (strip n2 G2)
  | _ => none

/-- The block in front of `S` (the last group of `A`) is merged into the front block in this bounce. -/
def intoFront (n0 : Nat) (A : List (Nat × Nat)) : Prop :=
  (∃ n1, bounceM n0 A = .next n1 []) ∨ ((norm n0 [] A).2.1 = [] ∧ (norm n0 [] A).2.2 = [])

theorem suffix_last {pre r L : List (Nat × Nat)} {x : Nat × Nat} (h : pre ++ r = L ++ [x]) (hr : r ≠ []) :
    ∃ r', r = r' ++ [x] := by
  obtain ⟨r', b, rfl⟩ := (List.eq_nil_or_concat r).resolve_left hr
  rw [List.concat_eq_append, ← List.append_assoc] at h
  obtain ⟨-, hb⟩ := List.append_inj' h rfl
  simp at hb; subst hb
  exact ⟨r', List.concat_eq_append⟩

/-- **The frame theorem.**  A bounce of `L ++ (d, x) :: S` (with `x ≠ 0`) either leaves `S` alone and keeps a
block of at least `x` in front of it, or it is an arrival at `S`: `S` makes its own step `sstep`, and the block in
front of it keeps at least `x - 1`; or the block is merged into the front block.  A halt is a halt of
`L ++ [(d, x)]` on its own, or a halt of `S` on its own. -/
theorem frame (n0 : Nat) (L : List (Nat × Nat)) (d x : Nat) (hx : x ≠ 0) (S : List (Nat × Nat)) :
    (bounceM n0 (L ++ (d, x) :: S) = .halt → bounceM n0 (L ++ [(d, x)]) = .halt ∨ sstep S = none) ∧
    (∀ n1 G1, bounceM n0 (L ++ (d, x) :: S) = .next n1 G1 →
      (∃ L' d' x', G1 = L' ++ (d', x') :: S ∧ x ≤ x') ∨
      (∃ L' d' x' S', sstep S = some S' ∧ G1 = L' ++ (d', x') :: S' ∧ x ≤ x' + 1) ∨
      intoFront n0 (L ++ [(d, x)])) := by
  have hna := norm_append S (d, x) hx (L.length) L (Nat.le_refl _) n0 []
  unfold bounceM
  rw [hna]
  obtain ⟨δ, M, r, h1, h2⟩ := norm_lin (S.length) S (Nat.le_refl _)
  have hs0 : bounceM 0 S = term δ M r := by unfold bounceM; rw [h1]; simp
  generalize hN : norm n0 [] (L ++ [(d, x)]) = N
  obtain ⟨nA, msA, rA⟩ := N
  simp only
  by_cases hrA : rA = []
  · subst hrA
    simp only [ite_true]
    rcases hm : msA.reverse with _ | ⟨a, T⟩
    · -- everything went into the front block
      have : msA = [] := List.reverse_eq_nil_iff.mp hm
      subst this
      rw [h1]
      refine ⟨fun h => Or.inr ?_, fun n1 G1 _ => Or.inr (Or.inr (Or.inr ?_))⟩
      · simp only at h
        simp [sstep, hs0, term_halt_indep _ δ _ _ h]
      · rw [hN]; exact ⟨rfl, rfl⟩
    · have hlast := norm_used_last d x hx (L.length) L (Nat.le_refl _) n0 []
      rw [hN] at hlast
      simp only [forall_const, hm] at hlast
      have hax : x ≤ a + 1 := by
        rcases hlast with h | ⟨a', T', h, h'⟩
        · cases h
        · cases h; exact h'
      rw [h2]
      have hT : T.reverse ++ (a + δ) :: M = T.reverse ++ (a + δ) :: M := rfl
      refine ⟨fun h => Or.inr ?_, fun n1 G1 h => Or.inr (Or.inl ?_)⟩
      · cases hs : term δ M r with
        | halt => simp [sstep, hs0, hs]
        | stuck => simp [sstep, hs0, hs]
        | next n2 G2 =>
          obtain ⟨n3, L', d', x', e, -⟩ := term_frame_next nA δ (a + δ) T.reverse M r n2 G2 hs
          rw [e] at h; cases h
      · cases hs : term δ M r with
        | halt =>
          have := term_frame_halt nA δ (a + δ) T.reverse M r hs
          rw [this] at h; cases h
        | stuck =>
          exact absurd (hs0.trans hs) (bounceM_ne_stuck 0 S)
        | next n2 G2 =>
          obtain ⟨n3, L', d', x', e, hb⟩ := term_frame_next nA δ (a + δ) T.reverse M r n2 G2 hs
          rw [e] at h
          obtain ⟨-, rfl⟩ := Res.next.inj h
          exact ⟨L', d', x', strip n2 G2, by simp [sstep, hs0, hs], rfl, by omega⟩
  · simp only [hrA, ite_false]
    obtain ⟨pre, hpre⟩ := norm_suffix n0 [] (L ++ [(d, x)])
    rw [hN] at hpre
    obtain ⟨r', rfl⟩ := suffix_last hpre hrA
    have hta := term_append nA msA r' (d, x) hx S
    rw [List.append_assoc, List.singleton_append, hta]
    have hb : bounceM n0 (L ++ [(d, x)]) = term nA msA (r' ++ [(d, x)]) := by unfold bounceM; rw [hN]
    rw [← hb]
    refine ⟨fun h => Or.inl ?_, fun n1 G1 h => ?_⟩
    · cases e : bounceM n0 (L ++ [(d, x)]) <;> rw [e] at h <;> simp [appendRes] at h
    · cases e : bounceM n0 (L ++ [(d, x)]) with
      | halt => rw [e] at h; cases h
      | stuck => rw [e] at h; cases h
      | next n1' G' =>
        rw [e] at h
        simp only [appendRes, Res.next.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hb] at e
        rcases term_last nA msA r' d x hx n1' G' e with rfl | ⟨g, hg, hgx⟩
        · exact Or.inr (Or.inr (Or.inl ⟨n1', by rw [hb, e]⟩))
        · obtain ⟨L', hL'⟩ := List.getLast?_eq_some_iff.mp hg
          left
          exact ⟨L', g.1, g.2, by rw [hL']; simp, hgx⟩

end H40361
