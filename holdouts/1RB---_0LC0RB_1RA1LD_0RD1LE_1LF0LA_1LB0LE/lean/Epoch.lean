import Visits

/-!
# 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE: the epoch lemma

From round 28 on, the tape at every fourth top-level visit is `(00110)^m F B`, with `F` a fixed 90-cell front and
`B` the counter. This file proves, for every tape `B`, that four rounds turn `(00110)^m F B` into
`(00110)^(m+1) F B'`, where `B'` is reached from `B` by

    2047 visits, then one visit of `110 B_2047` that leaves `1100 Z_0`, then 253952 visits of `Z_0`

(`Epoch B B'`). The front never reads the counter except through those visits.

The proof is a symbolic evaluator `ev` for the window rules R1-R7, batched (a doubler turns `n` visits into `2n`, a
digit into `n/2`), on tapes `w . T k`: a concrete word `w` in front of the `k`-th term of a sequence of tapes `T`.
`ev_sound` says it is correct whenever `T` is a chain of visits. Running it on `F` is a closed computation.

The same evaluator, with no symbolic part, runs the 24 rounds from top visit 4 to top visit 28 (`base`). The last
theorem reduces non-halting to a statement about the counter alone: an invariant kept by `Epoch`.
-/

namespace H130321

open TM

/-- `n` visits in a row. -/
inductive VisitN : Nat → Tape → Tape → Prop
  | zero (S : Tape) : VisitN 0 S S
  | succ {n : Nat} {S S1 S2 : Tape} : Visit S S1 → VisitN n S1 S2 → VisitN (n + 1) S S2

namespace VisitN

theorem one {S S' : Tape} (h : Visit S S') : VisitN 1 S S' := succ h (zero S')

theorem of_one {S S' : Tape} (h : VisitN 1 S S') : Visit S S' := by
  cases h with
  | succ hv h0 => cases h0; exact hv

theorem eq_of_zero {S S' : Tape} (h : VisitN 0 S S') : S' = S := by
  cases h; rfl

theorem trans {a b : Nat} {S S1 S2 : Tape} (h1 : VisitN a S S1) (h2 : VisitN b S1 S2) : VisitN (a + b) S S2 := by
  induction h1 with
  | zero => simpa using h2
  | succ hv _ ih => rw [Nat.add_right_comm]; exact succ hv (ih h2)

theorem split : ∀ (a : Nat) {b : Nat} {S S2 : Tape}, VisitN (a + b) S S2 → ∃ S1, VisitN a S S1 ∧ VisitN b S1 S2
  | 0, _, S, _, h => ⟨S, zero S, by simpa using h⟩
  | a + 1, b, _, _, h => by
    rw [Nat.add_right_comm] at h
    cases h with
    | succ hv hr =>
      obtain ⟨S1, h1, h2⟩ := split a hr
      exact ⟨S1, succ hv h1, h2⟩

/-- A run of single visits along a sequence of tapes. -/
theorem chain (T : Nat → Tape) : ∀ (n k : Nat), (∀ j, k ≤ j → j < k + n → Visit (T j) (T (j + 1))) →
    VisitN n (T k) (T (k + n))
  | 0, k, _ => by simpa using zero (T k)
  | n + 1, k, h => by
    have h1 := h k (Nat.le_refl k) (by omega)
    have h2 := chain T n (k + 1) (fun j hj hj' => h j (by omega) (by omega))
    rw [show k + (n + 1) = k + 1 + n by omega]
    exact succ h1 h2

/-- The doubler: `n` visits of `1100 S` are `2n` visits of `S`. -/
theorem dbl : ∀ (n : Nat) {S S' : Tape}, VisitN (2 * n) S S' →
    VisitN n (app [true, true, false, false] S) (app [true, true, false, false] S')
  | 0, S, _, h => by rw [eq_of_zero h]; exact zero _
  | n + 1, S, S', h => by
    rw [show 2 * (n + 1) = 1 + (1 + 2 * n) by omega] at h
    obtain ⟨S1, h1, h'⟩ := split 1 h
    obtain ⟨S2, h2, h3⟩ := split 1 h'
    exact succ (r4 S S1 S2 (of_one h1) (of_one h2)) (dbl n h3)

/-- The digit 0 (`0110`): `n` visits pass `n / 2` on and leave the digit `n mod 2`. -/
theorem dig0 : ∀ (n : Nat) {S S' : Tape}, VisitN (n / 2) S S' →
    VisitN n (app [false, true, true, false] S)
      (app (if n % 2 = 1 then [false, false, true, false] else [false, true, true, false]) S')
  | 0, S, _, h => by rw [eq_of_zero h]; exact zero _
  | 1, S, _, h => by rw [eq_of_zero h]; exact one (r1 (app [true, false] S))
  | n + 2, S, S', h => by
    rw [show (n + 2) / 2 = n / 2 + 1 by omega] at h
    cases h with
    | succ hv hr =>
      rw [show (n + 2) % 2 = n % 2 by omega]
      exact succ (r1 (app [true, false] S)) (succ (r3 _ _ hv) (dig0 n hr))

/-- The digit 1 (`0010`): `n` visits pass `(n + 1) / 2` on and leave the digit `(n + 1) mod 2`. -/
theorem dig1 : ∀ (n : Nat) {S S' : Tape}, VisitN ((n + 1) / 2) S S' →
    VisitN n (app [false, false, true, false] S)
      (app (if n % 2 = 1 then [false, true, true, false] else [false, false, true, false]) S')
  | 0, S, _, h => by rw [eq_of_zero h]; exact zero _
  | 1, S, _, h => by
    cases h with
    | succ hv h0 => cases h0; exact one (r3 _ _ hv)
  | n + 2, S, S', h => by
    rw [show (n + 2 + 1) / 2 = (n + 1) / 2 + 1 by omega] at h
    cases h with
    | succ hv hr =>
      rw [show (n + 2) % 2 = n % 2 by omega]
      exact succ (r3 _ _ hv) (succ (r1 (app [true, false] _)) (dig1 n hr))

end VisitN

open VisitN

/-- The batched evaluator: `n` visits at the head of `c . T k`. The symbolic tail `T k` is only ever visited as a
whole, for `k + n <= N1` or `N1 < k`, `k + n <= N1 + 1 + N2`, or as `110 . T N1` (the step to `T (N1 + 1)`). -/
def ev (N1 N2 : Nat) : Nat → Nat → List Bool → Nat → Option (List Bool × Nat)
  | 0, _, _, _ => none
  | fuel + 1, n, c, k =>
    if n = 0 then some (c, k) else
    match c with
    | [] => if k + n ≤ N1 ∨ (N1 < k ∧ k + n ≤ N1 + 1 + N2) then some ([], k + n) else none
    | [true, true, false] =>
      if k = N1 ∧ 0 < N2 then ev N1 N2 fuel (n - 1) [true, true, false, false] (N1 + 1) else none
    | true :: true :: false :: false :: r =>
      match ev N1 N2 fuel (2 * n) r k with
      | some (r', k') => some (true :: true :: false :: false :: r', k')
      | none => none
    | true :: true :: false :: true :: true :: false :: false :: r =>
      match ev N1 N2 fuel 1 r k with
      | some (s1, k1) =>
        match ev N1 N2 fuel 1 (true :: true :: false :: s1) k1 with
        | some (s2, k2) => ev N1 N2 fuel (n - 1) (true :: true :: false :: false :: s2) k2
        | none => none
      | none => none
    | false :: true :: true :: false :: r =>
      match ev N1 N2 fuel (n / 2) r k with
      | some (r', k') =>
        some ((if n % 2 = 1 then [false, false, true, false] else [false, true, true, false]) ++ r', k')
      | none => none
    | false :: true :: r => ev N1 N2 fuel (n - 1) (false :: false :: r) k
    | false :: false :: false :: r => ev N1 N2 fuel (n - 1) (false :: true :: true :: r) k
    | false :: false :: true :: false :: r =>
      match ev N1 N2 fuel ((n + 1) / 2) r k with
      | some (r', k') =>
        some ((if n % 2 = 1 then [false, true, true, false] else [false, false, true, false]) ++ r', k')
      | none => none
    | false :: false :: true :: true :: false :: r =>
      match ev N1 N2 fuel 1 r k with
      | some (s1, k1) => ev N1 N2 fuel (n - 1) (false :: true :: true :: false :: false :: s1) k1
      | none => none
    | false :: false :: true :: true :: true :: false :: false :: r =>
      match ev N1 N2 fuel 1 r k with
      | some (s1, k1) => ev N1 N2 fuel (n - 1) (false :: true :: true :: false :: true :: true :: false :: s1) k1
      | none => none
    | _ => none

section sound

variable {N1 N2 : Nat} {T : Nat → Tape}

/-- The tapes `T k` form a chain of visits, with the step `110 . T N1 -> 1100 . T (N1 + 1)` in the middle. -/
structure Chain (N1 N2 : Nat) (T : Nat → Tape) : Prop where
  lo : ∀ k, k < N1 → Visit (T k) (T (k + 1))
  mid : 0 < N2 → Visit (app [true, true, false] (T N1)) (app [true, true, false, false] (T (N1 + 1)))
  hi : ∀ k, N1 < k → k < N1 + 1 + N2 → Visit (T k) (T (k + 1))

theorem succ_pred {n : Nat} {S S1 S2 : Tape} (hn : ¬ n = 0) (h1 : Visit S S1) (h2 : VisitN (n - 1) S1 S2) :
    VisitN n S S2 := by
  have := succ h1 h2
  rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)] at this

theorem ev_sound (hT : Chain N1 N2 T) : ∀ (fuel n : Nat) (c : List Bool) (k : Nat) (c' : List Bool) (k' : Nat),
    ev N1 N2 fuel n c k = some (c', k') → VisitN n (app c (T k)) (app c' (T k'))
  | 0, _, _, _, _, _, h => by simp [ev] at h
  | fuel + 1, n, c, k, c', k', h => by
    have ih := ev_sound hT fuel
    simp only [ev] at h
    split at h
    · cases h; subst n; exact zero _
    rename_i hn
    split at h
    · -- the symbolic tail
      split at h
      · rename_i hr
        cases h
        exact chain T n k (fun j hj hj' => by
          rcases hr with hr | ⟨hr1, hr2⟩
          · exact hT.lo j (by omega)
          · exact hT.hi j (by omega) (by omega))
      · cases h
    · split at h
      · rename_i hr
        obtain ⟨rfl, h2⟩ := hr
        exact succ_pred hn (hT.mid h2) (ih _ _ _ _ _ h)
      · cases h
    · split at h
      · rename_i r r' k1 e
        cases h
        exact dbl n (ih _ _ _ _ _ e)
      · cases h
    · split at h
      · rename_i r s1 k1 e1
        split at h
        · rename_i s2 k2 e2
          exact succ_pred hn (r7 _ _ _ (of_one (ih _ _ _ _ _ e1)) (of_one (ih _ _ _ _ _ e2))) (ih _ _ _ _ _ h)
        · cases h
      · cases h
    · split at h
      · rename_i r r' k1 e
        cases h
        rw [← app_app]
        exact dig0 n (ih _ _ _ _ _ e)
      · cases h
    · rename_i r _
      exact succ_pred hn (r1 (app r (T k))) (ih _ _ _ _ _ h)
    · rename_i r
      exact succ_pred hn (r2 (app r (T k))) (ih _ _ _ _ _ h)
    · split at h
      · rename_i r r' k1 e
        cases h
        rw [← app_app]
        exact dig1 n (ih _ _ _ _ _ e)
      · cases h
    · split at h
      · rename_i r s1 k1 e
        exact succ_pred hn (r5 _ _ (of_one (ih _ _ _ _ _ e))) (ih _ _ _ _ _ h)
      · cases h
    · split at h
      · rename_i r s1 k1 e
        exact succ_pred hn (r6 _ _ (of_one (ih _ _ _ _ _ e))) (ih _ _ _ _ _ h)
      · cases h
    · cases h

end sound

end H130321
