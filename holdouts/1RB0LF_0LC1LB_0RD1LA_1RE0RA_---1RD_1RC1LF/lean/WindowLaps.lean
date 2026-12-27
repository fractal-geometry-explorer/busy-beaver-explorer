import Std.Data.HashMap

/-!
# Many laps at once on the bits of the window

`Lap.lean`: one lap replaces the bits W of the window, listed from the right end, by inc (not W).  Read with the three states of
LAP_COUNTER.md section 9 this is `tr .f W`, and the carry stays in the window when the reading ends in `.k` (then only the complement is
left, also for every bit further out).  So the laps of a block of bits depend on the blocks nearer to the right end only through the laps
at which their carry gets out.  `G` uses that: it runs the inner blocks until their carry leaves, applies the reading to the next block,
and remembers for every prefix it has seen how many laps the carry stays inside and what is there then.

`G_spec`: whatever is remembered, the answers are those of the laps done one after the other (`laps`).
-/

namespace H147101

inductive S3 | f | g | k deriving DecidableEq, Repr

def tr : S3 → List Bool → List Bool × S3
  | s, [] => ([], s)
  | .f, v :: l => let r := tr (if v then .g else .f) l; ((!v) :: r.1, r.2)
  | .g, v :: l => let r := tr (if v then .f else .k) l; (v :: r.1, r.2)
  | .k, v :: l => let r := tr .k l; ((!v) :: r.1, r.2)

abbrev Bl := List (List Bool)

structure Ex where
  d : Nat
  q : Bl
  s : S3

abbrev Memo := Std.HashMap Bl Ex

inductive Res | ex (e : Ex) | stay (q : Bl) | bad

def flipN (d : Nat) (b : List Bool) : List Bool := if d % 2 = 0 then b else b.map (!·)

mutual
/-- run laps until one leaves the prefix, fewer than `lim` whole laps before it -/
def G : Bl → Nat → Memo → Res × Memo
  | [], lim, m => if lim = 0 then (.stay [], m) else (.ex ⟨0, [], .f⟩, m)
  | b :: inner, lim, m =>
    match m[b :: inner]? with
    | some e => if e.d < lim then (.ex e, m) else loop b inner inner 0 lim 100000 m
    | none =>
      match loop b inner inner 0 lim 100000 m with
      | (.ex e, m) => (.ex e, m.insert (b :: inner) e)
      | r => r
  termination_by P => (P.length, 0)
def loop (b : List Bool) (cur : Bl) (len : Bl) (t lim : Nat) (fuel : Nat) (m : Memo) : Res × Memo :=
  match fuel with
  | 0 => (.bad, m)
  | fuel + 1 =>
    if _h : cur.length = len.length then
    match G cur (lim - t) m with
    | (.stay q, m) => (.stay (flipN (lim - t) b :: q), m)
    | (.bad, m) => (.bad, m)
    | (.ex e, m) =>
      let r := tr e.s (flipN e.d b)
      if r.2 = .k then loop r.1 e.q len (t + e.d + 1) lim fuel m
      else (.ex ⟨t + e.d, r.1 :: e.q, r.2⟩, m)
    else (.bad, m)
  termination_by (len.length, fuel + 1)
  decreasing_by all_goals simp_wf; omega
end

def chunks (f : Nat) (l : List Bool) (acc : Bl) : Bl :=
  match f with
  | 0 => l :: acc
  | f + 1 => if l.length ≤ 8 then l :: acc else chunks f (l.drop 8) (l.take 8 :: acc)

def flat (P : Bl) : List Bool := P.foldl (fun acc b => b ++ acc) []

/-! ## The answers are right -/

theorem tr_append : ∀ (A : List Bool) (s : S3) (B : List Bool),
    tr s (A ++ B) = ((tr s A).1 ++ (tr (tr s A).2 B).1, (tr (tr s A).2 B).2)
  | [], s, B => by cases s <;> rfl
  | v :: A, .f, B => by simp [tr, tr_append A]
  | v :: A, .g, B => by simp [tr, tr_append A]
  | v :: A, .k, B => by simp [tr, tr_append A]

theorem tr_k : ∀ l : List Bool, tr .k l = (l.map (!·), .k)
  | [] => rfl
  | v :: l => by simp [tr, tr_k l]

/-- `n` laps, each with its carry stopping inside the bits -/
def laps : Nat → List Bool → Option (List Bool)
  | 0, W => some W
  | n + 1, W => match tr .f W with
    | (U, .k) => laps n U
    | _ => none

theorem laps_add : ∀ (a b : Nat) (W : List Bool), laps (a + b) W = (laps a W).bind (laps b)
  | 0, b, W => by simp [laps]
  | a + 1, b, W => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [laps]
    split
    · exact laps_add a b _
    · rfl

theorem laps_one {W U : List Bool} (h : tr .f W = (U, .k)) : laps 1 W = some U := by simp [laps, h]

theorem flipN_succ (d : Nat) (b : List Bool) : flipN d (b.map (!·)) = flipN (d + 1) b := by
  unfold flipN
  by_cases h : d % 2 = 0
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_left (by omega)]; simp [Function.comp_def]

theorem laps_outer : ∀ (d : Nat) (W Q b : List Bool), laps d W = some Q → laps d (W ++ b) = some (Q ++ flipN d b)
  | 0, W, Q, b, h => by simp [laps] at h; subst h; rfl
  | d + 1, W, Q, b, h => by
    simp only [laps] at h ⊢
    split at h
    · rename_i U e
      have := laps_outer d U Q (b.map (!·)) h
      rw [tr_append, e, tr_k]
      dsimp only
      rw [this, flipN_succ]
    · cases h

theorem flat_foldl (P : Bl) (acc : List Bool) : P.foldl (fun acc b => b ++ acc) acc = flat P ++ acc := by
  induction P generalizing acc with
  | nil => rfl
  | cons b P ih =>
    unfold flat
    simp only [List.foldl_cons, List.append_nil]
    rw [ih, ih b, List.append_assoc]

theorem flat_cons (b : List Bool) (P : Bl) : flat (b :: P) = flat P ++ b := by
  conv => lhs; unfold flat
  rw [List.foldl_cons, List.append_nil, flat_foldl]

structure ExOK (P : Bl) (e : Ex) : Prop where
  h : ∃ Q, laps e.d (flat P) = some Q ∧ tr .f Q = (flat e.q, e.s) ∧ e.s ≠ .k

def MemoOK (m : Memo) : Prop := ∀ P e, m[P]? = some e → ExOK P e

theorem MemoOK.empty : MemoOK ∅ := by intro P e h; simp at h

theorem MemoOK.insert {m : Memo} (hm : MemoOK m) {P : Bl} {e : Ex} (h : ExOK P e) : MemoOK (m.insert P e) := by
  intro P' e' h'
  rw [Std.HashMap.getElem?_insert] at h'
  split at h'
  · rename_i hp
    simp only [beq_iff_eq] at hp
    simp only [Option.some.injEq] at h'
    subst hp; subst h'; exact h
  · exact hm _ _ h'

def ResOK (P : Bl) (lim : Nat) : Res → Prop
  | .stay q => laps lim (flat P) = some (flat q)
  | .ex e => e.d < lim ∧ ExOK P e
  | .bad => True

theorem loop_spec {n : Nat} (hG : ∀ P : Bl, P.length = n → ∀ lim m, MemoOK m → ResOK P lim (G P lim m).1 ∧ MemoOK (G P lim m).2)
    (b0 : List Bool) (P0 : Bl) (len : Bl) (hl : len.length = n) (lim : Nat) :
    ∀ (fuel : Nat) (b : List Bool) (cur : Bl) (t : Nat) (m : Memo), MemoOK m → t ≤ lim →
      laps t (flat (b0 :: P0)) = some (flat cur ++ b) →
      ResOK (b0 :: P0) lim (loop b cur len t lim fuel m).1 ∧ MemoOK (loop b cur len t lim fuel m).2
  | 0, b, cur, t, m, hm, ht, h => by
    rw [loop.eq_def]; exact ⟨trivial, hm⟩
  | fuel + 1, b, cur, t, m, hm, ht, h => by
    rw [loop.eq_def]
    dsimp only
    split
    · rename_i hc
      have hg := hG cur (by omega) (lim - t) m hm
      split
      · rename_i q m' he
        rw [he] at hg
        refine ⟨?_, hg.2⟩
        have h1 : laps (lim - t) (flat cur) = some (flat q) := hg.1
        have h2 := laps_outer _ _ _ b h1
        show laps lim _ = _
        rw [flat_cons (flipN _ b) q, ← h2]
        have h3 := laps_add t (lim - t) (flat (b0 :: P0))
        rw [h, show t + (lim - t) = lim by omega] at h3
        exact h3
      · rename_i m' he
        rw [he] at hg
        exact ⟨trivial, hg.2⟩
      · rename_i e m' he
        rw [he] at hg
        obtain ⟨⟨hd, ⟨Q, hq1, hq2, hq3⟩⟩, hm'⟩ := hg
        have h2 := laps_outer _ _ _ b hq1
        have h3 := laps_add t e.d (flat (b0 :: P0))
        rw [h, Option.bind_some, h2] at h3
        have h4 := tr_append Q .f (flipN e.d b)
        rw [hq2] at h4
        split
        · rename_i hk
          refine loop_spec hG b0 P0 len hl lim fuel _ _ _ _ hm' (by omega) ?_
          rw [laps_add, h3, Option.bind_some]
          exact laps_one (by rw [h4, hk])
        · rename_i hk
          refine ⟨⟨by show t + e.d < lim; omega, ⟨_, h3, ?_, hk⟩⟩, hm'⟩
          rw [h4, flat_cons]
    · exact ⟨trivial, hm⟩

theorem G_spec : ∀ (n : Nat) (P : Bl), P.length = n → ∀ lim m, MemoOK m →
    ResOK P lim (G P lim m).1 ∧ MemoOK (G P lim m).2
  | 0, P, hP, lim, m, hm => by
    have : P = [] := List.eq_nil_of_length_eq_zero hP
    subst this
    rw [G.eq_def]
    dsimp only
    split
    · rename_i h; subst h; exact ⟨rfl, hm⟩
    · refine ⟨⟨by show 0 < lim; omega, ⟨[], rfl, rfl, by simp⟩⟩, hm⟩
  | n + 1, P, hP, lim, m, hm => by
    match P, hP with
    | b :: inner, hP =>
      have hi : inner.length = n := by simpa using hP
      have hl := loop_spec (G_spec n) b inner inner hi lim 100000 b inner 0 m hm (Nat.zero_le _) (by rw [flat_cons]; rfl)
      rw [G.eq_def]
      dsimp only
      split
      · rename_i e he
        split
        · rename_i hd; exact ⟨⟨hd, hm _ _ he⟩, hm⟩
        · exact hl
      · split
        · rename_i e m' hh
          rw [hh] at hl
          exact ⟨hl.1, hl.2.insert hl.1.2⟩
        · exact hl

theorem chunks_spec : ∀ (f : Nat) (l : List Bool) (acc : Bl), flat (chunks f l acc) = flat acc ++ l
  | 0, l, acc => flat_cons l acc
  | f + 1, l, acc => by
    unfold chunks
    split
    · exact flat_cons l acc
    · rw [chunks_spec f, flat_cons, List.append_assoc, List.take_append_drop]

end H147101
