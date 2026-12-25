import Queue

/-! # A cycle of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC with a short counter cannot halt

When the counter is used up at some block, everything behind that block stays as it is, whatever it is: the block loses
one `011`, the blocks before it grow by two (the first two leave, as always), and the next cycle start is reached. So
the machine can halt only in a cycle whose counter lasts to the end of the row. -/

namespace H29687

open TM

/-- The last unit of the counter is used at the block of half size `i + 1`; the tape `L` behind it is not read. -/
theorem last_unit (x i u v : Nat) (E : List Nat) (L : Tape) (h : lastOk v E) :
    ReachGe trans (bound (u + 1) v (half x (blk (i + 1) L)) (entries E (term 1)))
      (bound (x + 2) (u + 1) (half i L) (entries (v :: E) blank)) 0 := by
  have h1 := round_term E (u + 1) v 0 (half x (blk (i + 1) L)) h
  rw [blk_half] at h1 ⊢
  have h2 := open_step x u v (half i L) (entries E (term 0))
  obtain ⟨k, _, h3⟩ := round_zero E (u + 1) v (rep (x + 1) [false, true, true, false, true, true]
    (app [false, true, true, false, false, true, true] (half i L))) h
  have h4 := move_step x (u + 1) v (half i L) (entries E blank)
  exact ReachGe.of (steps_seq trans (steps_seq trans (steps_seq trans h1 h2) h3) h4) (Nat.zero_le _)

/-- An odd block `(011)^(2i+1) 0111`. -/
theorem half_eq (i : Nat) (X : Tape) :
    half i X = app [false, true, true] (blk i X) := by
  unfold half blk
  show rep i _ (app [false, true, true] (app [false, true, true, true] X)) = cons false (cons true (cons true _))
  rw [app_nil, rot011]
  rfl

/-- **A short counter leaves the end of the row alone.** The blocks are `A, B`, `mid` (at least four), then the block
`i + 1` and any tape `L` (sizes halved), and the counter is `2 |mid| - 3`. The machine reaches the next cycle start with
the counter `2A + 8B + 13`; the blocks of `mid` are one larger, the next block has lost one `011`, and `L` is as before. -/
theorem short_counter {A B i : Nat} {mid : List Nat} (L : Tape) (hA : 2 ≤ A) (hB : 1 ≤ B) (hlen : 4 ≤ mid.length)
    (hpos : ∀ e ∈ mid, 0 < e) :
    ReachGe trans (startC (2 * mid.length - 3) (blks (A :: B :: (mid ++ [i + 1])) L))
      (startC (2 * A + 8 * B + 13) (blks (mid.map (· + 1)) (app [false, true, true] (blk i L))))
      (24 * later (A :: B :: mid.dropLast)) := by
  obtain ⟨a, rfl⟩ : ∃ a, A = a + 2 := ⟨A - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  obtain ⟨ns, rfl⟩ := map_succ_pos _ hpos
  rw [List.length_map] at hlen
  obtain ⟨c, x, js, p, rfl⟩ : ∃ c x js p, ns = c :: x :: (js ++ [p]) := by
    match ns, hlen with
    | c :: x :: y :: r, _ =>
      exact ⟨c, x, (y :: r).dropLast, (y :: r).getLast (by simp), by rw [List.dropLast_concat_getLast]⟩
  have hj : 1 ≤ js.length := by simp at hlen; omega
  have h1 := arrive a b c 1 js x p (blk (i + 1) L) rfl (by omega)
  have hF : ∀ l : List Nat, lastOk 0 (l ++ [c + 2, b + 2, a + 3]) := fun l =>
    lastOk_append _ _ 0 (List.cons_ne_nil _ _) (show 0 < a + 3 by omega)
  have h2 : ReachGe trans
      (boundL (((x :: js).map (· + 2)).reverse ++ [c + 2, b + 2, a + 3]) (half p (blk (i + 1) L)) (term 1))
      (boundL ((p + 2) :: (((x :: js).map (· + 2)).reverse ++ [c + 2, b + 2, a + 3])) (half i L) blank) 0 := by
    have hp : ∀ e ∈ ((x :: js).map (· + 2)).reverse ++ [c + 2, b + 2, a + 3], 0 < e := by
      intro e he
      simp only [List.mem_append, List.mem_reverse, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨y, _, rfl⟩ | rfl | rfl | rfl <;> omega
    have hl : 2 ≤ (((x :: js).map (· + 2)).reverse ++ [c + 2, b + 2, a + 3]).length := by
      rw [List.length_append]; simp only [List.length_cons, List.length_nil]; omega
    generalize ((x :: js).map (· + 2)).reverse ++ [c + 2, b + 2, a + 3] = l at hp hl ⊢
    match l, hp, hl with
    | u :: v :: E, hp, _ =>
      obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by have := hp u List.mem_cons_self; omega⟩
      exact last_unit p i u' v E L (lastOk_of_pos E v (hp v (by simp)) fun e he => hp e (by simp [he]))
  have h3 := finishC (b + 2) (a + 2) ((p + 2) :: (((x :: js).map (· + 2)).reverse ++ [c + 2])) (half i L)
  have e1 : (p + 2) :: (((x :: js).map (· + 2)).reverse ++ [c + 2, b + 2, a + 3]) =
      (p + 2) :: (((x :: js).map (· + 2)).reverse ++ [c + 2]) ++ [b + 2, a + 3] := by simp
  have e2 : ((p + 2) :: (((x :: js).map (· + 2)).reverse ++ [c + 2])).reverse =
      ((c :: x :: (js ++ [p])).map (· + 1)).map (· + 1) := by simp
  have e3 : blks ((a + 2) :: (b + 1) :: (c + 1) :: (x + 1) :: js.map (· + 1)) (blk (p + 1) (blk (i + 1) L)) =
      blks ((a + 2) :: (b + 1) :: ((c :: x :: (js ++ [p])).map (· + 1) ++ [i + 1])) L := by
    have := blks_append ((a + 2) :: (b + 1) :: (c + 1) :: (x + 1) :: js.map (· + 1)) [p + 1, i + 1] L
    refine this.symm.trans (congrArg (fun l => blks l L) ?_)
    simp
  have e4 : ((c :: x :: (js ++ [p])).map (· + 1)).dropLast = (c + 1) :: (x + 1) :: js.map (· + 1) := by
    have : (c :: x :: (js ++ [p])).map (· + 1) = ((c + 1) :: (x + 1) :: js.map (· + 1)) ++ [p + 1] := by simp
    rw [this, List.dropLast_concat]
  have e5 : 2 * ((c :: x :: (js ++ [p])).map (· + 1)).length - 3 = 1 + 2 * (js.length + 1) := by
    simp only [List.length_map, List.length_cons, List.length_append, List.length_nil]; omega
  rw [e1] at h2
  rw [e2] at h3
  rw [e3] at h1
  have h4 := ReachGe.trans trans (ReachGe.trans trans h1 h2) h3
  rw [show 8 * (b + 2) + 2 * (a + 2) + 5 = 2 * (a + 2) + 8 * (b + 1) + 13 by omega] at h4
  rw [e4, e5, ← half_eq]
  generalize 24 * later _ = Z at h4 ⊢
  exact ReachGe.mono trans h4 (Nat.le_succ _)

end H29687

#print axioms H29687.short_counter
