import Count
import TM.RLE

/-!
# 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA: a simulator that jumps to the counter's maximum

`go` runs the machine on a tape kept as runs of equal cells, with natural numbers of any size as lengths.  A sweep
over a run is one move.  In state C on a blank cell, when the cells to the left are a counter (`parse`), `jump`
takes it to its maximum at once: `count_max` of `Count.lean` gives the tape, and at least `k` steps for `k`
increments.  How far the jump may go is found by unverified code (`choose`); its answer is checked.

`go_sound`: the count returned by `go` is a number of steps the machine makes without a halt.
-/

namespace H164904

open TM

/-- One side of the tape, nearest cells first: `run b n s` is `n + 1` cells `b`, then `s`; `nil` is blank tape. -/
inductive S where
  | nil
  | run (b : Bool) (n : Nat) (s : S)

def dn : S → Tape
  | .nil => blank
  | .run b n s => rep (n + 1) [b] (dn s)

theorem rep_blank (n : Nat) : rep n [false] blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih]; exact cons_false_blank

theorem rep_snoc1 (n : Nat) (b : Bool) (T : Tape) : rep n [b] (cons b T) = cons b (rep n [b] T) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih]; rfl

/-- `n + 1` cells `b` in front. -/
@[inline] def pushN (b : Bool) (n : Nat) : S → S
  | .nil => if b then .run b n .nil else .nil
  | .run c m s => if b = c then .run b (n + m + 1) s else .run b n (.run c m s)

theorem dn_pushN (b : Bool) (n : Nat) (s : S) : dn (pushN b n s) = rep (n + 1) [b] (dn s) := by
  cases s with
  | nil => cases b with
    | true => rfl
    | false => exact (rep_blank (n + 1)).symm
  | run c m s =>
    simp only [pushN]
    split
    · rename_i h
      subst h
      simp only [dn]
      rw [show n + m + 1 + 1 = (n + 1) + (m + 1) by omega, rep_add]
    · rfl

/-- `n` cells `b` in front. -/
def pushAny (b : Bool) (n : Nat) (s : S) : S :=
  match n with
  | 0 => s
  | n + 1 => pushN b n s

theorem dn_pushAny (b : Bool) (n : Nat) (s : S) : dn (pushAny b n s) = rep n [b] (dn s) := by
  cases n with
  | zero => rfl
  | succ n => exact dn_pushN b n s

/-- The first cell. -/
@[inline] def hd : S → Bool
  | .nil => false
  | .run b _ _ => b

/-- All but the first cell. -/
@[inline] def tl : S → S
  | .nil => .nil
  | .run _ 0 s => s
  | .run b (n + 1) s => .run b n s

theorem dn_eq (s : S) : dn s = cons (hd s) (dn (tl s)) := by
  cases s with
  | nil => exact cons_false_blank.symm
  | run b n s => cases n <;> rfl

/-! ## Moves -/

theorem one_R {q q' : St} {w : Bool} (L : Tape) (r : S) (e : trans q (hd r) = some (w, .R, q')) :
    steps 1 ⟨L, dn r, q⟩ = some ⟨cons w L, dn (tl r), q'⟩ := by
  rw [dn_eq r]
  simp only [TM.steps, TM.step, cons_zero, e]
  rfl

theorem one_L {q q' : St} {w : Bool} (l r : S) (e : trans q (hd r) = some (w, .L, q')) :
    steps 1 ⟨dn l, dn r, q⟩ = some ⟨dn (tl l), cons (hd l) (cons w (dn (tl r))), q'⟩ := by
  rw [dn_eq r, dn_eq l]
  simp only [TM.steps, TM.step, cons_zero, e]
  rfl

theorem sweep_R {q : St} {b w : Bool} (e : trans q b = some (w, .R, q)) : ∀ (n : Nat) (L R : Tape),
    steps n ⟨L, rep n [b] R, q⟩ = some ⟨rep n [w] L, R, q⟩
  | 0, _, _ => rfl
  | n + 1, L, R => by
    have h1 : steps 1 ⟨L, rep (n + 1) [b] R, q⟩ = some ⟨cons w L, rep n [b] R, q⟩ := by
      simp only [TM.steps, TM.step, rep_succ, app_cons, app_nil, cons_zero, e]
      rfl
    have := steps_seq trans h1 (sweep_R e n (cons w L) R)
    rw [Nat.add_comm 1 n, rep_snoc1] at this
    exact this

theorem sweep_L {q : St} {b w : Bool} (e : trans q b = some (w, .L, q)) : ∀ (n : Nat) (L R : Tape),
    steps n ⟨rep n [b] L, cons b R, q⟩ = some ⟨L, cons b (rep n [w] R), q⟩
  | 0, _, _ => rfl
  | n + 1, L, R => by
    have h1 : steps 1 ⟨rep (n + 1) [b] L, cons b R, q⟩ = some ⟨rep n [b] L, cons b (cons w R), q⟩ := by
      simp only [TM.steps, TM.step, cons_zero, e]
      rfl
    have := steps_seq trans h1 (sweep_L e n L (cons w R))
    rw [Nat.add_comm 1 n, rep_snoc1] at this
    exact this

/-! ## Reading a counter -/

open Dg

/-- The digits from the low end up, consed on `acc` (so the highest digit comes first), the top, and the tape left of
the counter. -/
def parse : S → List Dg → Option (Top × List Dg × S)
  | .run true 2 (.run false (z + 1) s), acc => some (.lone, acc, pushAny false z s)
  | .run true a (.run false 0 (.run true b (.run false z s))), acc =>
    match a, b, z with
    | 2, 2, z + 1 => some (.d1, acc, pushAny false z s)
    | 1, 2, z + 1 => some (.d2, acc, pushAny false z s)
    | 2, 1, 0 => parse s (m :: acc)
    | 1, 1, 0 => parse s (o :: acc)
    | 2, 2, 0 => parse s (i :: acc)
    | 1, 2, 0 => parse s (t :: acc)
    | 2, 3, 0 => parse s (h :: acc)
    | _, _, _ => none
  | _, _ => none

theorem rep_ff (z : Nat) (T : Tape) : rep (z + 2) [false] T = app [false, false] (rep z [false] T) := rfl

theorem parse_sound (s : S) (acc : List Dg) : ∀ {p : Top} {ds : List Dg} {L : S}, parse s acc = some (p, ds, L) →
    ∃ e, ds = e ++ acc ∧ dn s = rest e.reverse (app (base p) (dn L)) := by
  fun_induction parse s acc <;> intro p ds L H
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at H
       obtain ⟨rfl, rfl, rfl⟩ := H
       refine ⟨[], rfl, ?_⟩
       simp only [dn_pushAny, List.reverse_nil, rest]
       rfl)
    | (cases H; done)
    | (rename_i ih
       obtain ⟨e, h1, h2⟩ := ih H
       refine ⟨e ++ [_], h1.trans (List.append_assoc e [_] _).symm, ?_⟩
       rw [List.reverse_append]
       simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, rest, ← h2]
       rfl)

/-- Digits at rest as runs, the lowest first. -/
def mk : List Dg → S → S
  | [], s => s
  | m :: l, s => .run true 2 (.run false 0 (.run true 1 (.run false 0 (mk l s))))
  | o :: l, s => .run true 1 (.run false 0 (.run true 1 (.run false 0 (mk l s))))
  | i :: l, s => .run true 2 (.run false 0 (.run true 2 (.run false 0 (mk l s))))
  | t :: l, s => .run true 1 (.run false 0 (.run true 2 (.run false 0 (mk l s))))
  | h :: l, s => .run true 2 (.run false 0 (.run true 3 (.run false 0 (mk l s))))

theorem dn_mk (l : List Dg) (s : S) : dn (mk l s) = rest l (dn s) := by
  induction l with
  | nil => rfl
  | cons d l ih => cases d <;> simp only [mk, dn, ih, rest] <;> rfl

/-- The top and the wall with `N` cells added. -/
def mkTop (p : Top) (N : Nat) (L : S) : S :=
  let w := pushAny true N L
  match p with
  | .lone => .run true 2 (.run false 1 w)
  | .d1 => .run true 2 (.run false 0 (.run true 2 (.run false 1 w)))
  | .d2 => .run true 1 (.run false 0 (.run true 2 (.run false 1 w)))

theorem dn_mkTop (p : Top) (N : Nat) (L : S) : dn (mkTop p N L) = app (base p) (ones N (dn L)) := by
  cases p <;> simp only [mkTop, dn, dn_pushAny] <;> rfl

/-! ## The jump -/

/-- How many digits above the lowest the jump may reset, and the number of increments: the digits from the low end up,
`T` is the largest value with the digits read so far, `v` their value, `pw` the next place value, `pend` says that a
3 still waits for a digit that can take its carry.  Nothing is proved about it. -/
def choose (z : Option Nat) : List Dg → Nat → (T v pw : Int) → (pend : Bool) → Option (Nat × Nat) → Option (Nat × Nat)
  | [], _, _, _, _, _, best => best
  | d :: l, j, T, v, pw, pend, best =>
    let v := v + dv d * pw
    let bad := d = h ∧ pend
    let pend : Bool := match d with | t => pend | h => true | _ => false
    let k := T - v
    let best := if d = h then none else best
    let best := if pend ∨ k ≤ 0 then best else
      match z with
      | none => some (j, k.toNat)
      | some z => if 2 * k.toNat ≤ z then some (j, k.toNat) else best
    if bad then none else choose z l (j + 1) (4 * T + 5) v (4 * pw) pend best

/-- The lowest digit counts as a pending 3 when it is 2. -/
def choose0 (z : Option Nat) : List Dg → Option (Nat × Nat)
  | [] => none
  | m :: _ => none
  | d :: l =>
    let k := (1 : Int) - dv d
    choose z l 1 9 (dv d) 4 (d == t || d == h) (if d == o && (match z with | none => true | some z => decide (2 ≤ z)) then some (0, k.toNat) else none)

/-- `n` blank cells off the right side. -/
def take0 (n : Nat) : S → Option S
  | .nil => some .nil
  | .run false c s => if n ≤ c + 1 then some (pushAny false (c + 1 - n) s) else none
  | _ => none

theorem take0_sound {n : Nat} {r r' : S} (H : take0 n r = some r') : dn r = zeros n (dn r') := by
  unfold take0 at H
  split at H
  · cases H; exact (rep_blank n).symm
  · split at H
    · cases H
      rw [dn_pushAny]
      unfold zeros
      rw [← rep_add]
      show rep _ _ _ = _
      congr 1
      omega
    · cases H
  · cases H

/-- The jump, for a tape whose left side is `1 0` and then `s`. -/
def jump (s r : S) : Option (S × S × Nat) :=
  match parse s [] with
  | none => none
  | some (p, ds, L) =>
    match choose0 (match r with | .run _ c _ => some (c + 1) | .nil => none) ds.reverse with
    | none => none
    | some (j, k) =>
      let Q := ds.take (ds.length - 1 - j)
      let ws := (ds.drop (ds.length - 1 - j)).take j
      let d := ds.getLastD m
      let N := cls (ws ++ [d]) + 2 * k - (7 * ws.length + 8)
      if ds = Q ++ ws ++ [d] ∧ h ∉ Q ∧ scan false (ws ++ [lowc d]) ≠ none ∧ d ≠ m ∧
          3 * (wv (ws ++ [d]) + k) = 2 * 4 ^ (ws.length + 1) - 5 ∧ N + (7 * ws.length + 8) = cls (ws ++ [d]) + 2 * k then
        match take0 (2 * k) r with
        | none => none
        | some r' => some (.run true 0 (.run false 0 (mk (i :: (Q ++ List.replicate ws.length t).reverse) (mkTop p N L))), r', k)
      else none

theorem jump_sound {s r l' r' : S} {k : Nat} (H : jump s r = some (l', r', k)) :
    ReachGe trans ⟨dn (.run true 0 (.run false 0 s)), dn r, .C⟩ ⟨dn l', dn r', .C⟩ k := by
  unfold jump at H
  split at H
  · cases H
  · rename_i p ds L hp
    split at H
    · cases H
    · rename_i j k0 _
      dsimp only at H
      generalize ds.take (ds.length - 1 - j) = Q at H
      generalize (ds.drop (ds.length - 1 - j)).take j = ws at H
      generalize ds.getLastD m = d at H
      generalize cls (ws ++ [d]) + 2 * k0 - (7 * ws.length + 8) = N at H
      split at H
      · rename_i hc
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
        split at H
        · cases H
        · rename_i r1 hr
          simp only [Option.some.injEq, Prod.mk.injEq] at H
          obtain ⟨rfl, rfl, rfl⟩ := H
          obtain ⟨e, h1, h2⟩ := parse_sound s [] hp
          rw [List.append_nil] at h1
          subst h1
          obtain ⟨n, hn, hs⟩ := count_max p Q c2 k0 ws d c3 c4 c5 N c6 (dn L) (dn r1)
          refine ⟨n, hn, ?_⟩
          rw [take0_sound hr]
          have e1 : dn (.run true 0 (.run false 0 s)) = app [true, false] (app (Rl d) (rest (Q ++ ws).reverse (app (base p) (dn L)))) := by
            show app [true, false] (dn s) = _
            rw [h2, c1, List.reverse_append]
            rfl
          have e2 : dn (.run true 0 (.run false 0 (mk (i :: (Q ++ List.replicate ws.length t).reverse) (mkTop p N L)))) =
              app [true, false] (app (Rl i) (rest (Q ++ List.replicate ws.length t).reverse (app (base p) (ones N (dn L))))) := by
            show app [true, false] (dn (mk _ _)) = _
            rw [dn_mk, dn_mkTop]
            rfl
          rw [e1, e2]
          exact hs
      · cases H

/-! ## The simulator -/

/-- One move without a jump; `none` if the machine halts. -/
@[inline] def mv (l r : S) (q : St) : Option (S × S × St) :=
  match trans q (hd r) with
  | none => none
  | some (w, .R, q') =>
    if q = q' then
      match r with
      | .run _ n r => some (pushN w n l, r, q')
      | .nil => some (pushN w 0 l, .nil, q')
    else some (pushN w 0 l, tl r, q')
  | some (w, .L, q') =>
    if q = q' then
      match l with
      | .run b n l =>
        if b = hd r then some (tl l, pushN (hd l) 0 (pushN w (n + 1) (tl r)), q')
        else some (tl (.run b n l), pushN b 0 (pushN w 0 (tl r)), q')
      | .nil => some (.nil, pushN false 0 (pushN w 0 (tl r)), q')
    else some (tl l, pushN (hd l) 0 (pushN w 0 (tl r)), q')

theorem mv_sound {l r l' r' : S} {q q' : St} (H : mv l r q = some (l', r', q')) :
    ReachGe trans ⟨dn l, dn r, q⟩ ⟨dn l', dn r', q'⟩ 0 := by
  unfold mv at H
  split at H
  · cases H
  · rename_i w q1 e
    have base : ReachGe trans ⟨dn l, dn r, q⟩ ⟨dn (pushN w 0 l), dn (tl r), q1⟩ 0 := by
      refine ⟨1, by omega, ?_⟩
      rw [dn_pushN]
      exact one_R (dn l) r e
    split at H
    · rename_i hq
      subst hq
      split at H
      · rename_i b n r0
        cases H
        refine ⟨n + 1, by omega, ?_⟩
        rw [dn_pushN]
        exact sweep_R e (n + 1) (dn l) (dn _)
      · cases H; exact base
    · cases H; exact base
  · rename_i w q1 e
    have base : ∀ l : S, ReachGe trans ⟨dn l, dn r, q⟩ ⟨dn (tl l), dn (pushN (hd l) 0 (pushN w 0 (tl r))), q1⟩ 0 := by
      intro l
      refine ⟨1, by omega, ?_⟩
      rw [dn_pushN, dn_pushN]
      exact one_L l r e
    split at H
    · rename_i hq
      subst hq
      split at H
      · rename_i b n l0
        split at H
        · rename_i hb
          cases H
          refine ⟨(n + 1) + 1, by omega, ?_⟩
          have h1 := sweep_L (b := b) (by rw [hb]; exact e) (n + 1) (dn l0) (dn (tl r))
          rw [dn_eq r, ← hb]
          refine steps_seq trans h1 ?_
          have h2 := one_L l0 (.run b 0 (pushN w n (tl r))) (by rw [← hb] at e; exact e)
          have h3 : dn (.run b 0 (pushN w n (tl r))) = cons b (rep (n + 1) [w] (dn (tl r))) := by
            show cons b (dn (pushN w n (tl r))) = _
            rw [dn_pushN]
          rw [h3] at h2
          refine h2.trans ?_
          rw [dn_pushN, dn_pushN]
          show some _ = some _
          congr 3
          show cons w (dn (pushN w n (tl r))) = _
          rw [dn_pushN]
          rfl
        · cases H; exact base (.run b n l0)
      · cases H; exact base .nil
    · cases H; exact base l

/-- `fuel` moves; the number returned counts steps of jumps only, and is 0 if the machine halts. -/
def go : Nat → S → S → St → Nat → Nat
  | 0, _, _, _, acc => acc
  | fuel + 1, l, r, q, acc =>
    let next := fun (_ : Unit) => match mv l r q with
      | none => 0
      | some (l, r, q) => go fuel l r q acc
    match q, l with
    | .C, .run true 0 (.run false 0 s) =>
      if hd r then next () else
      match jump s r with
      | some (l, r, k) => go fuel l r .C (acc + k)
      | none => next ()
    | _, _ => next ()

theorem go_sound (c : Config) : ∀ (fuel : Nat) (l r : S) (q : St) (acc : Nat),
    ReachGe trans c ⟨dn l, dn r, q⟩ acc → ∃ c', steps (go fuel l r q acc) c = some c' := by
  intro fuel
  induction fuel with
  | zero => intro l r q acc H; exact H.runs trans
  | succ fuel ih =>
    intro l r q acc H
    have next : ∃ c', steps (match mv l r q with | none => 0 | some (l, r, q) => go fuel l r q acc) c = some c' := by
      split
      · exact ⟨c, rfl⟩
      · rename_i e; exact ih _ _ _ _ (H.trans trans (mv_sound e))
    unfold go
    dsimp only
    split
    · split
      · exact next
      · split
        · rename_i e; exact ih _ _ _ _ (H.trans trans (jump_sound e))
        · exact next
    · exact next

/-- What the simulator counts from blank tape. -/
def count (fuel : Nat) : Nat := go fuel .nil .nil .A 0

theorem count_sound (fuel : Nat) {n : Nat} (H : n ≤ count fuel) : ∃ c, steps n init = some c := by
  obtain ⟨c, hc⟩ := go_sound init fuel .nil .nil .A 0 (ReachGe.refl trans _)
  have e : count fuel = n + (count fuel - n) := by omega
  unfold count at e
  rw [e] at hc
  exact steps_le trans hc

end H164904
