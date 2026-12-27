import StepCount

/-!
# A fast program for the list under the signal

`runs_of_signal` needs the first `k` words of the signal applied to the 59 blocks of round 80.  Block after block, the
whole row of moves is sent through one block, and what comes out is the row for the next block.  A row keeps a stretch
of `g` moves `s` as one number (`Row`), and the usual blocks 5, 6 and 2 3 let such a stretch through at once
(`sGo`).  Everything else goes through `ev`, so the program needs only `ev_sound`.  The leftmost block (`tipLoop`) turns
moves into new blocks; each new block is then passed by the rest of the row in the same way.

* `Pass`: what it means that a word goes through some blocks and comes out as another word.
* `pass_sound`, `blocks_sound`, `tipLoop_sound`: the program is right.
* `runs_of_check`: if the program succeeds on `n` periods of the signal, the machine makes that many steps.
-/

namespace H45336

open TM

/-- A row of moves; `s g t` is `g` times the move `s`, then `t`, and `h g t` is `h`, then `g` times `s`, then `t`. -/
inductive Row where
  | nil
  | s (g : Nat) (t : Row)
  | h (g : Nat) (t : Row)
  | o (a : Op) (t : Row)

/-- The word a row stands for. -/
def Row.den : Row → List Op
  | .nil => []
  | .s g t => List.replicate g .s ++ t.den
  | .h g t => .h :: (List.replicate g .s ++ t.den)
  | .o a t => a :: t.den

/-- The word of a row that is stored last move first. -/
def Row.rd : Row → List Op
  | .nil => []
  | .s g t => t.rd ++ List.replicate g .s
  | .h g t => t.rd ++ (.h :: List.replicate g .s)
  | .o a t => t.rd ++ [a]

@[inline] def pushS (g : Nat) : Row → Row
  | .h g' t => .h (g' + g) t
  | .s g' t => .s (g' + g) t
  | t => .s g t

theorem pushS_rd (g : Nat) (t : Row) : (pushS g t).rd = t.rd ++ List.replicate g .s := by
  cases t <;> simp [pushS, Row.rd]

def pushW : List Op → Row → Row
  | [], t => t
  | .s :: w, t => pushW w (pushS 1 t)
  | .h :: w, t => pushW w (.h 0 t)
  | a :: w, t => pushW w (.o a t)

theorem pushW_rd (w : List Op) (t : Row) : (pushW w t).rd = t.rd ++ w := by
  induction w generalizing t with
  | nil => simp [pushW]
  | cons a w ih => cases a <;> simp [pushW, ih, pushS_rd, Row.rd]

/-- Turn a row around, in front of `out`. -/
def Row.rev : Row → Row → Row
  | .nil, out => out
  | .s g t, out => t.rev (.s g out)
  | .h g t, out => t.rev (.h g out)
  | .o a t, out => t.rev (.o a out)

theorem Row.rev_den (a out : Row) : (a.rev out).den = a.rd ++ out.den := by
  induction a generalizing out with
  | nil => rfl
  | s g t ih => simp [Row.rev, ih, Row.den, Row.rd]
  | h g t ih => simp [Row.rev, ih, Row.den, Row.rd]
  | o a t ih => simp [Row.rev, ih, Row.den, Row.rd]

/-- The word `u` goes through the blocks `X`, comes out as `w` and leaves the blocks `Y`, whatever lies further left. -/
def Pass (u : List Op) (X : List Nat) (w : List Op) (Y : List Nat) : Prop :=
  ∀ L L', L ≠ [] → Wd w L (some L') → Wd u (X ++ L) (some (Y ++ L'))

theorem Pass.nil (X : List Nat) : Pass [] X [] X := by
  intro L L' _ h
  obtain rfl : L' = L := by simpa [Wd] using h
  rfl

theorem Pass.trans {u v w w' : List Op} {X Y Z : List Nat} (h : Pass u X w Y) (k : Pass v Y w' Z) :
    Pass (u ++ v) X (w ++ w') Z := by
  intro L L' hL hw
  rcases hw.append with ⟨_, e⟩ | ⟨L1, h1, h2⟩
  · cases e
  · exact (h L L1 hL h1).join (k L1 L' (h1.ne hL) h2)

theorem Pass.empty (u : List Op) : Pass u [] u [] := fun _ _ _ h => h

/-- A word through the blocks `X`, then what comes out through `X'`. -/
theorem Pass.stack {u v w : List Op} {X Y X' Y' : List Nat} (h : Pass u X v Y) (k : Pass v X' w Y') :
    Pass u (X ++ X') w (Y ++ Y') := by
  intro L L' hL hw
  rw [List.append_assoc, List.append_assoc]
  exact h _ _ (by simp [hL]) (k L L' hL hw)

theorem Pass.of_ev {f : Nat} {a : Op} {X Y : List Nat} {w : List Op} (h : ev f a X = some (w, Y)) : Pass [a] X w Y :=
  fun _ _ hL hw => .inr ⟨_, ev_sound h hL hw, rfl⟩

/-! ## One block -/

/-- `ev`, with the usual cases looked up. -/
def evq : Op → List Nat → Option (List Op × List Nat)
  | .h, [5] => some ([.s, .h], [6])
  | .h, [6] => some ([.s, .h], [3, 3])
  | .h, [2, 3] => some ([], [3, 4])
  | .s, [3, 3] => some ([], [6])
  | .s, [3, 4] => some ([], [7])
  | .s, [7] => some ([.s, .h], [5])
  | a, X => ev 60 a X

theorem evq_eq (a : Op) (X : List Nat) : evq a X = ev 60 a X := by
  unfold evq
  split <;> first | rfl | decide +kernel

/-- `g` times `s` on the blocks `X`; `a` is what came out before, last move first. -/
def sGo : Nat → List Nat → Row → Option (List Nat × Row)
  | 0, X, a => some (X, a)
  | g + 1, X, a =>
    match X with
    | [] => some ([], pushS (g + 1) a)
    | [5] => some ([5], pushS (g + 1) a)
    | [6] => some (if g % 2 = 0 then [2, 3] else [6], pushS (g + 1) a)
    | [2, 3] => some (if g % 2 = 0 then [6] else [2, 3], pushS (g + 1) a)
    | X =>
      match evq .s X with
      | none => none
      | some (v, Y) => sGo g Y (pushW v a)

theorem s_five (g : Nat) : Pass (List.replicate g .s) [5] (List.replicate g .s) [5] := by
  induction g with
  | zero => exact Pass.nil _
  | succ g ih => exact (Pass.of_ev (f := 30) (a := .s) (w := [.s]) (by decide +kernel)).trans ih

theorem s_six (g : Nat) :
    Pass (List.replicate g .s) [6] (List.replicate g .s) (if g % 2 = 0 then [6] else [2, 3]) ∧
    Pass (List.replicate g .s) [2, 3] (List.replicate g .s) (if g % 2 = 0 then [2, 3] else [6]) := by
  induction g with
  | zero => exact ⟨Pass.nil _, Pass.nil _⟩
  | succ g ih =>
    have a := (Pass.of_ev (f := 30) (a := .s) (X := [6]) (Y := [2, 3]) (w := [.s]) (by decide +kernel)).trans ih.2
    have b := (Pass.of_ev (f := 30) (a := .s) (X := [2, 3]) (Y := [6]) (w := [.s]) (by decide +kernel)).trans ih.1
    rcases Nat.mod_two_eq_zero_or_one g with e | e
    · have e' : (g + 1) % 2 = 1 := by omega
      simp only [e, e', ite_true, ite_eq_right (show ¬(1 = 0) by decide)] at a b ⊢
      exact ⟨a, b⟩
    · have e' : (g + 1) % 2 = 0 := by omega
      simp only [e, e', ite_true, ite_eq_right (show ¬(1 = 0) by decide)] at a b ⊢
      exact ⟨a, b⟩

theorem sGo_sound {g : Nat} {X Y : List Nat} {a b : Row} (h : sGo g X a = some (Y, b)) :
    ∃ w, b.rd = a.rd ++ w ∧ Pass (List.replicate g .s) X w Y := by
  induction g generalizing X a with
  | zero =>
    simp only [sGo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, Pass.nil _⟩
  | succ g ih =>
    simp only [sGo] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, pushS_rd _ _, Pass.empty _⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, pushS_rd _ _, s_five _⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨_, pushS_rd _ _, ?_⟩
      have := (s_six (g + 1)).1
      rcases Nat.mod_two_eq_zero_or_one g with e | e
      · rw [ite_eq_right (by omega)] at this; rwa [ite_eq_left e]
      · rw [ite_eq_left (by omega)] at this; rwa [ite_eq_right (by omega)]
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨_, pushS_rd _ _, ?_⟩
      have := (s_six (g + 1)).2
      rcases Nat.mod_two_eq_zero_or_one g with e | e
      · rw [ite_eq_right (by omega)] at this; rwa [ite_eq_left e]
      · rw [ite_eq_left (by omega)] at this; rwa [ite_eq_right (by omega)]
    · split at h
      · cases h
      · rename_i v Z hv
        rw [evq_eq] at hv
        obtain ⟨w, e, k⟩ := ih h
        exact ⟨v ++ w, by rw [e, pushW_rd, List.append_assoc], (Pass.of_ev hv).trans k⟩

/-- Put a row behind one that is stored last move first. -/
def Row.onto : Row → Row → Row
  | .nil, a => a
  | .s g t, a => t.onto (pushS g a)
  | .h g t, a => t.onto (.h g a)
  | .o c t, a => t.onto (.o c a)

theorem Row.onto_rd (t a : Row) : (t.onto a).rd = a.rd ++ t.den := by
  induction t generalizing a with
  | nil => simp [Row.onto, Row.den]
  | s g t ih => simp [Row.onto, ih, pushS_rd, Row.den]
  | h g t ih => simp [Row.onto, ih, Row.rd, Row.den]
  | o c t ih => simp [Row.onto, ih, Row.rd, Row.den]

/-- Blocks that are better passed one after the other: three or more, two with a 5 or 6 in front, or none at all. -/
def apart : List Nat → Bool
  | [] => true
  | _ :: _ :: _ :: _ => true
  | [5, _] => true
  | [6, _] => true
  | _ => false

/-- A move `h` with `g` times `s` behind it on a usual block: `s h` comes out, then as many `s` as the first number. -/
def quick : List Nat → Nat → Option (Nat × List Nat)
  | [5], g + 2 => some (g + 2, if g % 2 = 0 then [6] else [2, 3])
  | [6], g + 2 => some (g + 1, if g % 2 = 0 then [2, 3] else [6])
  | [2, 3], g + 2 => some (g, [5])
  | _, _ => none

theorem quick_sound {X Y : List Nat} {g k : Nat} (h : quick X g = some (k, Y)) :
    Pass (.h :: List.replicate g .s) X ([.s, .h] ++ List.replicate k .s) Y := by
  unfold quick at h
  split at h
  · rename_i g
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := (Pass.of_ev (f := 30) (a := .h) (X := [5]) (Y := [6]) (w := [.s, .h]) (by decide +kernel)).trans
      (s_six (g + 2)).1
    rwa [Nat.add_mod_right] at this
  · rename_i g
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have a := (Pass.of_ev (f := 30) (a := .h) (X := [6]) (Y := [3, 3]) (w := [.s, .h]) (by decide +kernel)).trans
      ((Pass.of_ev (f := 30) (a := .s) (X := [3, 3]) (Y := [6]) (w := []) (by decide +kernel)).trans (s_six (g + 1)).1)
    rcases Nat.mod_two_eq_zero_or_one g with e | e
    · rw [ite_eq_right (by omega)] at a; rwa [ite_eq_left e]
    · rw [ite_eq_left (by omega)] at a; rwa [ite_eq_right (by omega)]
  · rename_i g
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact (Pass.of_ev (f := 30) (a := .h) (X := [2, 3]) (Y := [3, 4]) (w := []) (by decide +kernel)).trans
      ((Pass.of_ev (f := 30) (a := .s) (X := [3, 4]) (Y := [7]) (w := []) (by decide +kernel)).trans
      ((Pass.of_ev (f := 30) (a := .s) (X := [7]) (Y := [5]) (w := [.s, .h]) (by decide +kernel)).trans (s_five g)))
  · cases h

/-- The usual blocks 5, 6 and 2 3 as a type of three elements. -/
inductive Usual where
  | five | six | pair

def Usual.list : Usual → List Nat
  | .five => [5]
  | .six => [6]
  | .pair => [2, 3]

def usual : List Nat → Option Usual
  | [5] => some .five
  | [6] => some .six
  | [2, 3] => some .pair
  | _ => none

theorem usual_list {X : List Nat} {q : Usual} (h : usual X = some q) : X = q.list := by
  unfold usual at h
  split at h <;> cases h <;> rfl

/-- **The loop that does nearly all the work**: a usual block as long as each `h` has two `s` or more behind it.  It is
`quick` in place (`glide_sound`). -/
def glide : Row → Usual → Row → List Nat × Row × Row
  | .h g t, q, a =>
    if g < 2 then (q.list, a, .h g t) else
    match q with
    | .five => glide t (if g % 2 = 0 then .six else .pair) (.h g (pushS 1 a))
    | .six => glide t (if g % 2 = 0 then .pair else .six) (.h (g - 1) (pushS 1 a))
    | .pair => glide t .five (.h (g - 2) (pushS 1 a))
  | t, q, a => (q.list, a, t)

/-- One entry of a row on the blocks `X`. -/
def entry : Row → List Nat → Row → Option (List Nat × Row × Row)
  | .nil, _, _ => none
  | .s g t, X, a => (sGo g X a).map fun x => (x.1, x.2, t)
  | .h g t, X, a =>
    match evq .h X with
    | none => none
    | some (v, Y) => (sGo g Y (pushW v a)).map fun x => (x.1, x.2, t)
  | .o c t, X, a => (evq c X).map fun x => (x.2, pushW x.1 a, t)

/-- A row through the blocks `X`: the new blocks, what comes out, last move first, and the rest of the row if the
blocks should be passed one by one from there on. -/
def pass : Nat → Row → List Nat → Row → Option (List Nat × Row × Row)
  | 0, _, _, _ => none
  | f + 1, t, X, a =>
    match (match usual X with | some q => glide t q a | none => (X, a, t)) with
    | (X, a, .nil) => some (X, a, .nil)
    | (X, a, t) =>
      if apart X then some (X, a, t) else
      match entry t X a with
      | none => none
      | some (X, a, t) => pass f t X a

/-- What `pass_sound` says. -/
def PassOk (t : Row) (X : List Nat) (a : Row) (Y : List Nat) (b t' : Row) : Prop :=
  ∃ u w, t.den = u ++ t'.den ∧ b.rd = a.rd ++ w ∧ Pass u X w Y

theorem PassOk.stay {t t' : Row} {X Y : List Nat} {a b : Row} (h : some (X, a, t) = some (Y, b, t')) :
    PassOk t X a Y b t' := by
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨[], [], rfl, by simp, Pass.nil _⟩

theorem PassOk.refl (t : Row) (X : List Nat) (a : Row) : PassOk t X a X a t := .stay rfl

theorem PassOk.trans {t t1 t' : Row} {X Y Z : List Nat} {a b c : Row} (h : PassOk t X a Z c t1)
    (k : PassOk t1 Z c Y b t') : PassOk t X a Y b t' := by
  obtain ⟨u, w, e, e2, h⟩ := h
  obtain ⟨u', w', e', e2', k⟩ := k
  exact ⟨u ++ u', w ++ w', by rw [e, e', List.append_assoc], by rw [e2', e2, List.append_assoc], h.trans k⟩

theorem PassOk.quick {t a : Row} {X Y : List Nat} {g k : Nat} (h : quick X g = some (k, Y)) :
    PassOk (.h g t) X a Y (.h k (pushS 1 a)) t :=
  ⟨_, _, by simp [Row.den], by simp [Row.rd, pushS_rd], quick_sound h⟩

theorem glide_sound (t : Row) (q : Usual) (a : Row) :
    PassOk t q.list a (glide t q a).1 (glide t q a).2.1 (glide t q a).2.2 := by
  induction t generalizing q a with
  | nil => exact .refl _ _ _
  | s g t ih => exact .refl _ _ _
  | o c t ih => exact .refl _ _ _
  | h g t ih =>
    unfold glide
    split
    · exact .refl _ _ _
    · rename_i hg
      obtain ⟨g, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
      cases q
      · exact .trans (.quick (by simp only [Usual.list, H45336.quick, Nat.add_mod_right]; split <;> rfl)) (ih _ _)
      · exact .trans (.quick (by simp only [Usual.list, H45336.quick, Nat.add_mod_right]; split <;> rfl)) (ih _ _)
      · exact .trans (.quick rfl) (ih _ _)

theorem entry_sound {t t' : Row} {X Y : List Nat} {a b : Row} (h : entry t X a = some (Y, b, t')) :
    PassOk t X a Y b t' := by
  cases t with
  | nil => cases h
  | s g t =>
    simp only [entry, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨Z, c⟩, hs, rfl, rfl, rfl⟩ := h
    obtain ⟨w, e, k⟩ := sGo_sound hs
    exact ⟨_, w, rfl, e, k⟩
  | h g t =>
    simp only [entry] at h
    split at h
    · cases h
    · rename_i v Z hv
      rw [evq_eq] at hv
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨Z, c⟩, hs, rfl, rfl, rfl⟩ := h
      obtain ⟨w, e, k⟩ := sGo_sound hs
      exact ⟨_, _, by simp [Row.den], by rw [e, pushW_rd, List.append_assoc], (Pass.of_ev hv).trans k⟩
  | o c t =>
    simp only [entry, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨v, Z⟩, hv, rfl, rfl, rfl⟩ := h
    rw [evq_eq] at hv
    exact ⟨[c], v, by simp [Row.den], pushW_rd _ _, Pass.of_ev hv⟩

theorem pass_sound {f : Nat} {t t' : Row} {X Y : List Nat} {a b : Row} (h : pass f t X a = some (Y, b, t')) :
    PassOk t X a Y b t' := by
  induction f generalizing t X a with
  | zero => cases h
  | succ f ih =>
    have g : ∀ r : List Nat × Row × Row, r = (match usual X with | some q => glide t q a | none => (X, a, t)) →
        PassOk t X a r.1 r.2.1 r.2.2 := by
      rintro r rfl
      split
      · rename_i q hq
        rw [usual_list hq]; exact glide_sound _ _ _
      · exact .refl _ _ _
    simp only [pass] at h
    split at h
    · rename_i X1 a1 e
      exact (g _ e.symm).trans (.stay h)
    · rename_i X1 a1 t1 _ e
      refine (g _ e.symm).trans ?_
      split at h
      · exact .stay h
      · split at h
        · cases h
        · rename_i hv
          exact (entry_sound hv).trans (ih h)

/-- A row through one block after the other.  If a block falls apart on the way, the rest of the row takes its pieces
first, and then all that came out goes on. -/
def blocks : Nat → List Nat → Row → Option Row
  | 0, _, _ => none
  | _ + 1, _, .nil => some .nil
  | _ + 1, [], t => some t
  | f + 1, b :: B, t =>
    match pass f t [b] .nil with
    | none => none
    | some (X, c, t') =>
      match blocks f X t' with
      | none => none
      | some u => blocks f B (c.rev u)

theorem blocks_sound {f : Nat} {B : List Nat} {t u : Row} (h : blocks f B t = some u) : ∃ Y, Pass t.den B u.den Y := by
  induction f generalizing B t u with
  | zero => simp [blocks] at h
  | succ f ih =>
    match B, t, h with
    | B, .nil, h => simp only [blocks, Option.some.injEq] at h; subst h; exact ⟨B, Pass.nil _⟩
    | [], .s g t, h => simp only [blocks, Option.some.injEq] at h; subst h; exact ⟨[], Pass.empty _⟩
    | [], .h g t, h => simp only [blocks, Option.some.injEq] at h; subst h; exact ⟨[], Pass.empty _⟩
    | [], .o c t, h => simp only [blocks, Option.some.injEq] at h; subst h; exact ⟨[], Pass.empty _⟩
    | b :: B, .s _ _, h | b :: B, .h _ _, h | b :: B, .o _ _, h =>
      simp only [blocks] at h
      split at h
      · cases h
      · rename_i X c t' hv
        split at h
        · cases h
        · rename_i v hc
          obtain ⟨w', w, e, e2, k⟩ := pass_sound hv
          obtain ⟨Y, k2⟩ := ih hc
          obtain ⟨Z, k3⟩ := ih h
          rw [Row.rev_den, e2] at k3
          refine ⟨Y ++ Z, Pass.stack (X := [b]) ?_ k3⟩
          rw [e]; simpa [Row.rd] using k.trans k2

/-! ## The leftmost block -/

/-- A row on the leftmost block `b`.  Each time a move leaves more than one block, all but the leftmost of them are
passed by the rest of the row first. -/
def tipLoop : Nat → Row → Nat → Bool
  | 0, _, _ => false
  | _ + 1, .nil, _ => true
  | f + 1, .s 0 t, b => tipLoop f t b
  | f + 1, .s (g + 1) t, b =>
    if b = 3 then tipLoop f t 3 else tipMove f (run 60 .s [b]) (.s g t)
  | f + 1, .h g t, b => tipMove f (run 60 .h [b]) (.s g t)
  | f + 1, .o a t, b => tipMove f (run 60 a [b]) t
where
  tipMove (f : Nat) (r : Option (Option (List Nat))) (t : Row) : Bool :=
    match r with
    | some (some X) =>
      match X.getLast? with
      | none => false
      | some c =>
        match blocks f X.dropLast t with
        | none => false
        | some u => tipLoop f u c
    | _ => false

theorem s_three_many (g : Nat) : Wd (List.replicate g .s) [3] (some [3]) := by
  induction g with
  | zero => rfl
  | succ g ih => exact .inr ⟨[3], s_three, ih⟩

theorem tipLoop_sound (f : Nat) : ∀ t b, tipLoop f t b = true → ∃ L', Wd t.den [b] (some L') := by
  induction f with
  | zero => intro t b h; simp [tipLoop] at h
  | succ f ih =>
    have mv : ∀ a t b, tipLoop.tipMove f (run 60 a [b]) t = true → ∃ L', Wd (a :: t.den) [b] (some L') := by
      intro a t b h
      unfold tipLoop.tipMove at h
      split at h
      · rename_i X hX
        split at h
        · cases h
        · rename_i c hc
          split at h
          · cases h
          · rename_i u hu
            obtain ⟨L', k⟩ := ih _ _ h
            obtain ⟨Y, m⟩ := blocks_sound hu
            have e : X.dropLast ++ [c] = X := by
              obtain ⟨h1, h2⟩ := List.getLast?_eq_some_iff.1 hc
              rw [h2]; simp
            refine ⟨Y ++ L', .inr ⟨X, run_sound hX, ?_⟩⟩
            have := m [c] L' (by simp) k
            rwa [e] at this
      · cases h
    intro t b h0
    match t, h0 with
    | .nil, _ => exact ⟨[b], rfl⟩
    | .s 0 t, h1 => simpa [Row.den] using ih t b (by simpa only [tipLoop] using h1)
    | .s (g + 1) t, h1 =>
      by_cases e : b = 3
      · subst e
        obtain ⟨L', k⟩ := ih t 3 (by simpa only [tipLoop, ite_true] using h1)
        exact ⟨L', (s_three_many (g + 1)).join k⟩
      · exact mv .s (.s g t) b (by simpa only [tipLoop, ite_eq_right e] using h1)
    | .h g t, h1 => exact mv .h (.s g t) b (by simpa only [tipLoop] using h1)
    | .o a t, h1 => exact mv a t b (by simpa only [tipLoop] using h1)

/-! ## The signal -/

/-- `n` copies of a row behind one that is stored last move first. -/
def copies : Nat → Row → Row → Row
  | 0, _, a => a
  | n + 1, t, a => copies n t (t.onto a)

/-- `n` copies of a word. -/
def times : Nat → List Op → List Op
  | 0, _ => []
  | n + 1, w => w ++ times n w

theorem copies_rd (n : Nat) (t a : Row) : (copies n t a).rd = a.rd ++ times n t.den := by
  induction n generalizing a with
  | zero => simp [copies, times]
  | succ n ih => simp [copies, times, ih, Row.onto_rd]

def ofWord (w : List Op) : Row := (pushW w .nil).rev .nil

theorem ofWord_den (w : List Op) : (ofWord w).den = w := by simp [ofWord, Row.rev_den, pushW_rd, Row.rd, Row.den]

/-- The words of the signal from `x` on, `n` of them, in one. -/
def coll : Nat → List Op × List Nat → List Op
  | 0, _ => []
  | n + 1, x => x.1 ++ coll n (nxt x)

theorem sig_succ (k : Nat) : sig (k + 1) = nxt (sig k) := rfl

theorem sig_zero : sig 0 = sig0 := rfl

theorem coll_zero (x : List Op × List Nat) : coll 0 x = [] := rfl
theorem coll_succ (n : Nat) (x : List Op × List Nat) : coll (n + 1) x = x.1 ++ coll n (nxt x) := rfl

seal sig sig0 nxt coll

theorem flat_add (k n : Nat) : flat (k + n) = flat k ++ coll n (sig k) := by
  induction n generalizing k with
  | zero => simp [coll_zero]
  | succ n ih =>
    rw [show k + (n + 1) = (k + 1) + n by omega, ih (k + 1)]
    rw [coll_succ, sig_succ, ← List.append_assoc]; rfl

theorem flat_periods (n : Nat) : flat (76 + 160 * n) = flat 76 ++ times n (coll 160 (sig 76)) := by
  have p : ∀ n, sig (76 + 160 * n) = sig 76 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [show 76 + 160 * (n + 1) = 76 + 160 * n + 160 by omega, sig_periodic, ih]
  have q : ∀ n, times (n + 1) (coll 160 (sig 76)) = times n (coll 160 (sig 76)) ++ coll 160 (sig 76) := by
    intro n
    induction n with
    | zero => simp [times]
    | succ n ih =>
      show coll 160 (sig 76) ++ times (n + 1) (coll 160 (sig 76)) = (coll 160 (sig 76) ++ times n (coll 160 (sig 76))) ++ _
      rw [ih, List.append_assoc]
  induction n with
  | zero => simp [times]
  | succ n ih =>
    rw [show 76 + 160 * (n + 1) = (76 + 160 * n) + 160 by omega, flat_add, ih, p, q, List.append_assoc]

/-- The row of the first `76 + 160 n` words of the signal. -/
def row (n : Nat) : Row :=
  let x := Nat.repeat nxt 76 sig0
  (copies n (ofWord (coll 160 x)) (pushW (coll 76 sig0) .nil)).rev .nil

theorem row_den (n : Nat) : (row n).den = flat (76 + 160 * n) := by
  have r : ∀ k, Nat.repeat nxt k sig0 = sig k := by
    intro k
    induction k with
    | zero => exact sig_zero.symm
    | succ k ih => rw [sig_succ, ← ih]; rfl
  have f : flat 76 = coll 76 sig0 := by
    have := flat_add 0 76
    rwa [Nat.zero_add, sig_zero, show flat 0 = [] from rfl, List.nil_append] at this
  simp only [row, Row.rev_den, copies_rd, ofWord_den, pushW_rd, r, flat_periods, f]
  simp [Row.rd, Row.den]

/-- The 59 blocks take `n` periods of the signal, by the fast program. -/
def check (fuel n : Nat) : Bool :=
  match blocks fuel L1.dropLast (row n) with
  | none => false
  | some u => tipLoop fuel u 3

/-- **If the program succeeds on `n` periods, the machine makes that many steps without a halt.** -/
theorem runs_of_check {fuel n N : Nat} (h : check fuel n = true) (hN : N ≤ pairCost * tri 80 (32 * (76 + 160 * n))) :
    ∃ c, steps N init = some c := by
  unfold check at h
  split at h
  · cases h
  · rename_i u hu
    obtain ⟨Y, m⟩ := blocks_sound hu
    obtain ⟨L', k⟩ := tipLoop_sound _ _ _ h
    have w := m [3] L' (by simp) k
    rw [row_den, show L1.dropLast ++ [3] = L1 by decide +kernel] at w
    exact runs_of_signal w hN

/-- `tri` without a loop. -/
theorem le_tri {N n m : Nat} (h : 2 * N + pairCost * m ≤ pairCost * (2 * n * m + m * m)) : N ≤ pairCost * tri n m := by
  have := tri_eq n m
  rw [← this, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm pairCost 2, Nat.mul_assoc] at h
  omega

theorem runs_e10 : ∃ c, steps (10 ^ 10) init = some c :=
  runs_of_check (fuel := 100000) (n := 2) (by native_decide) (le_tri (by decide +kernel))

end H45336
