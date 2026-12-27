import TM.MacroRun
import Machine
import Std.Data.HashMap

/-!
# A fast checked block simulator for 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

The tape is two lists of runs (block of 24 cells, count), a block being a number whose bit 0 is the cell nearest to the head.
One move runs the machine on the faced block and the block behind the head (`TM.MR.lrun`) until the head leaves the two; if
it leaves on the far side in the same state and the next copy of the faced block would do the same again, the whole run is
crossed at once.  The answers are kept in a hash table, which carries the proof that every entry is the computed one.
`frun_reach`: what `frun` returns is reached by the machine.
-/

namespace H60438

open TM TM.MR

/-- The 24 cells of a block, nearest to the head first. -/
def bl (v : Nat) : List Bool := (List.range 24).map v.testBit

def enc24 (l : List Bool) : Nat := l.foldr (fun b a => 2 * a + (if b then 1 else 0)) 0

abbrev FSide := List (Nat × Nat)

/-- The tape a list of runs stands for. -/
def dn : FSide → Tape
  | [] => blank
  | (v, n) :: s => rep n (bl v) (dn s)

/-- The head moves right (`d = true`) onto the right side, or left onto the left side. -/
def fcfg (q : St) (d : Bool) (L R : Tape) : Config := if d then ⟨L, R, q⟩ else lcfg L R q

/-- The answer of a window: the head leaves to the right (`d`) or left in state q; the two blocks it leaves behind it are x
(next to it) and y; `st = some z`: a run of the faced block is crossed as a whole, x moving along and z left behind for each copy. -/
inductive WR where
  | out (q : St) (d : Bool) (x y : Nat) (st : Option Nat)
  | bad
  deriving Inhabited

def ofQ : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5
def toQ : Nat → St
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F

/-- The window run: faced block t, block behind b. -/
def win0 (q : St) (d : Bool) (t b : Nat) : Option (St × Bool × Nat × Nat) :=
  let r := if d then lrun trans 5000 0 (bl b) (bl t) q
    else match bl t with
      | [] => none
      | a :: t' => lrun trans 5000 0 t' (a :: bl b) q
  match r with
  | some (.exR _ l q') =>
    let x := enc24 (l.take 24); let y := enc24 (l.drop 24)
    if bl x ++ bl y = l then some (q', true, x, y) else none
  | some (.exL _ l q') =>
    let x := enc24 (l.take 24); let y := enc24 (l.drop 24)
    if bl x ++ bl y = l then some (q', false, x, y) else none
  | _ => none

def win (q : St) (d : Bool) (t b : Nat) : WR :=
  match win0 q d t b with
  | none => .bad
  | some (q', d', x, y) => .out q' d' x y (if q' = q ∧ d' = d then
      match win0 q d t x with
      | some (q2, d2, x2, z) => if q2 = q ∧ d2 = d ∧ x2 = x then some z else none
      | none => none
    else none)

def key (q : St) (d : Bool) (t b : Nat) : Nat := (t * 16777216 + b) * 16 + (ofQ q * 2 + (if d then 1 else 0))

theorem toQ_ofQ (q : St) : toQ (ofQ q) = q := by cases q <;> rfl

theorem ofQ_lt (q : St) : ofQ q < 6 := by cases q <;> decide

def winK (k : Nat) : WR := win (toQ (k % 16 / 2)) (k % 2 == 1) (k / 16 / 16777216) (k / 16 % 16777216)

theorem winK_key (q : St) (d : Bool) (t b : Nat) (h : b < 16777216) : winK (key q d t b) = win q d t b := by
  have hq := ofQ_lt q
  have hd : (if d then 1 else 0 : Nat) < 2 := by cases d <;> decide
  have h2 : ((if d then 1 else 0 : Nat) == 1) = d := by cases d <;> rfl
  unfold winK key
  generalize (if d then 1 else 0 : Nat) = e at *
  have h1 : ((t * 16777216 + b) * 16 + (ofQ q * 2 + e)) % 16 / 2 = ofQ q := by omega
  have h3 : ((t * 16777216 + b) * 16 + (ofQ q * 2 + e)) % 2 = e := by omega
  have h4 : ((t * 16777216 + b) * 16 + (ofQ q * 2 + e)) / 16 / 16777216 = t := by omega
  have h5 : ((t * 16777216 + b) * 16 + (ofQ q * 2 + e)) / 16 % 16777216 = b := by omega
  rw [h1, h3, h4, h5, h2, toQ_ofQ]

/-- The table of answers, with the proof that they are right. -/
structure Memo where
  m : Std.HashMap Nat WR
  ok : ∀ k v, m[k]? = some v → v = winK k

def Memo.empty : Memo := ⟨{}, by intro k v h; simp at h⟩

def Memo.add (c : Memo) (k : Nat) : Memo :=
  ⟨c.m.insert k (winK k), by
    intro k' v h
    rw [Std.HashMap.getElem?_insert] at h
    split at h
    · rename_i e; simp at e; subst e; simpa using h.symm
    · exact c.ok k' v h⟩

@[inline] def push (v n : Nat) (s : FSide) : FSide :=
  if n = 0 then s else
  match s with
  | [] => if v = 0 then [] else [(v, n)]
  | (w, m) :: s' => if v = w then (w, n + m) :: s' else (v, n) :: s

/-- The block behind the head and the rest of that side. -/
@[inline] def popF : FSide → Nat × FSide
  | [] => (0, [])
  | (v, 0) :: s => (0, (v, 0) :: s)
  | (v, 1) :: s => (v, s)
  | (v, n + 2) :: s => (v, (v, n + 1) :: s)

def okB : FSide → Bool
  | (_, 0) :: _ => false
  | _ => true

/-- `fuel` moves; `none` if a window halts or does not end. -/
def frun : Nat → Memo → St → Bool → FSide → FSide → Option (St × Bool × FSide × FSide)
  | 0, _, q, d, L, R => some (q, d, L, R)
  | fuel + 1, c, q, d, L, R =>
    match popF (if d then L else R) with
    | (b, B') =>
    if b < 16777216 && okB (if d then L else R) then
    match (if d then R else L) with
    | [] =>
      let k := key q d 0 b
      match c.m[k]? with
      | none => frun fuel (c.add k) q d L R
      | some .bad => none
      | some (.out q' d' x y _) =>
        if d' = d then
          let N := push x 1 (push y 1 B')
          if d then frun fuel c q' d' N [] else frun fuel c q' d' [] N
        else
          let N := push x 1 (push y 1 [])
          if d then frun fuel c q' d' B' N else frun fuel c q' d' N B'
    | (_, 0) :: _ => none
    | (t, n + 1) :: F' =>
      let k := key q d t b
      match c.m[k]? with
      | none => frun fuel (c.add k) q d L R
      | some .bad => none
      | some (.out q' d' x y st) =>
        match st with
        | some z =>
          if d' = d then
            let N := push x 1 (push z n (push y 1 B'))
            if d then frun fuel c q' d' N F' else frun fuel c q' d' F' N
          else none
        | none =>
          let F1 := if n = 0 then F' else (t, n) :: F'
          if d' = d then
            let N := push x 1 (push y 1 B')
            if d then frun fuel c q' d' N F1 else frun fuel c q' d' F1 N
          else
            let N := push x 1 (push y 1 F1)
            if d then frun fuel c q' d' B' N else frun fuel c q' d' N B'
    else none

/-! ## Soundness -/

theorem bl_zero : bl 0 = List.replicate 24 false := by decide

theorem den_push (v n : Nat) (s : FSide) : dn (push v n s) = rep n (bl v) (dn s) := by
  unfold push
  split
  · rename_i h; subst h; rfl
  split
  · split
    · rename_i h; subst h
      exact (rep_allF_blank (by decide) n).symm
    · rfl
  · split
    · rename_i h; subst h; simp [dn, rep_add]
    · rfl

theorem bl_blank : app (bl 0) blank = blank := by rw [bl_zero]; exact app_replicate_false_blank 24

/-- What an answer means: the window run, for every tape outside the two blocks. -/
theorem win0_sound (q : St) (d : Bool) (t b : Nat) (q' : St) (d' : Bool) (x y : Nat)
    (h : win0 q d t b = some (q', d', x, y)) (F B : Tape) :
    ∃ s, steps s (if d then fcfg q true (app (bl b) B) (app (bl t) F) else fcfg q false (app (bl t) F) (app (bl b) B)) =
      some (if d then (if d' then fcfg q' true (app (bl x) (app (bl y) B)) F else fcfg q' false B (app (bl x) (app (bl y) F)))
        else (if d' then fcfg q' true (app (bl x) (app (bl y) F)) B else fcfg q' false F (app (bl x) (app (bl y) B)))) := by
  unfold win0 at h
  cases d with
  | true =>
    simp only [ite_true] at h
    split at h
    · rename_i n l q2 e
      have hs := lrun_sound trans 5000 0 (bl b) (bl t) q _ e B F
      split at h
      · rename_i hl
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        refine ⟨n - 0, ?_⟩
        simp only [fcfg, ite_true]
        rw [app_app (bl (enc24 (l.take 24))) (bl (enc24 (l.drop 24))), hl]; exact hs
      · cases h
    · rename_i n l q2 e
      have hs := lrun_sound trans 5000 0 (bl b) (bl t) q _ e B F
      split at h
      · rename_i hl
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        refine ⟨n - 0, ?_⟩
        simp only [fcfg, ite_true, Bool.false_eq_true, ite_false]
        rw [app_app (bl (enc24 (l.take 24))) (bl (enc24 (l.drop 24))), hl]; exact hs
      · cases h
    · cases h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    split at h
    · rename_i n l q2 e
      split at e
      · cases e
      · rename_i a t' ht
        have hs := lrun_sound trans 5000 0 t' (a :: bl b) q _ e F B
        split at h
        · rename_i hl
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          refine ⟨n - 0, ?_⟩
          simp only [fcfg, ite_true, Bool.false_eq_true, ite_false]
          rw [app_app (bl (enc24 (l.take 24))) (bl (enc24 (l.drop 24))), hl, ht]; exact hs
        · cases h
    · rename_i n l q2 e
      split at e
      · cases e
      · rename_i a t' ht
        have hs := lrun_sound trans 5000 0 t' (a :: bl b) q _ e F B
        split at h
        · rename_i hl
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          refine ⟨n - 0, ?_⟩
          simp only [fcfg, ite_true, Bool.false_eq_true, ite_false]
          rw [app_app (bl (enc24 (l.take 24))) (bl (enc24 (l.drop 24))), hl, ht]; exact hs
        · cases h
    · cases h

/-- A whole run of equal blocks. -/
theorem steady_sound (q : St) (d : Bool) (t x z : Nat) (h : win0 q d t x = some (q, d, x, z)) (n : Nat) (F B : Tape) :
    ∃ s, steps s (if d then fcfg q true (app (bl x) B) (rep n (bl t) F) else fcfg q false (rep n (bl t) F) (app (bl x) B)) =
      some (if d then fcfg q true (app (bl x) (rep n (bl z) B)) F else fcfg q false F (app (bl x) (rep n (bl z) B))) := by
  induction n generalizing B with
  | zero => exact ⟨0, by cases d <;> rfl⟩
  | succ n ih =>
    obtain ⟨s1, h1⟩ := win0_sound q d t x q d x z h (rep n (bl t) F) B
    obtain ⟨s2, h2⟩ := ih (app (bl z) B)
    rw [rep_app_comm] at h2
    refine ⟨s1 + s2, ?_⟩
    cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h1 h2 ⊢ <;> exact steps_seq trans h1 h2

theorem win_out {q : St} {d : Bool} {t b : Nat} {q' : St} {d' : Bool} {x y : Nat} {st : Option Nat}
    (h : win q d t b = .out q' d' x y st) :
    win0 q d t b = some (q', d', x, y) ∧ (∀ z, st = some z → q' = q ∧ d' = d ∧ win0 q d t x = some (q, d, x, z)) := by
  unfold win at h
  split at h
  · cases h
  · rename_i e
    simp only [WR.out.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    refine ⟨e, fun z h => ?_⟩
    split at h
    · rename_i hq
      split at h
      · rename_i q2 d2 x2 z2 e2
        split at h
        · rename_i hh
          obtain ⟨rfl, rfl, rfl⟩ := hh
          simp only [Option.some.injEq] at h; subst h
          exact ⟨hq.1, hq.2, e2⟩
        · cases h
      · cases h
    · cases h

theorem dn_popF (s : FSide) (h : okB s = true) : dn s = app (bl (popF s).1) (dn (popF s).2) := by
  match s, h with
  | [], _ => exact bl_blank.symm
  | (v, 1) :: s, _ => rfl
  | (v, n + 2) :: s, _ => rfl

theorem dn_faced (t n : Nat) (s : FSide) : dn ((t, n + 1) :: s) = app (bl t) (dn (if n = 0 then s else (t, n) :: s)) := by
  split
  · rename_i h; subst h; rfl
  · rfl

/-- **What the simulator returns is reached by the machine.** -/
theorem frun_reach : ∀ (fuel : Nat) (c : Memo) (q : St) (d : Bool) (L R : FSide) (o : St × Bool × FSide × FSide),
    frun fuel c q d L R = some o → ∃ s, steps s (fcfg q d (dn L) (dn R)) = some (fcfg o.1 o.2.1 (dn o.2.2.1) (dn o.2.2.2))
  | 0, _, q, d, L, R, o, h => by
    simp only [frun, Option.some.injEq] at h; subst h; exact ⟨0, rfl⟩
  | fuel + 1, c, q, d, L, R, o, h => by
    have ih := frun_reach fuel
    have go : ∀ {q1 d1 L1 R1 c1}, (∃ s, steps s (fcfg q d (dn L) (dn R)) = some (fcfg q1 d1 (dn L1) (dn R1))) →
        frun fuel c1 q1 d1 L1 R1 = some o →
        ∃ s, steps s (fcfg q d (dn L) (dn R)) = some (fcfg o.1 o.2.1 (dn o.2.2.1) (dn o.2.2.2)) := by
      intro q1 d1 L1 R1 c1 ⟨s1, h1⟩ h2
      obtain ⟨s2, h3⟩ := ih _ _ _ _ _ _ h2
      exact ⟨s1 + s2, steps_seq trans h1 h3⟩
    rw [frun] at h
    cases d
    all_goals
      simp only [Bool.false_eq_true, ite_false, ite_true] at h
      split at h
      · rename_i hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨hb1, hb2⟩ := hb
        have hB := dn_popF _ hb2
        generalize hp : popF _ = p at h hB hb1
        obtain ⟨b, B'⟩ := p
        simp only at h hB hb1
        split at h
        · -- blank tape ahead
          split at h
          · exact ih _ _ _ _ _ _ h
          · cases h
          · rename_i q' d' x y st hk
            have hw := c.ok _ _ hk
            rw [winK_key _ _ _ _ hb1] at hw
            have hs := win0_sound _ _ _ _ q' d' x y (win_out hw.symm).1 blank (dn B')
            rw [bl_blank, ← hB] at hs
            cases d' <;> simp only [Bool.false_eq_true, ite_false, ite_true, reduceCtorEq] at h hs <;>
              (refine go ?_ h; simpa only [den_push, rep_one, dn] using hs)
        · cases h
        · rename_i t n F'
          split at h
          · exact ih _ _ _ _ _ _ h
          · cases h
          · rename_i q' d' x y st hk
            have hw := c.ok _ _ hk
            rw [winK_key _ _ _ _ hb1] at hw
            obtain ⟨hw1, hw2⟩ := win_out hw.symm
            split at h
            · rename_i z
              obtain ⟨rfl, rfl, hw3⟩ := hw2 z rfl
              obtain ⟨s1, h1⟩ := win0_sound _ _ _ _ _ _ _ _ hw1 (rep n (bl t) (dn F')) (dn B')
              obtain ⟨s2, h2⟩ := steady_sound _ _ _ _ _ hw3 n (dn F') (app (bl y) (dn B'))
              simp only [Bool.false_eq_true, ite_false, ite_true] at h h1 h2
              refine go ⟨s1 + s2, ?_⟩ h
              rw [hB, den_push, den_push, den_push]; exact steps_seq trans h1 h2
            · have hs := win0_sound _ _ _ _ q' d' x y hw1 (dn (if n = 0 then F' else (t, n) :: F')) (dn B')
              rw [← hB, ← dn_faced] at hs
              cases d' <;> simp only [Bool.false_eq_true, ite_false, ite_true, reduceCtorEq] at h hs <;>
                (refine go ?_ h; simpa only [den_push, rep_one] using hs)
      · cases h

end H60438
