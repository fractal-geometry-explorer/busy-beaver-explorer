import Calls

/-!
# 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA: a verified macro engine and a halts-iff

The tape is kept as two lists of items, nearest the head first: plain cells, and runs `w^k` of one of the four words
`D n`, `S n`, `PL n`, `110` with the count `k` a number of any size.  One move of the engine (`F`) is one machine step
on this tape (`raw`) followed by as many run rules as apply (`macroStep`):

* `mRight`, `mLeft`: a run of blocks `D n` becomes a run of `S n` on the way down and comes back on the way up;
* `mPairs`: a run of blocks `D (n+2)` is paired off into half as many `PL n`;
* `mRet`: a run of `PL (3n+1)` comes back as blocks of the next level, `2n+1` calls each, where the calls are served
  by the reservoir (`callsF`: two reservoir blocks per call, or two new ones at the end of the tape);
* `mZ`, `mZJ`: the head crosses the reservoir and comes back;
* `mLoopL`, `mLoopJ`: the `c` calls of one word `(10)^b (111)^c` are served together.

Every rule is a theorem of `Calls.lean`, so a move of the engine is at least one step of the machine and nothing
else (`F_sound`), and the engine stops only where the machine halts.  Hence `halts_iff`: the machine halts from blank
tape if and only if the engine, started on the empty tape, stops.  There is no hypothesis: where no run rule
applies, the engine steps cell by cell.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace H164391

open TM

/-! ## Words and items -/

inductive Kind where
  | D | S | P | Z
  /-- `10`, and a single `1`: only `Fast.lean` uses these two. -/
  | T | U
  deriving DecidableEq, Repr

/-- A list repeated `n` times. -/
def lrep : Nat → List Bool → List Bool
  | 0, _ => []
  | n + 1, w => w ++ lrep n w

theorem app_append (v w : List Bool) (T : Tape) : app (v ++ w) T = app v (app w T) := (app_app v w T).symm

theorem app_lrep (n : Nat) (w v : List Bool) (T : Tape) : app (lrep n w ++ v) T = rep n w (app v T) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [lrep, List.append_assoc, app_append, ih, rep_succ]

/-- The cells of a word, nearest first. -/
def word : Kind → Nat → List Bool
  | .D, n => lrep n [true, true] ++ [true, false, false]
  | .S, n => lrep (n + 1) [true, false] ++ [true]
  | .P, n => lrep (n + 4) [true, false] ++ (lrep n [true, true] ++ [true, false, true, true, false, true])
  | .Z, _ => [true, true, false]
  | .T, _ => [true, false]
  | .U, _ => [true]

/-- A word in front of a tape. -/
def wt : Kind → Nat → Tape → Tape
  | .D, n => Dt n
  | .S, n => Swt n
  | .P, n => PLt n
  | .Z, _ => Zt
  | .T, _ => app [true, false]
  | .U, _ => cons true

theorem app_word (kd : Kind) (n : Nat) (T : Tape) : app (word kd n) T = wt kd n T := by
  cases kd <;> simp [word, wt, app_lrep, Dt, Swt, PLt, Zt]

inductive Item where
  | bits (w : List Bool)
  | run (kd : Kind) (n k : Nat)
  deriving DecidableEq, Repr

/-- The tape a list of items stands for, in front of `T`. -/
def den : List Item → Tape → Tape
  | [], T => T
  | .bits w :: xs, T => app w (den xs T)
  | .run kd n k :: xs, T => pw (wt kd n) k (den xs T)

/-- Put an item in front, merging it with the first item where they are of the same kind. -/
def push : Item → List Item → List Item
  | .bits w, xs =>
    if w = [] then xs
    else match xs with
      | .bits v :: ys => .bits (w ++ v) :: ys
      | _ => .bits w :: xs
  | .run kd n k, xs =>
    if k = 0 then xs
    else match xs with
      | .run kd' n' k' :: ys => if kd = kd' ∧ n = n' then .run kd n (k + k') :: ys else .run kd n k :: xs
      | _ => .run kd n k :: xs

theorem den_push (it : Item) (xs : List Item) (T : Tape) : den (push it xs) T = den (it :: xs) T := by
  cases it with
  | bits w =>
    simp only [push]
    split
    · next h => subst h; rfl
    · split
      · simp only [den, app_append]
      · rfl
  | run kd n k =>
    simp only [push]
    split
    · next h => subst h; rfl
    · split
      · split
        · next h => obtain ⟨h1, h2⟩ := h; subst h1 h2; simp only [den, pw_add]
        · rfl
      · rfl

/-- The first cell and the rest. -/
def pop : List Item → Bool × List Item
  | [] => (false, [])
  | .bits [] :: xs => pop xs
  | .bits (b :: w) :: xs => (b, push (.bits w) xs)
  | .run _ _ 0 :: xs => pop xs
  | .run kd n (k + 1) :: xs =>
    match word kd n with
    | [] => pop xs
    | b :: w => (b, push (.bits w) (push (.run kd n k) xs))

theorem pop_spec (xs : List Item) : den xs blank = cons (pop xs).1 (den (pop xs).2 blank) := by
  induction xs with
  | nil => exact cons_false_blank.symm
  | cons it xs ih =>
    cases it with
    | bits w =>
      cases w with
      | nil => simpa [pop, den] using ih
      | cons b w => simp [pop, den, den_push]
    | run kd n k =>
      cases k with
      | zero => simpa [pop, den, pw] using ih
      | succ k =>
        have e : den (.run kd n (k + 1) :: xs) blank = app (word kd n) (pw (wt kd n) k (den xs blank)) := by
          rw [app_word]; rfl
        rw [e]
        unfold pop
        split
        · next h => rw [h]; simp only [app_nil]
                    have e2 : pw (wt kd n) k (den xs blank) = den xs blank := by
                      have hw : ∀ T, wt kd n T = T := fun T => by rw [← app_word, h]; rfl
                      clear e
                      induction k with
                      | zero => rfl
                      | succ k ihk => simp only [pw, hw, ihk]
                    rw [e2]; exact ih
        · next b w h => rw [h]; simp [den_push, den]

/-! ## Machine steps on items -/

structure Node where
  L : List Item
  R : List Item
  q : St
  deriving Repr

/-- The configuration a node stands for: `L` left of the head, `R` from the head cell on. -/
def Node.cfg (n : Node) : Config := ⟨den n.L blank, den n.R blank, n.q⟩

/-- One machine step; `none` when the machine halts. -/
def raw (n : Node) : Option Node :=
  let p := pop n.R
  match trans n.q p.1 with
  | none => none
  | some (w, .R, s) => some ⟨push (.bits [w]) n.L, p.2, s⟩
  | some (w, .L, s) => let p' := pop n.L; some ⟨p'.2, push (.bits [p'.1, w]) p.2, s⟩

theorem raw_step (n : Node) : step n.cfg = (raw n).map Node.cfg := by
  have hR := pop_spec n.R
  have hL := pop_spec n.L
  have h0 : (den n.R blank) 0 = (pop n.R).1 := by rw [hR]; rfl
  unfold raw
  show TM.step trans n.cfg = _
  unfold TM.step
  simp only [Node.cfg, h0]
  cases h : trans n.q (pop n.R).1 with
  | none => rfl
  | some x =>
    obtain ⟨w, d, s⟩ := x
    cases d with
    | R =>
      simp only [Option.map, Node.cfg, den_push, den, app_cons, app_nil]
      rw [hR]; rfl
    | L =>
      simp only [Option.map, Node.cfg, den_push, den, app_cons, app_nil]
      rw [hR, hL]; rfl

/-! ## Reading words off the items -/

/-- `stripL pre w = some r` when `w = pre ++ r`. -/
def stripL : List Bool → List Bool → Option (List Bool)
  | [], w => some w
  | a :: p, b :: w => if a = b then stripL p w else none
  | _ :: _, [] => none

theorem stripL_spec : ∀ (p w r : List Bool), stripL p w = some r → w = p ++ r
  | [], w, r, h => by simp [stripL] at h; simp [h]
  | a :: p, b :: w, r, h => by
    simp only [stripL] at h
    split at h
    · next e => subst e; rw [stripL_spec p w r h]; rfl
    · cases h
  | _ :: _, [], r, h => by simp [stripL] at h

/-- Remove the cells `pre` from the front of the items, if the first item is plain cells that start with them. -/
def strip (pre : List Bool) : List Item → Option (List Item)
  | .bits w :: xs => (stripL pre w).map fun r => push (.bits r) xs
  | _ => none

theorem strip_spec {pre : List Bool} {xs ys : List Item} (h : strip pre xs = some ys) (T : Tape) :
    den xs T = app pre (den ys T) := by
  cases xs with
  | nil => simp [strip] at h
  | cons it xs =>
    cases it with
    | run kd n k => simp [strip] at h
    | bits w =>
      simp only [strip] at h
      cases e : stripL pre w with
      | none => rw [e] at h; cases h
      | some r =>
        rw [e] at h
        simp only [Option.map, Option.some.injEq] at h
        subst h
        rw [den_push, stripL_spec pre w r e]
        simp only [den, app_append]

/-- The leading ones of a list, counted, and the rest. -/
def ones : List Bool → Nat × List Bool
  | true :: t => ((ones t).1 + 1, (ones t).2)
  | l => (0, l)

theorem ones_spec (w : List Bool) (T : Tape) : app w T = rep (ones w).1 [true] (app (ones w).2 T) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | false => rfl
    | true => simp only [ones, rep_succ, app_cons, app_nil, ih]

theorem rep_ones (n : Nat) (T : Tape) : rep (2 * n + 1) [true] T = rep n [true, true] (cons true T) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : 2 * (n + 1) + 1 = 2 + (2 * n + 1) := by omega
    rw [e, rep_add 2 (2 * n + 1), ih]; rfl

/-- Read one block `D n` off the front of a list of cells. -/
def tokD (w : List Bool) : Option (Nat × List Bool) :=
  if (ones w).1 % 2 = 1 then
    match (ones w).2 with
    | false :: false :: r => some ((ones w).1 / 2, r)
    | _ => none
  else none

theorem tokD_spec {w : List Bool} {n : Nat} {r : List Bool} (h : tokD w = some (n, r)) (T : Tape) :
    app w T = Dt n (app r T) := by
  unfold tokD at h
  split at h
  · next hodd =>
    split at h
    · next r' hr =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h2
      have e : (ones w).1 = 2 * n + 1 := by omega
      rw [ones_spec w T, hr, e, rep_ones]
      rfl
    · cases h
  · cases h

/-- Rewrite the leading plain cells as blocks `D n` as far as they read as blocks. -/
def retok : Nat → List Item → List Item
  | f + 1, .bits w :: xs =>
    match tokD w with
    | some (n, r) => push (.run .D n 1) (retok f (push (.bits r) xs))
    | none => .bits w :: xs
  | _, xs => xs

theorem den_retok (f : Nat) : ∀ (xs : List Item) (T : Tape), den (retok f xs) T = den xs T := by
  induction f with
  | zero => intro xs T; rfl
  | succ f ih =>
    intro xs T
    cases xs with
    | nil => rfl
    | cons it xs =>
      cases it with
      | run kd n k => rfl
      | bits w =>
        simp only [retok]
        cases e : tokD w with
        | none => rfl
        | some x =>
          obtain ⟨n, r⟩ := x
          simp only [den_push, den, ih, pw, wt]
          rw [tokD_spec e]

/-- The items after the cells `pre`, with their leading cells read as blocks. -/
def after (pre : List Bool) (xs : List Item) : Option (List Item) := (strip pre xs).map (retok 4096)

theorem after_spec {pre : List Bool} {xs ys : List Item} (h : after pre xs = some ys) (T : Tape) :
    den xs T = app pre (den ys T) := by
  unfold after at h
  cases e : strip pre xs with
  | none => rw [e] at h; cases h
  | some zs =>
    rw [e] at h
    simp only [Option.map, Option.some.injEq] at h
    subst h
    rw [strip_spec e, den_retok]

/-! ## Calls served by the reservoir -/

/-- The collision case: `r = D j ^ (k+1), 1 0, D 0 ^ kd, ...` with `kd ≥ 2` serves up to `kd / 2` calls. -/
def coll (h j k : Nat) (xs : List Item) : Option (Nat × List Item) :=
  match after [true, false] xs with
  | some (.run .D 0 kd :: ys) =>
    let hd := min h (kd / 2)
    if hd = 0 then none
    else some (hd, push (.run .D j k) (push (.run .D (j + 1) 1) (push (.run .D 3 (hd - 1)) (push (.run .D 2 1)
      (push (.bits [true, false]) (push (.run .D 0 (kd - 2 * hd)) ys))))))
  | _ => none

/-- Up to `h` calls into the tape `r`: the number served and the tape they leave. -/
def callsF (h : Nat) : List Item → Option (Nat × List Item)
  | [] => none
  | .bits w :: xs => if w = [true] ∧ xs = [] then some (h, [.run .D 0 (2 * h), .bits [true]]) else none
  | .run kd j k :: xs =>
    if kd = .D then
      match k with
      | 0 => none
      | k + 1 =>
        match coll h j k xs with
        | some x => some x
        | none => (callsF h xs).map fun x => (x.1, push (.run .D j (k + 1)) x.2)
    else none

theorem coll_spec {h j k : Nat} {xs : List Item} {hd : Nat} {s : List Item} (H : coll h j k xs = some (hd, s)) :
    calls hd (den (.run .D j (k + 1) :: xs) blank) (den s blank) := by
  unfold coll at H
  split at H
  · next kd ys ha =>
    simp only at H
    split at H
    · cases H
    · next hne =>
      simp only [Option.some.injEq, Prod.mk.injEq] at H
      obtain ⟨h1, h2⟩ := H
      subst h2
      have hle : 2 * hd ≤ kd := by rw [← h1]; have := Nat.min_le_right h (kd / 2); omega
      have hpos : hd = (hd - 1) + 1 := by rw [h1] at hne; omega
      have ekd : kd = 2 * ((hd - 1) + 1) + (kd - 2 * hd) := by omega
      have e1 : den (.run .D j (k + 1) :: xs) blank
          = pw (Dt j) k (Dt j (cons true (cons false (pw (Dt 0) (2 * ((hd - 1) + 1)) (pw (Dt 0) (kd - 2 * hd) (den ys blank)))))) := by
        show pw (Dt j) (k + 1) (den xs blank) = _
        rw [after_spec ha blank, pw_comm (Dt j) k, ← pw_add, ← ekd]
        rfl
      rw [e1, h1]
      simp only [den_push, den, wt, pw, app_cons, app_nil]
      rw [hpos]
      exact calls_D_pow j k (calls_collision (hd - 1) j _)
  · cases H

theorem callsF_spec (h : Nat) : ∀ (r : List Item) (hd : Nat) (s : List Item), callsF h r = some (hd, s) →
    calls hd (den r blank) (den s blank) := by
  intro r
  induction r with
  | nil => intro hd s H; simp [callsF] at H
  | cons it xs ih =>
    intro hd s H
    cases it with
    | bits w =>
      simp only [callsF] at H
      split at H
      · next hw =>
        obtain ⟨hw1, hw2⟩ := hw
        subst hw1 hw2
        simp only [Option.some.injEq, Prod.mk.injEq] at H
        obtain ⟨h1, h2⟩ := H
        subst h1 h2
        exact calls_end h
      · cases H
    | run kd j k =>
      simp only [callsF] at H
      split at H
      · next hk =>
        subst hk
        cases k with
        | zero => simp at H
        | succ k =>
          simp only at H
          cases e : coll h j k xs with
          | some x =>
            rw [e] at H
            simp only [Option.some.injEq] at H
            subst H
            exact coll_spec e
          | none =>
            rw [e] at H
            cases e2 : callsF h xs with
            | none => rw [e2] at H; cases H
            | some y =>
              rw [e2] at H
              simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at H
              obtain ⟨h1, h2⟩ := H
              subst h1 h2
              rw [den_push]
              exact calls_D_pow j (k + 1) (ih y.1 y.2 (by rw [e2]))
      · cases H

/-! ## The run rules -/

def mRight (n : Node) : Option Node :=
  if n.q = .E then
    match strip [true] n.R, after [false, true, false, false] n.L with
    | some l, some (.run .D d k :: r) =>
      some ⟨push (.bits [false, true, false, false]) r, push (.bits [true]) (push (.run .S d k) l), .E⟩
    | _, _ => none
  else none

def mPairs (n : Node) : Option Node :=
  if n.q = .E then
    match strip [true] n.R, after [false, true, false, false, true, false] n.L with
    | some l, some (.run .D d k :: r) =>
      if 2 ≤ d ∧ 2 ≤ k then
        some ⟨push (.bits [false, true, false, false, true, false]) (push (.run .D d (k % 2)) r),
          push (.bits [true]) (push (.run .P (d - 2) (k / 2)) l), .E⟩
      else none
    | _, _ => none
  else none

def mLeft (n : Node) : Option Node :=
  if n.q = .B then
    match n.R, after [true, true] n.L with
    | .run .S d k :: l, some r => some ⟨push (.bits [true, true]) (push (.run .D d k) r), l, .B⟩
    | _, _ => none
  else none

def mZ (n : Node) : Option Node :=
  if n.q = .E then
    match strip [false] n.R, n.L with
    | some X, .run .D 0 k :: Y => some ⟨Y, push (.bits [false]) (push (.run .Z 0 k) X), .E⟩
    | _, _ => none
  else none

def mZJ (n : Node) : Option Node :=
  if n.q = .C then
    match n.R, after [true, true, false, false] n.L with
    | .run .Z _ k :: l, some r => some ⟨push (.bits [true, true, false, false]) (push (.run .D 0 k) r), l, .C⟩
    | _, _ => none
  else none

/-- Return `k2` of the `k` words `PL pn` in front, as many as the reservoir can pay for. -/
def mRetJ (n : Node) : Option Node :=
  if n.q = .C then
    match n.R, after [true, true, false, false] n.L with
    | .run .P pn k :: l, some r =>
      if pn % 3 = 1 then
        match callsF (k * (2 * (pn / 3) + 1)) r with
        | some (hd, _) =>
          let k2 := min (hd / (2 * (pn / 3) + 1)) k
          match callsF (k2 * (2 * (pn / 3) + 1)) r with
          | some (hd', s) =>
            if hd' = k2 * (2 * (pn / 3) + 1) ∧ 0 < k2 then
              some ⟨push (.bits [true, true, false, false]) (push (.run .D (pn + 5) k2) s), push (.run .P pn (k - k2)) l, .C⟩
            else none
          | none => none
        | none => none
      else none
    | _, _ => none
  else none

def mRetL (n : Node) : Option Node :=
  if n.q = .B then
    match n.R, after [true, true] n.L with
    | .run .P pn k :: l, some r =>
      if pn % 3 = 1 then
        match callsF (k * (2 * (pn / 3) + 1)) r with
        | some (hd, _) =>
          let k2 := min (hd / (2 * (pn / 3) + 1)) k
          match callsF (k2 * (2 * (pn / 3) + 1)) r with
          | some (hd', s) =>
            if hd' = k2 * (2 * (pn / 3) + 1) ∧ 0 < k2 then
              some ⟨push (.bits [true, true, false, false]) (push (.run .D (pn + 5) (k2 - 1)) (push (.run .D (pn + 4) 1) s)),
                push (.run .P pn (k - k2)) l, .C⟩
            else none
          | none => none
        | none => none
      else none
    | _, _ => none
  else none

theorem mRight_sound {n n' : Node} (h : mRight n = some n') : Reach n.cfg n'.cfg := by
  unfold mRight at h
  split at h
  · next hq =>
    split at h
    · next l d k r hs ha =>
      simp only [Option.some.injEq] at h
      subst h
      have e1 : n.cfg = cfgR (den l blank) (pw (Dt d) k (den r blank)) := by
        simp only [Node.cfg, hq, strip_spec hs, after_spec ha]; rfl
      have e2 : (Node.mk (push (.bits [false, true, false, false]) r) (push (.bits [true]) (push (.run .S d k) l)) .E).cfg
          = cfgR (pw (Swt d) k (den l blank)) (den r blank) := by
        simp only [Node.cfg, den_push, den]; rfl
      rw [e1, e2]
      exact right_pow d k _ _
    · cases h
  · cases h

theorem mPairs_sound {n n' : Node} (h : mPairs n = some n') : Reach n.cfg n'.cfg := by
  unfold mPairs at h
  split at h
  · next hq =>
    split at h
    · next l d k r hs ha =>
      split at h
      · next hdk =>
        simp only [Option.some.injEq] at h
        subst h
        have ek : k = 2 * (k / 2) + k % 2 := by omega
        have ed : d = (d - 2) + 2 := by omega
        have e1 : n.cfg = cfgR (den l blank)
            (cons true (cons false (pw (Dt ((d - 2) + 2)) (2 * (k / 2)) (pw (Dt d) (k % 2) (den r blank))))) := by
          simp only [Node.cfg, hq, strip_spec hs, after_spec ha]
          rw [← ed, ← pw_add, ← ek]; rfl
        have e2 : (Node.mk (push (.bits [false, true, false, false, true, false]) (push (.run .D d (k % 2)) r))
            (push (.bits [true]) (push (.run .P (d - 2) (k / 2)) l)) .E).cfg
            = cfgR (pw (PLt (d - 2)) (k / 2) (den l blank)) (cons true (cons false (pw (Dt d) (k % 2) (den r blank)))) := by
          simp only [Node.cfg, den_push, den]; rfl
        rw [e1, e2]
        exact pairs (d - 2) (k / 2) _ _
      · cases h
    · cases h
  · cases h

theorem mLeft_sound {n n' : Node} (h : mLeft n = some n') : Reach n.cfg n'.cfg := by
  unfold mLeft at h
  split at h
  · next hq =>
    split at h
    · next d k l r hR ha =>
      simp only [Option.some.injEq] at h
      subst h
      have e1 : n.cfg = cfgL (pw (Swt d) k (den l blank)) (den r blank) := by
        simp only [Node.cfg, hq, hR, after_spec ha]; rfl
      have e2 : (Node.mk (push (.bits [true, true]) (push (.run .D d k) r)) l .B).cfg
          = cfgL (den l blank) (pw (Dt d) k (den r blank)) := by
        simp only [Node.cfg, den_push, den]; rfl
      rw [e1, e2]
      exact left_pow d k _ _
    · cases h
  · cases h

theorem mZ_sound {n n' : Node} (h : mZ n = some n') : Reach n.cfg n'.cfg := by
  unfold mZ at h
  split at h
  · next hq =>
    split at h
    · next X k Y hs hL =>
      simp only [Option.some.injEq] at h
      subst h
      have e1 : n.cfg = ⟨pw (Dt 0) k (den Y blank), cons false (den X blank), .E⟩ := by
        simp only [Node.cfg, hq, strip_spec hs, hL]; rfl
      have e2 : (Node.mk Y (push (.bits [false]) (push (.run .Z 0 k) X)) .E).cfg
          = ⟨den Y blank, cons false (pw Zt k (den X blank)), .E⟩ := by
        simp only [Node.cfg, den_push, den]; rfl
      rw [e1, e2]
      exact z_pow k _ _
    · cases h
  · cases h

theorem mZJ_sound {n n' : Node} (h : mZJ n = some n') : Reach n.cfg n'.cfg := by
  unfold mZJ at h
  split at h
  · next hq =>
    split at h
    · next z k l r hR ha =>
      simp only [Option.some.injEq] at h
      subst h
      have e1 : n.cfg = cfgJ (pw Zt k (den l blank)) (den r blank) := by
        simp only [Node.cfg, hq, hR, after_spec ha]; rfl
      have e2 : (Node.mk (push (.bits [true, true, false, false]) (push (.run .D 0 k) r)) l .C).cfg
          = cfgJ (den l blank) (pw (Dt 0) k (den r blank)) := by
        simp only [Node.cfg, den_push, den]; rfl
      rw [e1, e2]
      exact zj_pow k _ _
    · cases h
  · cases h

theorem mRetJ_sound {n n' : Node} (h : mRetJ n = some n') : Reach n.cfg n'.cfg := by
  unfold mRetJ at h
  split at h
  · next hq =>
    split at h
    · next pn k l r hR ha =>
      split at h
      · next hpn =>
        split at h
        · next hd x hc0 =>
          simp only at h
          split at h
          · next hd' s hc =>
            split at h
            · next hok =>
              simp only [Option.some.injEq] at h
              subst h
              obtain ⟨hh, hpos⟩ := hok
              generalize hk2 : min (hd / (2 * (pn / 3) + 1)) k = k2 at *
              have hle : k2 ≤ k := by rw [← hk2]; exact Nat.min_le_right _ _
              have epn : pn = 3 * (pn / 3) + 1 := by omega
              have ek : k = k2 + (k - k2) := by omega
              have hcalls := callsF_spec _ r hd' s hc
              rw [hh] at hcalls
              have e1 : n.cfg = cfgJ (pw (PLt (3 * (pn / 3) + 1)) k2 (pw (PLt pn) (k - k2) (den l blank))) (den r blank) := by
                simp only [Node.cfg, hq, hR, after_spec ha]
                rw [← epn, ← pw_add, ← ek]; rfl
              have e2 : (Node.mk (push (.bits [true, true, false, false]) (push (.run .D (pn + 5) k2) s))
                  (push (.run .P pn (k - k2)) l) .C).cfg
                  = cfgJ (pw (PLt pn) (k - k2) (den l blank)) (pw (Dt (3 * (pn / 3) + 6)) k2 (den s blank)) := by
                have e5 : pn + 5 = 3 * (pn / 3) + 6 := by omega
                simp only [Node.cfg, den_push, den, e5]; rfl
              rw [e1, e2]
              exact returnsP_J k2 (pn / 3) hcalls _
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem mRetL_sound {n n' : Node} (h : mRetL n = some n') : Reach n.cfg n'.cfg := by
  unfold mRetL at h
  split at h
  · next hq =>
    split at h
    · next pn k l r hR ha =>
      split at h
      · next hpn =>
        split at h
        · next hd x hc0 =>
          simp only at h
          split at h
          · next hd' s hc =>
            split at h
            · next hok =>
              simp only [Option.some.injEq] at h
              subst h
              obtain ⟨hh, hpos⟩ := hok
              generalize hk2 : min (hd / (2 * (pn / 3) + 1)) k = k2 at *
              have hle : k2 ≤ k := by rw [← hk2]; exact Nat.min_le_right _ _
              have epn : pn = 3 * (pn / 3) + 1 := by omega
              have ek : k = ((k2 - 1) + 1) + (k - k2) := by omega
              have ek2 : k2 = (k2 - 1) + 1 := by omega
              have hcalls := callsF_spec _ r hd' s hc
              rw [hh, ek2] at hcalls
              have e1 : n.cfg = cfgL (pw (PLt (3 * (pn / 3) + 1)) ((k2 - 1) + 1) (pw (PLt pn) (k - k2) (den l blank))) (den r blank) := by
                simp only [Node.cfg, hq, hR, after_spec ha]
                rw [← epn, ← pw_add, ← ek]; rfl
              have e2 : (Node.mk (push (.bits [true, true, false, false]) (push (.run .D (pn + 5) (k2 - 1)) (push (.run .D (pn + 4) 1) s)))
                  (push (.run .P pn (k - k2)) l) .C).cfg
                  = cfgJ (pw (PLt pn) (k - k2) (den l blank))
                      (pw (Dt (3 * (pn / 3) + 6)) (k2 - 1) (Dt (3 * (pn / 3) + 5) (den s blank))) := by
                have e5 : pn + 5 = 3 * (pn / 3) + 6 := by omega
                have e4 : pn + 4 = 3 * (pn / 3) + 5 := by omega
                simp only [Node.cfg, den_push, den, e5, e4]; rfl
              rw [e1, e2]
              exact returnsP_L (k2 - 1) (pn / 3) hcalls _
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## The calls of one word, in one go

A word `(10)^(b+1) (111)^c` in front of the head in `cfgL` makes `c` calls, one after the other (`loopL`).  Where the
reservoir can serve them in closed form they are taken together, instead of one round trip over the whole tape each.
-/

/-- Count the leading copies of `w` (at most `f`), and the rest. -/
def takeW (w : List Bool) : Nat → List Bool → Nat × List Bool
  | 0, v => (0, v)
  | f + 1, v =>
    match stripL w v with
    | some r => ((takeW w f r).1 + 1, (takeW w f r).2)
    | none => (0, v)

theorem takeW_spec (w : List Bool) (f : Nat) : ∀ (v : List Bool) (T : Tape),
    app v T = rep (takeW w f v).1 w (app (takeW w f v).2 T) := by
  induction f with
  | zero => intro v T; rfl
  | succ f ih =>
    intro v T
    simp only [takeW]
    cases e : stripL w v with
    | none => rfl
    | some r =>
      simp only [rep_succ]
      rw [← ih r T, stripL_spec w v r e, app_append]

/-- Write out the first word of a run of `PL` words. -/
def expose : List Item → List Item
  | .run .P pn (k + 1) :: xs => push (.bits (word .P pn)) (push (.run .P pn k) xs)
  | xs => xs

theorem den_expose (xs : List Item) (T : Tape) : den (expose xs) T = den xs T := by
  unfold expose
  split
  · simp only [den_push, den, app_word, pw]
  · rfl

def mLoopL (n : Node) : Option Node :=
  if n.q = .B then
    match after [true, true] n.L, expose n.R with
    | some r, .bits w :: l =>
      if 0 < (takeW [true, false] w.length w).1
          ∧ 0 < (takeW [true, true, true] w.length (takeW [true, false] w.length w).2).1 then
        match callsF (takeW [true, true, true] w.length (takeW [true, false] w.length w).2).1 r with
        | some (hd, s) =>
          if 0 < hd ∧ hd ≤ (takeW [true, true, true] w.length (takeW [true, false] w.length w).2).1 then
            some ⟨push (.bits [true, true]) s,
              push (.bits (lrep (takeW [true, false] w.length w).1 [true, false]
                ++ (lrep ((takeW [true, true, true] w.length (takeW [true, false] w.length w).2).1 - hd) [true, true, true]
                ++ (takeW [true, true, true] w.length (takeW [true, false] w.length w).2).2))) l, .B⟩
          else none
        | none => none
      else none
    | _, _ => none
  else none

def mLoopJ (n : Node) : Option Node :=
  if n.q = .C then
    match after [true, true, false, false] n.L, expose n.R with
    | some r, .bits w :: l =>
      if 0 < (takeW [true, true, true] w.length (takeW [true, false] w.length w).2).1 then
        match callsF (takeW [true, true, true] w.length (takeW [true, false] w.length w).2).1 r with
        | some (hd, s) =>
          if 0 < hd ∧ hd ≤ (takeW [true, true, true] w.length (takeW [true, false] w.length w).2).1 then
            some ⟨push (.bits [true, true]) s,
              push (.bits (lrep ((takeW [true, false] w.length w).1 + 1) [true, false]
                ++ (lrep ((takeW [true, true, true] w.length (takeW [true, false] w.length w).2).1 - hd) [true, true, true]
                ++ (takeW [true, true, true] w.length (takeW [true, false] w.length w).2).2))) l, .B⟩
          else none
        | none => none
      else none
    | _, _ => none
  else none

theorem loop_den {w : List Bool} {l : List Item} {R : List Item} (hR : expose R = .bits w :: l) (hd : Nat)
    (hle : hd ≤ (takeW [true, true, true] w.length (takeW [true, false] w.length w).2).1) :
    den R blank = rep (takeW [true, false] w.length w).1 [true, false] (rep hd [true, true, true]
      (rep ((takeW [true, true, true] w.length (takeW [true, false] w.length w).2).1 - hd) [true, true, true]
        (app (takeW [true, true, true] w.length (takeW [true, false] w.length w).2).2 (den l blank)))) := by
  rw [← den_expose, hR]
  show app w (den l blank) = _
  rw [takeW_spec [true, false] w.length w, takeW_spec [true, true, true] w.length (takeW [true, false] w.length w).2,
    ← rep_add]
  congr 2
  omega

theorem mLoopL_sound {n n' : Node} (h : mLoopL n = some n') : Reach n.cfg n'.cfg := by
  unfold mLoopL at h
  split at h
  · next hq =>
    split at h
    · next r w l ha hR =>
      split at h
      · next hpos =>
        split at h
        · next hd s hc =>
          split at h
          · next hok =>
            simp only [Option.some.injEq] at h
            subst h
            obtain ⟨hb, hu⟩ := hpos
            obtain ⟨hhd, hle⟩ := hok
            have hcalls := callsF_spec _ r hd s hc
            generalize hbv : (takeW [true, false] w.length w).1 = b at *
            have eb : b = (b - 1) + 1 := by omega
            have e1 : n.cfg = cfgL (rep ((b - 1) + 1) [true, false] (rep hd [true, true, true]
                (rep ((takeW [true, true, true] w.length (takeW [true, false] w.length w).2).1 - hd) [true, true, true]
                  (app (takeW [true, true, true] w.length (takeW [true, false] w.length w).2).2 (den l blank))))) (den r blank) := by
              simp only [Node.cfg, hq, after_spec ha, loop_den hR hd hle, hbv]
              rw [← eb]; rfl
            rw [e1]
            refine (loopL hcalls _ (b - 1)).trans' ?_
            rw [← eb]
            simp only [Node.cfg, den_push, den, app_lrep, cfgL]
            exact Reach.refl _
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem mLoopJ_sound {n n' : Node} (h : mLoopJ n = some n') : Reach n.cfg n'.cfg := by
  unfold mLoopJ at h
  split at h
  · next hq =>
    split at h
    · next r w l ha hR =>
      split at h
      · next hu =>
        split at h
        · next hd s hc =>
          split at h
          · next hok =>
            simp only [Option.some.injEq] at h
            subst h
            obtain ⟨hhd, hle⟩ := hok
            have hcalls := callsF_spec _ r hd s hc
            have ehd : hd = (hd - 1) + 1 := by omega
            have e1 : n.cfg = cfgJ (rep (takeW [true, false] w.length w).1 [true, false] (rep ((hd - 1) + 1) [true, true, true]
                (rep ((takeW [true, true, true] w.length (takeW [true, false] w.length w).2).1 - hd) [true, true, true]
                  (app (takeW [true, true, true] w.length (takeW [true, false] w.length w).2).2 (den l blank))))) (den r blank) := by
              simp only [Node.cfg, hq, after_spec ha, loop_den hR hd hle]
              rw [← ehd]; rfl
            rw [e1]
            rw [ehd] at hcalls
            refine (loopJ hcalls _ _).trans' ?_
            simp only [Node.cfg, den_push, den, app_lrep, cfgL]
            exact Reach.refl _
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## Three more rules on plain cells

`mTurnB` and `mEvenB` are the turns of a left sweep that meets `11` (rules `turnB` and `evenB` of `Calls.lean`);
`mLeftW` is the left rule for a word `S` that is still written as plain cells.
-/

def mTurnB (n : Node) : Option Node :=
  if n.q = .B then
    match strip [true, true] n.R, after [true, true] n.L with
    | some l, some (.run .D d (k + 1) :: r) =>
      some ⟨push (.bits [false, true, false, false]) (push (.run .D d k) r),
        push (.bits (true :: lrep (d + 1) [true, false])) l, .E⟩
    | _, _ => none
  else none

def mEvenB (n : Node) : Option Node :=
  if n.q = .B then
    match strip [true, true] n.R, after [true, true, true] n.L with
    | some l, some (.run .D d (k + 1) :: r) =>
      some ⟨push (.bits [true, true, true, false]) (push (.run .D d k) r),
        push (.bits (lrep (d + 2) [true, false])) l, .B⟩
    | _, _ => none
  else none

def mLeftW (n : Node) : Option Node :=
  match n.R with
  | .bits w :: xs =>
    match takeW [true, false] w.length w with
    | (a + 1, true :: v) =>
      if n.q = .B then
        (after [true, true] n.L).map fun r =>
          ⟨push (.bits [true, true]) (push (.run .D a 1) r), push (.bits v) xs, .B⟩
      else if n.q = .C then
        (after [true, true, false, false] n.L).map fun r =>
          ⟨push (.bits [true, true]) (push (.run .D (a + 1) 1) r), push (.bits v) xs, .B⟩
      else none
    | _ => none
  | _ => none

theorem lrep_den (n : Nat) (w : List Bool) (T : Tape) : app (lrep n w) T = rep n w T := by
  have := app_lrep n w [] T
  simpa using this

theorem mTurnB_sound {n n' : Node} (h : mTurnB n = some n') : Reach n.cfg n'.cfg := by
  unfold mTurnB at h
  split at h
  · next hq =>
    split at h
    · next l d k r hs ha =>
      simp only [Option.some.injEq] at h
      subst h
      have e1 : n.cfg = cfgL (cons true (cons true (den l blank))) (Dt d (pw (Dt d) k (den r blank))) := by
        simp only [Node.cfg, hq, strip_spec hs, after_spec ha]; rfl
      have e2 : (Node.mk (push (.bits [false, true, false, false]) (push (.run .D d k) r))
          (push (.bits (true :: lrep (d + 1) [true, false])) l) .E).cfg
          = cfgR (rep (d + 1) [true, false] (den l blank)) (pw (Dt d) k (den r blank)) := by
        simp only [Node.cfg, den_push, den, app_cons, lrep_den]; rfl
      rw [e1, e2]
      exact turnB d _ _
    · cases h
  · cases h

theorem mEvenB_sound {n n' : Node} (h : mEvenB n = some n') : Reach n.cfg n'.cfg := by
  unfold mEvenB at h
  split at h
  · next hq =>
    split at h
    · next l d k r hs ha =>
      simp only [Option.some.injEq] at h
      subst h
      have e1 : n.cfg = cfgL (cons true (cons true (den l blank)))
          (cons true (Dt d (pw (Dt d) k (den r blank)))) := by
        simp only [Node.cfg, hq, strip_spec hs, after_spec ha]; rfl
      have e2 : (Node.mk (push (.bits [true, true, true, false]) (push (.run .D d k) r))
          (push (.bits (lrep (d + 2) [true, false])) l) .B).cfg
          = cfgL (rep (d + 2) [true, false] (den l blank)) (cons true (cons false (pw (Dt d) k (den r blank)))) := by
        simp only [Node.cfg, den_push, den, lrep_den]; rfl
      rw [e1, e2]
      exact evenB d _ _
    · cases h
  · cases h

theorem mLeftW_sound {n n' : Node} (h : mLeftW n = some n') : Reach n.cfg n'.cfg := by
  unfold mLeftW at h
  split at h
  · next w xs hR =>
    split at h
    · next a v ht =>
      have ew : ∀ T : Tape, app w T = Swt a (app v T) := by
        intro T
        have := takeW_spec [true, false] w.length w T
        rw [ht] at this
        exact this
      split at h
      · next hq =>
        cases ea : after [true, true] n.L with
        | none => rw [ea] at h; cases h
        | some r =>
          rw [ea] at h
          simp only [Option.map, Option.some.injEq] at h
          subst h
          have e1 : n.cfg = cfgL (Swt a (den (.bits v :: xs) blank)) (den r blank) := by
            simp only [Node.cfg, hq, hR, after_spec ea, den, ew]; rfl
          have e2 : (Node.mk (push (.bits [true, true]) (push (.run .D a 1) r)) (push (.bits v) xs) .B).cfg
              = cfgL (den (.bits v :: xs) blank) (Dt a (den r blank)) := by
            simp only [Node.cfg, den_push, den]; rfl
          rw [e1, e2]
          exact left1 a _ _
      · split at h
        · next hq =>
          cases ea : after [true, true, false, false] n.L with
          | none => rw [ea] at h; cases h
          | some r =>
            rw [ea] at h
            simp only [Option.map, Option.some.injEq] at h
            subst h
            have e1 : n.cfg = cfgJ (Swt a (den (.bits v :: xs) blank)) (den r blank) := by
              simp only [Node.cfg, hq, hR, after_spec ea, den, ew]; rfl
            have e2 : (Node.mk (push (.bits [true, true]) (push (.run .D (a + 1) 1) r)) (push (.bits v) xs) .B).cfg
                = cfgL (den (.bits v :: xs) blank) (Dt (a + 1) (den r blank)) := by
              simp only [Node.cfg, den_push, den]; rfl
            rw [e1, e2]
            exact leftJ a _ _
        · cases h
    · cases h
  · cases h

/-! ## PR 82's defect rules and four more rules on plain cells

`mDefect` is PR 82's three defect rules (a `10` in front of two blocks that do not pair), `mPaired` its `rule_paired`
for one `1010`, `mEven` its `rule_even`. `mScanB` is state B walking over `(01)^k`; `mCollB` and `mFinB` are
`rule_collision` and `rule_finishP` for words written as plain cells.
-/

/-- Take one block `D m` off the front. -/
def popD : List Item → Option (Nat × List Item)
  | .run .D m (k + 1) :: r => some (m, push (.run .D m k) r)
  | _ => none

theorem popD_spec {xs ys : List Item} {m : Nat} (h : popD xs = some (m, ys)) (T : Tape) :
    den xs T = Dt m (den ys T) := by
  unfold popD at h
  split at h
  · next m' k r =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    simp only [den_push, den, pw]; rfl
  · cases h

def mDefect (n : Node) : Option Node :=
  if n.q = .E then
    match strip [true] n.R, after [false, true, false, false, true, false] n.L with
    | some l, some r0 =>
      match popD r0 with
      | some (a, r1) =>
        match popD r1 with
        | some (m, r2) =>
          match a with
          | 0 => some ⟨push (.bits [true, true, false, false])
              (push (.run .D (m + 2) 1) (push (.bits [true, false]) r2)), l, .C⟩
          | 1 => some ⟨push (.bits [true, true]) (push (.run .D 0 2)
              (push (.run .D (m + 1) 1) (push (.bits [true, false]) r2))), l, .B⟩
          | a + 2 => some ⟨push (.bits [false, true, false, false]) (push (.bits [true, false]) r2),
              push (.bits (true :: (lrep (m + 2) [true, false] ++ (lrep a [true, true]
                ++ [true, false, true, true, false, true])))) l, .E⟩
        | none => none
      | none => none
    | _, _ => none
  else none

def mPaired (n : Node) : Option Node :=
  if n.q = .E then
    match strip [true] n.R, after [false, true, false, false, true, false, true, false] n.L with
    | some l, some r0 =>
      match popD r0 with
      | some (d, r1) =>
        some ⟨push (.bits [false, true, false, false]) r1,
          push (.bits (true :: (lrep d [true, false] ++ [true, true, false, true, true, false, true]))) l, .E⟩
      | none => none
    | _, _ => none
  else none

def mEven (n : Node) : Option Node :=
  if n.q = .E then
    match strip [true] n.R, after [false, true, false, false, true] n.L with
    | some l, some r0 =>
      match popD r0 with
      | some (d, r1) =>
        some ⟨push (.bits [true, true]) (push (.run .D (d + 1) 1) (push (.bits [true, false]) r1)), l, .B⟩
      | none => none
    | _, _ => none
  else none

def mScanB (n : Node) : Option Node :=
  if n.q = .B then
    match n.R with
    | .bits w :: xs =>
      match takeW [false, true] w.length w with
      | (a + 1, v) => some ⟨push (.bits (lrep (a + 1) [true, true])) n.L, push (.bits v) xs, .B⟩
      | _ => none
    | _ => none
  else none

def mCollB (n : Node) : Option Node :=
  if n.q = .B then
    match strip [false, false, true, true, false, true] n.R, after [true, true] n.L with
    | some l, some r =>
      match popD r with
      | some (d, r1) => some ⟨push (.bits [true, true, false, false]) (push (.run .D (d + 2) 1) r1), l, .C⟩
      | none => some ⟨push (.bits [true, true, false, false, true, true, true, true]) r, l, .C⟩
    | _, _ => none
  else none

def mFinB (n : Node) : Option Node :=
  if n.q = .B then
    match n.R, after [true, true] n.L with
    | .bits w :: xs, some r =>
      match takeW [true, false] w.length w with
      | (a + 1, v) =>
        match stripL [false, true, true, false, true] v with
        | some v' => some ⟨push (.bits [true, true, false, false]) (push (.run .D (a + 1) 1) r), push (.bits v') xs, .C⟩
        | none => none
      | _ => none
    | _, _ => none
  else none

theorem mDefect_sound {n n' : Node} (h : mDefect n = some n') : Reach n.cfg n'.cfg := by
  unfold mDefect at h
  split at h
  · next hq =>
    split at h
    · next l r0 hs ha =>
      split at h
      · next a r1 h1 =>
        split at h
        · next m r2 h2 =>
          have e1 : n.cfg = cfgR (den l blank) (cons true (cons false (Dt a (Dt m (den r2 blank))))) := by
            simp only [Node.cfg, hq, strip_spec hs, after_spec ha, popD_spec h1, popD_spec h2]; rfl
          rw [e1]
          split at h
          · simp only [Option.some.injEq] at h
            subst h
            have e2 : (Node.mk (push (.bits [true, true, false, false])
                (push (.run .D (m + 2) 1) (push (.bits [true, false]) r2))) l .C).cfg
                = cfgJ (den l blank) (Dt (m + 2) (cons true (cons false (den r2 blank)))) := by
              simp only [Node.cfg, den_push, den]; rfl
            rw [e2]
            exact defect0 m _ _
          · simp only [Option.some.injEq] at h
            subst h
            have e2 : (Node.mk (push (.bits [true, true]) (push (.run .D 0 2)
                (push (.run .D (m + 1) 1) (push (.bits [true, false]) r2)))) l .B).cfg
                = cfgL (den l blank) (Dt 0 (Dt 0 (Dt (m + 1) (cons true (cons false (den r2 blank)))))) := by
              simp only [Node.cfg, den_push, den]; rfl
            rw [e2]
            exact defect1 m _ _
          · next a' =>
            simp only [Option.some.injEq] at h
            subst h
            have e2 : (Node.mk (push (.bits [false, true, false, false]) (push (.bits [true, false]) r2))
                (push (.bits (true :: (lrep (m + 2) [true, false] ++ (lrep a' [true, true]
                  ++ [true, false, true, true, false, true])))) l) .E).cfg
                = cfgR (rep (m + 2) [true, false] (rep a' [true, true]
                    (cons true (cons false (cons true (cons true (cons false (cons true (den l blank)))))))))
                  (cons true (cons false (den r2 blank))) := by
              simp only [Node.cfg, den_push, den, app_cons, app_lrep]; rfl
            rw [e2]
            exact defect2 a' m _ _
        · cases h
      · cases h
    · cases h
  · cases h

theorem mPaired_sound {n n' : Node} (h : mPaired n = some n') : Reach n.cfg n'.cfg := by
  unfold mPaired at h
  split at h
  · next hq =>
    split at h
    · next l r0 hs ha =>
      split at h
      · next d r1 h1 =>
        simp only [Option.some.injEq] at h
        subst h
        have e1 : n.cfg = cfgR (den l blank)
            (cons true (cons false (cons true (cons false (Dt d (den r1 blank)))))) := by
          simp only [Node.cfg, hq, strip_spec hs, after_spec ha, popD_spec h1]; rfl
        have e2 : (Node.mk (push (.bits [false, true, false, false]) r1)
            (push (.bits (true :: (lrep d [true, false] ++ [true, true, false, true, true, false, true]))) l) .E).cfg
            = cfgR (rep d [true, false] (cons true (cons true (cons false (cons true
                (cons true (cons false (cons true (den l blank))))))))) (den r1 blank) := by
          simp only [Node.cfg, den_push, den, app_cons, app_lrep]; rfl
        rw [e1, e2]
        exact paired d _ _
      · cases h
    · cases h
  · cases h

theorem mEven_sound {n n' : Node} (h : mEven n = some n') : Reach n.cfg n'.cfg := by
  unfold mEven at h
  split at h
  · next hq =>
    split at h
    · next l r0 hs ha =>
      split at h
      · next d r1 h1 =>
        simp only [Option.some.injEq] at h
        subst h
        have e1 : n.cfg = cfgR (den l blank) (cons true (Dt d (den r1 blank))) := by
          simp only [Node.cfg, hq, strip_spec hs, after_spec ha, popD_spec h1]; rfl
        have e2 : (Node.mk (push (.bits [true, true]) (push (.run .D (d + 1) 1) (push (.bits [true, false]) r1))) l .B).cfg
            = cfgL (den l blank) (Dt (d + 1) (cons true (cons false (den r1 blank)))) := by
          simp only [Node.cfg, den_push, den]; rfl
        rw [e1, e2]
        exact even1 d _ _
      · cases h
    · cases h
  · cases h

theorem mScanB_sound {n n' : Node} (h : mScanB n = some n') : Reach n.cfg n'.cfg := by
  unfold mScanB at h
  split at h
  · next hq =>
    split at h
    · next w xs hR =>
      split at h
      · next a v ht =>
        simp only [Option.some.injEq] at h
        subst h
        have ew : ∀ T : Tape, app w T = rep (a + 1) [false, true] (app v T) := by
          intro T
          have := takeW_spec [false, true] w.length w T
          rw [ht] at this
          exact this
        have e1 : n.cfg = ⟨den n.L blank, rep (a + 1) [false, true] (den (.bits v :: xs) blank), .B⟩ := by
          simp only [Node.cfg, hq, hR, den, ew]
        have e2 : (Node.mk (push (.bits (lrep (a + 1) [true, true])) n.L) (push (.bits v) xs) .B).cfg
            = ⟨rep (a + 1) [true, true] (den n.L blank), den (.bits v :: xs) blank, .B⟩ := by
          simp only [Node.cfg, den_push, den, lrep_den]
        rw [e1, e2]
        exact scanB (a + 1) _ _
      · cases h
    · cases h
  · cases h

theorem mCollB_sound {n n' : Node} (h : mCollB n = some n') : Reach n.cfg n'.cfg := by
  unfold mCollB at h
  split at h
  · next hq =>
    split at h
    · next l r hs ha =>
      have e1 : n.cfg = cfgL (cons false (cons false (cons true (cons true (cons false (cons true (den l blank)))))))
          (den r blank) := by
        simp only [Node.cfg, hq, strip_spec hs, after_spec ha]; rfl
      rw [e1]
      split at h
      · next d r1 h1 =>
        simp only [Option.some.injEq] at h
        subst h
        have e2 : (Node.mk (push (.bits [true, true, false, false]) (push (.run .D (d + 2) 1) r1)) l .C).cfg
            = cfgJ (den l blank) (cons true (cons true (cons true (cons true (den r blank))))) := by
          simp only [Node.cfg, den_push, den, popD_spec h1]; rfl
        rw [e2]
        exact collB _ _
      · simp only [Option.some.injEq] at h
        subst h
        have e2 : (Node.mk (push (.bits [true, true, false, false, true, true, true, true]) r) l .C).cfg
            = cfgJ (den l blank) (cons true (cons true (cons true (cons true (den r blank))))) := by
          simp only [Node.cfg, den_push, den]; rfl
        rw [e2]
        exact collB _ _
    · cases h
  · cases h

theorem mFinB_sound {n n' : Node} (h : mFinB n = some n') : Reach n.cfg n'.cfg := by
  unfold mFinB at h
  split at h
  · next hq =>
    split at h
    · next w xs r hR ha =>
      split at h
      · next a v ht =>
        split at h
        · next v' hv =>
          simp only [Option.some.injEq] at h
          subst h
          have ew : ∀ T : Tape, app w T = rep (a + 1) [true, false]
              (cons false (cons true (cons true (cons false (cons true (app v' T)))))) := by
            intro T
            have := takeW_spec [true, false] w.length w T
            rw [ht, stripL_spec _ v v' hv, app_append] at this
            exact this
          have e1 : n.cfg = cfgL (rep (a + 1) [true, false]
              (cons false (cons true (cons true (cons false (cons true (den (.bits v' :: xs) blank)))))))
              (den r blank) := by
            simp only [Node.cfg, hq, hR, after_spec ha, den, ew]; rfl
          have e2 : (Node.mk (push (.bits [true, true, false, false]) (push (.run .D (a + 1) 1) r))
              (push (.bits v') xs) .C).cfg = cfgJ (den (.bits v' :: xs) blank) (Dt (a + 1) (den r blank)) := by
            simp only [Node.cfg, den_push, den]; rfl
          rw [e1, e2]
          exact finishP a _ _
        · cases h
      · cases h
    · cases h
  · cases h

/-- The first run rule that applies. -/
def macroStep (n : Node) : Option Node :=
  match mRight n with
  | some m => some m
  | none => match mPairs n with
    | some m => some m
    | none => match mLeft n with
      | some m => some m
      | none => match mZ n with
        | some m => some m
        | none => match mZJ n with
          | some m => some m
          | none => match mRetJ n with
            | some m => some m
            | none => match mRetL n with
              | some m => some m
              | none => match mLoopL n with
                | some m => some m
                | none => match mLoopJ n with
                  | some m => some m
                  | none => match mTurnB n with
                    | some m => some m
                    | none => match mEvenB n with
                      | some m => some m
                      | none => match mLeftW n with
                        | some m => some m
                        | none => match mDefect n with
                          | some m => some m
                          | none => match mPaired n with
                            | some m => some m
                            | none => match mEven n with
                              | some m => some m
                              | none => match mScanB n with
                                | some m => some m
                                | none => match mCollB n with
                                  | some m => some m
                                  | none => mFinB n

theorem macroStep_sound {n n' : Node} (h : macroStep n = some n') : Reach n.cfg n'.cfg := by
  unfold macroStep at h
  split at h
  · next e => cases h; exact mRight_sound e
  · split at h
    · next e => cases h; exact mPairs_sound e
    · split at h
      · next e => cases h; exact mLeft_sound e
      · split at h
        · next e => cases h; exact mZ_sound e
        · split at h
          · next e => cases h; exact mZJ_sound e
          · split at h
            · next e => cases h; exact mRetJ_sound e
            · split at h
              · next e => cases h; exact mRetL_sound e
              · split at h
                · next e => cases h; exact mLoopL_sound e
                · split at h
                  · next e => cases h; exact mLoopJ_sound e
                  · split at h
                    · next e => cases h; exact mTurnB_sound e
                    · split at h
                      · next e => cases h; exact mEvenB_sound e
                      · split at h
                        · next e => cases h; exact mLeftW_sound e
                        · split at h
                          · next e => cases h; exact mDefect_sound e
                          · split at h
                            · next e => cases h; exact mPaired_sound e
                            · split at h
                              · next e => cases h; exact mEven_sound e
                              · split at h
                                · next e => cases h; exact mScanB_sound e
                                · split at h
                                  · next e => cases h; exact mCollB_sound e
                                  · exact mFinB_sound h

/-- Run rules, as long as one applies (at most `f` of them). -/
def accel : Nat → Node → Node
  | 0, n => n
  | f + 1, n =>
    match macroStep n with
    | some n' => accel f n'
    | none => n

theorem accel_sound (f : Nat) : ∀ n : Node, Reach n.cfg (accel f n).cfg := by
  induction f with
  | zero => intro n; exact Reach.refl _
  | succ f ih =>
    intro n
    unfold accel
    split
    · next n' e => exact (macroStep_sound e).trans' (ih n')
    · exact Reach.refl _

/-! ## The engine and the halts-iff -/

/-- One move of the engine: a machine step, then run rules.  `none` when the machine halts. -/
def F (n : Node) : Option Node := (raw n).map (accel 4096)

/-- `k` moves of the engine. -/
def run : Nat → Node → Option Node
  | 0, n => some n
  | k + 1, n =>
    match F n with
    | none => none
    | some n' => run k n'

/-- The empty tape, in the start state. -/
def node0 : Node := ⟨[], [], .A⟩

theorem F_none {n : Node} (h : F n = none) : step n.cfg = none := by
  rw [raw_step]
  unfold F at h
  cases e : raw n with
  | none => rfl
  | some m => rw [e] at h; cases h

/-- A move of the engine is at least one step of the machine. -/
theorem F_sound {n n' : Node} (h : F n = some n') : ∃ t, steps (t + 1) n.cfg = some n'.cfg := by
  unfold F at h
  cases e : raw n with
  | none => rw [e] at h; cases h
  | some m =>
    rw [e] at h
    simp only [Option.map, Option.some.injEq] at h
    subst h
    obtain ⟨t, ht⟩ := accel_sound 4096 m
    refine ⟨t, ?_⟩
    have h1 : steps 1 n.cfg = some m.cfg := by
      show TM.steps trans 1 n.cfg = _
      have hs := raw_step n
      rw [e] at hs
      simp only [TM.steps]
      have hs' : TM.step trans n.cfg = some m.cfg := hs
      rw [hs']
    have := TM.steps_seq trans h1 ht
    rwa [Nat.add_comm] at this

theorem halts_of_steps {t : Nat} {c d : Config} (h : steps t c = some d) (hd : TM.Halts trans d) : TM.Halts trans c := by
  obtain ⟨m, c', h1, h2⟩ := hd
  exact ⟨t + m, c', TM.steps_seq trans h h1, h2⟩

theorem run_halts : ∀ (k : Nat) (n : Node), run k n = none → TM.Halts trans n.cfg := by
  intro k
  induction k with
  | zero => intro n h; cases h
  | succ k ih =>
    intro n h
    unfold run at h
    split at h
    · next e => exact ⟨0, n.cfg, rfl, F_none e⟩
    · next n' e =>
      obtain ⟨t, ht⟩ := F_sound e
      exact halts_of_steps ht (ih n' h)

/-- A halting run of length `T` that starts with `a` steps to `d` goes on from `d` for `T - a` steps. -/
theorem steps_split {a T : Nat} {c d c' : Config} (h : steps a c = some d) (hT : steps T c = some c')
    (hh : step c' = none) : a ≤ T ∧ steps (T - a) d = some c' := by
  induction a generalizing c T with
  | zero =>
    simp only [TM.steps_zero, Option.some.injEq] at h
    subst h
    exact ⟨Nat.zero_le _, hT⟩
  | succ a ih =>
    cases T with
    | zero =>
      simp only [TM.steps_zero, Option.some.injEq] at hT
      subst hT
      have hh' : TM.step trans c = none := hh
      simp [TM.steps, hh'] at h
    | succ T =>
      cases hs : TM.step trans c with
      | none => simp [TM.steps, hs] at h
      | some e =>
        have h' : TM.steps trans (a + 1) c = some d := h
        have hT' : TM.steps trans (T + 1) c = some c' := hT
        rw [TM.steps_succ_of_step trans a hs] at h'
        rw [TM.steps_succ_of_step trans T hs] at hT'
        obtain ⟨h1, h2⟩ := ih h' hT'
        refine ⟨by omega, ?_⟩
        have e2 : T + 1 - (a + 1) = T - a := by omega
        rw [e2]; exact h2

theorem halts_run : ∀ (T : Nat) (n : Node) (c' : Config), steps T n.cfg = some c' → step c' = none →
    ∃ k, run k n = none := by
  intro T
  induction T using Nat.strongRecOn with
  | _ T ih =>
    intro n c' hT hh
    cases e : F n with
    | none => exact ⟨1, by simp [run, e]⟩
    | some n' =>
      obtain ⟨t, ht⟩ := F_sound e
      obtain ⟨h1, h2⟩ := steps_split ht hT hh
      obtain ⟨k, hk⟩ := ih (T - (t + 1)) (by omega) n' c' h2 hh
      exact ⟨k + 1, by simp [run, e, hk]⟩

/-- From any tape the engine can write down: the machine halts if and only if the engine stops. -/
theorem halts_iff_node (n : Node) : TM.Halts trans n.cfg ↔ ∃ k, run k n = none := by
  constructor
  · rintro ⟨T, c', hT, hh⟩
    exact halts_run T n c' hT hh
  · rintro ⟨k, hk⟩
    exact run_halts k n hk

/-- **The machine halts from blank tape if and only if the macro engine stops.** -/
theorem halts_iff : HaltsFromBlank ↔ ∃ k, run k node0 = none := halts_iff_node node0

end H164391
