import Words
import Std.Data.HashMap

/-!
# Exponentially many trips

The tape is a left end, then fronts with words between them, then `X 0 0 0 ...`.  A word is stored as items `X^m` and `(X^a W)^n` with numbers of any size
(`It`).  A step of a front (`step₁`) is a fact `Loc` that was worked out once and is remembered with its proof: a few trips on the next symbols
(`near`), many trips along a run of X (`cyc`), or many trips through a pile `(X^a W)^n` (`cross`).  Steps are joined as
long as the word right of the front lasts (`Mvs.more`); without this the work doubles with every further front.  `arrive` sends `N` trips to a front, passes on those that
go through, and collects what is handed back; `run` does the same for the left end.  `run_ok` is the only thing that has to be believed about all of it.
-/

namespace H23160

open TM

/-! ## Codes for short words -/

def enc : List Bool → Nat
  | [] => 1
  | b :: u => 2 * enc u + b.toNat

def dec (c : Nat) : List Bool := if _h : c < 2 then [] else (c % 2 == 1) :: dec (c / 2)
termination_by c
decreasing_by omega

theorem enc_pos (u : List Bool) : 0 < enc u := by
  induction u with
  | nil => decide
  | cons b u ih => simp only [enc]; omega

theorem dec_enc (u : List Bool) : dec (enc u) = u := by
  induction u with
  | nil => rw [dec]; rfl
  | cons b u ih =>
    have := enc_pos u
    rw [dec, dite_eq_right (by simp only [enc]; omega)]
    have h₁ : enc (b :: u) / 2 = enc u := by cases b <;> simp only [enc, Bool.toNat] <;> simp <;> omega
    have h₂ : (enc (b :: u) % 2 == 1) = b := by cases b <;> simp [enc]
    rw [h₁, h₂, ih]

/-! ## Words with numbers -/

inductive It where
  | x (m : Nat)
  | p (a n : Nat)
  deriving DecidableEq, Inhabited

def xs (m : Nat) : List Bool := List.replicate m false
def pile (a : Nat) : List Bool := xs a ++ [true]

def It.den : It → List Bool
  | .x m => xs m
  | .p a n => pw n (pile a)

def It.len : It → Nat
  | .x m => m
  | .p a n => n * (a + 1)

theorem It.len_ok (i : It) : i.den.length = i.len := by cases i <;> simp [It.den, It.len, xs, pile, pw_length]

/-- Items in reading order. -/
def denF : List It → List Bool
  | [] => []
  | i :: l => i.den ++ denF l

/-- Items with the last one first. -/
def denB : List It → List Bool
  | [] => []
  | i :: l => denB l ++ i.den

def lenB : List It → Nat
  | [] => 0
  | i :: l => lenB l + i.len

theorem lenB_ok (l : List It) : (denB l).length = lenB l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [denB, lenB, ih, It.len_ok]

theorem denF_append (l m : List It) : denF (l ++ m) = denF l ++ denF m := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [denF, ih]

theorem denF_reverse (l : List It) : denF l.reverse = denB l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [denF_append, denF, denB, ih]

theorem denB_rev' (l : List It) : denB l.reverse = denF l := by rw [← denF_reverse, List.reverse_reverse]

theorem denB_rev (l : List It) : (denB l.reverse).length = lenB l := by
  rw [← lenB_ok, denB_rev']
  induction l with
  | nil => rfl
  | cons i l ih => simp [denF, denB, ih, Nat.add_comm]

theorem xs_zero : xs 0 = [] := rfl
theorem xs_succ (m : Nat) : xs (m + 1) = false :: xs m := rfl
theorem xs_add (m n : Nat) : xs (m + n) = xs m ++ xs n := by simp [xs, List.replicate_append_replicate]
theorem pw_one (u : List Bool) : pw 1 u = u := by simp [pw_succ, pw_zero]
theorem pw_add (m n : Nat) (u : List Bool) : pw (m + n) u = pw m u ++ pw n u := by
  induction m with
  | zero => simp [pw_zero]
  | succ m ih => rw [Nat.add_right_comm, pw_succ, pw_succ, ih, List.append_assoc]
theorem pile_add (m a : Nat) : xs m ++ pile a = pile (m + a) := by simp [pile, xs_add]

/-- A pile more at the far end. -/
def addP (l : List It) (a n : Nat) : List It :=
  match l with
  | .p b k :: t => if b = a then .p b (k + n) :: t else .p a n :: l
  | _ => .p a n :: l

theorem addP_ok (l : List It) (a n : Nat) : denB (addP l a n) = denB l ++ pw n (pile a) := by
  unfold addP
  split
  · split
    · next h => subst h; simp [denB, It.den, pw_add]
    · simp [denB, It.den]
  · simp [denB, It.den]

/-- One item more at the far end. -/
def push : List It → It → List It
  | .x m :: l, .x k => .x (m + k) :: l
  | .x m :: l, .p a n =>
    if n = 0 then .x m :: l else if n = 1 then addP l (m + a) 1 else addP (addP l (m + a) 1) a (n - 1)
  | l, .p a n => addP l a n
  | l, .x m => if m = 0 then l else .x m :: l

theorem push_ok (l : List It) (i : It) : denB (push l i) = denB l ++ i.den := by
  unfold push
  split
  · simp [denB, It.den, xs_add]
  · next m l a n =>
    split
    · next h => subst h; simp [It.den, pw_zero]
    · next h =>
      have e : pw n (pile a) = pile a ++ pw (n - 1) (pile a) := by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h; exact pw_succ _ _
      split
      · next h => subst h; simp [addP_ok, denB, It.den, pw_one, ← pile_add]
      · simp [addP_ok, denB, It.den, pw_one, ← pile_add, e]
  · exact addP_ok _ _ _
  · split
    · next h => subst h; simp [It.den, xs_zero]
    · simp [denB]

/-- Many more (`m`: last one first). -/
def pushes (l : List It) : List It → List It
  | [] => l
  | i :: m => push (pushes l m) i

theorem pushes_ok (l m : List It) : denB (pushes l m) = denB l ++ denB m := by
  induction m with
  | nil => simp [pushes, denB]
  | cons i m ih => simp [pushes, push_ok, ih, denB]

/-- One item more in front. -/
def front : It → List It → List It
  | .x m, .x k :: l => .x (m + k) :: l
  | .x m, .p a n :: l =>
    if m = 0 ∨ n = 0 then .x m :: .p a n :: l else
    if n = 1 then
      match l with
      | .p b k :: t => if b = m + a then .p b (k + 1) :: t else .p (m + a) 1 :: l
      | _ => .p (m + a) 1 :: l
    else .p (m + a) 1 :: .p a (n - 1) :: l
  | .x m, [] => [.x m]
  | .p a n, .p b k :: l => if a = b then .p b (n + k) :: l else .p a n :: .p b k :: l
  | .p a n, l => .p a n :: l

theorem front_ok (i : It) (l : List It) : denF (front i l) = i.den ++ denF l := by
  unfold front
  split
  · simp [denF, It.den, xs_add]
  · next m a n l =>
    split
    · simp [denF]
    · next h =>
      split
      · next h' =>
        subst h'
        split
        · split
          · next h => subst h; simp [denF, It.den, Nat.add_comm _ 1, pw_add, pw_one, ← pile_add]
          · simp [denF, It.den, pw_one, ← pile_add]
        · simp [denF, It.den, pw_one, ← pile_add]
      · have e : pw n (pile a) = pile a ++ pw (n - 1) (pile a) := by
          obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); exact pw_succ _ _
        simp [denF, It.den, pw_one, ← pile_add, e]
  · simp [denF]
  · split
    · next h => subst h; simp [denF, It.den, pw_add]
    · simp [denF]
  · simp [denF]

def fronts (m l : List It) : List It := m.foldr front l

theorem fronts_ok (m l : List It) : denF (fronts m l) = denF m ++ denF l := by
  induction m with
  | nil => rfl
  | cons i m ih => simp only [fronts, List.foldr_cons] at *; rw [front_ok, ih]; simp [denF]

/-- A word between two fronts: taken at one end, added to at the other. -/
structure Qu where
  fr : List It
  bk : List It
  deriving DecidableEq, Inhabited

def Qu.den (v : Qu) : List Bool := denF v.fr ++ denB v.bk

/-- Something in `fr`, if there is anything. -/
def Qu.flip (v : Qu) : Qu := match v.fr with
  | [] => ⟨v.bk.reverse, []⟩
  | _ => v

theorem Qu.flip_ok (v : Qu) : v.flip.den = v.den := by
  unfold Qu.flip
  split
  · next h => simp [Qu.den, h, denF_reverse, denF, denB]
  · rfl

def Qu.atLeast (v : Qu) (g : Nat) : Bool := g = 0 || go v.fr (fun g => go v.bk (fun g => g = 0) g) g
where go : List It → (Nat → Bool) → Nat → Bool
  | [], k, g => k g
  | i :: l, k, g => if g ≤ i.len then true else go l k (g - i.len)

theorem Qu.atLeast_ok {v : Qu} {g : Nat} (h : v.atLeast g = true) : g ≤ v.den.length := by
  have key : ∀ (l : List It) (k : Nat → Bool) (m : Nat), (∀ g, k g = true → g ≤ m) → ∀ g, atLeast.go l k g = true → g ≤ (denF l).length + m := by
    intro l k m hk
    induction l with
    | nil => intro g h; simpa [denF] using hk g h
    | cons i l ih =>
      intro g h
      simp only [atLeast.go] at h
      split at h
      · simp [denF, It.len_ok]; omega
      · have := ih _ h; simp [denF, It.len_ok]; omega
  have rev : ∀ l : List It, (denF l).length = (denB l).length := by
    intro l; induction l with
    | nil => rfl
    | cons i l ih => simp [denF, denB, ih]; omega
  simp only [atLeast, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · have := key v.fr _ (denF v.bk).length (key v.bk _ 0 (by simp)) g h
    simpa [Qu.den, rev v.bk] using this

/-- The first symbol. -/
def pop : List It → Option (Bool × List It)
  | [] => none
  | .x m :: l => if m = 0 then pop l else some (false, if m = 1 then l else .x (m - 1) :: l)
  | .p a n :: l =>
    if n = 0 then pop l else
    let l := if n = 1 then l else .p a (n - 1) :: l
    if a = 0 then some (true, l) else some (false, .p (a - 1) 1 :: l)

theorem pop_ok : ∀ {l l' : List It} {s : Bool}, pop l = some (s, l') → denF l = s :: denF l' := by
  intro l
  induction l with
  | nil => intro l' s h; simp [pop] at h
  | cons i l ih =>
    intro l' s h
    cases i with
    | x m =>
      simp only [pop] at h
      split at h
      · next hm => subst hm; simpa [denF, It.den, xs_zero] using ih h
      · next hm =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        cases h
        split
        · next h' => have : m = 0 := by omega
                     subst this; simp [denF, It.den, xs_succ, xs_zero]
        · simp [denF, It.den, xs_succ]
    | p a n =>
      simp only [pop] at h
      split at h
      · next hm => subst hm; simpa [denF, It.den, pw_zero] using ih h
      · next hm =>
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        have e : denF (if n + 1 = 1 then l else It.p a (n + 1 - 1) :: l) = pw n (pile a) ++ denF l := by
          split
          · next h' => have : n = 0 := by omega
                       subst this; simp [pw_zero]
          · simp [denF, It.den]
        split at h
        · next ha => cases h; subst ha; rw [e]; simp [denF, It.den, pw_succ, pile, xs_zero]
        · next ha =>
          obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
          cases h
          simp only [denF, e]
          simp [It.den, pw_succ, pile, xs_succ, pw_zero]

/-- The first symbols, at most `k`, as a word, and what is left. -/
def window : Nat → List It → List Bool × List It
  | 0, l => ([], l)
  | k + 1, l =>
    match pop l with
    | none => ([], l)
    | some (s, l') => let r := window k l'; (s :: r.1, r.2)

theorem window_ok : ∀ (k : Nat) (l : List It), denF l = (window k l).1 ++ denF (window k l).2 := by
  intro k
  induction k with
  | zero => intro l; rfl
  | succ k ih =>
    intro l
    simp only [window]
    split
    · rfl
    · next s l' h => simp [pop_ok h, ← ih l']

/-- `k` symbols X taken off the first item. -/
def dropX (k : Nat) : List It → Option (List It)
  | .x m :: l => if k ≤ m then some (if k = m then l else .x (m - k) :: l) else none
  | .p a n :: l => if k ≤ a ∧ 0 < n then some (.p (a - k) 1 :: (if n = 1 then l else .p a (n - 1) :: l)) else none
  | [] => none

theorem dropX_ok {k : Nat} {l l' : List It} (h : dropX k l = some l') : denF l = xs k ++ denF l' := by
  unfold dropX at h
  split at h
  · next m l =>
    split at h
    · next hk =>
      cases h
      split
      · next h => subst h; simp [denF, It.den]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
        simp [denF, It.den, xs_add]
    · cases h
  · next a n l =>
    split at h
    · next hk =>
      obtain ⟨hk, hn⟩ := hk
      cases h
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have e : denF (if n + 1 = 1 then l else It.p (k + j) (n + 1 - 1) :: l) = pw n (pile (k + j)) ++ denF l := by
        split
        · next h' => have : n = 0 := by omega
                     subst this; simp [pw_zero]
        · simp [denF, It.den]
      simp only [denF, e]
      simp [It.den, pw_succ, pw_zero, ← pile_add]
    · cases h
  · cases h

/-! ## One trip, tidied up -/

/-- Symbols at the near end of some cells. -/
def lead : List Bool → List Bool × List Bool
  | true :: false :: true :: true :: true :: false :: r => let p := lead r; (false :: p.1, p.2)
  | true :: false :: true :: true :: true :: true :: false :: r => let p := lead r; (true :: p.1, p.2)
  | r => ([], r)

/-- The same in cells that are read backwards. -/
def trail : List Bool → List Bool × List Bool
  | false :: true :: true :: true :: false :: true :: r => let p := trail r; (false :: p.1, p.2)
  | false :: true :: true :: true :: true :: false :: true :: r => let p := trail r; (true :: p.1, p.2)
  | r => ([], r)

/-- `f` does something in `n` trips with the word `K`. -/
structure Did (left : Bool) (f K : List Bool) where
  n : Nat
  g : Nat
  d : Nat
  e : List Bool
  f' : List Bool
  K' : List Bool
  far : Nat         -- so many symbols at the far end were not looked at
  ok : Loc left g n f K d e f' K'

/-- After one trip the front is the cells `c`: symbols at the two ends go to the words there, but the last one on the left stays with the front. -/
def tidy {left : Bool} {f K : List Bool} {g d : Nat} {e c K' : List Bool} (far : Nat) (h : Loc left g 1 f K d e c K') : Option (Did left f K) :=
  match left with
  | true =>
    let q := trail c.reverse
    let m := q.2.reverse; let b := q.1.reverse
    if hc : c = m ++ cellsW b then some ⟨1, g, d, e, m, b ++ K', far, (hc ▸ h : Loc true g 1 f K d e (m ++ cellsW b) K').back⟩ else none
  | false =>
    let p := lead c
    let q := trail p.2.reverse
    let t := p.1; let m := q.2.reverse; let b := q.1.reverse
    if hc : c = cellsW t ++ (m ++ cellsW b) then
      have h₁ : Loc false g 1 f K d (e ++ t) m (b ++ K') := by rw [hc] at h; exact h.out.back
      if m = [] then some ⟨1, g, d, e ++ t, m, b ++ K', far, h₁⟩ else
      match hl : (e ++ t).reverse with
      | [] => none
      | s :: r =>
        have hs : e ++ t = r.reverse ++ [s] := by have := congrArg List.reverse hl; simpa using this
        some ⟨1, max g (1 - r.reverse.length), d, r.reverse, cellsW [s] ++ m, b ++ K', far,
          (hs ▸ h₁ : Loc false g 1 f K d (r.reverse ++ [s]) m (b ++ K')).pull (by omega) (by omega)⟩
    else none

/-- One trip, with `K` known on the right; the first `k` symbols of it are looked at (or more, `fuel`). -/
def micro (left : Bool) (f K : List Bool) : Nat → Nat → Option (Did left f K)
  | 0, _ => none
  | fuel + 1, k =>
    let u := K.take k
    have hK : u ++ K.drop k = K := List.take_append_drop k K
    match left with
    | false =>
      match h : one (f ++ cellsW u) none with
      | some (o, c, false) => tidy (left := false) (K.length - k) (hK ▸ (Loc.of_one h).frame (K.drop k))
      | _ =>
        match hs : K.drop k with
        | [] => none
        | s :: t =>
          have hK' : u ++ [s] ++ t = K := by rw [List.append_assoc, List.singleton_append, ← hs]; exact hK
          match h : one (f ++ cellsW u) (some s) with
          | some (o, c, true) => tidy (left := false) t.length (hK' ▸ (Loc.of_one_rest h).frame t)
          | _ => micro false f K fuel (k + 1)
    | true =>
      match h : oneL (f ++ cellsW u) none with
      | some (c, false) => tidy (left := true) (K.length - k) (hK ▸ (Loc.of_oneL h).frame (K.drop k))
      | _ =>
        match hs : K.drop k with
        | [] => none
        | s :: t =>
          have hK' : u ++ [s] ++ t = K := by rw [List.append_assoc, List.singleton_append, ← hs]; exact hK
          match h : oneL (f ++ cellsW u) (some s) with
          | some (c, true) => tidy (left := true) t.length (hK' ▸ (Loc.of_oneL_rest h).frame t)
          | _ => micro true f K fuel (k + 1)

/-- Trips one after the other until `stop`, or until more than `K` is needed. -/
def some_ {left : Bool} {f K : List Bool} (stop : List Bool → List Bool → Bool) : Nat → Did left f K → Did left f K
  | 0, D => D
  | fuel + 1, D =>
    if 0 < D.n && stop D.f' D.K' then D else
    match micro left D.f' D.K' 14 0 with
    | none => D
    | some M => some_ stop fuel ⟨D.n + M.n, max D.g (M.g + D.n - D.e.length), D.d + M.d, D.e ++ M.e, M.f', M.K', min D.far M.far,
        D.ok.seq M.ok (Nat.le_max_left _ _) (by have := Nat.le_max_right D.g (M.g + D.n - D.e.length); omega)⟩

/-! ## What is remembered -/

/-- Symbols as items, last one first. -/
def items (w : List Bool) : List It := w.foldl (fun l s => push l (if s then .p 0 1 else .x 1)) []

theorem den_sym (s : Bool) : (if s then It.p 0 1 else It.x 1).den = [s] := by cases s <;> simp [It.den, pw_one, pile, xs_zero, xs_succ]

theorem items_ok (w : List Bool) : denB (items w) = w := by
  have : ∀ (w : List Bool) (l : List It), denB (w.foldl (fun l s => push l (if s then .p 0 1 else .x 1)) l) = denB l ++ w := by
    intro w
    induction w with
    | nil => intro l; simp
    | cons s w ih => intro l; rw [List.foldl_cons, ih, push_ok, den_sym]; simp
  simpa [denB, items] using this w []

/-- The front `f` with the symbols `u` (both as codes); `K` are the first of them, the others (`rest`) do not matter. -/
structure Near (left : Bool) where
  f : Nat
  u : Nat
  K : Nat
  rest : List It
  hK : dec u = dec K ++ denF rest
  n : Nat
  g : Nat
  d : Nat
  e : List It
  len : Nat
  f' : Nat
  K' : List It
  big : Bool      -- the new front is long and may be two
  hl : lenB e = len
  ok : Loc left g n (dec f) (dec K) d (denB e) (dec f') (denF K')

def near (left : Bool) (fuel : Nat) (f u : Nat) : Option (Near left) :=
  let w := dec u
  let trips (w : List Bool) : Did left (dec f) w :=
    -- stop where a wall has just been passed
    some_ (fun f' K' => f'.isEmpty || 26 < f'.length || (K'.length < w.length && w[w.length - K'.length - 1]? == some true && K' == w.drop (w.length - K'.length))) fuel ⟨0, 0, 0, [], dec f, w, w.length, Loc.refl left _ _⟩
  let k := w.length - (trips w).far
  let D := trips (w.take k)
  if D.n = 0 then none else
  some ⟨f, u, enc (w.take k), (items (w.drop k)).reverse, by rw [dec_enc, denF_reverse, items_ok, List.take_append_drop], D.n, D.g, D.d, items D.e, _, enc D.f', (items D.K').reverse, 26 < D.f'.length, rfl, by
    rw [items_ok, dec_enc, dec_enc, denF_reverse, items_ok]; exact D.ok⟩

/-- Along a run of X: `c` of them are used up in `n` trips. -/
structure Cyc (left : Bool) where
  f : Nat
  n : Nat
  g : Nat
  d : Nat
  m : Nat
  c : Nat
  k : Nat
  hc : 0 < c ∧ 0 < n
  ok : Loc left g n (dec f) (xs c ++ xs k) d (xs m) (dec f) (xs k)

def cyc (left : Bool) (f : Nat) : Option (Cyc left) :=
  let u := dec f
  let D := some_ (fun f' K' => f' == u && K'.length < 6) 20 ⟨0, 0, 0, [], u, xs 6, 6, Loc.refl left _ _⟩
  let k := D.K'.length; let m := D.e.length
  if h : k < 6 ∧ 0 < D.n ∧ D.f' = u ∧ D.K' = xs k ∧ D.e = xs m then
    some ⟨f, D.n, D.g, D.d, m, 6 - k, k, ⟨by omega, h.2.1⟩, by
      have := D.ok
      rw [h.2.2.1, h.2.2.2.1, h.2.2.2.2] at this
      rw [show xs (6 - k) ++ xs k = xs 6 by rw [← xs_add]; congr 1; omega]
      exact this⟩
  else none

/-- Through `c` walls of a pile `(X^a W)^(c + m)` that comes after `X^b W`. -/
structure Cross (left : Bool) where
  f : Nat
  a : Nat
  b : Nat
  c : Nat
  m : Nat
  n : Nat
  g : Nat
  d : Nat
  e : List It
  len : Nat
  hl : lenB e = len
  hn : 0 < n ∧ 0 < c
  ok : Loc left g n (dec f) (pile b ++ pw (c + m) (pile a)) d (denB e) (dec f) (pile b ++ pw m (pile a))

structure Mem (left : Bool) where
  near : Std.HashMap Nat (Option (Near left))
  one : Std.HashMap Nat (Option (Near left))
  cyc : Std.HashMap Nat (Option (Cyc left))
  cross : Std.HashMap (Nat × Nat × Nat) (Option (Cross left))

instance (left : Bool) : Inhabited (Mem left) := ⟨⟨{}, {}, {}, {}⟩⟩

variable {left : Bool}

def Mem.getNear (M : Mem left) (f K : Nat) : Mem left × Option (Near left) :=
  let k := f * 16384 + K
  match M.near[k]? with
  | some r => (M, r)
  | none => let r := H23160.near left 64 f K; ({ M with near := M.near.insert k r }, r)

def Mem.getOne (M : Mem left) (f K : Nat) : Mem left × Option (Near left) :=
  let k := f * 16384 + K
  match M.one[k]? with
  | some r => (M, r)
  | none => let r := H23160.near left 1 f K; ({ M with one := M.one.insert k r }, r)

def Mem.getCyc (M : Mem left) (f : Nat) : Mem left × Option (Cyc left) :=
  match M.cyc[f]? with
  | some r => (M, r)
  | none => let r := H23160.cyc left f; ({ M with cyc := M.cyc.insert f r }, r)

/-! ## A step of a front -/

/-- At most `N` trips of the front `f` with the word `v` right of it: the first part of `v` becomes `K'`, the rest of it (`v₁`) stays. -/
structure Mv (left : Bool) (f : Nat) (v : List Bool) (N : Nat) where
  n : Nat
  g : Nat
  d : Nat
  e : List It
  len : Nat
  f' : Nat
  K' : List It
  v₁ : Qu
  big : Bool
  hl : lenB e = len
  hn : n ≤ N
  ok : ∃ K, v = K ++ v₁.den ∧ Loc left g n (dec f) K d (denB e) (dec f') (denF K')

/-- Along the run of X at the near end. -/
def stepX (C : Cyc left) (f : Nat) (v : Qu) (m N : Nat) : Option (Mv left f v.den N) :=
  if hf : C.f = f then
    let q := min (N / C.n) ((m - 6) / C.c + 1)
    if q = 0 then none else
    match h : dropX (q * C.c + C.k) v.fr with
    | none => none
    | some r =>
      let e := if q * C.m = 0 then [] else [It.x (q * C.m)]
      have he : denB e = pw q (xs C.m) := by
        have : ∀ q m, pw q (xs m) = xs (q * m) := by intro q m; simp [pw, xs]
        rw [this]
        simp only [e]
        split
        · next h => rw [h]; rfl
        · simp [denB, It.den]
      some ⟨q * C.n, C.g + q * (C.n - C.m), q * C.d, e, _, f, [.x C.k], ⟨r, v.bk⟩, false, rfl,
        Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) (Nat.div_mul_le_self _ _),
        pw q (xs C.c) ++ xs C.k, by
          have : pw q (xs C.c) = xs (q * C.c) := by simp [pw, xs]
          rw [this, ← xs_add, Qu.den, dropX_ok h, Qu.den, List.append_assoc], by
          have := C.ok.pow (by rw [← xs_add, ← xs_add, Nat.add_comm]) q
          rw [hf] at this
          rw [he]
          simpa [denF, It.den, xs] using this⟩
  else none

/-- A few trips. -/
def stepNear (M : Mem left) (f : Nat) (v : Qu) (N : Nat) : Mem left × Option (Mv left f v.den N) :=
  let w := window 12 v.fr
  let u := enc w.1
  let use (r : Option (Near left)) : Option (Mv left f v.den N) :=
    match r with
    | none => none
    | some D =>
      if h : D.f = f ∧ D.u = u ∧ D.n ≤ N then
        some ⟨D.n, D.g, D.d, D.e, D.len, D.f', D.K', ⟨fronts D.rest w.2, v.bk⟩, D.big, D.hl, h.2.2, dec D.K, by
          have := D.hK
          rw [h.2.1, dec_enc] at this
          rw [Qu.den, window_ok 12 v.fr, this, Qu.den, fronts_ok]; simp only [List.append_assoc]; rfl, by
          have := D.ok; rw [h.1] at this; exact this⟩
      else none
  let r := M.getNear f u
  match use r.2 with
  | some m => (r.1, some m)
  | none => let r := r.1.getOne f u; (r.1, use r.2)

def runX : List It → Nat
  | .x m :: _ => m
  | .p a _ :: _ => a
  | [] => 0

/-- A step without piles; `v` should have something in front. -/
def stepC (M : Mem left) (f : Nat) (v : Qu) (N : Nat) : Mem left × Option (Mv left f v.den N) :=
  let m := runX v.fr
  if m < 6 then stepNear M f v N else
  match M.getCyc f with
  | (M, none) => stepNear M f v N
  | (M, some C) =>
    match stepX C f v m N with
    | some m => (M, some m)
    | none => stepNear M f v N

/-- `X^b W (X^a W)^n` as a word between fronts. -/
def two (b a n : Nat) : Qu := if b = a then ⟨[.p a (n + 1)], []⟩ else ⟨[.p b 1, .p a n], []⟩

theorem two_ok (b a n : Nat) : (two b a n).den = pile b ++ pw n (pile a) := by
  unfold two
  split
  · next h => subst h; simp [Qu.den, denF, denB, It.den, pw_succ]
  · simp [Qu.den, denF, denB, It.den, pw_one]

/-- How many piles `X^a W` there still are, if that is all after `X^b W`. -/
def pilesLeft (v : Qu) : Nat :=
  match v.fr with
  | [.p _ n] => n - 1
  | [.p _ _, .p _ n] => n
  | _ => 0

/-- Steps until the front looks the same again in front of fewer piles. -/
def solo (f a b : Nat) : Nat → Mem left → (n g d : Nat) → (e : List It) → (len : Nat) → (f' : Nat) → (v : Qu) →
    (lenB e = len ∧ Loc left g n (dec f) (pile b ++ pw 8 (pile a)) d (denB e) (dec f') v.den) → Mem left × Option (Cross left)
  | 0, M, _, _, _, _, _, _, _, _ => (M, none)
  | fuel + 1, M, n, g, d, e, len, f', v, H =>
    let m := pilesLeft v
    if h : f' = f ∧ v = two b a m ∧ 0 < n ∧ m < 8 ∧ 0 < m then
      (M, some ⟨f, a, b, 8 - m, m, n, g, d, e, len, H.1, ⟨h.2.2.1, by omega⟩, by
        have := H.2
        rw [h.1, h.2.1, two_ok] at this
        rw [show 8 - m + m = 8 by omega]; exact this⟩)
    else
      match stepC M f' v (n + 10 ^ 9 * (a + 1)) with
      | (M, none) => (M, none)
      | (M, some m) =>
        if m.big then (M, none) else
        solo f a b fuel M (n + m.n) (max g (m.g + n - len)) (d + m.d) (pushes e m.e) (len + m.len) m.f' ⟨fronts m.K' m.v₁.fr, m.v₁.bk⟩ (by
          obtain ⟨K, hv, hK⟩ := m.ok
          have h₁ := H.2
          rw [hv] at h₁
          have h₂ := h₁.seq (hK.frame m.v₁.den) (Nat.le_max_left _ (m.g + n - len)) (by
            rw [lenB_ok, H.1]; have := Nat.le_max_right g (m.g + n - len); omega)
          refine ⟨?_, ?_⟩
          · rw [← lenB_ok, pushes_ok, List.length_append, lenB_ok, lenB_ok, H.1, m.hl]
          · rw [pushes_ok]
            simpa [Qu.den, fronts_ok, List.append_assoc] using h₂)

def Mem.getCross (M : Mem left) (f a b : Nat) : Mem left × Option (Cross left) :=
  match M.cross[(f, a, b)]? with
  | some r => (M, r)
  | none =>
    let r := solo f a b 100 M 0 0 0 [] 0 f (two b a 8) ⟨rfl, by rw [two_ok]; simpa [denB] using Loc.refl left _ _⟩
    ({ r.1 with cross := r.1.cross.insert (f, a, b) r.2 }, r.2)

theorem pw_mul (q n : Nat) (u : List Bool) : pw q (pw n u) = pw (q * n) u := by
  induction q with
  | zero => simp [pw_zero]
  | succ q ih => rw [pw_succ, ih, ← pw_add, Nat.succ_mul, Nat.add_comm]

theorem pw_shift (q : Nat) (u v : List Bool) : pw (q + 1) (u ++ v) = u ++ (pw q (v ++ u) ++ v) := by
  induction q with
  | zero => simp [pw_succ, pw_zero]
  | succ q ih => rw [pw_succ, ih, pw_succ q (v ++ u)]; simp [List.append_assoc]

/-- A word many times over (only for the shapes that happen, or not too often). -/
def power (e : List It) (q : Nat) : Option { l : List It // denB l = pw q (denB e) } :=
  match e with
  | [] => some ⟨[], by simp [denB, pw]⟩
  | [.x m] => some ⟨[.x (q * m)], by simp [denB, It.den, pw, xs]⟩
  | [.p a n] => some ⟨[.p a (q * n)], by simp [denB, It.den, pw_mul]⟩
  | [.x j, .p k 1] =>
    if h : q = 0 then some ⟨[], by subst h; simp [denB, pw]⟩ else
    some ⟨[.x j, .p (j + k) (q - 1), .p k 1], by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      simp only [denB, It.den, List.nil_append, pw_one, pw_shift, pile_add]
      simp⟩
  | e =>
    let rec go : (q : Nat) → { l : List It // denB l = pw q (denB e) }
      | 0 => ⟨[], by simp [denB, pw]⟩
      | q + 1 => let r := go q; ⟨pushes r.1 e, by rw [pushes_ok, r.2, pw_comm rfl, ← pw_succ]⟩
    if q ≤ 64 then some (go q) else none

/-- `X^b W` and then `(X^a W)^n`, `n ≥ 9`, at the near end of a word, and what comes after it. -/
def piles : List It → Option (Nat × Nat × Nat × List It)
  | .p a n :: r =>
    if 10 ≤ n then some (a, a, n - 1, r) else
    if n = 1 then
      match r with
      | .p a' n' :: r => if 9 ≤ n' ∧ a < a' ∧ a' ≤ a + 8 then some (a, a', n', r) else none
      | _ => none
    else none
  | _ => none

theorem piles_ok {l r : List It} {b a n : Nat} (h : piles l = some (b, a, n, r)) : denF l = pile b ++ (pw n (pile a) ++ denF r) := by
  unfold piles at h
  split at h
  · next a' n' r' =>
    split at h
    · next hn =>
      cases h
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n' ≠ 0)
      simp [denF, It.den, pw_succ]
    · split at h
      · next hn =>
        subst hn
        split at h
        · split at h
          · cases h; simp [denF, It.den, pw_one]
          · cases h
        · cases h
      · cases h
  · cases h

/-- Through a pile, all at once. -/
def stepP (C : Cross left) (f : Nat) (v : Qu) (N : Nat) : Option (Mv left f v.den N) :=
  match hv : piles v.fr with
  | some (b, a, n, r) =>
    if hf : C.f = f ∧ C.a = a ∧ C.b = b ∧ C.m ≤ n then
      let q := min (N / C.n) ((n - C.m) / C.c)
      let q := if 3 ≤ C.e.length then min q 64 else q
      have hq : q ≤ N / C.n ∧ q ≤ (n - C.m) / C.c := by simp only [q]; split <;> omega
      if q = 0 then none else
      match power C.e q with
      | none => none
      | some e =>
        some ⟨q * C.n, C.g + q * (C.n - C.len), q * C.d, e.1, _, f, [.p b 1, .p a C.m], ⟨if n = q * C.c + C.m then r else .p a (n - (q * C.c + C.m)) :: r, v.bk⟩,
          false, rfl, Nat.le_trans (Nat.mul_le_mul_right _ hq.1) (Nat.div_mul_le_self _ _),
          pile b ++ pw (q * C.c + C.m) (pile a), by
            have hn : q * C.c + C.m ≤ n := by
              have := Nat.le_trans (Nat.mul_le_mul_right C.c hq.2) (Nat.div_mul_le_self _ _); omega
            have : denF (if n = q * C.c + C.m then r else .p a (n - (q * C.c + C.m)) :: r) = pw (n - (q * C.c + C.m)) (pile a) ++ denF r := by
              split
              · next h => rw [← h, Nat.sub_self]; rfl
              · rfl
            rw [Qu.den, Qu.den, piles_ok hv, this]
            conv => lhs; rw [show n = (q * C.c + C.m) + (n - (q * C.c + C.m)) by omega, pw_add]
            simp only [List.append_assoc], by
            have := C.ok.powA q
            rw [lenB_ok, C.hl, hf.1, hf.2.1, hf.2.2.1] at this
            rw [e.2]
            simpa [denF, It.den, pw_one] using this⟩
    else none
  | none => none

def step₁ (M : Mem left) (f : Nat) (v : Qu) (N : Nat) : Mem left × Option (Mv left f v.den N) :=
  match piles v.fr with
  | some (b, a, _, _) =>
    match M.getCross f a b with
    | (M, none) => stepC M f v N
    | (M, some C) =>
      match stepP C f v N with
      | some m => (M, some m)
      | none => stepC M f v N
  | _ => stepC M f v N

/-! ## The whole tape -/

/-! ## Several steps at once

A front goes on by itself as long as the word right of it lasts, and the trips that it passes on are made together at the end. -/

/-- At most `N` trips of the front `f` with the word `v` right of it, which becomes `w`; at least the last `s` symbols of `v` stay. -/
structure Mvs (left : Bool) (f : Nat) (v : List Bool) (N : Nat) where
  n : Nat
  g : Nat
  d : Nat
  e : List It
  len : Nat
  f' : Nat
  w : Qu
  s : Nat
  big : Bool
  hl : lenB e = len
  hn : n ≤ N
  ok : ∃ K K' t, v = K ++ t ∧ w.den = K' ++ t ∧ s ≤ t.length ∧ Loc left g n (dec f) K d (denB e) (dec f') K'

/-- A length that `v` has at least, from its first few items. -/
def Qu.room (v : Qu) : Nat := lenB (v.fr.take 5) + lenB (v.bk.take 5)

theorem lenB_take (k : Nat) (l : List It) : lenB (l.take k) ≤ lenB l := by
  induction l generalizing k with
  | nil => simp
  | cons i l ih => cases k with
    | zero => simp [lenB]
    | succ k => simpa [lenB] using ih k

theorem Qu.room_ok (v : Qu) : v.room ≤ v.den.length := by
  have a := lenB_take 5 v.fr
  have b := lenB_take 5 v.bk
  have c : (denF v.fr).length = lenB v.fr := by
    have := denB_rev v.fr
    rwa [denB_rev'] at this
  rw [Qu.room, Qu.den, List.length_append, lenB_ok, c]
  omega

def Mv.all {f N : Nat} {v : List Bool} (m : Mv left f v N) : Mvs left f v N :=
  ⟨m.n, m.g, m.d, m.e, m.len, m.f', ⟨fronts m.K' m.v₁.fr, m.v₁.bk⟩, m.v₁.room, m.big, m.hl, m.hn, by
    obtain ⟨K, hv, hK⟩ := m.ok
    exact ⟨K, _, _, hv, by simp [Qu.den, fronts_ok, List.append_assoc], m.v₁.room_ok, hK⟩⟩

/-- One step after the others. -/
def Mvs.add {f N : Nat} {v : List Bool} (b : Mvs left f v N) (m : Mvs left b.f' b.w.den (N - b.n)) : Mvs left f v N :=
  ⟨b.n + m.n, max b.g (m.g + b.n - b.len), b.d + m.d, pushes b.e m.e, b.len + m.len, m.f', m.w, min b.s m.s, m.big,
    by rw [← lenB_ok, pushes_ok, List.length_append, lenB_ok, lenB_ok, b.hl, m.hl],
    by have := b.hn; have := m.hn; omega, by
    obtain ⟨K, K', t, hv, hw, hs, h⟩ := b.ok
    obtain ⟨L, L', u, hv', hw', hs', h'⟩ := m.ok
    have h1 := Nat.le_max_left b.g (m.g + b.n - b.len)
    have h2 : m.g + b.n ≤ max b.g (m.g + b.n - b.len) + (denB b.e).length := by
      rw [lenB_ok, b.hl]; have := Nat.le_max_right b.g (m.g + b.n - b.len); omega
    rw [hw] at hv'
    simp only [pushes_ok]
    rcases List.append_eq_append_iff.mp hv' with ⟨r, rfl, rfl⟩ | ⟨r, rfl, rfl⟩
    · exact ⟨K ++ r, L', u, by rw [hv, List.append_assoc], hw', by omega, (h.frame r).seq h' h1 h2⟩
    · exact ⟨K, L' ++ r, t, hv, by rw [hw', List.append_assoc], by omega, h.seq (h'.frame r) h1 h2⟩⟩

/-- More steps, as long as `room` symbols stay. -/
def Mvs.more {f N : Nat} {v : List Bool} : Nat → Mem left → Mvs left f v N → Mem left × Mvs left f v N
  | 0, M, b => (M, b)
  | k + 1, M, b =>
    if b.n = N ∨ b.s < 8 ∨ b.big then (M, b) else
    match step₁ M b.f' b.w.flip (N - b.n) with
    | (M, none) => (M, b)
    | (M, some m) => if m.v₁.room < 8 then (M, b) else more k M (b.add (b.w.flip_ok ▸ m.all))

/-- A front and the word right of it. -/
structure Fr where
  f : Nat
  v : Qu
  deriving Inhabited

/-- Fronts and words, then the blank end. -/
def den : List Fr → Tape
  | [] => E
  | x :: r => app (dec x.f) (word x.v.den (den r))

/-- Two or more symbols inside a front cut it in two: the first part, the symbols between them, and the second part, which begins with a symbol. -/
def cut (f : Nat) : Option (Nat × List Bool × Nat) :=
  let rec go : Nat → List Bool → List Bool → Option (List Bool × List Bool × List Bool)
    | 0, _, _ => none
    | n + 1, l, r =>
      let p := lead r
      if 2 ≤ p.1.length && 8 ≤ l.length then
        match p.1.reverse with
        | s :: t => some (l.reverse, t.reverse, cells s ++ p.2)
        | [] => none
      else match r with
        | [] => none
        | c :: r => go n (c :: l) r
  let u := dec f
  match go 200 [] u with
  | some (a, w, b) => if a ++ (cellsW w ++ b) = u then some (enc a, w, enc b) else none
  | none => none

theorem cut_ok {f a b : Nat} {w : List Bool} (h : cut f = some (a, w, b)) (T : Tape) : app (dec f) T = app (dec a) (word w (app (dec b) T)) := by
  unfold cut at h
  simp only at h
  split at h
  · split at h
    · next e =>
      cases h
      rw [← e, app2, app2, dec_enc, dec_enc, app_word]
    · cases h
  · cases h

/-- What a front has done: `n` trips, `e` handed back (`len` symbols), `g` as in `Rel`. -/
structure Acc where
  n : Nat
  g : Nat
  e : List It
  len : Nat

/-- The trips of a step that go on to the rest `r`, sent there by `arr`. -/
def pass (arr : Mem false → List Fr → Nat → Mem false × Option (Acc × List Fr)) {f N : Nat} {v : List Bool} (M : Mem false) (r : List Fr)
    (m : Mvs left f v N) : Mem false × Option (Acc × List Fr) :=
  match (if m.d = 0 then (M, some (⟨0, 0, [], 0⟩, r)) else arr M r m.d) with
  | (M, none) => (M, none)
  | (M, some (B, r)) => if B.g ≤ m.s then (M, some (B, r)) else (M, none)

/-- The word right of the front after a step. -/
def Mvs.next {f N : Nat} {v : List Bool} (m : Mvs left f v N) (e : List It) : Qu := ⟨m.w.fr, pushes m.w.bk e⟩

/-- The front after a step, cut in two if that is possible. -/
def Mvs.after {f N : Nat} {v : List Bool} (m : Mvs left f v N) (e : List It) (r : List Fr) : Fr × List Fr :=
  match (if m.big then cut m.f' else none) with
  | none => (⟨m.f', m.next e⟩, r)
  | some (a, w, b) => (⟨a, ⟨(items w).reverse, []⟩⟩, ⟨b, m.next e⟩ :: r)

/-- Two fronts that stand close together as one. -/
def join (f : Nat) (v : Qu) : List Fr → Option (Fr × List Fr)
  | [] => none
  | ⟨f₂, v₂⟩ :: r => if v.atLeast 20 then none else some (⟨enc (dec f ++ (cellsW v.den ++ dec f₂)), v₂⟩, r)

/-- What a front did: `n` trips, `g`, what was handed back with its length, and the tape from this front on. -/
abbrev Got := Nat × Nat × List It × Nat × Fr × List Fr

/-- One trip. -/
def single (arr : Mem false → List Fr → Nat → Mem false × Option (Acc × List Fr)) (f : Nat) (v : Qu) (r : List Fr) (M : Mem false) :
    Mem false × Option Got :=
  match stepNear (left := false) M f v 1 with
  | (M, none) => (M, none)
  | (M, some m) => let m := m.all
    match pass arr M r m with
    | (M, none) => (M, none)
    | (M, some (B, r)) => (M, some (m.n, m.g, m.e, m.len, m.after B.e r))

/-- A step of at most `N` trips; `els` if too little of the word stays between this front and the next. -/
def many (arr : Mem false → List Fr → Nat → Mem false × Option (Acc × List Fr)) (f : Nat) (v : Qu) (r : List Fr) (N : Nat)
    (els : Mem false → Nat → Mem false × Option Got) (M : Mem false) : Mem false × Option Got :=
  match step₁ (left := false) M f v N with
  | (M, none) => single arr f v r M
  | (M, some m) => match m.all.more 100 M with
  | (M, m) => match pass arr M r m with
    | (M, none) => els M m.n
    | (M, some (B, r)) => (M, some (m.n, m.g, m.e, m.len, m.after B.e r))

/-- A step of at most `N` trips; if too little of the word stays between the two fronts, with a quarter of them, and so on. -/
def down (arr : Mem false → List Fr → Nat → Mem false × Option (Acc × List Fr)) (f : Nat) (v : Qu) (r : List Fr) : Nat → Nat → Mem false → Mem false × Option Got
  | 0, _, M => single arr f v r M
  | k + 1, N, M => many arr f v r N (fun M n => down arr f v r k (n / 4) M) M

/-- `N` more trips to the first front of `fs`. -/
def arrive : Nat → Mem false → List Fr → Nat → Acc → Mem false × Option (Acc × List Fr)
  | 0, M, _, _, _ => (M, none)
  | fuel + 1, M, fs, N, A =>
    if N = 0 then (M, some (A, fs)) else
    match fs with
    | [] => (M, some (⟨A.n + N, max A.g (A.n - A.len), push A.e (.p 0 N), A.len + N⟩, []))
    | x :: r =>
      if x.f = 1 then     -- the front is gone: its word goes to the left
        arrive fuel M r N ⟨A.n, A.g, pushes (pushes A.e x.v.fr.reverse) x.v.bk, A.len + lenB x.v.fr + lenB x.v.bk⟩
      else
      let v := x.v.flip
      let arr := fun M r d => arrive fuel M r d ⟨0, 0, [], 0⟩
      match down arr x.f v r 1000 N M with
      | (M, some (n, g, e, len, y, r)) => arrive fuel M (y :: r) (N - n) ⟨A.n + n, max A.g (g + A.n - A.len), pushes A.e e, A.len + len⟩
      | (M, none) =>
        match join x.f v r with
        | none => (M, none)
        | some (y, r) => arrive fuel M (y :: r) N A

/-- A tape and what is remembered. -/
structure Sta where
  L : Mem true
  M : Mem false
  x : Fr
  fs : List Fr
  n : Nat

abbrev GotL := Mem true × Mem false × Option (Nat × Fr × List Fr)

def singleL (arr : Mem false → List Fr → Nat → Mem false × Option (Acc × List Fr)) (f : Nat) (v : Qu) (r : List Fr) (L : Mem true) (M : Mem false) : GotL :=
  match stepNear L f v 1 with
  | (L, none) => (L, M, none)
  | (L, some m) => let m := m.all
    match pass arr M r m with
    | (M, none) => (L, M, none)
    | (M, some (B, r)) => (L, M, some (m.n, m.after B.e r))

def manyL (arr : Mem false → List Fr → Nat → Mem false × Option (Acc × List Fr)) (f : Nat) (v : Qu) (r : List Fr) (N : Nat)
    (els : Mem true → Mem false → Nat → GotL) (L : Mem true) (M : Mem false) : GotL :=
  match step₁ L f v N with
  | (L, none) => singleL arr f v r L M
  | (L, some m) => match m.all.more 100 L with
  | (L, m) => match pass arr M r m with
    | (M, none) => els L M m.n
    | (M, some (B, r)) => (L, M, some (m.n, m.after B.e r))

def downL (arr : Mem false → List Fr → Nat → Mem false × Option (Acc × List Fr)) (f : Nat) (v : Qu) (r : List Fr) : Nat → Nat → Mem true → Mem false → GotL
  | 0, _, L, M => singleL arr f v r L M
  | k + 1, N, L, M => manyL arr f v r N (fun L M n => downL arr f v r k (n / 4) L M) L M

/-- Trips of the left end until there are `N` of them. -/
def run (N : Nat) : Nat → Sta → Sta
  | 0, s => s
  | fuel + 1, s =>
    if N ≤ s.n then s else
    let v := s.x.v.flip
    let arr := fun M r d => arrive fuel M r d ⟨0, 0, [], 0⟩
    match downL arr s.x.f v s.fs 1000 (N - s.n + 64) s.L s.M with
    | (L, M, some (n, y, r)) => run N fuel ⟨L, M, y, r, s.n + n⟩
    | (L, M, none) =>
      match join s.x.f v s.fs with
      | none => ⟨L, M, ⟨s.x.f, v⟩, s.fs, s.n⟩
      | some (y, r) => run N fuel ⟨L, M, y, r, s.n⟩

/-- `k` trips from a few cells and blank tape. -/
def begins : Nat → List Bool → Option (List Bool)
  | 0, c => some c
  | k + 1, c =>
    match oneL c none with
    | some (c, false) => begins k c
    | _ => none

def ends : List Bool → List Bool
  | false :: r => ends r
  | r => r

/-- The front that makes up the whole tape after 200 trips, up to the last X. -/
@[irreducible] def f200 : Nat :=
  match begins 200 (List.replicate 400 false) with
  | some c => enc ((ends c.reverse).drop 5).reverse
  | none => 1

def sta : Sta := ⟨default, default, ⟨f200, ⟨[], []⟩⟩, [], 200⟩

/-! ## The program is right -/

theorem den_cons (x : Fr) (r : List Fr) : den (x :: r) = app (dec x.f) (word x.v.den (den r)) := rfl

def Sound (arr : Mem false → List Fr → Nat → Mem false × Option (Acc × List Fr)) : Prop :=
  ∀ M r d M' B r', arr M r d = (M', some (B, r')) → Rel false B.g d (den r) (denB B.e) (den r')

theorem pass_ok {arr : Mem false → List Fr → Nat → Mem false × Option (Acc × List Fr)} (ha : Sound arr) {f N : Nat} {v : List Bool} {M M' : Mem false}
    {r r' : List Fr} {m : Mvs left f v N} {B : Acc} (h : pass arr M r m = (M', some (B, r'))) :
    Rel left m.g m.n (app (dec f) (word v (den r))) (denB m.e) (app (dec m.f') (word (m.next B.e).den (den r'))) := by
  unfold pass at h
  have key : ∀ x, (if m.d = 0 then (M, some ((⟨0, 0, [], 0⟩ : Acc), r)) else arr M r m.d) = x →
      ∀ M' B r', x = (M', some (B, r')) → Rel false B.g m.d (den r) (denB B.e) (den r') := by
    intro x hx M' B r' e
    rw [e] at hx
    split at hx
    · next hd => cases hx; rw [hd]; exact Rel.refl false _
    · exact ha _ _ _ _ _ _ hx
  split at h
  · cases h
  · next M₁ B₁ r₁ e =>
    split at h
    · next hg =>
      cases h
      obtain ⟨K, K', t, hv, hw, hs, hK⟩ := m.ok
      have := hK.join (key _ rfl _ _ _ e) (Nat.le_trans hg hs)
      rw [← hv, ← hw] at this
      simpa [Mvs.next, Qu.den, pushes_ok, List.append_assoc] using this
    · cases h

theorem after_ok {f N : Nat} {v : List Bool} (m : Mvs left f v N) (e : List It) (r : List Fr) :
    den ((m.after e r).1 :: (m.after e r).2) = app (dec m.f') (word (m.next e).den (den r)) := by
  unfold Mvs.after
  split
  · rfl
  · next a w b h =>
    split at h
    · rw [cut_ok h]
      simp only [den_cons]
      simp [Qu.den, denF_reverse, items_ok, denB]
    · cases h

theorem join_ok {f : Nat} {v : Qu} {r r' : List Fr} {y : Fr} (h : join f v r = some (y, r')) : den (y :: r') = app (dec f) (word v.den (den r)) := by
  unfold join at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; simp only [den_cons, dec_enc, app2, app_word]

/-- A `Got` that is right. -/
def Good (f : Nat) (v : Qu) (r : List Fr) (N : Nat) (x : Mem false × Option Got) : Prop :=
  ∀ M n g e len y r', x = (M, some (n, g, e, len, y, r')) → n ≤ N ∧ lenB e = len ∧ Rel false g n (app (dec f) (word v.den (den r))) (denB e) (den (y :: r'))

theorem single_ok {arr : Mem false → List Fr → Nat → Mem false × Option (Acc × List Fr)} (ha : Sound arr) {f N : Nat} {v : Qu} {r : List Fr} {M : Mem false}
    (hN : 0 < N) : Good f v r N (single arr f v r M) := by
  intro M' n g e len y r' h
  unfold single at h
  split at h
  · cases h
  · next m₀ _ =>
    generalize m₀.all = m at h
    dsimp only at h
    split at h
    · cases h
    · next hp =>
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨-, rfl, rfl, rfl, rfl, h⟩ := h
      refine ⟨Nat.le_trans m.hn hN, m.hl, ?_⟩
      have := pass_ok ha hp
      rw [← after_ok, h] at this
      exact this

theorem many_ok {arr : Mem false → List Fr → Nat → Mem false × Option (Acc × List Fr)} (ha : Sound arr) {f N N' : Nat} {v : Qu} {r : List Fr} {M : Mem false}
    {els : Mem false → Nat → Mem false × Option Got} (hN : 0 < N) (hN' : N' ≤ N) (he : ∀ M n, n ≤ N → Good f v r N (els M n)) : Good f v r N (many arr f v r N' els M) := by
  unfold many
  split
  · exact single_ok ha hN
  · next m₀ _ =>
    generalize m₀.all.more 100 _ = p
    obtain ⟨M, m⟩ := p
    dsimp only
    split
    · exact he _ _ (Nat.le_trans m.hn hN')
    · next hp =>
      intro M' n g e len y r' h
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨-, rfl, rfl, rfl, rfl, h⟩ := h
      refine ⟨Nat.le_trans m.hn hN', m.hl, ?_⟩
      have := pass_ok ha hp
      rw [← after_ok, h] at this
      exact this

theorem down_ok {arr : Mem false → List Fr → Nat → Mem false × Option (Acc × List Fr)} (ha : Sound arr) {f N : Nat} {v : Qu} {r : List Fr} (hN : 0 < N) :
    ∀ (k N' : Nat) (M : Mem false), N' ≤ N → Good f v r N (down arr f v r k N' M) := by
  intro k
  induction k with
  | zero => intro N' M _; exact single_ok ha hN
  | succ k ih => intro N' M h; exact many_ok ha hN h fun M n hn => ih _ _ (by omega)

/-- **`arrive` does what the machine does.** -/
theorem arrive_ok : ∀ (fuel : Nat) (M : Mem false) (fs : List Fr) (N : Nat) (A : Acc) {M' : Mem false} {A' : Acc} {fs' : List Fr},
    arrive fuel M fs N A = (M', some (A', fs')) → ∀ U : Tape, lenB A.e = A.len → Rel false A.g A.n U (denB A.e) (den fs) →
      A'.n = A.n + N ∧ lenB A'.e = A'.len ∧ Rel false A'.g A'.n U (denB A'.e) (den fs') := by
  intro fuel
  induction fuel with
  | zero => intro M fs N A M' A' fs' h; simp [arrive] at h
  | succ fuel ih =>
    intro M fs N A M' A' fs' h U hl hU
    have ha : Sound (fun M r d => arrive fuel M r d ⟨0, 0, [], 0⟩) := by
      intro M r d M' B r' h
      have := ih _ _ _ _ h (den r) rfl (Rel.refl false _)
      simpa [this.1] using this.2.2
    unfold arrive at h
    split at h
    · next hN => cases h; exact ⟨by omega, hl, hU⟩
    · next hN =>
      split at h
      · cases h
        have he : (It.p 0 N).den = List.replicate N true := by simp [It.den, pw, pile, xs]
        refine ⟨rfl, ?_, ?_⟩
        · rw [← lenB_ok, push_ok, List.length_append, lenB_ok, hl, he]; simp
        · rw [push_ok, he]
          exact hU.seq (rel_end N) (Nat.le_max_left _ _) (by
            show 0 + A.n ≤ max A.g (A.n - A.len) + (denB A.e).length
            rw [lenB_ok, hl]; have := Nat.le_max_right A.g (A.n - A.len); omega)
      · next x r =>
        split at h
        · next hx =>
          refine ih _ _ _ _ h U ?_ ?_
          · simp only [← lenB_ok, pushes_ok, List.length_append, denB_rev]; rw [lenB_ok, hl]
          · rw [den_cons, hx, show dec 1 = [] by rw [dec]; rfl, app_nil] at hU
            have := hU.out
            simp only [pushes_ok, denB_rev']
            simpa [Qu.den, List.append_assoc] using this
        · dsimp only at h
          split at h
          · next M₁ n g e len y r₁ hm =>
            obtain ⟨a, b, c⟩ := down_ok ha (Nat.pos_of_ne_zero hN) 1000 N _ (Nat.le_refl N) _ _ _ _ _ _ _ hm
            rw [Qu.flip_ok, ← den_cons] at c
            obtain ⟨d₁, d₂, d₃⟩ := ih _ _ _ _ h U (by simp only [← lenB_ok, pushes_ok, List.length_append]; rw [lenB_ok, lenB_ok, hl, b]) (by
              simp only [pushes_ok]
              exact hU.seq c (Nat.le_max_left _ _) (by rw [lenB_ok, hl]; have := Nat.le_max_right A.g (g + A.n - A.len); omega))
            exact ⟨by simp only at d₁; omega, d₂, d₃⟩
          · split at h
            · cases h
            · next hj =>
              refine ih _ _ _ _ h U hl ?_
              rw [join_ok hj, Qu.flip_ok, ← den_cons]; exact hU

/-- The left end: the tape after `s.n` trips is `s`. -/
def GoodL (f : Nat) (v : Qu) (r : List Fr) (x : GotL) : Prop :=
  ∀ L M n y r', x = (L, M, some (n, y, r')) → ReachGe trans (C (app (dec f) (word v.den (den r)))) (C (den (y :: r'))) n

theorem singleL_ok {arr : Mem false → List Fr → Nat → Mem false × Option (Acc × List Fr)} (ha : Sound arr) {f : Nat} {v : Qu} {r : List Fr}
    {L : Mem true} {M : Mem false} : GoodL f v r (singleL arr f v r L M) := by
  intro L' M' n y r' h
  unfold singleL at h
  split at h
  · cases h
  · next m₀ _ =>
    generalize m₀.all = m at h
    dsimp only at h
    split at h
    · cases h
    · next hp =>
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨-, -, rfl, h⟩ := h
      have := (pass_ok ha hp).2
      rw [← after_ok, h] at this
      exact this

theorem manyL_ok {arr : Mem false → List Fr → Nat → Mem false × Option (Acc × List Fr)} (ha : Sound arr) {f N : Nat} {v : Qu} {r : List Fr}
    {L : Mem true} {M : Mem false} {els : Mem true → Mem false → Nat → GotL} (he : ∀ L M n, GoodL f v r (els L M n)) : GoodL f v r (manyL arr f v r N els L M) := by
  unfold manyL
  split
  · exact singleL_ok ha
  · next m₀ _ =>
    generalize m₀.all.more 100 _ = p
    obtain ⟨M, m⟩ := p
    dsimp only
    split
    · exact he _ _ _
    · next hp =>
      intro L' M' n y r' h
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨-, -, rfl, h⟩ := h
      have := (pass_ok ha hp).2
      rw [← after_ok, h] at this
      exact this

theorem downL_ok {arr : Mem false → List Fr → Nat → Mem false × Option (Acc × List Fr)} (ha : Sound arr) {f : Nat} {v : Qu} {r : List Fr} :
    ∀ (k N : Nat) (L : Mem true) (M : Mem false), GoodL f v r (downL arr f v r k N L M) := by
  intro k
  induction k with
  | zero => intro N L M; exact singleL_ok ha
  | succ k ih => intro N L M; exact manyL_ok ha fun L M n => ih _ _ _

theorem run_ok (N : Nat) {c : Cfg St} : ∀ (fuel : Nat) (s : Sta), ReachGe trans c (C (den (s.x :: s.fs))) s.n →
    ReachGe trans c (C (den ((run N fuel s).x :: (run N fuel s).fs))) (run N fuel s).n := by
  intro fuel
  induction fuel with
  | zero => intro s h; exact h
  | succ fuel ih =>
    intro s h
    have ha : Sound (fun M r d => arrive fuel M r d ⟨0, 0, [], 0⟩) := by
      intro M r d M' B r' h
      have := arrive_ok _ _ _ _ _ h (den r) rfl (Rel.refl false _)
      simpa [this.1] using this.2.2
    unfold run
    split
    · exact h
    · dsimp only
      split
      · next hm =>
        have := downL_ok ha 1000 _ _ _ _ _ _ _ _ hm
        rw [Qu.flip_ok, ← den_cons] at this
        exact ih _ (h.trans trans this)
      · split
        · simp only [den_cons, Qu.flip_ok] at *; exact h
        · next hj => exact ih _ (by simp only; rw [join_ok hj, Qu.flip_ok, ← den_cons]; exact h)

/-! ## From blank tape -/

theorem begins_ok : ∀ (k : Nat) (c c' : List Bool), begins k c = some c' → ReachGe trans (C (app c blank)) (C (app c' blank)) k := by
  intro k
  induction k with
  | zero => intro c c' h; simp only [begins] at h; cases h; exact ReachGe.refl trans _
  | succ k ih =>
    intro c c' h
    simp only [begins] at h
    split at h
    · next c₁ h₁ =>
      have := oneL_ok h₁ (U := blank) (U' := blank) (by simp)
      exact (this.trans trans (ih _ _ h)).mono trans (by omega)
    · cases h

/-- The first 200 trips end with the tape `sta`. -/
def staOk : Bool :=
  match begins 200 (List.replicate 400 false) with
  | some c => let u := dec f200 ++ cells false; c == u ++ List.replicate (c.length - u.length) false
  | none => false

theorem sta_ok (h : staOk = true) : ReachGe trans (C blank) (C (den (sta.x :: sta.fs))) sta.n := by
  unfold staOk at h
  split at h
  · next c hc =>
    have h₁ := begins_ok _ _ _ hc
    have h₂ := beq_iff_eq.mp h
    rw [h₂, app2, app_blanks, app_blanks, app2] at h₁
    have e : den (sta.x :: sta.fs) = app (dec f200) (app (cells false) blank) := rfl
    rw [e]; exact h₁
  · cases h

/-- `N` trips from blank tape, counted by the program. -/
def longRun (N : Nat) : Bool := staOk && decide (N + 1 ≤ (run (N + 1) 1000000000000 sta).n)

/-- **The run from blank tape does not halt within `N` steps**, if the program counts `N` trips. -/
theorem longRun_ok {N : Nat} (h : longRun N = true) : ∃ c, TM.steps trans N (blankCfg .A) = some c := by
  simp only [longRun, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨m, hm, e⟩ := run_ok (N + 1) 1000000000000 sta (sta_ok h.1)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans h.2 hm)
  rw [show N + 1 + k = (N + k) + 1 by omega] at e
  have s : TM.step trans (C blank) = some (blankCfg .A) := by
    have h : blank 0 = false := rfl
    simp [TM.step, C, trans, blankCfg, cons_false_blank, h, tail_blank]
  rw [steps_succ_of_step trans _ s] at e
  exact (ReachGe.of_steps trans e).mono trans (Nat.le_add_right N k) |>.runs trans

end H23160
