import Letters
import Std.Data.HashMap

/-!
# The far end of the tape, one letter at a time, with run lengths

The far end is a list of runs `(w, n)` in front of blank tape.  `far` sends a head into it in a given state until it comes back over the
cut on the left.  A run is crossed in one move when the head leaves one copy of its word in the state it came in (`cross_right`,
`cross_left`), or when it does so with the cells `y` just behind it restored (`cross_right'`, `cross_left'`).  Which move is tried is
unproved choice.  `same` compares two descriptions of a tape without writing out long runs (`same_sound`), so the program that looks
for repeated words needs no proof either.
-/

namespace Walls

open TM TM.Chunk

variable {Q : Type} [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q)) {b a f : Q}

/-- Runs, nearest first: the number of a word (in reading order, see `dec`) and how often it stands there. -/
abbrev Runs := List (Nat × Nat)

/-- The runs `s` on the right of a cut, then the tape `X`. -/
def on : Runs → Tape → Tape
  | [], X => X
  | (w, n) :: s, X => rep n (dec w) (on s X)

/-- The runs `s` on the left of a cut, then the tape `X`. -/
def onL : Runs → Tape → Tape
  | [], X => X
  | (w, n) :: s, X => rep n (dec w).reverse (onL s X)

omit [DecidableEq Q]

/-! ## Crossing a run -/

/-- Leaves one word: `d` the side entered from (`true`: right). -/
theorem enter_reach (X Y : Tape) {fuel : Nat} {d : Bool} {q : Q} {w : List Bool} {o : Out Q} (h : enter δ fuel d q w = some o) :
    ReachGe δ (if d then at' true (app w.reverse X) Y q else at' false X (app w Y) q) (o.cfg X Y) 0 :=
  (ReachGe.of_steps δ (enter_ok δ X Y h)).mono δ (Nat.zero_le _)

/-- `y s> w^n` goes to `z^n y s>` when one copy does (`y` nearest first, `z` too). -/
theorem cross_right {q : Q} {y w z : List Bool}
    (h : ∀ X Y : Tape, ReachGe δ (at' false (app y X) (app w Y) q) (at' false (app y (app z X)) Y q) 0) (n : Nat) (X Y : Tape) :
    ReachGe δ (at' false (app y X) (rep n w Y) q) (at' false (app y (rep n z X)) Y q) 0 := by
  induction n generalizing X with
  | zero => exact ReachGe.refl δ _
  | succ n ih =>
    have h₁ := h X (rep n w Y)
    have h₂ := ih (app z X)
    rw [rep_app_comm] at h₂
    exact (h₁.trans δ h₂).mono δ (by omega)

theorem cross_left {q : Q} {y w z : List Bool}
    (h : ∀ X Y : Tape, ReachGe δ (at' true (app w X) (app y Y) q) (at' true X (app y (app z Y)) q) 0) (n : Nat) (X Y : Tape) :
    ReachGe δ (at' true (rep n w X) (app y Y) q) (at' true X (app y (rep n z Y)) q) 0 := by
  induction n generalizing Y with
  | zero => exact ReachGe.refl δ _
  | succ n ih =>
    have h₁ := h (rep n w X) Y
    have h₂ := ih (app z Y)
    rw [rep_app_comm] at h₂
    exact (h₁.trans δ h₂).mono δ (by omega)

variable [DecidableEq Q]

/-- One copy of `w` with the cells `y` behind the head: `z`, if the head comes out in the same state with `y` behind it again. -/
def chainR (fuel : Nat) (q : Q) (y w : List Bool) : Option (List Bool) :=
  match walk δ fuel y w q 0 with
  | some ⟨false, v, q', _⟩ =>
    let z := (v.take w.length).reverse
    if q' = q ∧ v.reverse = y ++ z then some z else none
  | _ => none

theorem chainR_ok {fuel : Nat} {q : Q} {y w z : List Bool} (h : chainR δ fuel q y w = some z) (X Y : Tape) :
    ReachGe δ (at' false (app y X) (app w Y) q) (at' false (app y (app z X)) Y q) 0 := by
  unfold chainR at h
  split at h
  · next v q' m hw =>
    obtain ⟨m, -, h₂⟩ := walk_ok δ X Y _ _ _ _ _ hw
    simp only at h
    split at h
    · next hc =>
      cases h
      obtain ⟨rfl, hv⟩ := hc
      have h₃ := (ReachGe.of_steps δ h₂).mono δ (Nat.zero_le _)
      simp only [Out.cfg, Bool.false_eq_true, ite_false, hv, app_append] at h₃
      simpa [at'] using h₃
    · cases h
  · cases h

/-- The same to the left: `w` nearest first, `y` the cells right of the head in reading order. -/
def chainL (fuel : Nat) (q : Q) (y w : List Bool) : Option (List Bool) :=
  match w with
  | [] => none
  | c :: l =>
    match walk δ fuel l (c :: y) q 0 with
    | some ⟨true, v, q', _⟩ =>
      let z := v.drop y.length
      if q' = q ∧ v = y ++ z then some z else none
    | _ => none

theorem chainL_ok {fuel : Nat} {q : Q} {y w z : List Bool} (h : chainL δ fuel q y w = some z) (X Y : Tape) :
    ReachGe δ (at' true (app w X) (app y Y) q) (at' true X (app y (app z Y)) q) 0 := by
  unfold chainL at h
  split at h
  · cases h
  · next c l =>
    split at h
    · next v q' m hw =>
      obtain ⟨m, -, h₂⟩ := walk_ok δ X Y _ _ _ _ _ hw
      simp only at h
      split at h
      · next hc =>
        obtain ⟨rfl, hv⟩ := hc
        cases h
        have h₃ := (ReachGe.of_steps δ h₂).mono δ (Nat.zero_le _)
        simp only [Out.cfg, ite_true] at h₃
        rw [hv, app_append] at h₃
        simpa [at'] using h₃
      · cases h
    · cases h

/-! ## What the head does in one word, remembered -/

variable {δ}


variable (δ) in
/-- The head enters the word `w` in state `q` (`d`: from the right) and leaves the word `v` in state `q'` (`d'`: to the left). -/
structure Pass where
  d : Bool
  q : Q
  w : Nat
  d' : Bool
  q' : Q
  v : Nat
  ok : ∀ X Y : Tape, ReachGe δ (if d then at' true (app (dec w).reverse X) Y q else at' false X (app (dec w) Y) q)
    (if d' then at' true X (app (dec v) Y) q' else at' false (app (dec v).reverse X) Y q') 0

variable (δ) in
def pass1 (d : Bool) (q : Q) (w : Nat) : Option (Pass δ) :=
  match h : enter δ 5000 d q (dec w) with
  | none => none
  | some o =>
    if hv : dec (enc o.w) = o.w then
      some ⟨d, q, w, o.d, o.q, enc o.w, by
        intro X Y
        have := enter_reach δ X Y h
        unfold Out.cfg at this
        rw [hv]; exact this⟩
    else none

variable (δ) in
/-- `m` copies of `w`, with the cells `y` behind the head, become `z`, and the head comes out as it went in. -/
structure Chain where
  d : Bool
  q : Q
  w : Nat
  m : Nat
  y : List Bool
  z : Nat
  ok : ∀ X Y : Tape, if d then
      ReachGe δ (at' true (rep m (dec w).reverse X) (app y Y) q) (at' true X (app y (app (dec z) Y)) q) 0
    else ReachGe δ (at' false (app y X) (rep m (dec w) Y) q) (at' false (app y (app (dec z).reverse X)) Y q) 0

/-- `m` copies of a word as one. -/
def pow (m : Nat) (w : List Bool) : List Bool := (List.replicate m w).flatten

omit [DecidableEq Q] in
theorem app_pow (m : Nat) (w : List Bool) (Y : Tape) : app (pow m w) Y = rep m w Y := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [pow, List.replicate_succ, List.flatten_cons, rep_succ] at *; rw [app_append, ih]

variable (δ) in
def chain1 (d : Bool) (q : Q) (w m : Nat) (y : List Bool) : Option (Chain δ) :=
  if hd : d then
    match h : chainL δ 5000 q y (pow m (dec w).reverse) with
    | none => none
    | some z =>
      if hz : dec (enc z) = z then
        some ⟨d, q, w, m, y, enc z, by
          intro X Y
          have := chainL_ok δ h X Y
          rw [app_pow] at this
          rw [ite_eq_left hd, hz]; exact this⟩
      else none
  else
    match h : chainR δ 5000 q y (pow m (dec w)) with
    | none => none
    | some z =>
      if hz : dec (enc z.reverse) = z.reverse then
        some ⟨d, q, w, m, y, enc z.reverse, by
          intro X Y
          have := chainR_ok δ h X Y
          rw [app_pow] at this
          rw [ite_eq_right hd, hz, List.reverse_reverse]; exact this⟩
      else none

variable (δ) in
/-- What is remembered.  Every entry carries its proof, so a wrong key can do no harm; `ix` numbers the states. -/
structure Book where
  ix : Q → Nat
  small : Array (Option (Pass δ))      -- by `key`, for words of at most twelve cells
  pass : Std.HashMap Nat (Pass δ)      -- for the others
  chain : Std.HashMap UInt64 (Option (Chain δ))

def key (ix : Nat) (d : Bool) (w : Nat) : Nat := (w * 8 + ix) * 2 + d.toNat

def Book.new (ix : Q → Nat) (size : Nat) : Book δ := ⟨ix, Array.replicate size none, {}, {}⟩

def Book.getPass (S : Book δ) (d : Bool) (q : Q) (w : Nat) : Book δ × Option (Pass δ) :=
  let k := key (S.ix q) d w
  if h : k < S.small.size then
    match S.small[k] with
    | some e => (S, some e)
    | none =>
      match pass1 δ d q w with
      | none => (S, none)
      | some e => ({ S with small := S.small.set k (some e) }, some e)
  else
  match S.pass[k]? with
  | some e => (S, some e)
  | none =>
    match pass1 δ d q w with
    | none => (S, none)
    | some e => ({ S with pass := S.pass.insert k e }, some e)

def Book.getChain (S : Book δ) (d : Bool) (q : Q) (w m : Nat) (y : List Bool) : Book δ × Option (Chain δ) :=
  let k := mixHash (hash (key (S.ix q) d w)) (hash (m, y))
  match S.chain[k]? with
  | some e => (S, e)
  | none =>
    let e := chain1 δ d q w m y
    ({ S with chain := S.chain.insert k e }, e)

/-! ## The run into the far end -/

/-- The nearest cells on one side (`left`: nearest cell first), at least `k` if there are so many, and what is left. -/
def take (left : Bool) : Nat → Nat → Runs → List Bool × Runs
  | 0, _, s => ([], s)
  | _ + 1, _, [] => ([], [])
  | fuel + 1, k, (w, n) :: s =>
    if k = 0 then ([], (w, n) :: s) else
    match n with
    | 0 => take left fuel k s
    | m + 1 =>
      let u := if left then (dec w).reverse else dec w
      let r := take left fuel (k - u.length) (if m = 0 then s else (w, m) :: s)
      (u ++ r.1, r.2)

omit [DecidableEq Q] in
theorem take_ok : ∀ (fuel k : Nat) (s : Runs) (X : Tape), app (take false fuel k s).1 (on (take false fuel k s).2 X) = on s X := by
  intro fuel
  induction fuel with
  | zero => intro k s X; rfl
  | succ fuel ih =>
    intro k s X
    cases s with
    | nil => rfl
    | cons p s =>
      obtain ⟨w, n⟩ := p
      simp only [take]
      split
      · rfl
      · cases n with
        | zero => simpa [on] using ih k s X
        | succ m =>
          simp only [app_append, ih, on, Bool.false_eq_true, ite_false]
          split
          · next hm => subst hm; rfl
          · rfl

omit [DecidableEq Q] in
theorem takeL_ok : ∀ (fuel k : Nat) (s : Runs) (X : Tape), app (take true fuel k s).1 (onL (take true fuel k s).2 X) = onL s X := by
  intro fuel
  induction fuel with
  | zero => intro k s X; rfl
  | succ fuel ih =>
    intro k s X
    cases s with
    | nil => rfl
    | cons p s =>
      obtain ⟨w, n⟩ := p
      simp only [take]
      split
      · rfl
      · cases n with
        | zero => simpa [onL] using ih k s X
        | succ m =>
          simp only [app_append, ih, onL, ite_true]
          split
          · next hm => subst hm; rfl
          · rfl

/-- A run put in front, merged with an equal one. -/
def put (w n : Nat) (s : Runs) : Runs :=
  match s with
  | (v, m) :: t => if v = w then (v, m + n) :: t else (w, n) :: s
  | [] => [(w, n)]

omit [DecidableEq Q] in
theorem put_ok (w n : Nat) (s : Runs) (X : Tape) : on (put w n s) X = rep n (dec w) (on s X) := by
  unfold put
  split
  · split
    · next h => subst h; simp only [on]; rw [Nat.add_comm, rep_add]
    · rfl
  · rfl

omit [DecidableEq Q] in
theorem putL_ok (w n : Nat) (s : Runs) (X : Tape) : onL (put w n s) X = rep n (dec w).reverse (onL s X) := by
  unfold put
  split
  · split
    · next h => subst h; simp only [onL]; rw [Nat.add_comm, rep_add]
    · rfl
  · rfl

/-- Cells put in front, in words of twelve (`fuel` of them, and the rest as one). -/
def putCells (left : Bool) : Nat → List Bool → Runs → Runs
  | 0, u, s => if u = [] then s else (enc (if left then u.reverse else u), 1) :: s
  | fuel + 1, u, s =>
    if u.length ≤ 12 then putCells left 0 u s else
    let v := u.take 12
    (enc (if left then v.reverse else v), 1) :: putCells left fuel (u.drop 12) s

omit [DecidableEq Q] in
theorem dec_enc (u : List Bool) : dec (enc u) = u := by
  have key : ∀ (u : List Bool) (n : Nat), 0 < n → dec (u.foldl (fun n x => 2 * n + x.toNat) n) = dec n ++ u := by
    intro u
    induction u with
    | nil => intro n _; simp
    | cons x u ih =>
      intro n hn
      rw [List.foldl_cons, ih _ (by omega)]
      have : dec (2 * n + x.toNat) = dec n ++ [x] := by
        rw [dec, dite_eq_right (by omega)]
        cases x
        · simp
        · rw [show (2 * n + true.toNat) / 2 = n by simp; omega, show (2 * n + true.toNat) % 2 = 1 by simp]; simp
      rw [this]; simp
  have := key u 1 (by decide)
  rw [show dec 1 = [] by rw [dec]; simp] at this
  simpa [enc] using this

omit [DecidableEq Q] in
theorem putCells_ok : ∀ (fuel : Nat) (u : List Bool) (s : Runs) (X : Tape), on (putCells false fuel u s) X = app u (on s X) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u s X
    simp only [putCells]
    split
    · next h => subst h; rfl
    · simp [on, dec_enc]
  | succ fuel ih =>
    intro u s X
    simp only [putCells]
    split
    · split
      · next h => subst h; rfl
      · simp [on, dec_enc]
    · simp only [on, ih, rep_succ, rep_zero, dec_enc, Bool.false_eq_true, ite_false]
      rw [← app_append, List.take_append_drop]

omit [DecidableEq Q] in
theorem putCellsL_ok : ∀ (fuel : Nat) (u : List Bool) (s : Runs) (X : Tape), onL (putCells true fuel u s) X = app u (onL s X) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u s X
    simp only [putCells]
    split
    · next h => subst h; rfl
    · simp [onL, dec_enc]
  | succ fuel ih =>
    intro u s X
    simp only [putCells]
    split
    · split
      · next h => subst h; rfl
      · simp [onL, dec_enc]
    · simp only [onL, ih, rep_succ, rep_zero, dec_enc, ite_true, List.reverse_reverse]
      rw [← app_append, List.take_append_drop]

/-- Ways to cross a run with cells behind the head: `m` copies at a time, with at least `c` words' length of cells. -/
def ways : List (Nat × Nat) := [(0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (4, 1), (4, 2)]

/-- Tries them; `s` is the side behind the head. -/
def tryWays (d : Bool) (q : Q) (w n : Nat) (s : Runs) : List (Nat × Nat) → Book δ → Book δ × Option (Chain δ × Runs)
  | [], S => (S, none)
  | (c, m) :: ws, S =>
    if m = 0 ∨ n < m then tryWays d q w n s ws S else
    let y := take (!d) 100 (c * w.log2) s
    match S.getChain d q w m y.1 with
    | (S, some e) => if e.d = d ∧ e.q = q ∧ e.w = w ∧ e.m = m ∧ e.y = y.1 then (S, some (e, y.2)) else tryWays d q w n s ws S
    | (S, none) => tryWays d q w n s ws S

theorem tryWays_ok {d : Bool} {q : Q} {w n : Nat} {s : Runs} : ∀ {ws : List (Nat × Nat)} {S S' : Book δ} {e : Chain δ} {t : Runs},
    tryWays d q w n s ws S = (S', some (e, t)) → e.d = d ∧ e.q = q ∧ e.w = w ∧
      (d = false → ∀ X, app e.y (onL t X) = onL s X) ∧ (d = true → ∀ X, app e.y (on t X) = on s X) := by
  intro ws
  induction ws with
  | nil => intro S S' e t h; simp [tryWays] at h
  | cons p ws ih =>
    obtain ⟨c, m⟩ := p
    intro S S' e t h
    simp only [tryWays] at h
    split at h
    · exact ih h
    · split at h
      · split at h
        · next hc =>
          simp only [Prod.mk.injEq, Option.some.injEq] at h
          obtain ⟨-, rfl, rfl⟩ := h
          obtain ⟨h₁, h₂, h₃, -, h₅⟩ := hc
          refine ⟨h₁, h₂, h₃, ?_, ?_⟩
          · intro hd X; subst hd; rw [h₅]; exact takeL_ok _ _ _ X
          · intro hd X; subst hd; rw [h₅]; exact take_ok _ _ _ X
        · exact ih h
      · exact ih h

variable (f) in
/-- The head goes into the far end, until it comes back in `f` (`d`: it moves left).  `ls`: the runs left of it, `rs`: right of it, then
blank tape. -/
def far : Nat → Bool → Runs → Runs → Q → Book δ → Book δ × Option Runs
  | 0, _, _, _, _, S => (S, none)
  | fuel + 1, false, ls, [], q, S => far fuel false ls [(256, 1)] q S
  | fuel + 1, false, ls, (_, 0) :: rs, q, S => far fuel false ls rs q S
  | fuel + 1, false, ls, (w, n + 1) :: rs, q, S =>
    match S.getPass false q w with
    | (S, none) => (S, none)
    | (S, some e) =>
      if ¬ (e.d = false ∧ e.q = q ∧ e.w = w) then (S, none) else
      if e.d' = false ∧ e.q' = q then far fuel false (put e.v (n + 1) ls) rs q S else
      match if n < 3 then (S, none) else tryWays false q w (n + 1) ls ways S with
      | (S, some (c, t)) =>
        far fuel false (putCells true 100 c.y (put c.z ((n + 1) / c.m) t)) ((w, (n + 1) % c.m) :: rs) q S
      | (S, none) =>
        if e.d' then far fuel true ls (put e.v 1 (if n = 0 then rs else (w, n) :: rs)) e.q' S
        else far fuel false (put e.v 1 ls) (if n = 0 then rs else (w, n) :: rs) e.q' S
  | _ + 1, true, [], rs, q, S => (S, if q = f then some rs else none)
  | fuel + 1, true, (_, 0) :: ls, rs, q, S => far fuel true ls rs q S
  | fuel + 1, true, (w, n + 1) :: ls, rs, q, S =>
    match S.getPass true q w with
    | (S, none) => (S, none)
    | (S, some e) =>
      if ¬ (e.d = true ∧ e.q = q ∧ e.w = w) then (S, none) else
      if e.d' = true ∧ e.q' = q then far fuel true ls (put e.v (n + 1) rs) q S else
      match if n < 3 then (S, none) else tryWays true q w (n + 1) rs ways S with
      | (S, some (c, t)) =>
        far fuel true ((w, (n + 1) % c.m) :: ls) (putCells false 100 c.y (put c.z ((n + 1) / c.m) t)) q S
      | (S, none) =>
        if e.d' then far fuel true (if n = 0 then ls else (w, n) :: ls) (put e.v 1 rs) e.q' S
        else far fuel false (put e.v 1 (if n = 0 then ls else (w, n) :: ls)) rs e.q' S

omit [DecidableEq Q] in
theorem on_less (w n : Nat) (s : Runs) (X : Tape) : on (if n = 0 then s else (w, n) :: s) X = rep n (dec w) (on s X) := by
  split
  · next h => subst h; rfl
  · rfl

omit [DecidableEq Q] in
theorem onL_less (w n : Nat) (s : Runs) (X : Tape) : onL (if n = 0 then s else (w, n) :: s) X = rep n (dec w).reverse (onL s X) := by
  split
  · next h => subst h; rfl
  · rfl

omit [DecidableEq Q] in
theorem rep_parts (w : List Bool) (n m : Nat) (X : Tape) : rep n w X = rep (n / m) (pow m w) (rep (n % m) w X) := by
  have : ∀ a (X : Tape), rep a (pow m w) X = rep (a * m) w X := by
    intro a
    induction a with
    | zero => intro X; simp
    | succ a ih => intro X; rw [rep_succ, ih, app_pow, Nat.succ_mul, Nat.add_comm, rep_add]
  rw [this, ← rep_add, Nat.div_add_mod']

theorem jumpR {q : Q} {w n : Nat} {ls rs t : Runs} {S S' : Book δ} {c : Chain δ}
    (h : (if n < 3 then (S, none) else tryWays false q w (n + 1) ls ways S) = (S', some (c, t))) (L : Tape) :
    ReachGe δ (at' false (onL ls L) (on ((w, n + 1) :: rs) blank) q)
      (at' false (onL (putCells true 100 c.y (put c.z ((n + 1) / c.m) t)) L) (on ((w, (n + 1) % c.m) :: rs) blank) q) 0 := by
  split at h
  · cases h
  · obtain ⟨h₁, h₂, h₃, h₄, -⟩ := tryWays_ok h
    have one := c.ok
    rw [h₁, h₂, h₃] at one
    have := cross_right δ (w := pow c.m (dec w)) (z := (dec c.z).reverse) (y := c.y)
      (fun X Y => by simpa [app_pow] using one X Y) ((n + 1) / c.m) (onL t L) (rep ((n + 1) % c.m) (dec w) (on rs blank))
    rw [h₄ rfl, ← rep_parts] at this
    simpa [on, putCellsL_ok, putL_ok] using this

theorem jumpL {q : Q} {w n : Nat} {ls rs t : Runs} {S S' : Book δ} {c : Chain δ}
    (h : (if n < 3 then (S, none) else tryWays true q w (n + 1) rs ways S) = (S', some (c, t))) (L : Tape) :
    ReachGe δ (at' true (onL ((w, n + 1) :: ls) L) (on rs blank) q)
      (at' true (onL ((w, (n + 1) % c.m) :: ls) L) (on (putCells false 100 c.y (put c.z ((n + 1) / c.m) t)) blank) q) 0 := by
  split at h
  · cases h
  · obtain ⟨h₁, h₂, h₃, -, h₄⟩ := tryWays_ok h
    have one := c.ok
    rw [h₁, h₂, h₃] at one
    have := cross_left δ (w := pow c.m (dec w).reverse) (z := dec c.z) (y := c.y)
      (fun X Y => by simpa [app_pow] using one X Y) ((n + 1) / c.m) (rep ((n + 1) % c.m) (dec w).reverse (onL ls L)) (on t blank)
    rw [h₄ rfl, ← rep_parts] at this
    simpa [onL, putCells_ok, put_ok] using this

theorem far_ok : ∀ (fuel : Nat) (d : Bool) (ls rs : Runs) (q : Q) (S : Book δ) {S' : Book δ} {rs' : Runs},
    far f fuel d ls rs q S = (S', some rs') → ∀ L : Tape,
      ReachGe δ (at' d (onL ls L) (on rs blank) q) ⟨tail L, cons (L 0) (on rs' blank), f⟩ 0 := by
  intro fuel
  induction fuel with
  | zero => intro d ls rs q S S' rs' h; simp [far] at h
  | succ fuel ih =>
    intro d ls rs q S S' rs' h L
    have go : ∀ {c : Cfg Q} {d' : Bool} {ls' rs₁ : Runs} {q' : Q} {S₁ : Book δ}, far f fuel d' ls' rs₁ q' S₁ = (S', some rs') →
        ReachGe δ c (at' d' (onL ls' L) (on rs₁ blank) q') 0 → ReachGe δ c ⟨tail L, cons (L 0) (on rs' blank), f⟩ 0 :=
      fun hh hr => (hr.trans δ (ih _ _ _ _ _ hh L)).mono δ (by omega)
    cases d with
    | false =>
      cases rs with
      | nil =>
        simp only [far] at h
        refine go h ?_
        have e : on [(256, 1)] blank = on [] blank := by
          have : dec 256 = List.replicate 8 false := by simp [dec]
          simp [on, this, List.replicate, cons_false_blank]
        rw [e]; exact ReachGe.refl δ _
      | cons p rs =>
        obtain ⟨w, n⟩ := p
        cases n with
        | zero => simp only [far] at h; exact go h (ReachGe.refl δ _)
        | succ n =>
          simp only [far] at h
          split at h
          · cases h
          · next S₁ e _ =>
            split at h
            · cases h
            · next hk =>
              obtain ⟨k₁, k₂, k₃⟩ := Decidable.not_not.mp hk
              have one := e.ok
              rw [k₁, k₂, k₃] at one
              split at h
              · next hq =>
                obtain ⟨h₁, h₂⟩ := hq
                rw [h₁, h₂] at one
                refine go h ?_
                rw [putL_ok]
                exact cross_right δ (y := []) (fun X Y => by simpa using one X Y) (n + 1) (onL ls L) (on rs blank)
              · split at h
                · next hj => exact go h (jumpR hj L)
                · have one := one (onL ls L) (rep n (dec w) (on rs blank))
                  split at h
                  · next hd =>
                    refine go h ?_
                    rw [put_ok, on_less]
                    simpa [hd, on] using one
                  · next hd =>
                    refine go h ?_
                    rw [putL_ok, on_less]
                    simpa [hd, on] using one
    | true =>
      cases ls with
      | nil =>
        simp only [far, Prod.mk.injEq] at h
        obtain ⟨-, h⟩ := h
        split at h
        · next hq => cases h; subst hq; exact ReachGe.refl δ _
        · cases h
      | cons p ls =>
        obtain ⟨w, n⟩ := p
        cases n with
        | zero => simp only [far] at h; exact go h (ReachGe.refl δ _)
        | succ n =>
          simp only [far] at h
          split at h
          · cases h
          · next S₁ e _ =>
            split at h
            · cases h
            · next hk =>
              obtain ⟨k₁, k₂, k₃⟩ := Decidable.not_not.mp hk
              have one := e.ok
              rw [k₁, k₂, k₃] at one
              split at h
              · next hq =>
                obtain ⟨h₁, h₂⟩ := hq
                rw [h₁, h₂] at one
                refine go h ?_
                rw [put_ok]
                exact cross_left δ (y := []) (fun X Y => by simpa using one X Y) (n + 1) (onL ls L) (on rs blank)
              · split at h
                · next hj => exact go h (jumpL hj L)
                · have one := one (rep n (dec w).reverse (onL ls L)) (on rs blank)
                  split at h
                  · next hd =>
                    refine go h ?_
                    rw [put_ok, onL_less]
                    simpa [hd, onL] using one
                  · next hd =>
                    refine go h ?_
                    rw [putL_ok, onL_less]
                    simpa [hd, onL] using one

/-! ## A piece in the middle of the tape, word by word

As `far`, but where the known cells end on the right the head hands a letter on and comes back in `f` (compare `go` in `Letters.lean`). -/

variable (b a f) in
def mid : Nat → Bool → Runs → Runs → Q → List Bool → Book δ → Book δ × Option (Runs × List Bool)
  | 0, _, _, _, _, _, S => (S, none)
  | fuel + 1, false, ls, [], q, ys, S =>
    if q = b then mid fuel true ls [] f (true :: ys) S
    else if q = a then mid fuel true ls [] f (false :: ys) S
    else (S, none)
  | fuel + 1, false, ls, (_, 0) :: rs, q, ys, S => mid fuel false ls rs q ys S
  | fuel + 1, false, ls, (w, n + 1) :: rs, q, ys, S =>
    match S.getPass false q w with
    | (S, none) => (S, none)
    | (S, some e) =>
      if ¬ (e.d = false ∧ e.q = q ∧ e.w = w) then (S, none) else
      if e.d' then mid fuel true ls ((e.v, 1) :: (if n = 0 then rs else (w, n) :: rs)) e.q' ys S
      else mid fuel false ((e.v, 1) :: ls) (if n = 0 then rs else (w, n) :: rs) e.q' ys S
  | _ + 1, true, [], rs, q, ys, S => (S, if q = f then some (rs, ys) else none)
  | fuel + 1, true, (_, 0) :: ls, rs, q, ys, S => mid fuel true ls rs q ys S
  | fuel + 1, true, (w, n + 1) :: ls, rs, q, ys, S =>
    match S.getPass true q w with
    | (S, none) => (S, none)
    | (S, some e) =>
      if ¬ (e.d = true ∧ e.q = q ∧ e.w = w) then (S, none) else
      if e.d' then mid fuel true (if n = 0 then ls else (w, n) :: ls) ((e.v, 1) :: rs) e.q' ys S
      else mid fuel false ((e.v, 1) :: (if n = 0 then ls else (w, n) :: ls)) rs e.q' ys S

theorem mid_ok : ∀ (fuel : Nat) (d : Bool) (ls rs : Runs) (q : Q) (ys : List Bool) (S : Book δ) {S' : Book δ} {rs' : Runs} {ys' : List Bool},
    mid b a f fuel d ls rs q ys S = (S', some (rs', ys')) → ∃ zs, ys' = zs.reverse ++ ys ∧ ∀ {T T' : Tape} {k : Nat},
      Seq δ b a f zs T T' k → ∀ L : Tape, ReachGe δ (at' d (onL ls L) (on rs T) q) ⟨tail L, cons (L 0) (on rs' T'), f⟩ k := by
  intro fuel
  induction fuel with
  | zero => intro d ls rs q ys S S' rs' ys' h; simp [mid] at h
  | succ fuel ih =>
    intro d ls rs q ys S S' rs' ys' h
    have go : ∀ {d d' : Bool} {ls ls' rs rs₁ : Runs} {q q' : Q} {S₁ : Book δ}, mid b a f fuel d' ls' rs₁ q' ys S₁ = (S', some (rs', ys')) →
        (∀ L T : Tape, ReachGe δ (at' d (onL ls L) (on rs T) q) (at' d' (onL ls' L) (on rs₁ T) q') 0) →
        ∃ zs, ys' = zs.reverse ++ ys ∧ ∀ {T T' : Tape} {k : Nat}, Seq δ b a f zs T T' k → ∀ L : Tape,
          ReachGe δ (at' d (onL ls L) (on rs T) q) ⟨tail L, cons (L 0) (on rs' T'), f⟩ k := by
      intro d d' ls ls' rs rs₁ q q' S₁ hh hr
      obtain ⟨zs, h₁, h₂⟩ := ih _ _ _ _ _ _ hh
      exact ⟨zs, h₁, fun hT L => ((hr L _).trans δ (h₂ hT L)).mono δ (by omega)⟩
    have out : ∀ (x : Bool) {S₁ : Book δ}, q = lt b a x → mid b a f fuel true ls [] f (x :: ys) S₁ = (S', some (rs', ys')) →
        ∃ zs, ys' = zs.reverse ++ ys ∧ ∀ {T T' : Tape} {k : Nat}, Seq δ b a f zs T T' k → ∀ L : Tape,
          ReachGe δ (at' false (onL ls L) (on [] T) q) ⟨tail L, cons (L 0) (on rs' T'), f⟩ k := by
      intro x S₁ hq hh
      obtain ⟨zs, h₁, h₂⟩ := ih _ _ _ _ _ _ hh
      refine ⟨x :: zs, by rw [h₁]; simp, ?_⟩
      intro T T' k hT L
      cases hT with
      | cons h₃ t =>
        have h₄ := h₃ (onL ls L)
        rw [← hq] at h₄
        exact h₄.trans δ (h₂ t L)
    cases d with
    | false =>
      cases rs with
      | nil =>
        simp only [mid] at h
        split at h
        · next hq => exact out true (by simp [lt, hq]) h
        · split at h
          · next hq => exact out false (by simp [lt, hq]) h
          · cases h
      | cons p rs =>
        obtain ⟨w, n⟩ := p
        cases n with
        | zero => simp only [mid] at h; exact go h (fun _ _ => ReachGe.refl δ _)
        | succ n =>
          simp only [mid] at h
          split at h
          · cases h
          · next S₁ e _ =>
            split at h
            · cases h
            · next hk =>
              obtain ⟨k₁, k₂, k₃⟩ := Decidable.not_not.mp hk
              have one := e.ok
              rw [k₁, k₂, k₃] at one
              split at h
              · next hd =>
                refine go h fun L T => ?_
                have one := one (onL ls L) (rep n (dec w) (on rs T))
                simpa [hd, on, on_less] using one
              · next hd =>
                refine go h fun L T => ?_
                have one := one (onL ls L) (rep n (dec w) (on rs T))
                simpa [hd, on, onL, on_less] using one
    | true =>
      cases ls with
      | nil =>
        simp only [mid, Prod.mk.injEq] at h
        obtain ⟨-, h⟩ := h
        split at h
        · next hq =>
          cases h; subst hq
          exact ⟨[], rfl, fun hT L => by cases hT; exact ReachGe.refl δ _⟩
        · cases h
      | cons p ls =>
        obtain ⟨w, n⟩ := p
        cases n with
        | zero => simp only [mid] at h; exact go h (fun _ _ => ReachGe.refl δ _)
        | succ n =>
          simp only [mid] at h
          split at h
          · cases h
          · next S₁ e _ =>
            split at h
            · cases h
            · next hk =>
              obtain ⟨k₁, k₂, k₃⟩ := Decidable.not_not.mp hk
              have one := e.ok
              rw [k₁, k₂, k₃] at one
              split at h
              · next hd =>
                refine go h fun L T => ?_
                have one := one (rep n (dec w).reverse (onL ls L)) (on rs T)
                simpa [hd, on, onL, onL_less] using one
              · next hd =>
                refine go h fun L T => ?_
                have one := one (rep n (dec w).reverse (onL ls L)) (on rs T)
                simpa [hd, on, onL, onL_less] using one

variable (b a f) in
/-- A piece of the tape answers letters; `ys` collects what it hands on, last letter first. -/
def mids : List Bool → Runs → List Bool → Book δ → Book δ × Option (Runs × List Bool)
  | [], W, ys, S => (S, some (W, ys))
  | x :: xs, W, ys, S =>
    match mid b a f 1000000 false [] W (lt b a x) ys S with
    | (S, none) => (S, none)
    | (S, some (W, ys)) => mids xs W ys S

theorem mids_ok : ∀ (xs : List Bool) (W : Runs) (ys : List Bool) (S : Book δ) {S' : Book δ} {W' : Runs} {ys' : List Bool},
    mids b a f xs W ys S = (S', some (W', ys')) → ∃ zs, ys' = zs.reverse ++ ys ∧ ∀ {T T' : Tape} {k : Nat},
      Seq δ b a f zs T T' k → Seq δ b a f xs (on W T) (on W' T') k := by
  intro xs
  induction xs with
  | nil => intro W ys S S' W' ys' h; cases h; exact ⟨[], rfl, fun hT => by cases hT; exact .nil _⟩
  | cons x xs ih =>
    intro W ys S S' W' ys' h
    simp only [mids] at h
    split at h
    · cases h
    · next S₁ W₁ ys₁ e =>
      obtain ⟨zs, h₁, h₂⟩ := mid_ok _ _ _ _ _ _ _ e
      obtain ⟨zs', h₃, h₄⟩ := ih _ _ _ h
      refine ⟨zs ++ zs', by rw [h₃, h₁]; simp, ?_⟩
      intro T T' k hT
      obtain ⟨T₁, i, j, rfl, hT₁, hT₂⟩ := hT.split
      exact .cons (fun L => by simpa [at', onL] using h₂ hT₁ L) (h₄ hT₂)

/-- The cells of runs, written out. -/
def flat : Runs → List Bool
  | [] => []
  | (w, n) :: s => pow n (dec w) ++ flat s

omit [DecidableEq Q] in
theorem flat_ok (s : Runs) (X : Tape) : app (flat s) X = on s X := by
  induction s with
  | nil => rfl
  | cons p s ih => obtain ⟨w, n⟩ := p; simp only [flat, on]; rw [app_append, app_pow, ih]

/-! ## Two descriptions of one tape -/

/-- Do `s` and `x` followed by `t` describe the same tape? -/
def same : Nat → Runs → List Bool → Runs → Bool
  | 0, _, _, _ => false
  | fuel + 1, s, x, t =>
    match s, t with
    | [], [] => x.isEmpty
    | (_, 0) :: s, t => same fuel s x t
    | s, (_, 0) :: t => same fuel s x t
    | (w, n + 1) :: s, (v, m + 1) :: t =>
      if x.isEmpty ∧ w = v ∧ n = m then same fuel s x t
      else if 0 < n ∧ 0 < m ∧ dec w ++ x == x ++ dec v then
        same fuel ((w, n + 1 - (min n m + 1)) :: s) x ((v, m + 1 - (min n m + 1)) :: t)
      else if x.length < w.log2 then same fuel ((w, n + 1) :: s) (x ++ dec v) ((v, m) :: t)
      else if x.take (dec w).length == dec w then same fuel ((w, n) :: s) (x.drop (dec w).length) ((v, m + 1) :: t)
      else false
    | (w, n + 1) :: s, [] =>
      if x.take (dec w).length == dec w then same fuel ((w, n) :: s) (x.drop (dec w).length) [] else false
    | [], _ :: _ => false

omit [DecidableEq Q] in
theorem same_sound : ∀ (fuel : Nat) (s : Runs) (x : List Bool) (t : Runs), same fuel s x t = true →
    ∀ X : Tape, on s X = app x (on t X) := by
  intro fuel
  induction fuel with
  | zero => intro s x t h; simp [same] at h
  | succ fuel ih =>
    intro s x t h X
    have cut : ∀ {w : List Bool} {Y : Tape}, x.take w.length = w → app w (app (x.drop w.length) Y) = app x Y := by
      intro w Y hw
      have := List.take_append_drop w.length x
      rw [hw] at this
      rw [← app_append, this]
    simp only [same] at h
    split at h
    · simp only [List.isEmpty_iff] at h; subst h; rfl
    · exact ih _ _ _ h X
    · simpa [on] using ih _ _ _ h X
    · next w n s v m t =>
      split at h
      · next hc =>
        obtain ⟨h₁, rfl, rfl⟩ := hc
        simp only [List.isEmpty_iff] at h₁; subst h₁
        have := ih _ _ _ h X
        simp only [on, app_nil] at this ⊢
        rw [this]
      · split at h
        · next hc =>
          obtain ⟨-, -, hc⟩ := hc
          have := ih _ _ _ h X
          have key : ∀ (k i j : Nat) (A B : Tape), n + 1 = k + i → m + 1 = k + j → rep i (dec w) A = app x (rep j (dec v) B) →
              rep (n + 1) (dec w) A = app x (rep (m + 1) (dec v) B) := by
            intro k i j A B h₁ h₂ h₃
            rw [h₁, h₂, rep_add, rep_add, h₃]
            exact (rep_rotate k x (dec v) (dec w) (beq_iff_eq.mp hc).symm _).symm
          exact key (min n m + 1) _ _ _ _ (by omega) (by omega) this
        · split at h
          · have := ih _ _ _ h X
            simpa [on, app_append] using this
          · split at h
            · next hw =>
              have := ih _ _ _ h X
              simp only [on] at this ⊢
              rw [rep_succ, this, cut (beq_iff_eq.mp hw)]
            · cases h
    · split at h
      · next hw =>
        have := ih _ _ _ h X
        simp only [on] at this ⊢
        rw [rep_succ, this, cut (beq_iff_eq.mp hw)]
      · cases h
    · cases h

end Walls
