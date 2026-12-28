import Row
import TM.Fin

/-!
# The whole tape: the left end, the row of groups, the far end

See `Row.lean`.  `play N` runs a machine from blank tape until it has counted `N` steps; `play_ok`: then the machine makes `N` steps without halting.
-/

namespace Walls

set_option linter.unusedSectionVars false

open TM

variable {Q : Type} [DecidableEq Q] {δ : Q → Bool → Option (Bool × Dir × Q)} {b a f : Q}

/-! ## Looking for repeated words (unproved: `same` checks the result) -/

/-- A stretch of cells, then the word `w`, `n` times. -/
structure Piece where
  raw : Array Bool
  w : Array Bool
  n : Nat
deriving Inhabited

partial def absorb (P : Array Piece) (c : Array Bool) : Array Piece × Array Bool := Id.run do
  if P.isEmpty then return (P, c)
  let p := P.back!
  let L := p.w.size
  let mut i := 0
  let mut n := 0
  let mut go := true
  while go do
    if i + L > c.size then go := false
    else
      let mut e := true
      for j in [0:L] do
        if c[i + j]! != p.w[j]! then e := false; break
      if e then i := i + L; n := n + 1 else go := false
  if n = 0 then return (P, c)
  return (P.pop.push { p with n := p.n + n }, c.extract i c.size)

/-- A run after the cells `c`: moved to the left as far as it goes, joined with the run before if it is the same one. -/
partial def addRun (P : Array Piece) (c : Array Bool) (w : Array Bool) (n : Nat) : Array Piece × Array Bool := Id.run do
  let L := w.size
  let mut c := c
  let mut sh := 0
  while c.size > 0 && c.back! == w[(2 * L - 1 - sh % L) % L]! do
    c := c.pop
    sh := sh + 1
  let r := sh % L
  let v := w.extract (L - r) L ++ w.extract 0 (L - r)
  let m := n + sh / L
  if c.isEmpty && !P.isEmpty && P.back!.w == v then
    let p := P.back!
    return (P.pop.push { p with n := p.n + m }, v.extract 0 r)
  return (P.push ⟨c, v, m⟩, v.extract 0 r)

/-- The next run in the cells `c` from place `i` on: where it begins, its period, the number of repeats. -/
def findRun (c : Array Bool) (i₀ : Nat) : Option (Nat × Nat × Nat) := Id.run do
  let mut last : Array Nat := Array.replicate 1024 0
  let mut win : UInt32 := 0
  let mut per := 0
  let mut cnt := 0
  for j in [i₀:c.size] do
    let x := c[j]!
    win := ((win <<< 1) ||| (if x then 1 else 0)) &&& 0xFFFFFF
    if per != 0 then
      if c[j - per]! == x then cnt := cnt + 1
      else
        if cnt + per ≥ 4 * per && cnt ≥ 40 then return some (j - cnt - per, per, (cnt + per) / per)
        per := 0
    if j ≥ i₀ + 23 then
      let h := ((win * 2654435761) >>> 22).toNat
      if per == 0 then
        let q := last[h]!
        if q > i₀ + 23 && j - q ≥ 3 && j - q ≤ 60 then
          let p := j - q
          let mut k := 0
          while k ≤ j && j - k ≥ i₀ + p && c[j - k]! == c[j - k - p]! do k := k + 1
          if k ≥ 24 then per := p; cnt := k
      last := last.set! h j
  if per != 0 && cnt + per ≥ 4 * per && cnt ≥ 40 then return some (c.size - cnt - per, per, (cnt + per) / per)
  return none

partial def cells (P : Array Piece) (c : Array Bool) : Array Piece × Array Bool := Id.run do
  let mut (P, c) := absorb P c
  let mut go := true
  while go do
    match findRun c 0 with
    | none => go := false
    | some (i, p, n) =>
      let rest := c.extract (i + n * p) c.size
      let (P', r) := addRun P (c.extract 0 i) (c.extract i (i + p)) n
      let (P₂, c₂) := absorb P' (r ++ rest)
      P := P₂; c := c₂
  return (P, c)

def chop (c : Array Bool) (s : Runs) : Runs := Id.run do
  let mut s := s
  let mut e := c.size
  while e > 0 do
    let i := e - min e 12
    s := (enc (c.extract i e).toList, 1) :: s
    e := i
  return s

/-- To be written out cell by cell: few copies, or a stretch of ground that is not very long. -/
def plain (w n : Nat) : Bool :=
  n < 3 || w < 8 || (let u := dec w; u.drop 2 == u.take (u.length - 2) && n * u.length < 2000)

def squeeze (F : Runs) : Runs := Id.run do
  let mut P : Array Piece := #[]
  let mut c : Array Bool := #[]
  for (w, n) in F do
    let u := dec w
    if plain w n then
      for _ in [0:n] do
        for x in u do c := c.push x
    else
      let (P', c') := cells P c
      let (P₂, c₂) := addRun P' c' u.toArray n
      P := P₂; c := c₂
  let (P', c') := cells P c
  let mut s := chop c' []
  for p in P'.toList.reverse do
    s := chop p.raw ((enc p.w.toList, p.n) :: s)
  return s

/-- Ground in front of a side: how many fours, and the rest. -/
def leadS : Nat → Runs → Nat × Runs
  | 0, s => (0, s)
  | fuel + 1, s =>
    let y := take false 6 4 s
    if y.1.take 4 = G then
      let p := leadS fuel (putCells false 100 (y.1.drop 4) y.2)
      (p.1 + 1, p.2)
    else (0, s)

omit [DecidableEq Q] in
theorem leadS_ok : ∀ (fuel : Nat) (s : Runs) (X : Tape), rep (leadS fuel s).1 G (on (leadS fuel s).2 X) = on s X := by
  intro fuel
  induction fuel with
  | zero => intro s X; rfl
  | succ fuel ih =>
    intro s X
    simp only [leadS]
    split
    · next h =>
      rw [rep_succ, ih, putCells_ok, ← h, ← app_append, List.take_append_drop, take_ok]
    · rfl

/-- The first long stretch of ground in a word: the cells before, its length in fours, the cells after. -/
partial def cutW (w : List Bool) (seen : List Bool) : Option (List Bool × Nat × List Bool) :=
  match w with
  | [] => none
  | x :: t =>
    let p := lead w
    if p.1 ≥ 8 then some (seen.reverse, p.1, p.2) else cutW t (x :: seen)

/-- The same for the cells in front of the first long run of a side. -/
def cutS (s : Runs) : Option (List Bool × Nat × Runs) := Id.run do
  let mut raw : List (List Bool) := []
  let mut t := s
  let mut go := true
  while go do
    match t with
    | (w, n) :: t' => if plain w n then raw := (pow n (dec w)) :: raw; t := t' else go := false
    | [] => go := false
  match cutW raw.reverse.flatten [] with
  | some (u, k, v) => some (u, k, chop v.toArray t)
  | none => none

/-! ## The row -/

inductive Row where
  | front (lim : Nat) (F : Runs)      -- `lim`: when `F` is longer than that, look for repeated words
  | cons (i n : Nat) (t : Row)
deriving Inhabited

def Row.Den (N : Array (List Bool)) : Row → Tape → Prop
  | .front _ F, T => T = on F blank
  | .cons i n t, T => ∃ w T₁, N[i]? = some w ∧ t.Den N T₁ ∧ T = app w (rep n G T₁)

theorem Row.Den.ext {M N : Mem δ b a f} (h : Ext M N) : ∀ {R : Row} {T : Tape}, R.Den M.names T → R.Den N.names T := by
  intro R
  induction R with
  | front _ F => exact fun h => h
  | cons i n t ih => intro T ⟨w, T₁, h₁, h₂, h₃⟩; exact ⟨w, T₁, h i w h₁, ih h₂, h₃⟩

theorem dec21 : dec 21 = G := by simp [dec, G]

/-- Cuts a side at its long stretches of ground. -/
def cutF : Nat → Mem δ b a f → Nat → Runs → Mem δ b a f × Nat × Row
  | 0, M, l, F => (M, l, .front (F.length + F.length / 8 + 40) F)
  | n + 1, M, l, F =>
    match cutS F with
    | none => (M, l, .front (F.length + F.length / 8 + 40) F)
    | some (w, k, F') =>
      if same 100000 ((enc w, 1) :: (21, k) :: F') [] F then
        if w = [] then cutF n M (l + k) F' else
        let r := M.num w
        let s := cutF n r.2 0 F'
        (s.1, l, .cons r.1 (k + s.2.1) s.2.2)
      else (M, l, .front (F.length + F.length / 8 + 40) F)

theorem cutF_ok : ∀ (n : Nat) (M : Mem δ b a f) (l : Nat) (F : Runs), Ext M (cutF n M l F).1 ∧
    ∃ T, (cutF n M l F).2.2.Den (cutF n M l F).1.names T ∧ rep (cutF n M l F).2.1 G T = rep l G (on F blank) := by
  intro n
  induction n with
  | zero => intro M l F; exact ⟨Ext.refl M, _, rfl, rfl⟩
  | succ n ih =>
    intro M l F
    simp only [cutF]
    split
    · exact ⟨Ext.refl M, _, rfl, rfl⟩
    · next w k F' _ =>
      split
      · next hs =>
        have e := same_sound _ _ _ _ hs blank
        simp only [on, rep_succ, rep_zero, app_nil, dec_enc, dec21] at e
        split
        · next hw =>
          subst hw
          obtain ⟨h₁, T, h₂, h₃⟩ := ih M (l + k) F'
          refine ⟨h₁, T, h₂, ?_⟩
          rw [h₃, rep_add, ← e]; rfl
        · obtain ⟨h₁, T, h₂, h₃⟩ := ih (M.num w).2 0 F'
          refine ⟨(M.num_ok w).1.trans h₁, _, ⟨w, T, h₁ _ _ (M.num_ok w).2, h₂, rfl⟩, ?_⟩
          rw [rep_add, h₃, ← e]; rfl
      · exact ⟨Ext.refl M, _, rfl, rfl⟩

/-- Puts a group in front of a row: an empty one is left out, one with long ground inside is cut in two. -/
def link (M : Mem δ b a f) (l i n : Nat) (t : Row) : Mem δ b a f × Nat × Row :=
  match M.names[i]? with
  | none => (M, l, .cons i n t)
  | some w =>
    if w = [] then (M, l + n, t)
    else if w.length < 40 then (M, l, .cons i n t)
    else match cutW w [] with
      | none => (M, l, .cons i n t)
      | some (u, k, v) =>
        if w = u ++ (gs k ++ v) then
          let r := M.num u
          let s := r.2.num v
          (s.2, l, .cons r.1 k (.cons s.1 n t))
        else (M, l, .cons i n t)

theorem link_ok (M : Mem δ b a f) (l i n : Nat) (t : Row) {w : List Bool} {T : Tape} (hw : M.names[i]? = some w) (ht : t.Den M.names T) :
    Ext M (link M l i n t).1 ∧ ∃ T', (link M l i n t).2.2.Den (link M l i n t).1.names T' ∧
      rep (link M l i n t).2.1 G T' = rep l G (app w (rep n G T)) := by
  have base : Ext M M ∧ ∃ T', (Row.cons i n t).Den M.names T' ∧ rep l G T' = rep l G (app w (rep n G T)) :=
    ⟨Ext.refl M, _, ⟨w, T, hw, ht, rfl⟩, rfl⟩
  unfold link
  rw [hw]
  simp only
  split
  · next h => subst h; exact ⟨Ext.refl M, T, ht, by rw [rep_add]; rfl⟩
  · split
    · exact base
    · split
      · exact base
      · next u k v _ =>
        split
        · next e =>
          have h₁ := M.num_ok u
          have h₂ := (M.num u).2.num_ok v
          refine ⟨h₁.1.trans h₂.1, _, ⟨u, _, h₂.1 _ _ h₁.2, ⟨v, T, h₂.2, ht.ext (h₁.1.trans h₂.1), rfl⟩, rfl⟩, ?_⟩
          rw [e, app_append, app_append, app_gs]
        · exact base

/-- The far end answers letters, with `l` fours of ground in front.  When it has more than `lim` runs, repeated words are looked for. -/
def front (lim : Nat) : List Bool → Nat → Runs → Nat → Book δ → Book δ × Res (Nat × Runs × Nat)
  | [], l, F, k, S => (S, .ok (l, F, k))
  | _ :: _, 0, _, _, S => (S, .left)
  | _ :: _, 1, _, _, S => (S, .left)
  | x :: xs, l + 2, F, k, S =>
    match far f 100000000 false [] ((21, 2) :: F) (lt b a x) S with
    | (S, none) => (S, .right)
    | (S, some F₁) =>
      let F₂ := if F₁.length ≤ lim then F₁ else let F₂ := squeeze F₁; if same 100000 F₂ [] F₁ then F₂ else F₁
      let p := leadS 100 F₂
      front lim xs (l + p.1) p.2 (k + 8 * l) S

theorem front_ok {s : Q} (H : OnGround δ b a f s) (lim : Nat) : ∀ (xs : List Bool) (l : Nat) (F : Runs) (k : Nat) (S : Book δ)
    {S' : Book δ} {l' k' : Nat} {F' : Runs}, front (b := b) (a := a) (f := f) lim xs l F k S = (S', .ok (l', F', k')) →
      ∃ j, k' = k + j ∧ Seq δ b a f xs (rep l G (on F blank)) (rep l' G (on F' blank)) j := by
  intro xs
  induction xs with
  | nil => intro l F k S S' l' k' F' h; cases h; exact ⟨0, rfl, .nil _⟩
  | cons x xs ih =>
    intro l F k S S' l' k' F' h
    match l, h with
    | l + 2, h =>
      simp only [front] at h
      split at h
      · cases h
      · next S₁ F₁ hF =>
        have one : Ans δ f (lt b a x) (rep (l + 2) G (on F blank)) (rep l G (on F₁ blank)) (8 * l) := by
          have : Ans δ f (lt b a x) (rep 2 G (on F blank)) (on F₁ blank) 0 := by
            intro L
            simpa [TM.Chunk.at', on, onL, dec21] using far_ok _ _ _ _ _ _ hF L
          have := ans_rep H x l this
          rw [← rep_add, Nat.zero_add] at this
          exact this
        obtain ⟨j, h₁, h₂⟩ := ih _ _ _ _ h
        have e : on (if F₁.length ≤ lim then F₁ else if same 100000 (squeeze F₁) [] F₁ then squeeze F₁ else F₁) blank = on F₁ blank := by
          split
          · rfl
          · split
            · next hs => exact same_sound _ _ _ _ hs blank
            · rfl
        rw [rep_add, leadS_ok, e] at h₂
        exact ⟨8 * l + j, by omega, .cons one h₂⟩

/-- A word of letters in two halves; `none` for a single letter. -/
def halves (cs : List Nat) : Option (List Nat × List Nat) :=
  match cs with
  | [] => none
  | [c] =>
    if c < 4 then none else
    let k := c.log2 / 2
    let x := c / 2 ^ k
    let y := 2 ^ k + c % 2 ^ k
    if sem [c] = sem [x, y] then some ([x], [y]) else none
  | cs => some (cs.splitAt (cs.length / 2))

omit [DecidableEq Q] in
theorem halves_ok {cs xs ys : List Nat} (h : halves cs = some (xs, ys)) : sem cs = sem xs ++ sem ys := by
  unfold halves at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only at h
      split at h
      · next e => cases h; rw [e]; simp [sem]
      · cases h
  · simp only [List.splitAt_eq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [sem, sem, sem, ← List.flatMap_append, List.take_append_drop]

/-- Joins group `i` with what follows it. -/
def join (M : Mem δ b a f) (i n : Nat) (t : Row) : Mem δ b a f × Option Row :=
  match M.names[i]?, t with
  | some w, .front _ F => (M, some (.front 0 ((enc w, 1) :: (21, n) :: F)))
  | some w, .cons j m t =>
    match M.names[j]? with
    | some v => let r := M.num (w ++ (gs n ++ v)); (r.2, some (.cons r.1 m t))
    | none => (M, none)
  | none, _ => (M, none)

theorem join_ok (M : Mem δ b a f) (i n : Nat) (t : Row) : Ext M (join M i n t).1 ∧ ∀ R, (join M i n t).2 = some R →
    ∀ T, (Row.cons i n t).Den M.names T → R.Den (join M i n t).1.names T := by
  unfold join
  split
  · next w _ F hw =>
    refine ⟨Ext.refl M, ?_⟩
    intro R h T ⟨w', T₁, h₁, h₂, h₃⟩
    cases h
    rw [hw] at h₁; cases h₁
    simp only [Row.Den] at h₂
    subst h₂
    simp [Row.Den, on, h₃, dec_enc, dec21]
  · next w j m t hw =>
    split
    · next v hv =>
      refine ⟨(M.num_ok _).1, ?_⟩
      intro R h T ⟨w', T₁, h₁, ⟨v', T₂, h₄, h₅, h₆⟩, h₃⟩
      cases h
      rw [hw] at h₁; cases h₁
      rw [hv] at h₄; cases h₄
      exact ⟨_, T₂, (M.num_ok _).2, h₅.ext (M.num_ok _).1, by rw [h₃, h₆, app_append, app_append, app_gs]⟩
    · exact ⟨Ext.refl M, fun R h => by cases h⟩
  · exact ⟨Ext.refl M, fun R h => by cases h⟩

/-- The row answers a word of letters, with `l` fours of ground in front of it. -/
def run : Nat → Mem δ b a f → Nat → Row → List Nat → Mem δ b a f × Res (Nat × Row × Nat)
  | 0, M, _, _, _ => (M, .right)
  | fuel + 1, M, l, R, cs =>
    match R with
    | .front lim F =>
      let S := M.book
      let M := M.setBook ⟨S.ix, #[], {}, {}⟩
      match front (b := b) (a := a) (f := f) lim (sem cs) l F 0 S with
      | (S, .ok (l', F', k)) =>
        if F'.length ≤ lim ∧ 2 * F'.length + 100 ≥ lim then (M.setBook S, .ok (l', .front lim F', k)) else
        let r := cutF 20 (M.setBook S) l' F'
        (r.1, .ok (r.2.1, r.2.2, k))
      | (S, .left) => (M.setBook S, .left)
      | (S, .right) => (M.setBook S, .right)
    | .cons i n t =>
      let again : Mem δ b a f → Mem δ b a f × Res (Nat × Row × Nat) := fun M =>
        match halves cs with
        | some (xs, ys) =>
          match run fuel M l (.cons i n t) xs with
          | (M, .ok (l₁, R₁, k₁)) =>
            match run fuel M l₁ R₁ ys with
            | (M, .ok (l₂, R₂, k₂)) => (M, .ok (l₂, R₂, k₁ + k₂))
            | (M, e) => (M, e)
          | (M, e) => (M, e)
        | none =>
          match join M i n t with
          | (M, some R) => run fuel M l R cs
          | (M, none) => (M, .right)
      match group M cs i l (n / 2) Buf.empty 0 with
      | (M, .left) => (M, .left)
      | (M, .right) => again M
      | (M, .ok (i', l', r', B, k)) =>
        match run fuel M (n - n / 2) t B.codes with
        | (M, .ok (l₂, t', k₂)) => let r := link M l' i' (r' + l₂) t'; (r.1, .ok (r.2.1, r.2.2, k + k₂))
        | (M, _) => again M

/-- What `run` promises: the row and the ground in front of it answer the letters, in at least the counted steps. -/
def Good (M : Mem δ b a f) (l : Nat) (R : Row) (cs : List Nat) (x : Mem δ b a f × Res (Nat × Row × Nat)) : Prop :=
  Ext M x.1 ∧ ∀ l' R' k, x.2 = .ok (l', R', k) → ∀ T, R.Den M.names T →
    ∃ T', R'.Den x.1.names T' ∧ Seq δ b a f (sem cs) (rep l G T) (rep l' G T') k

theorem run_ok {s : Q} (H : OnGround δ b a f s) : ∀ (fuel : Nat) (M : Mem δ b a f) (l : Nat) (R : Row) (cs : List Nat),
    Good M l R cs (run fuel M l R cs) := by
  intro fuel
  induction fuel with
  | zero => intro M l R cs; exact ⟨Ext.refl M, fun _ _ _ h => by cases h⟩
  | succ fuel ih =>
    intro M l R cs
    cases R with
    | front lim F =>
      simp only [run]
      split
      · next S l' F' k h =>
        obtain ⟨j, h₄, h₅⟩ := front_ok H _ _ _ _ _ _ h
        split
        · refine ⟨fun _ _ h => h, ?_⟩
          intro l₂ R₂ k₂ e T hT
          cases e
          refine ⟨_, rfl, ?_⟩
          rw [hT, h₄, Nat.zero_add]
          exact h₅
        · obtain ⟨h₁, T', h₂, h₃⟩ := cutF_ok 20 ((M.setBook ⟨M.book.ix, #[], {}, {}⟩).setBook S) l' F'
          refine ⟨h₁, ?_⟩
          intro l₂ R₂ k₂ e T hT
          cases e
          refine ⟨T', h₂, ?_⟩
          rw [h₃, hT, h₄, Nat.zero_add]
          exact h₅
      · exact ⟨fun _ _ h => h, fun _ _ _ h => by cases h⟩
      · exact ⟨fun _ _ h => h, fun _ _ _ h => by cases h⟩
    | cons i n t =>
      simp only [run]
      have again : ∀ (N : Mem δ b a f), Ext M N → Good M l (.cons i n t) cs (match halves cs with
          | some (xs, ys) =>
            match run fuel N l (.cons i n t) xs with
            | (M, .ok (l₁, R₁, k₁)) =>
              match run fuel M l₁ R₁ ys with
              | (M, .ok (l₂, R₂, k₂)) => (M, .ok (l₂, R₂, k₁ + k₂))
              | (M, e) => (M, e)
            | (M, e) => (M, e)
          | none =>
            match join N i n t with
            | (M, some R) => run fuel M l R cs
            | (M, none) => (M, .right)) := by
        intro N hN
        split
        · next xs ys hh =>
          have I := ih N l (.cons i n t) xs
          split
          · next N₁ l₁ R₁ k₁ e₁ =>
            rw [e₁] at I
            have J := ih N₁ l₁ R₁ ys
            split
            · next N₂ l₂ R₂ k₂ e₂ =>
              rw [e₂] at J
              refine ⟨hN.trans (I.1.trans J.1), ?_⟩
              intro l' R' k e T hT
              cases e
              obtain ⟨T₁, h₁, h₂⟩ := I.2 _ _ _ rfl T (hT.ext hN)
              obtain ⟨T₂, h₃, h₄⟩ := J.2 _ _ _ rfl T₁ h₁
              exact ⟨T₂, h₃, by rw [halves_ok hh]; exact h₂.append _ _ _ _ h₄⟩
            · next N₂ e₂ hne he =>
              rw [he] at J
              refine ⟨hN.trans (I.1.trans J.1), ?_⟩
              intro l' R' k e
              exact (hne l' R' k e).elim
          · next N₁ e₁ hne he =>
            rw [he] at I
            refine ⟨hN.trans I.1, ?_⟩
            intro l' R' k e
            exact (hne l' R' k e).elim
        · have I := join_ok N i n t
          split
          · next N₁ R₁ e₁ =>
            rw [e₁] at I
            have J := ih N₁ l R₁ cs
            refine ⟨hN.trans (I.1.trans J.1), ?_⟩
            intro l' R' k e T hT
            exact J.2 _ _ _ e T (I.2 R₁ rfl T (hT.ext hN))
          · next N₁ e₁ =>
            rw [e₁] at I
            exact ⟨hN.trans I.1, fun _ _ _ h => by cases h⟩
      have C := group_ok H cs M i l (n / 2) Buf.empty 0
      split
      · next N e => rw [e] at C; exact ⟨C.1, fun _ _ _ h => by cases h⟩
      · next N e => rw [e] at C; exact again N C.1
      · next N i' l' r' B k e =>
        rw [e] at C
        have I := ih N (n - n / 2) t B.codes
        split
        · next N₁ l₂ t' k₂ e₁ =>
          rw [e₁] at I
          have L := fun {w T} => link_ok N₁ l' i' (r' + l₂) t' (w := w) (T := T)
          refine ⟨?_, ?_⟩
          · refine (C.1.trans I.1).trans ?_
            unfold link
            split
            · exact Ext.refl _
            · next w hw =>
              split
              · exact Ext.refl _
              · split
                · exact Ext.refl _
                · split
                  · exact Ext.refl _
                  · split
                    · exact (Mem.num_ok _ _).1.trans (Mem.num_ok _ _).1
                    · exact Ext.refl _
          · intro l₃ R₃ k₃ e₃ T hT
            obtain ⟨w, T₁, hw, hT₁, rfl⟩ := hT
            obtain ⟨w', ys, j, h₁, h₂, h₃, h₄⟩ := C.2 _ _ _ _ _ rfl w hw
            obtain ⟨T₂, h₅, h₆⟩ := I.2 _ _ _ rfl T₁ (hT₁.ext C.1)
            rw [h₂] at h₆
            have h₇ := h₄ (show Seq δ b a f ys _ _ k₂ by simpa [sem, Buf.codes, Buf.empty, show dec 1 = [] by rw [dec]; simp] using h₆)
            obtain ⟨-, T₃, h₈, h₉⟩ := L (I.1 _ _ h₁) h₅
            simp only [Res.ok.injEq, Prod.mk.injEq] at e₃
            obtain ⟨rfl, rfl, rfl⟩ := e₃
            refine ⟨T₃, h₈, ?_⟩
            rw [h₉, rep_add, h₃]
            rw [← rep_add, show n / 2 + (n - n / 2) = n by omega] at h₇
            exact h₇.of_eq _ _ _ _ (by omega)
        · next N₁ _ _ e₁ =>
          rw [e₁] at I
          exact again N₁ (C.1.trans I.1)

/-! ## The left end

Before a sweep the head stands in state `a` on a blank cell, with blank tape on its left and `T` on its right. -/

def Sw (δ : Q → Bool → Option (Bool × Dir × Q)) (a : Q) (T T' : Tape) (k : Nat) : Prop :=
  ReachGe δ ⟨blank, cons false T, a⟩ ⟨blank, cons false T', a⟩ k

variable (δ b a f) in
/-- `n` sweeps of a left end `W`: the new one and the letters it hands on. -/
def sweeps : Nat → List Bool → Option (List Bool × List Bool)
  | 0, W => some (W, [])
  | n + 1, W =>
    match feed δ b a f 5000 (false :: W) [false] with
    | none => none
    | some (y, ys) => (sweeps n (true :: y)).map fun p => (p.1, ys ++ p.2)

theorem sweeps_ok {s : Q} (H : OnGround δ b a f s) : ∀ (n : Nat) {W W' ys : List Bool}, sweeps δ b a f n W = some (W', ys) →
    ∀ {U U' : Tape} {k : Nat}, Seq δ b a f ys U U' k → Sw δ a (app W U) (app W' U') k := by
  intro n
  induction n with
  | zero => intro W W' ys h U U' k hU; cases h; cases hU; exact ReachGe.refl δ _
  | succ n ih =>
    intro W W' ys h U U' k hU
    simp only [sweeps] at h
    split at h
    · cases h
    · next y zs hf =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨p, hp, he⟩ := h
      cases he
      obtain ⟨U₁, i, j, rfl, h₁, h₂⟩ := hU.split
      have h₃ := feed_sound hf h₁
      cases h₃ with
      | @cons _ _ _ T₁ _ i₁ i₂ h₄ t =>
        cases t
        have h₅ := h₄ blank
        have h₆ : steps δ 1 ⟨tail blank, cons (blank 0) (app y U₁), f⟩ = some ⟨blank, cons false (cons true (app y U₁)), a⟩ := by
          simp [steps, step, H.f0, show blank 0 = false from rfl]
          exact ⟨rfl, rfl⟩
        exact ((h₅.trans δ (ReachGe.of_steps δ h₆)).trans δ (ih hp h₂)).mono δ (by omega)

variable (δ b a f) in
/-- Eight sweeps of the left end `w` with ground behind it: the new end, the ground now behind it, the letters. -/
def eight (w : List Bool) : Option (List Bool × Nat × Nat) :=
  match sweeps δ b a f 8 (w ++ gs 4) with
  | none => none
  | some (W, ys) =>
    let p := leadR W.reverse
    if W = p.2.reverse ++ gs p.1 ∧ dec (enc ys) = ys ∧ 0 < enc ys then some (p.2.reverse, p.1, enc ys) else none

theorem eight_ok {s : Q} (H : OnGround δ b a f s) {w w' : List Bool} {q o : Nat} (h : eight δ b a f w = some (w', q, o)) :
    0 < o ∧ ∀ {r : Nat}, 4 ≤ r → ∀ {U U' : Tape} {k : Nat}, Seq δ b a f (dec o) U U' k →
      Sw δ a (app w (rep r G U)) (app w' (rep (r - 4 + q) G U')) (k + 8 * (o.log2 * (r - 4))) := by
  unfold eight at h
  split at h
  · cases h
  · next W ys hf =>
    simp only at h
    split at h
    · next hc =>
      cases h
      obtain ⟨h₁, h₂, h₃⟩ := hc
      refine ⟨h₃, ?_⟩
      intro r hr U U' k hU
      rw [h₂] at hU
      have h₄ := seq_ground H (r - 4) hU
      rw [← dec_length, h₂]
      have h₅ := sweeps_ok H 8 hf h₄
      rw [app_append, app_gs, ← rep_add, show 4 + (r - 4) = r by omega] at h₅
      rw [h₁, app_append, app_gs, ← rep_add, Nat.add_comm _ (r - 4)] at h₅
      rw [Nat.mul_left_comm]
      exact h₅
    · cases h

variable (δ b a f) in
structure SrcE where
  w : List Bool
  w' : List Bool
  q : Nat
  o : Nat
  h : eight δ b a f w = some (w', q, o)

variable (δ b a f) in
def src1 (w : List Bool) : Option (SrcE δ b a f) :=
  match h : eight δ b a f w with
  | some (w', q, o) => some ⟨w, w', q, o, h⟩
  | none => none

/-- `8 m` sweeps of the left end. -/
def src : Nat → Std.HashMap (List Bool) (SrcE δ b a f) → List Bool → Nat → Buf → Nat →
    Std.HashMap (List Bool) (SrcE δ b a f) × Option (List Bool × Nat × Buf × Nat)
  | 0, S, w, r, B, k => (S, some (w, r, B, k))
  | m + 1, S, w, r, B, k =>
    if r < 4 then (S, none) else
    match S[w]? with
    | some e => if e.w = w then src m S e.w' (r - 4 + e.q) (B.push e.o) (k + 8 * (e.o.log2 * (r - 4))) else (S, none)
    | none =>
      match src1 δ b a f w with
      | none => (S, none)
      | some e => if e.w = w then src m (S.insert w e) e.w' (r - 4 + e.q) (B.push e.o) (k + 8 * (e.o.log2 * (r - 4))) else (S, none)

theorem src_ok {s : Q} (H : OnGround δ b a f s) : ∀ (m : Nat) (S : Std.HashMap (List Bool) (SrcE δ b a f)) (w : List Bool) (r : Nat) (B : Buf)
    (k : Nat) {w' : List Bool} {r' : Nat} {B' : Buf} {k' : Nat}, (src m S w r B k).2 = some (w', r', B', k') →
      ∃ ys j, sem B'.codes = sem B.codes ++ ys ∧ k' = k + j ∧ ∀ {U U' : Tape} {n : Nat}, Seq δ b a f ys U U' n →
        Sw δ a (app w (rep r G U)) (app w' (rep r' G U')) (n + j) := by
  intro m
  induction m with
  | zero =>
    intro S w r B k w' r' B' k' h
    cases h
    exact ⟨[], 0, by simp, rfl, fun hU => by cases hU; exact ReachGe.refl δ _⟩
  | succ m ih =>
    intro S w r B k w' r' B' k' h
    have key : ∀ (S : Std.HashMap (List Bool) (SrcE δ b a f)) (e : SrcE δ b a f), e.w = w → 4 ≤ r →
        (src m S e.w' (r - 4 + e.q) (B.push e.o) (k + 8 * (e.o.log2 * (r - 4)))).2 = some (w', r', B', k') →
        ∃ ys j, sem B'.codes = sem B.codes ++ ys ∧ k' = k + j ∧ ∀ {U U' : Tape} {n : Nat}, Seq δ b a f ys U U' n →
          Sw δ a (app w (rep r G U)) (app w' (rep r' G U')) (n + j) := by
      intro S e he hr h
      obtain ⟨ho, h₁⟩ := eight_ok H e.h
      obtain ⟨ys, j, h₂, h₃, h₄⟩ := ih _ _ _ _ _ h
      refine ⟨dec e.o ++ ys, 8 * (e.o.log2 * (r - 4)) + j, by rw [h₂, push_ok B ho, List.append_assoc], by omega, ?_⟩
      intro U U' n hU
      obtain ⟨U₁, n₁, n₂, en, hU₁, hU₂⟩ := hU.split
      have := h₁ hr hU₁
      rw [he] at this
      exact (ReachGe.trans δ this (h₄ hU₂)).mono δ (by omega)
    simp only [src] at h
    split at h
    · cases h
    · next hr =>
      split at h
      · next e _ =>
        split at h
        · next he => exact key _ e he (by omega) h
        · cases h
      · split at h
        · cases h
        · next e _ =>
          split at h
          · next he => exact key _ e he (by omega) h
          · cases h

/-! ## The whole run -/

/-- A row with its groups numbered anew in another memory. -/
def Row.move (M : Mem δ b a f) : Row → Mem δ b a f → Mem δ b a f × Option Row
  | .front lim F, N => (N, some (.front lim F))
  | .cons i n t, N =>
    match M.names[i]? with
    | none => (N, none)
    | some w =>
      match (N.num w).2 |> t.move M with
      | (K, some t') => (K, some (.cons (N.num w).1 n t'))
      | (K, none) => (K, none)

theorem Row.move_ok (M : Mem δ b a f) : ∀ (R : Row) (N : Mem δ b a f), Ext N (R.move M N).1 ∧ ∀ R', (R.move M N).2 = some R' →
    ∀ T, R.Den M.names T → R'.Den (R.move M N).1.names T := by
  intro R
  induction R with
  | front _ F => intro N; exact ⟨Ext.refl N, fun R' h T hT => by cases h; exact hT⟩
  | cons i n t ih =>
    intro N
    simp only [Row.move]
    split
    · exact ⟨Ext.refl N, fun _ h => by cases h⟩
    · next w hw =>
      have I := ih (N.num w).2
      split
      · next K t' e =>
        rw [e] at I
        refine ⟨(N.num_ok w).1.trans I.1, ?_⟩
        intro R' h T ⟨w', T₁, h₁, h₂, h₃⟩
        cases h
        rw [hw] at h₁; cases h₁
        exact ⟨w, T₁, I.1 _ _ (N.num_ok w).2, I.2 t' rfl T₁ h₂, h₃⟩
      · next K e =>
        rw [e] at I
        exact ⟨(N.num_ok w).1.trans I.1, fun _ h => by cases h⟩

/-- Runs until `N` steps are counted; the answer is the number of steps counted. -/
def go' (N : Nat) : Nat → Mem δ b a f → Std.HashMap (List Bool) (SrcE δ b a f) → List Bool → Nat → Row → Nat → Nat
  | 0, _, _, _, _, _, k => k
  | fuel + 1, M, S, w, n, R, k =>
    if N ≤ k then k else
    match src (min (n / 32) 8192) S w (n / 2) Buf.empty 0 with
    | (_, none) => k
    | (S, some (w', r, B, k₁)) =>
      match run 1000000 M (n - n / 2) R B.codes with
      | (M, .ok (l, R', k₂)) =>
        if M.names.size < 30000 then go' N fuel M S w' (r + l) R' (k + (k₁ + k₂))
        else match R'.move M (Mem.new δ b a f M.book) with
          | (M', some R₂) => go' N fuel M' S w' (r + l) R₂ (k + (k₁ + k₂))
          | (_, none) => k
      | _ => k

theorem go'_ok {s : Q} (H : OnGround δ b a f s) (N : Nat) {c₀ : Cfg Q} : ∀ (fuel : Nat) (M : Mem δ b a f)
    (S : Std.HashMap (List Bool) (SrcE δ b a f)) (w : List Bool) (n : Nat) (R : Row) (k : Nat) (T : Tape), R.Den M.names T →
      ReachGe δ c₀ ⟨blank, cons false (app w (rep n G T)), a⟩ k → ∃ d, steps δ (go' N fuel M S w n R k) c₀ = some d := by
  intro fuel
  induction fuel with
  | zero => intro M S w n R k T _ h; exact h.runs δ
  | succ fuel ih =>
    intro M S w n R k T hT h
    simp only [go']
    split
    · exact h.runs δ
    · split
      · exact h.runs δ
      · next S' w' r B k₁ e =>
        obtain ⟨ys, j, h₁, h₂, h₃⟩ := src_ok H _ S w (n / 2) Buf.empty 0 (show _ = some (w', r, B, k₁) by rw [e])
        have I := run_ok H 1000000 M (n - n / 2) R B.codes
        split
        · next M' l R' k₂ e₂ =>
          rw [e₂] at I
          obtain ⟨T', h₄, h₅⟩ := I.2 _ _ _ rfl T hT
          rw [h₁] at h₅
          have h₆ := h₃ (show Seq δ b a f ys _ _ k₂ by simpa [sem, Buf.codes, Buf.empty, show dec 1 = [] by rw [dec]; simp] using h₅)
          rw [← rep_add, ← rep_add, show n / 2 + (n - n / 2) = n by omega] at h₆
          have h₇ : ReachGe δ c₀ ⟨blank, cons false (app w' (rep (r + l) G T')), a⟩ (k + (k₁ + k₂)) :=
            (h.trans δ h₆).mono δ (by omega)
          split
          · exact ih _ _ _ _ _ _ T' h₄ h₇
          · have J := R'.move_ok M' (Mem.new δ b a f M'.book)
            split
            · next M₂ R₂ e₃ => rw [e₃] at J; exact ih _ _ _ _ _ _ T' (J.2 R₂ rfl T' h₄) h₇
            · exact h.runs δ
        · exact h.runs δ

variable (δ b a f) in
/-- The first step after `m` at which a sweep begins (unproved: it is checked). -/
def seek (m : Nat) : Nat → Nat → FCfg Q → Nat
  | 0, n, _ => n
  | fuel + 1, n, c =>
    if m ≤ n ∧ c.st = a ∧ c.r.headD false = false ∧ c.l.all (· == false) then n else
    match fstep δ c with
    | some c => seek m fuel (n + 1) c
    | none => n

variable (δ b a f) in
/-- Runs the machine from blank tape until `N` steps are counted; the answer is the number of steps counted. -/
def play (ix : Q → Nat) (q : Q) (m N : Nat) : Nat :=
  match fsteps δ (seek δ a m (100 * m) 0 (FCfg.blank q)) (FCfg.blank q) with
  | some ⟨l, false :: T, s⟩ =>
    if l.all (· == false) ∧ s = a then
      match cutW T [] with
      | some (w, k, v) =>
        if T = w ++ (gs k ++ v) then
          go' N N (Mem.new δ b a f (Book.new ix 131072)) {} w k (.front 0 [(enc v, 1)]) 0
        else 0
      | none => 0
    else 0
  | _ => 0

theorem all_blank : ∀ {l : List Bool}, l.all (· == false) = true → app l blank = blank := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x l ih =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, app, ih h.2, cons_false_blank]

/-- **The machine makes as many steps from blank tape as `play` counts.** -/
theorem play_ok {s : Q} (H : OnGround δ b a f s) {ix : Q → Nat} {q : Q} {m N : Nat} (h : N ≤ play δ b a f ix q m N) :
    ∃ c, steps δ N (blankCfg q) = some c := by
  have low : ∀ K, N ≤ K → (∃ c, steps δ K (blankCfg q) = some c) → ∃ c, steps δ N (blankCfg q) = some c := by
    intro K hK ⟨c, hc⟩
    exact ReachGe.runs δ (c' := c) ⟨K, hK, hc⟩
  refine low _ h ?_
  unfold play
  split
  · next l T s' e =>
    split
    · next hl =>
      obtain ⟨hl, rfl⟩ := hl
      split
      · next w k v _ =>
        split
        · next hT =>
          have h₁ := blank_reaches δ e
          refine go'_ok H N _ _ _ _ _ _ _ (on [(enc v, 1)] blank) rfl ?_
          have : (FCfg.toCfg ⟨l, false :: T, s'⟩ : Cfg Q) = ⟨blank, cons false (app w (rep k G (on [(enc v, 1)] blank))), s'⟩ := by
            simp [FCfg.toCfg, all_blank hl, hT, app_append, app_gs, on, dec_enc]
          rw [← this]
          exact ((ReachGe.of_steps δ h₁).mono δ (Nat.zero_le _))
        · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end Walls
