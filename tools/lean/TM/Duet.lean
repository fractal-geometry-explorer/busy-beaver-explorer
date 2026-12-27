import TM.DialogueFind
import TM.Insert

/-!
# Two half tapes that answer each other

Cut the tape in front of the head.  The head enters the right half, comes back, enters the left half, comes back, and so on.
If the visits to the right half are the dialogue `D` (`TM.Dialogue`), then the visits to the left half, seen in a mirror,
are the dialogue `turn D e`, and the two halves can be followed one at a time (`duet`).  When the visits at the cut repeat a
word `w` very many times, both dialogues are one run, and `half` follows each half through all its blocks at once.

`drive` follows a run from blank tape in rounds: some plain steps, then `k` copies of a word `w` at the cut.  An unproved
program (`pick`) chooses them, and a wrong choice only makes the check fail.  Main theorem: `drive_sound`.
-/

namespace TM.Dlg

variable {Q : Type}

/-- The mirrored table. -/
def flipT (δ : Q → Bool → Option (Bool × Dir × Q)) (q : Q) (b : Bool) : Option (Bool × Dir × Q) :=
  (δ q b).map fun t => (t.1, t.2.1.flip, t.2.2)

/-- The state of the first letter, or `e`. -/
def first : List (Letter Q) → Q → Q
  | [], e => e
  | x :: _, _ => x.q

/-- The dialogue of the left half, when `D` is the one of the right half and the head enters the right half in `e` after it. -/
def turn : List (Letter Q) → Q → List (Letter Q)
  | [], _ => []
  | x :: D, e => ⟨x.r, none, first D e⟩ :: turn D e

theorem turn_append (u v : List (Letter Q)) (e : Q) : turn (u ++ v) e = turn u (first v e) ++ turn v e := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have : first (u ++ v) e = first u (first v e) := by cases u <;> rfl
    simp only [List.cons_append, turn, ih, this]

theorem turn_copies (k : Nat) (w : List (Letter Q)) (e : Q) (he : first w e = e) :
    turn (copies k w) e = copies k (turn w e) := by
  have h : ∀ k, first (copies k w) e = e := by
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      cases w with
      | nil => rw [copies_nil]; rfl
      | cons x w => exact he
  induction k with
  | zero => rfl
  | succ k ih => rw [copies, turn_append, h, ih, copies]

theorem mirror_inj {c d : Cfg Q} (h : mirrorCfg id c = mirrorCfg id d) : c = d := by
  obtain ⟨l, r, q⟩ := c
  obtain ⟨l', r', q'⟩ := d
  simp only [mirrorCfg, id, Cfg.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : r 0 = r' 0 := congrFun h2 0
  have e2 : l = l' := by funext n; exact congrFun h2 (n + 1)
  have e3 : r = r' := by
    funext n
    cases n with
    | zero => exact e1
    | succ n => exact congrFun h1 n
  rw [e2, e3]

variable [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q))

theorem steps_flip (k : Nat) (c : Cfg Q) :
    steps (flipT δ) k (mirrorCfg id c) = (steps δ k c).map (mirrorCfg id) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    have h := step_mirrorCfg δ (flipT δ) id (fun _ _ => rfl) c
    cases hs : step δ c with
    | none => rw [hs] at h; simp only [steps, hs, h]; rfl
    | some c' => rw [hs] at h; simp only [steps, hs, h, Option.map_some]; exact ih c'

/-- A visit to the left half, seen from the right. -/
theorem visit_left {n : Nat} {s r : Q} {L L' : Tape} (h : Visit (flipT δ) n s r L L') (R : Tape) :
    ∃ k, n ≤ k ∧ steps δ k ⟨tail L, cons (L 0) R, s⟩ = some ⟨L', R, r⟩ := by
  obtain ⟨k, hk, e⟩ := h R
  refine ⟨k, hk, ?_⟩
  have h1 := steps_flip δ k ⟨tail L, cons (L 0) R, s⟩
  have e1 : mirrorCfg id (⟨tail L, cons (L 0) R, s⟩ : Cfg Q) = ⟨R, L, s⟩ := by
    simp only [mirrorCfg, id, tail_cons, cons_zero, Cfg.mk.injEq, and_true, true_and]
    funext n; cases n <;> rfl
  rw [e1, e] at h1
  cases hs : steps δ k ⟨tail L, cons (L 0) R, s⟩ with
  | none => rw [hs] at h1; cases h1
  | some c =>
    rw [hs] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    rw [mirror_inj (c := ⟨L', R, r⟩) (d := c) h1]

/-- **The duet.** -/
theorem duet (D : List (Letter Q)) (e : Q) (hD : ∀ x ∈ D, x.a = none) (n m : Nat) (R R' L L' : Tape)
    (h₁ : Side δ D n R R') (h₂ : Side (flipT δ) (turn D e) m L L') :
    ∃ k, n + m ≤ k ∧ steps δ k ⟨L, R, first D e⟩ = some ⟨L', R', e⟩ := by
  induction D generalizing n m R L with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h₁
    obtain ⟨rfl, rfl⟩ := h₂
    exact ⟨0, Nat.le_refl _, rfl⟩
  | cons x D ih =>
    obtain ⟨a, b, R₁, rfl, hx, h1⟩ := h₁
    obtain ⟨c, d, L₁, rfl, hy, h2⟩ := h₂
    have hx' : Visit δ a x.q x.r R R₁ := by
      have := hD x (by simp)
      unfold Ans at hx; rw [this] at hx; exact hx
    obtain ⟨k1, hk1, e1⟩ := hx' L
    obtain ⟨k2, hk2, e2⟩ := visit_left δ (show Visit (flipT δ) c x.r (first D e) L L₁ from hy) R₁
    obtain ⟨k3, hk3, e3⟩ := ih (fun y hy => hD y (by simp [hy])) _ _ _ _ h1 h2
    exact ⟨k1 + (k2 + k3), by omega, steps_seq δ e1 (steps_seq δ e2 e3)⟩

variable [Inhabited Q]

/-- What the finder knows from earlier rounds. -/
structure Mem (Q : Type) where
  R : S Q
  L : S Q
  /-- the size of the largest number of repetitions so far -/
  big : Nat := 0
  /-- how many plain steps to look at -/
  look : Nat := 300

/-- `t` plain steps, then `k` copies of the word `w` at the cut. -/
structure Move (Q : Type) where
  t : Nat
  w : List (Letter Q) := []
  k : Nat := 0

/-! ## The choice of the moves (nothing here is proved) -/

/-- The crossings of every border in the next `n` steps, each with its time and the state after it; border `b` is on the
left of cell `b`, and the head starts on cell `n`. -/
def crossings (δ : Q → Bool → Option (Bool × Dir × Q)) (n : Nat) (c : FCfg Q) : Array (Array (Nat × Q)) := Id.run do
  let mut a : Array (Array (Nat × Q)) := Array.replicate (2 * n + 2) #[]
  let mut c := c
  let mut p := n
  for i in [0:n] do
    match δ c.st (c.r.headD false) with
    | none => return a
    | some (_, d, q) =>
      match fstep δ c with
      | none => return a
      | some c' =>
        let b := match d with | .R => p + 1 | .L => p
        p := match d with | .R => p + 1 | .L => p - 1
        a := a.modify b (·.push (i + 1, q))
        c := c'
  return a

/-- The end of `a` repeats a word at least three times: where that part starts and the length of the word.  The entries to
the right are those whose number has the same parity as `s`. -/
def period (a : Array (Nat × Q)) (s P : Nat) : Option (Nat × Nat) := Id.run do
  let n := a.size
  let st := fun i => a[i]!.2
  for k in [1:P + 1] do
    let p := 2 * k
    if n < 3 * p then return none
    let mut i := n - p
    while i > 0 && decide (st (i - 1) = st (i - 1 + p)) do i := i - 1
    if n - i ≥ 3 * p then return some (if i % 2 = s then i else i + 1, p)
  return none

/-- How many of `m` copies of `w` the two halves answer as they should; `none` when that takes too long. -/
def copiesOk (eR eL : Env Q) (c : FCfg Q) (w : List (Letter Q)) (m cap : Nat) (s : Mem Q) : Option Nat × Mem Q :=
  let f := fun (m : Nat) (r : Option Nat) => match r with | none => m | some i => min m (i / w.length)
  let (r, sR) := misses eR [(w, m)] c.r s.R cap
  let s := { s with R := sR }
  match r with
  | none => (none, s)
  | some r =>
    let k := f m r
    if k = 0 then (some 0, s) else
    let (r, sL) := misses eL [(turn w c.st, k)] c.l s.L cap
    (r.map (f k), { s with L := sL })

/-- As many copies as possible: first try a number that should be too large, then go up from a small one. -/
def most (eR eL : Env Q) (c : FCfg Q) (w : List (Letter Q)) (s : Mem Q) : Nat × Mem Q := Id.run do
  let cap := 20 * (c.l.length + c.r.length) + 1000
  let m := 2 ^ (s.big + 8)
  let (r, s) := copiesOk eR eL c w m cap s
  if let some k := r then return (k, s)
  let mut s := s
  let mut k := 0
  let mut m := 16
  for _ in [0:4000] do
    let (r, s') := copiesOk eR eL c w m cap s
    s := s'
    match r with
    | none => return (k, s)
    | some k' =>
      k := max k k'
      if k' < m then return (k, s)
      m := m * 256
  return (k, s)

/-- The next move. -/
def pick (eR eL : Env Q) (c : FCfg Q) (s : Mem Q) : Move Q × Mem Q := Id.run do
  let S := s.look
  let a := crossings eR.δ S c
  let mut cs : Array (Nat × Nat × Nat) := #[]
  for b in [0:a.size] do
    if a[b]!.size ≥ 6 then
      if let some (j, p) := period a[b]! (if b > S then 0 else 1) 12 then cs := cs.push (b, j, p)
  cs := cs.qsort fun u v => a[u.1]!.size > a[v.1]!.size
  let mut best : Move Q := ⟨S, [], 0⟩
  let mut s := s
  for i in [0, cs.size / 4, cs.size / 2] do
    if best.k.log2 + 4 > s.big ∧ best.k > 0 then break
    if h : i < cs.size then
      let (b, j, p) := cs[i]
      let x := a[b]!
      let w := (List.range (p / 2)).map fun k => (⟨x[j + 2 * k]!.2, none, x[j + 2 * k + 1]!.2⟩ : Letter Q)
      let t := x[j]!.1
      if let some c' := fsteps eR.δ t c then
        let (k, s') := most eR eL c' w s
        s := s'
        if k > best.k then best := ⟨t, w, k⟩
  if best.k * best.w.length * 20 < S ∧ best.k < 16 then
    return (⟨S, [], 0⟩, { s with look := min (S * 2) 5000 })
  return (best, { s with look := max 300 (S / 2) })

/-! ## The checked run -/

/-- One move, checked; the number of steps is at least `2^M - 1` for the `M` returned. -/
def move (eR eL : Env Q) (c : FCfg Q) (m : Move Q) (s : Mem Q) : Option (FCfg Q × Nat) × Mem Q :=
  match fsteps eR.δ m.t c with
  | none => (none, s)
  | some c =>
    if m.k = 0 then (some (c, 0), s) else
    if first m.w c.st = c.st ∧ m.w.all (fun x => x.a = none) = true then
      match half eR [(m.w, m.k)] c.r s.R, half eL [(turn m.w c.st, m.k)] c.l s.L with
      | (some (r, M), sR), (some (l, _), sL) => (some (⟨(trim l).reverse, (trim r).reverse, c.st⟩, M), { s with R := sR, L := sL })
      | (_, sR), (_, sL) => (none, { s with R := sR, L := sL })
    else (none, s)

/-- At most `f` moves, until one has `2^N` repetitions. -/
def drive (eR eL : Env Q) (N : Nat) : Nat → FCfg Q → Mem Q → Bool
  | 0, _, _ => false
  | f + 1, c, s =>
    let (m, s) := pick eR eL c s
    match move eR eL c m s with
    | (some (c, M), s) => if N ≤ M then true else drive eR eL N f c { s with big := max s.big M }
    | (none, _) => false

theorem move_sound (eR eL : Env Q) (hR : eR.δ = δ) (hL : eL.δ = flipT δ) (c : FCfg Q) (m : Move Q) (s : Mem Q)
    (d : FCfg Q) (M : Nat) (h : (move eR eL c m s).1 = some (d, M)) :
    ∃ n, 2 ^ M ≤ n + 1 ∧ steps δ n c.toCfg = some d.toCfg := by
  unfold move at h
  rw [hR] at h
  split at h
  · cases h
  · next c₁ e1 =>
    have g1 : steps δ m.t c.toCfg = some c₁.toCfg := by rw [FCfg.steps_eq, e1]; rfl
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, by simp, g1⟩
    · split at h
      · next hw =>
        obtain ⟨hf, ha⟩ := hw
        split at h
        · next r M₁ sR l M₂ sL h1 h2 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨n1, hn1, s1⟩ := half_sound eR _ _ _ r M₁ (by rw [h1])
          obtain ⟨n2, _, s2⟩ := half_sound eL _ _ _ l M₂ (by rw [h2])
          rw [hR, den, den, List.append_nil, ← trim_app] at s1
          rw [hL, den, den, List.append_nil, ← trim_app, ← turn_copies _ _ _ hf] at s2
          have hc : ∀ k, ∀ x ∈ copies k m.w, x.a = none := by
            intro k
            induction k with
            | zero => intro x hx; cases hx
            | succ k ih =>
              intro x hx
              rcases List.mem_append.1 hx with hx | hx
              · exact of_decide_eq_true (List.all_eq_true.1 ha x hx)
              · exact ih x hx
          obtain ⟨n, hn, e⟩ := duet δ _ _ (hc _) _ _ _ _ _ _ s1 s2
          have hq : first (copies m.k m.w) c₁.st = c₁.st := by
            cases hk : m.k with
            | zero => rfl
            | succ k =>
              cases hw : m.w with
              | nil => rw [copies_nil]; rfl
              | cons x w => rw [hw] at hf; exact hf
          rw [hq] at e
          exact ⟨m.t + n, by omega, steps_seq δ g1 e⟩
        · cases h
      · cases h

theorem drive_sound (eR eL : Env Q) (hR : eR.δ = δ) (hL : eL.δ = flipT δ) (N f : Nat) (c : FCfg Q) (s : Mem Q)
    (h : drive eR eL N f c s = true) : ∃ n d, 2 ^ N ≤ n + 1 ∧ steps δ n c.toCfg = some d := by
  induction f generalizing c s with
  | zero => cases h
  | succ f ih =>
    rw [drive] at h
    simp only at h
    split at h
    · next d M s' e =>
      obtain ⟨n, hn, e1⟩ := move_sound δ eR eL hR hL c _ _ d M (by rw [e])
      split at h
      · next hN => exact ⟨n, _, Nat.le_trans (Nat.pow_le_pow_right (by omega) hN) hn, e1⟩
      · obtain ⟨m, d', hm, e2⟩ := ih _ _ h
        exact ⟨n + m, d', by omega, steps_seq δ e1 e2⟩
    · cases h

/-- The run from blank tape in state `q` with blocks of `M` cells, until one move has `2^N` repetitions; `all` are the states. -/
def farBlank (δ : Q → Bool → Option (Bool × Dir × Q)) (all : Array Q) (ix : Q → Nat) (q : Q) (M N f : Nat) : Bool :=
  let s : S Q := { pred := {}, dflt := Array.replicate 12 q, lev := #[] }
  drive (mkEnv δ all ix M) (mkEnv (flipT δ) all ix M) N f (FCfg.blank q) { R := s, L := s }

/-- **A long run from blank tape.** -/
theorem farBlank_sound (all : Array Q) (ix : Q → Nat) (q : Q) (M N f : Nat) (h : farBlank δ all ix q M N f = true) :
    ∃ n d, 2 ^ N ≤ n + 1 ∧ steps δ n (blankCfg q) = some d :=
  drive_sound δ _ _ rfl rfl N f _ _ h

end TM.Dlg
