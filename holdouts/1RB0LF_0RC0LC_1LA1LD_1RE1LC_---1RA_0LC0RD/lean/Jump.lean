import Pass
import TM.RLE
import TM.MacroRun

/-!
# Many sweeps at once, and a proved run by jumps

Between two events that change the list of walls, a sweep that turns inside the walls `ws` changes them by `rpass`
(`mpass` of `Pass.lean` without the left end, so whatever lies beyond the walls is an arbitrary tape `Y`).  Each visit
to a wall adds constants to the runs beside it that depend only on its digit, and the next wall is visited when the
digit was 0, 3 or 5.  So `P` sweeps are a sum over visits:

* `J P ws` is the wall list after `P` sweeps, computed in one pass over the list;
* `jump_reach`: if `OkJ P ws` (no visit gets past the last wall of `ws`, and every run is long enough for its number
  of visits), then `P` sweeps reach it, in at least `20 n0 P` steps.

`jump` reads the walls off a configuration of the run-length simulator of `tools/lean/TM/RLE.lean`, chooses `P`
(unverified code) and applies the theorem (`sweepJump`); `oneSweep` makes a single sweep when a run is shorter.
Merges, births and the left end are run by crossings and single steps.  The crossings are those of that simulator, also
with 4 to 7 carried cells (the sweeps of a birth need them) and for runs whose word starts a few cells away from the
head (`turnR`, `turnL`); `tidy` merges runs near the head.  `jump_ok`: every such move is a run of the machine.
No run is shortened: the simulator works with the true lengths.  `JumpRun.lean` evaluates it from blank tape.
-/

namespace H66058

open TM

/-! ## One sweep that turns inside the walls -/

/-- The walls after a sweep that turns at one of them, with the blocks it leaves to their right; else `none`. -/
def rpass : List (Nat × Nat) → Option (Nat × List (Nat × Nat))
  | [] => none
  | (s, n) :: ws =>
    if isT s then
      if need s + 1 ≤ n then
        match rpass ws with
        | some (o, ws') => some (dout s, (nxt s, n - need s + o) :: ws')
        | none => none
      else none
    else if need s ≤ n then some (dout s, (nxt s, n - need s + lup s) :: ws)
    else none

theorem rpass_spec : ∀ (ws : List (Nat × Nat)) (o : Nat) (ws' : List (Nat × Nat)),
    (∀ p ∈ ws, p.1 < 10) → rpass ws = some (o, ws') → ∀ Y R : Tape,
    ∃ S, steps S ⟨walls ws Y, cons false (app cR R), .F⟩ = some ⟨app t6 (rep o wL (walls ws' Y)), R, .B⟩ := by
  intro ws
  induction ws with
  | nil => intro o ws' _ h; cases h
  | cons p ws ih =>
    intro o ws' hlt h Y R
    obtain ⟨s, n⟩ := p
    have hs : s < 10 := hlt (s, n) (List.mem_cons_self ..)
    have hlt' : ∀ p ∈ ws, p.1 < 10 := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    simp only [rpass] at h
    cases hT : isT s
    · rw [hT] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hn
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨a, rfl⟩ : ∃ a, n = a + need s := ⟨n - need s, by omega⟩
        rw [Nat.add_sub_cancel]
        exact ⟨stR s, evR s hs hT a _ R⟩
      · cases h
    · rw [hT] at h
      simp only [↓reduceIte] at h
      split at h
      · rename_i hn
        cases hm : rpass ws with
        | none => rw [hm] at h; cases h
        | some q =>
          obtain ⟨o2, ws2⟩ := q
          rw [hm] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 + need s := ⟨n - need s - 1, by omega⟩
          rw [Nat.add_sub_cancel]
          have h1 := evT s hT (a + 1) (walls ws Y) R
          obtain ⟨S, h2⟩ := ih o2 ws2 hlt' hm Y (rep a cR (app (xlit s) (app cR R)))
          have h3 := rm a (rep o2 wL (walls ws2 Y)) (app (xlit s) (app cR R))
          have h4 := evX s hT (rep a wL (rep o2 wL (walls ws2 Y))) R
          have h1234 := steps_seq trans (steps_seq trans (steps_seq trans h1 h2) h3) h4
          have e3 : rep 1 wL (rep a wL (rep o2 wL (walls ws2 Y))) = rep (a + 1 + o2) wL (walls ws2 Y) := by
            rw [← rep_add, ← rep_add]; congr 1; omega
          rw [e3] at h1234
          exact ⟨_, h1234⟩
      · cases h

/-- The record with the walls `ws` in front of any tape `Y`. -/
def recY (n0 : Nat) (ws : List (Nat × Nat)) (Y : Tape) : Config := ⟨app t6 (rep n0 wL (walls ws Y)), blank, .B⟩

theorem sweep_reach {n0 : Nat} {ws ws' : List (Nat × Nat)} {o : Nat} (hlt : ∀ p ∈ ws, p.1 < 10)
    (h : rpass ws = some (o, ws')) (Y : Tape) : ReachGe trans (recY n0 ws Y) (recY (n0 + o) ws' Y) (20 * n0) := by
  have h0 := right_end (rep n0 wL (walls ws Y))
  have h1 := lm n0 (walls ws Y) (app cR blank)
  have e : rep n0 cR (app cR blank) = app cR (rep n0 cR blank) := by rw [rep_app_comm]; rfl
  rw [e] at h1
  obtain ⟨S, h2⟩ := rpass_spec ws o ws' hlt h Y (rep n0 cR blank)
  have h3 := rm n0 (rep o wL (walls ws' Y)) blank
  have h := steps_seq trans (steps_seq trans (steps_seq trans h0 h1) h2) h3
  rw [← rep_add] at h
  exact ⟨_, by omega, h⟩

/-! ## Sums over visits -/

/-- The sum of `f` over the digits of `r` visits, from digit `s`. -/
def pre (f : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => pre f s r + f ((s + r) % 10)

/-- The same for any number of visits, by whole turns of ten. -/
def cnt (f : Nat → Nat) (s v : Nat) : Nat := v / 10 * pre f s 10 + pre f s (v % 10)

theorem cnt_succ (f : Nat → Nat) (s v : Nat) : cnt f s (v + 1) = cnt f s v + f ((s + v) % 10) := by
  have e : (s + v) % 10 = (s + v % 10) % 10 := by omega
  unfold cnt
  by_cases h : v % 10 = 9
  · have h1 : (v + 1) % 10 = 0 := by omega
    have h2 : (v + 1) / 10 = v / 10 + 1 := by omega
    rw [h1, h2, e, h, Nat.succ_mul]
    show _ + (pre f s 9 + f ((s + 9) % 10)) + 0 = _
    omega
  · have h1 : (v + 1) % 10 = v % 10 + 1 := by omega
    have h2 : (v + 1) / 10 = v / 10 := by omega
    rw [h1, h2, e]
    show _ + (pre f s (v % 10) + f ((s + v % 10) % 10)) = _
    omega

/-- 1 for a digit that lets the head through. -/
def tc (s : Nat) : Nat := if isT s then 1 else 0

theorem cnt_mono (f : Nat → Nat) (s : Nat) {v v' : Nat} (h : v ≤ v') : cnt f s v ≤ cnt f s v' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [cnt_succ]; omega

theorem pre_bounds : ∀ s < 10, ∀ r < 10,
    (pre need s 10 = 5 ∧ pre lup s 10 = 1 ∧ pre dout s 10 = 6 ∧ pre tc s 10 = 3) ∧
    10 * pre need s r ≤ 5 * r + 25 ∧ r ≤ 10 * pre lup s r + 9 ∧ 6 * r ≤ 10 * pre dout s r + 14 ∧
    3 * r ≤ 10 * pre tc s r + 12 := by decide

theorem cnt_bounds {s : Nat} (hs : s < 10) (v : Nat) :
    10 * cnt need s v ≤ 5 * v + 25 ∧ v ≤ 10 * cnt lup s v + 9 ∧ 6 * v ≤ 10 * cnt dout s v + 14 ∧
    3 * v ≤ 10 * cnt tc s v + 12 := by
  obtain ⟨⟨a, b, c, d⟩, h1, h2, h3, h4⟩ := pre_bounds s hs (v % 10) (Nat.mod_lt _ (by decide))
  unfold cnt
  rw [a, b, c, d]
  omega

/-- After `v` visits to the first wall: the blocks put to its right, and the walls. -/
def J : Nat → List (Nat × Nat) → Nat × List (Nat × Nat)
  | _, [] => (0, [])
  | v, (s, n) :: ws =>
    (cnt dout s v, ((s + v) % 10, n + cnt lup s v + (J (cnt tc s v) ws).1 - cnt need s v) :: (J (cnt tc s v) ws).2)

/-- `v` visits are safe: nothing passes the last wall, and a wall visited `v` times has `(22 v + 900) / 100` blocks. -/
def OkJ : Nat → List (Nat × Nat) → Prop
  | v, [] => v = 0
  | v, (s, n) :: ws => s < 10 ∧ 22 * v + 900 ≤ 100 * n ∧ OkJ (cnt tc s v) ws

instance decOkJ : ∀ (v : Nat) (ws : List (Nat × Nat)), Decidable (OkJ v ws)
  | v, [] => inferInstanceAs (Decidable (v = 0))
  | v, (s, n) :: ws =>
    have := decOkJ (cnt tc s v) ws
    inferInstanceAs (Decidable (s < 10 ∧ 22 * v + 900 ≤ 100 * n ∧ OkJ (cnt tc s v) ws))

theorem OkJ.mono : ∀ (ws : List (Nat × Nat)) {v v' : Nat}, v ≤ v' → OkJ v' ws → OkJ v ws
  | [], v, v', h, h' => by simp only [OkJ] at h' ⊢; omega
  | (s, n) :: ws, v, v', h, h' => by
    obtain ⟨h1, h2, h3⟩ := h'
    exact ⟨h1, by omega, OkJ.mono ws (cnt_mono tc s h) h3⟩

theorem J_long {s n v : Nat} {ws : List (Nat × Nat)} (h : OkJ v ((s, n) :: ws)) :
    cnt need s v + 2 ≤ n + cnt lup s v + (J (cnt tc s v) ws).1 := by
  obtain ⟨hs, hn, hw⟩ := h
  obtain ⟨a, b, _, d⟩ := cnt_bounds hs v
  match ws, hw with
  | [], hw =>
    simp only [OkJ] at hw
    simp only [J]
    omega
  | (s2, n2) :: ws, hw =>
    obtain ⟨_, _, c, _⟩ := cnt_bounds hw.1 (cnt tc s v)
    simp only [J]
    omega

theorem J_lt : ∀ (ws : List (Nat × Nat)) (v : Nat), ∀ p ∈ (J v ws).2, p.1 < 10
  | [], _, p, hp => by cases hp
  | (s, n) :: ws, v, p, hp => by
    simp only [J, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact Nat.mod_lt _ (by decide)
    · exact J_lt ws _ p hp

theorem J_zero : ∀ (ws : List (Nat × Nat)), OkJ 0 ws → J 0 ws = (0, ws)
  | [], _ => rfl
  | (s, n) :: ws, h => by
    have hs := h.1
    have e : ∀ f, cnt f s 0 = 0 := fun f => by simp [cnt, pre]
    have h3 := h.2.2
    rw [e] at h3
    simp only [J, e, J_zero ws h3]
    simp [Nat.mod_eq_of_lt hs]

/-- One more sweep is one more visit. -/
theorem J_step : ∀ (ws : List (Nat × Nat)) (v : Nat), ws ≠ [] → OkJ (v + 1) ws →
    ∃ o, rpass (J v ws).2 = some (o, (J (v + 1) ws).2) ∧ (J (v + 1) ws).1 = (J v ws).1 + o
  | [], _, h, _ => absurd rfl h
  | (s, n) :: ws, v, _, h => by
    have hv := OkJ.mono _ (Nat.le_succ v) h
    have hl := J_long hv
    have hl' := J_long h
    refine ⟨dout ((s + v) % 10), ?_, by simp only [J, cnt_succ]⟩
    have hd : nxt ((s + v) % 10) = (s + (v + 1)) % 10 := by unfold nxt; omega
    have ht := cnt_succ tc s v
    have hnd := cnt_succ need s v
    have hlu := cnt_succ lup s v
    have hb : need ((s + v) % 10) ≤ 1 := by
      have : (s + v) % 10 < 10 := Nat.mod_lt _ (by decide)
      revert this; generalize (s + v) % 10 = d; intro hd; revert d; decide
    have hT0 : isT ((s + v) % 10) = true → lup ((s + v) % 10) = 0 := by
      have : (s + v) % 10 < 10 := Nat.mod_lt _ (by decide)
      revert this; generalize (s + v) % 10 = d; intro hd; revert d; decide
    simp only [J, rpass]
    cases hT : isT ((s + v) % 10)
    · have e : cnt tc s (v + 1) = cnt tc s v := by rw [ht]; simp [tc, hT]
      rw [e] at hl' ⊢
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_left (by omega), hd]
      simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true, true_and]
      omega
    · have e : cnt tc s (v + 1) = cnt tc s v + 1 := by rw [ht]; simp [tc, hT]
      have hw := h.2.2
      rw [e] at hw hl' ⊢
      have hne : ws ≠ [] := by
        rintro rfl
        simp only [OkJ] at hw
        omega
      obtain ⟨o, h1, h2⟩ := J_step ws (cnt tc s v) hne hw
      have h0 := hT0 hT
      simp only [↓reduceIte]
      rw [ite_eq_left (by omega), h1, hd]
      simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true, true_and]
      omega

/-- **`P` sweeps at once.** -/
theorem jump_reach (n0 : Nat) (ws : List (Nat × Nat)) (hne : ws ≠ []) (Y : Tape) : ∀ P, OkJ P ws →
    ReachGe trans (recY n0 ws Y) (recY (n0 + (J P ws).1) (J P ws).2 Y) (20 * n0 * P)
  | 0, h => by rw [J_zero ws h]; exact ReachGe.refl trans _
  | P + 1, h => by
    have ih := jump_reach n0 ws hne Y P (OkJ.mono ws (Nat.le_succ P) h)
    obtain ⟨o, h1, h2⟩ := J_step ws P hne h
    have hs := sweep_reach (n0 := n0 + (J P ws).1) (J_lt ws P) h1 Y
    rw [h2, ← Nat.add_assoc]
    refine (ih.trans trans hs).mono trans ?_
    rw [Nat.mul_succ]
    omega

/-! ## Reading the walls off runs

Each reader returns what it found and the rest of the side, with the proof that the tape is the same. -/

/-- A run of a rotation of `w` with the `j` cells in front that make it a run of `w`: `u (q u)^n = (u q)^n u`. -/
def pull (j : Nat) (s : Side) : Option (Nat × Side) :=
  match (peel j s).2 with
  | (v, n) :: r =>
    if (peel j s).1 ++ v.take (7 - j) = wL ∧ v.take (7 - j) ++ (peel j s).1 = v then
      some (n, pushCells (peel j s).1 r)
    else none
  | [] => none

theorem pull_spec {j n : Nat} {s r : Side} (h : pull j s = some (n, r)) : den s = rep n wL (den r) := by
  unfold pull at h
  have e := peel_spec j s
  split at h
  · rename_i v n' r' hr
    split at h
    · rename_i hc
      obtain ⟨h1, h2⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [e, hr, den_cons, den_pushCells, ← h1]
      conv => lhs; rw [← h2]
      exact rep_rotate _ _ _ _ (List.append_assoc _ _ _).symm _
    · cases h
  · cases h

/-- One whole copy of `w` in front. -/
def one7 (s : Side) : Option (Nat × Side) := if (peel 7 s).1 = wL then some (1, (peel 7 s).2) else none

theorem one7_spec {n : Nat} {s r : Side} (h : one7 s = some (n, r)) : den s = rep n wL (den r) := by
  unfold one7 at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [peel_spec 7 s, hc]; rfl
  · cases h

/-- Some copies of `w` in front. -/
def some7 (s : Side) : Option (Nat × Side) :=
  orL (pull 0 s) fun _ => orL (pull 1 s) fun _ => orL (pull 2 s) fun _ => orL (pull 3 s) fun _ =>
  orL (pull 4 s) fun _ => orL (pull 5 s) fun _ => orL (pull 6 s) fun _ => one7 s

theorem some7_spec {n : Nat} {s r : Side} (h : some7 s = some (n, r)) : den s = rep n wL (den r) := by
  unfold some7 at h
  rcases orL_cases h with h | h; exact pull_spec h
  rcases orL_cases h with h | h; exact pull_spec h
  rcases orL_cases h with h | h; exact pull_spec h
  rcases orL_cases h with h | h; exact pull_spec h
  rcases orL_cases h with h | h; exact pull_spec h
  rcases orL_cases h with h | h; exact pull_spec h
  rcases orL_cases h with h | h; exact pull_spec h
  exact one7_spec h

/-- All copies of `w` in front (as far as the fuel goes). -/
def takeRun : Nat → Side → Nat × Side
  | 0, s => (0, s)
  | f + 1, s =>
    match some7 s with
    | some (n, r) => (n + (takeRun f r).1, (takeRun f r).2)
    | none => (0, s)

theorem takeRun_spec : ∀ (f : Nat) (s : Side), den s = rep (takeRun f s).1 wL (den (takeRun f s).2)
  | 0, _ => rfl
  | f + 1, s => by
    unfold takeRun
    split
    · rename_i n r h
      rw [some7_spec h, rep_add, ← takeRun_spec f r]
    · rfl

/-- A wall `s' ≤ s` in front, with a run of at least `m` blocks behind it. -/
def takeWall (m : Nat) : Nat → Side → Option ((Nat × Nat) × Side)
  | 0, _ => none
  | s + 1, l =>
    if (peel (wlit s).length l).1 = wlit s then
      let q := takeRun 24 (peel (wlit s).length l).2
      if m ≤ q.1 then some ((s, q.1), q.2) else takeWall m s l
    else takeWall m s l

theorem takeWall_spec (m : Nat) : ∀ (k : Nat) {l r : Side} {p : Nat × Nat}, takeWall m k l = some (p, r) →
    den l = app (wlit p.1) (rep p.2 wL (den r))
  | 0, _, _, _, h => by cases h
  | s + 1, l, r, p, h => by
    simp only [takeWall] at h
    split at h
    · rename_i hw
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [peel_spec (wlit s).length l, hw, ← takeRun_spec]
      · exact takeWall_spec m s h
    · exact takeWall_spec m s h

/-- The walls in front, as long as their runs have at least `m` blocks. -/
def takeWalls (m : Nat) : Nat → Side → List (Nat × Nat) × Side
  | 0, l => ([], l)
  | f + 1, l =>
    match takeWall m 10 l with
    | some (p, r) => let q := takeWalls m f r; (p :: q.1, q.2)
    | none => ([], l)

theorem takeWalls_spec (m : Nat) : ∀ (f : Nat) (l : Side),
    den l = walls (takeWalls m f l).1 (den (takeWalls m f l).2)
  | 0, _ => rfl
  | f + 1, l => by
    unfold takeWalls
    split
    · rename_i p r h
      rw [takeWall_spec m 10 h, takeWalls_spec m f r]
      rfl
    · rfl

/-- The walls as runs again. -/
def putWalls : List (Nat × Nat) → Side → Side
  | [], r => r
  | (s, n) :: ws, r => pushCells (wlit s) (rconsM wL n (putWalls ws r))

theorem putWalls_spec : ∀ (ws : List (Nat × Nat)) (r : Side), den (putWalls ws r) = walls ws (den r)
  | [], _ => rfl
  | (s, n) :: ws, r => by
    simp only [putWalls, den_pushCells, den_rconsM, putWalls_spec ws r]; rfl

/-! ## The jump -/

/-- Unverified search: the most visits `v ≤ b` with at most `L` heads let through. -/
def invT (s L : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, v => if cnt tc s v ≤ L then v else invT s L f (v - 1)

/-- Unverified search: the most visits that `OkJ` allows. -/
def maxV : List (Nat × Nat) → Nat
  | [] => 0
  | (s, n) :: ws => let L := maxV ws; min ((100 * n - 900) / 22) (invT s L 60 (10 * L / 3 + 20))

def noCells : Side → Bool
  | [] => true
  | (w, _) :: s => w.all (· == false) && noCells s

theorem noCells_spec : ∀ s : Side, noCells s = true → den s = blank
  | [], _ => rfl
  | (w, n) :: s, h => by
    simp only [noCells, Bool.and_eq_true] at h
    rw [den_cons, noCells_spec s h.2]
    exact rep_allzero_blank n w h.1

/-- At a record: read the walls and make as many sweeps as `OkJ` allows. -/
def sweepJump (c : RCfg St) : Option (RCfg St × Nat) :=
  if c.st = .B ∧ noCells c.r = true ∧ (peel 6 c.l).1 = t6 then
    let a := takeRun 24 (peel 6 c.l).2
    let q := takeWalls 9 10000 a.2
    let P := maxV q.1
    if 0 < P ∧ q.1 ≠ [] ∧ OkJ P q.1 then
      let j := J P q.1
      some (⟨pushCells t6 (rconsM wL (a.1 + j.1) (putWalls j.2 q.2)), [], .B⟩, 20 * a.1 * P)
    else none
  else none

theorem sweepJump_ok : JumpOK trans sweepJump := by
  intro c c' n h
  obtain ⟨l, r, st⟩ := c
  unfold sweepJump at h
  simp only at h
  split at h
  · rename_i h1
    obtain ⟨rfl, hr, hp⟩ := h1
    split at h
    · rename_i h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hj := jump_reach (takeRun 24 (peel 6 l).2).1 _ h2.2.1 (den (takeWalls 9 10000 (takeRun 24 (peel 6 l).2).2).2)
        _ h2.2.2
      unfold RCfg.toCfg
      simp only [den_pushCells, den_rconsM, putWalls_spec, noCells_spec r hr, den_nil]
      have e : den l = app t6 (rep (takeRun 24 (peel 6 l).2).1 wL
          (walls (takeWalls 9 10000 (takeRun 24 (peel 6 l).2).2).1
            (den (takeWalls 9 10000 (takeRun 24 (peel 6 l).2).2).2))) := by
        rw [← takeWalls_spec, ← takeRun_spec, ← hp]
        exact peel_spec 6 l
      rw [e]
      exact hj
    · cases h
  · cases h

/-- At a record: one sweep, when no wall that it reaches is about to merge. -/
def oneSweep (c : RCfg St) : Option (RCfg St × Nat) :=
  if c.st = .B ∧ noCells c.r = true ∧ (peel 6 c.l).1 = t6 then
    let a := takeRun 24 (peel 6 c.l).2
    let q := takeWalls 1 10000 a.2
    if q.1.all (fun p => decide (p.1 < 10)) = true then
      match rpass q.1 with
      | some (o, ws') => some (⟨pushCells t6 (rconsM wL (a.1 + o) (putWalls ws' q.2)), [], .B⟩, 20 * a.1)
      | none => none
    else none
  else none

theorem oneSweep_ok : JumpOK trans oneSweep := by
  intro c c' n h
  obtain ⟨l, r, st⟩ := c
  unfold oneSweep at h
  simp only at h
  split at h
  · rename_i h1
    obtain ⟨rfl, hr, hp⟩ := h1
    split at h
    · rename_i h2
      split at h
      · rename_i o ws' ho
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hj := sweep_reach (n0 := (takeRun 24 (peel 6 l).2).1)
          (fun p hp => by simpa using List.all_eq_true.mp h2 p hp) ho
          (den (takeWalls 1 10000 (takeRun 24 (peel 6 l).2).2).2)
        unfold RCfg.toCfg
        simp only [den_pushCells, den_rconsM, putWalls_spec, noCells_spec r hr, den_nil]
        have e : den l = app t6 (rep (takeRun 24 (peel 6 l).2).1 wL
            (walls (takeWalls 1 10000 (takeRun 24 (peel 6 l).2).2).1
              (den (takeWalls 1 10000 (takeRun 24 (peel 6 l).2).2).2))) := by
          rw [← takeWalls_spec, ← takeRun_spec, ← hp]
          exact peel_spec 6 l
        rw [e]
        exact hj
      · cases h
    · cases h
  · cases h

/-- All rotations of `w` and of `c`: the words of the runs. -/
def words : List (List Bool) :=
  (List.range 7).map (fun i => wL.drop i ++ wL.take i) ++ (List.range 7).map (fun i => cR.drop i ++ cR.take i)

/-- A run `v^n` (`n ≥ 3`) behind `j` cells `u`, where `v = q u`: the run moved to the front, `(u q)^n u`. -/
def turn (j : Nat) (s : Side) : Option Side :=
  match (peel j s).2 with
  | (v, n + 3) :: r =>
    if v.take (v.length - j) ++ (peel j s).1 = v then
      some (((peel j s).1 ++ v.take (v.length - j), n + 3) :: pushCells (peel j s).1 r)
    else none
  | _ => none

theorem turn_spec {j : Nat} {s s' : Side} (h : turn j s = some s') : den s' = den s := by
  unfold turn at h
  have e := peel_spec j s
  split at h
  · rename_i v n r hr
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      rw [e, hr, den_cons, den_cons, den_pushCells]
      conv => rhs; rw [← hc]
      exact (rep_rotate _ _ _ _ (List.append_assoc _ _ _).symm _).symm
    · cases h
  · cases h

/-- A crossing after the run on the right of the head has been moved to it. -/
def turnR (j : Nat) (c : RCfg St) : Option (RCfg St × Nat) :=
  match turn j c.r with
  | some r => tryCross trans words ⟨c.l, r, c.st⟩
  | none => none

theorem turnR_ok (j : Nat) : JumpOK trans (turnR j) := by
  intro c c' n h
  unfold turnR at h
  split at h
  · rename_i r hr
    have := tryCross_spec trans words _ _ _ h
    unfold RCfg.toCfg at this ⊢
    rw [turn_spec hr] at this
    exact ReachGe.of_steps trans this
  · cases h

/-- A crossing after the run on the left of the head has been moved to it. -/
def turnL (j : Nat) (c : RCfg St) : Option (RCfg St × Nat) :=
  match turn j c.l with
  | some l => tryCross trans words ⟨l, c.r, c.st⟩
  | none => none

theorem turnL_ok (j : Nat) : JumpOK trans (turnL j) := by
  intro c c' n h
  unfold turnL at h
  split at h
  · rename_i l hl
    have := tryCross_spec trans words _ _ _ h
    unfold RCfg.toCfg at this ⊢
    rw [turn_spec hl] at this
    exact ReachGe.of_steps trans this
  · cases h

/-- Single steps while the state is A or E, where no crossing starts. -/
def quick : Nat → RCfg St → Option (RCfg St × Nat)
  | 0, c => some (c, 0)
  | f + 1, c =>
    if c.st = .A ∨ c.st = .E then
      match rstep trans [] c with
      | some d =>
        match quick f d with
        | some (e, n) => some (e, n + 1)
        | none => none
      | none => none
    else some (c, 0)

theorem rstep_reach {ws : List (List Bool)} {c d : RCfg St} (h : rstep trans ws c = some d) :
    ReachGe trans c.toCfg d.toCfg 1 := by
  have := rstep_spec trans ws c
  rw [h] at this
  exact ReachGe.of_steps trans (by simp [TM.steps, this])

theorem quick_ok : ∀ f : Nat, JumpOK trans (quick f)
  | 0, c, c', n, h => by
    simp only [quick, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ReachGe.refl trans _
  | f + 1, c, c', n, h => by
    unfold quick at h
    split at h
    · split at h
      · rename_i d hd
        split at h
        · rename_i e m he
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ((rstep_reach hd).trans trans (quick_ok f d _ _ he)).mono trans (by omega)
        · cases h
      · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ReachGe.refl trans _

/-- The first move of a list that applies. -/
def firstOf : List (RCfg St → Option (RCfg St × Nat)) → RCfg St → Option (RCfg St × Nat)
  | [], _ => none
  | f :: fs, c => orL (f c) fun _ => firstOf fs c

theorem firstOf_ok : ∀ fs : List (RCfg St → Option (RCfg St × Nat)), (∀ f ∈ fs, JumpOK trans f) →
    JumpOK trans (firstOf fs)
  | [], _, _, _, _, h => by cases h
  | f :: fs, hf, c, c', n, h => by
    rcases orL_cases h with h | h
    · exact hf f (List.mem_cons_self ..) c c' n h
    · exact firstOf_ok fs (fun g hg => hf g (List.mem_cons_of_mem _ hg)) c c' n h

/-! ## Merging runs away from the head -/

/-- Unverified choice: the first `j ≤ k` for which `turn` puts a run of `v` in front. -/
def turnTo (v : List Bool) : Nat → Side → Option Side
  | 0, _ => none
  | j + 1, s =>
    match turn (j + 1) s with
    | some ((v', n) :: r) => if v' = v then some ((v', n) :: r) else turnTo v j s
    | _ => turnTo v j s

theorem turnTo_spec (v : List Bool) : ∀ (k : Nat) {s s' : Side}, turnTo v k s = some s' → den s' = den s
  | 0, _, _, h => by cases h
  | j + 1, s, s', h => by
    unfold turnTo at h
    split at h
    · rename_i v' n r hr
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact turn_spec hr
      · exact turnTo_spec v j h
    · exact turnTo_spec v j h

/-- `v^n s`, with the copies of `v` at the start of `s` taken into the run. -/
def absorb (v : List Bool) : Nat → Nat → Side → Side
  | 0, n, s => (v, n) :: s
  | f + 1, n, s =>
    match s with
    | (v', m) :: r =>
      if v' = v then absorb v f (n + m) r
      else if (peel v.length s).1 = v then absorb v f (n + 1) (peel v.length s).2
      else match turnTo v 6 s with
        | some s' => absorb v f n s'
        | none => (v, n) :: s
    | [] => [(v, n)]

theorem absorb_spec (v : List Bool) : ∀ (f n : Nat) (s : Side), den (absorb v f n s) = rep n v (den s)
  | 0, _, _ => rfl
  | f + 1, n, s => by
    unfold absorb
    split
    · rename_i v' m r
      split
      · rename_i h
        subst h
        rw [absorb_spec v' f, rep_add]; rfl
      · split
        · rename_i h
          rw [absorb_spec v f, rep_add]
          conv => rhs; rw [peel_spec v.length ((v', m) :: r), h]
          rfl
        · split
          · rename_i s' h
            rw [absorb_spec v f, turnTo_spec v 6 h]
          · rfl
    · rfl

/-- Merge what follows the first run (looked for behind at most `k` literal cells) into it. -/
def tidy : Nat → Side → Side
  | 0, s => s
  | k + 1, s =>
    match s with
    | (v, n + 2) :: r => absorb v 40 (n + 2) r
    | (v, 1) :: r => (v, 1) :: tidy k r
    | s => s

theorem tidy_spec : ∀ (k : Nat) (s : Side), den (tidy k s) = den s
  | 0, _ => rfl
  | k + 1, s => by
    unfold tidy
    split
    · rw [absorb_spec]; rfl
    · rw [den_cons, tidy_spec k, den_cons]
    · rfl

/-- A crossing to the right that carries `j` cells. -/
def cR' (j : Nat) (c : RCfg St) : Option (RCfg St × Nat) := crossR trans words j c
/-- A crossing to the left that carries `j` cells. -/
def cL' (j : Nat) (c : RCfg St) : Option (RCfg St × Nat) := crossL trans words j c

theorem cR'_ok (j : Nat) : JumpOK trans (cR' j) := fun c c' n h => ReachGe.of_steps trans (crossR_spec trans _ j c c' n h)
theorem cL'_ok (j : Nat) : JumpOK trans (cL' j) := fun c c' n h => ReachGe.of_steps trans (crossL_spec trans _ j c c' n h)

/-- The moves that are worth trying in each state (found by counting which ones apply). -/
def movesOf : St → List (RCfg St → Option (RCfg St × Nat))
  | .B => [sweepJump, oneSweep, cR' 0, cR' 4, cR' 5, cR' 6, turnR 6, turnR 5, turnR 4, turnR 3, turnR 2, turnR 1]
  | .C => [cR' 1, cL' 2, turnL 6, turnL 4, cR' 7, turnR 4, turnR 1, turnL 2, turnL 3]
  | .D => [turnL 6]
  | .F => [cL' 3, turnL 5]
  | _ => []

theorem movesOf_ok (q : St) : ∀ f ∈ movesOf q, JumpOK trans f := by
  intro f hf
  cases q <;> simp only [movesOf, List.mem_cons, List.not_mem_nil, or_false] at hf <;>
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact sweepJump_ok | exact oneSweep_ok | exact cR'_ok _ | exact cL'_ok _ | exact turnR_ok _ | exact turnL_ok _

/-- One step, as a move. -/
def step1 (c : RCfg St) : Option (RCfg St × Nat) :=
  match rstep trans words c with
  | some d => some (d, 1)
  | none => none

theorem step1_ok : JumpOK trans step1 := by
  intro c c' n h
  unfold step1 at h
  split at h
  · rename_i d hd
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact rstep_reach hd
  · cases h

/-- The moves handed to the simulator: a few steps in the states A and E; else the first move of `movesOf` that
applies, with the runs near the head merged after it; else a step. -/
def jump (c : RCfg St) : Option (RCfg St × Nat) :=
  if c.st = .A ∨ c.st = .E then quick 16 c else
  match firstOf (movesOf c.st) c with
  | some (d, n) => some (⟨tidy 24 d.l, tidy 24 d.r, d.st⟩, n)
  | none => step1 c

theorem jump_ok : JumpOK trans jump := by
  intro c c' n h
  unfold jump at h
  split at h
  · exact quick_ok 16 c c' n h
  · split at h
    · rename_i d m hd
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := firstOf_ok _ (movesOf_ok c.st) c d m hd
      unfold RCfg.toCfg at this ⊢
      simp only [tidy_spec]
      exact this
    · exact step1_ok c c' n h

end H66058
