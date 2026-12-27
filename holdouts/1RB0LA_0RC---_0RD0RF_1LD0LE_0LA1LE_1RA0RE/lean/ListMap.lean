import ListRules
import TM.MapOrbit
import TM.ListFrame

/-!
# 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE: the map on lists

The whole tape is a list of numbers: runs of 1s, each followed by a single 0 (an empty run is a 0 with a 0 next to it).
`w` lists the runs left of the head, nearest first, and `b` those to its right.  Beyond the ends of the lists every run
is empty.  The map has two kinds of state: `E w b` (state E on the 0 between the two lists) and `C x w b` (state C on
the first cell of `b`, during a sweep; the run left of it is x + 1).

`halts_iff`: the machine halts from blank tape if and only if the map stops.  `next_none_iff`: the map stops only at
C on a last single 1 with one empty run behind it and a nonempty one after that.
-/

namespace H25624

open TM

/-- The runs of a list, nearest first, each followed by one 0; then blank tape. -/
def tp : List Nat → Tape
  | [] => blank
  | x :: xs => rep x [true] (cons false (tp xs))

/-- The first run (0 past the end). -/
def hd : List Nat → Nat
  | [] => 0
  | x :: _ => x

/-- The other runs. -/
def tl (l : List Nat) : List Nat := l.drop 1

theorem tp_eq (l : List Nat) : tp l = rep (hd l) [true] (cons false (tp (tl l))) := by
  cases l with
  | nil => exact cons_false_blank.symm
  | cons x xs => rfl

/-- States of the map. -/
inductive S where
  | E (w b : List Nat)
  | C (x : Nat) (w b : List Nat)
  deriving DecidableEq, Repr

def cfg : S → Config
  | .E w b => ⟨tp w, cons false (tp b), .E⟩
  | .C x w b => ⟨cons false (rep (x + 1) [true] (cons false (tp w))), tp b, .C⟩

/-- The second run grows by 3. -/
def add3 (b : List Nat) : List Nat := (hd b + 3) :: tl b

/-- A run read during a sweep: the block `r` at the head, the rest `b`, the run `x + 1` and the list `w` on the left. -/
def sweep' (x : Nat) (w b : List Nat) : Nat → Option S
  | 0 => some (.E w ((x + hd b) :: add3 (tl b)))
  | 1 => match hd b with
    | a + 1 => some (.E ((x + 1) :: w) (a :: add3 (tl b)))
    | 0 => if hd (tl b) = 0 then some (.C 1 (0 :: (x + 1) :: w) (tl (tl b))) else none
  | 2 => some (.C 0 (0 :: (x + 1) :: w) b)
  | r + 3 => some (.C 0 ((x + 1) :: w) ((r + 1) :: b))

/-- State E: what happens is set by the first run on the left; the second run on the left is `k`, the others are `w`. -/
def ret (k : Nat) (w b : List Nat) : Nat → S
  | 0 => .C k w b
  | 1 => .E w ((k + hd b) :: add3 (tl b))
  | 2 => .E w (k :: add3 b)
  | j + 3 => .E w (k :: 3 :: (List.replicate j 0 ++ b))

/-- The map. -/
def next : S → Option S
  | .E w b => some (ret (hd (tl w)) (tl (tl w)) b (hd w))
  | .C x w b => sweep' x w (tl b) (hd b)

theorem next_E (w b : List Nat) : next (.E w b) = some (ret (hd (tl w)) (tl (tl w)) b (hd w)) := rfl

theorem next_C (x : Nat) (w b : List Nat) : next (.C x w b) = sweep' x w (tl b) (hd b) := rfl

theorem sweep_stop (x : Nat) (w b : List Nat) {a : Nat} (h : hd b = a + 1) :
    sweep' x w b 1 = some (.E ((x + 1) :: w) (a :: add3 (tl b))) := by simp only [sweep', h]

theorem sweep_edge (x : Nat) (w b : List Nat) (h : hd b = 0) (hc : hd (tl b) = 0) :
    sweep' x w b 1 = some (.C 1 (0 :: (x + 1) :: w) (tl (tl b))) := by simp [sweep', h, hc]

theorem sweep_halt (x : Nat) (w b : List Nat) {c : Nat} (h : hd b = 0) (hc : hd (tl b) = c + 1) :
    sweep' x w b 1 = none := by simp [sweep', h, hc]

/-! ## Tapes -/

theorem tp_add3 (b : List Nat) : tp (add3 b) = cons true (cons true (cons true (tp b))) := by
  rw [tp_eq b]
  show rep (hd b + 3) [true] (cons false (tp (tl b))) = _
  rfl

theorem tp_zeros (j : Nat) (b : List Nat) : tp (List.replicate j 0 ++ b) = rep j [false] (tp b) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show cons false (tp (List.replicate j 0 ++ b)) = cons false (rep j [false] (tp b))
    rw [ih]

theorem ones_add (k a : Nat) (s : Tape) : rep k [true] (cons true (rep a [true] s)) = rep (k + (a + 1)) [true] s := by
  rw [ones_cons, ones_ones]

/-- Two 0s after the first run of the left list. -/
theorem tp_two (w : List Nat) {n : Nat} (h : hd w = n) :
    tp w = rep n [true] (cons false (rep (hd (tl w)) [true] (cons false (tp (tl (tl w)))))) := by
  rw [tp_eq w, tp_eq (tl w), h]

abbrev Pl : Config → Config → Prop := Plus trans

/-! ## The lines of the map -/

theorem line_open (w b : List Nat) (h : hd w = 0) : Pl (cfg (.E w b)) (cfg (.C (hd (tl w)) (tl (tl w)) b)) := by
  refine plus_of (mOpen (rep (hd (tl w)) [true] (cons false (tp (tl (tl w))))) (tp b)) ?_ rfl
  exact cfg_eq (tp_two w h) rfl

theorem line_pop (w b : List Nat) (h : hd w = 1) :
    Pl (cfg (.E w b)) (cfg (.E (tl (tl w)) ((hd (tl w) + hd b) :: add3 (tl b)))) := by
  have e : ∀ n, hd b = n → cfg (.E w b) = ⟨cons true (cons false (rep (hd (tl w)) [true] (cons false (tp (tl (tl w)))))),
      cons false (rep n [true] (cons false (tp (tl b)))), .E⟩ := by
    intro n hn
    exact cfg_eq (tp_two w h) (cons_congr (by rw [tp_eq b, hn]))
  have f : ∀ n, tp (n :: add3 (tl b)) = rep n [true] (cons false (cons true (cons true (cons true (tp (tl b)))))) := by
    intro n; show rep n [true] (cons false (tp (add3 (tl b)))) = _; rw [tp_add3]
  match hb : hd b with
  | 0 =>
    cases hk : hd (tl w) with
    | zero =>
      refine plus_of (mPop0Z (tp (tl (tl w))) (tp (tl b))) ((e 0 hb).trans ?_) (cfg_eq rfl (cons_congr (by rw [f]; rfl)))
      rw [hk]; rfl
    | succ k =>
      refine plus_of (mPop0S k (tp (tl (tl w))) (tp (tl b))) ((e 0 hb).trans ?_) (cfg_eq rfl (cons_congr (by rw [f]; rfl)))
      rw [hk]; rfl
  | 1 =>
    refine plus_of (mPopPZ (hd (tl w)) (tp (tl (tl w))) (tp (tl b))) (e 1 hb) (cfg_eq rfl (cons_congr ?_))
    rw [f]; rfl
  | a + 2 =>
    refine plus_of (mPopPS a (hd (tl w)) (tp (tl (tl w))) (tp (tl b))) (e (a + 2) hb) (cfg_eq rfl (cons_congr ?_))
    rw [f, ones_add]; rfl

theorem line_split (w b : List Nat) (h : hd w = 2) :
    Pl (cfg (.E w b)) (cfg (.E (tl (tl w)) (hd (tl w) :: add3 b))) := by
  have f : ∀ n, tp (n :: add3 b) = rep n [true] (cons false (cons true (cons true (cons true (tp b))))) := by
    intro n; show rep n [true] (cons false (tp (add3 b))) = _; rw [tp_add3]
  cases hk : hd (tl w) with
  | zero =>
    refine plus_of (mSplitZ (tp (tl (tl w))) (tp b)) (cfg_eq ?_ rfl) (cfg_eq rfl (cons_congr (by rw [f]; rfl)))
    rw [tp_two w h, hk]; rfl
  | succ k =>
    refine plus_of (mSplitS k (tp (tl (tl w))) (tp b)) (cfg_eq ?_ rfl) (cfg_eq rfl (cons_congr (by rw [f]; rfl)))
    rw [tp_two w h, hk]; rfl

theorem line_split3 (j : Nat) (w b : List Nat) (h : hd w = j + 3) :
    Pl (cfg (.E w b)) (cfg (.E (tl (tl w)) (hd (tl w) :: 3 :: (List.replicate j 0 ++ b)))) := by
  have f : ∀ n, tp (n :: 3 :: (List.replicate j 0 ++ b)) =
      rep n [true] (cons false (cons true (cons true (cons true (cons false (rep j [false] (tp b))))))) := by
    intro n
    show rep n [true] (cons false (cons true (cons true (cons true (cons false (tp (List.replicate j 0 ++ b))))))) = _
    rw [tp_zeros]
  have g : ∀ (i : Nat) (X : Tape), rep (i + 1 + 3) [true] X = cons true (rep i [true] (cons true (cons true (cons true X)))) := by
    intro i X; rw [ones_snoc, ones_snoc, ones_snoc]; rfl
  cases hk : hd (tl w) with
  | zero =>
    cases j with
    | zero =>
      refine plus_of (mSplit3ZZ (tp (tl (tl w))) (tp b)) (cfg_eq ?_ rfl) (cfg_eq rfl (cons_congr (by rw [f]; rfl)))
      rw [tp_two w h, hk]; rfl
    | succ i =>
      refine plus_of (mSplit3ZS i (tp (tl (tl w))) (tp b)) (cfg_eq ?_ rfl) (cfg_eq rfl (cons_congr ?_))
      · rw [tp_two w h, hk, g]; rfl
      · rw [f, ← rep_near1]; rfl
  | succ k =>
    cases j with
    | zero =>
      refine plus_of (mSplit3SZ k (tp (tl (tl w))) (tp b)) (cfg_eq ?_ rfl) (cfg_eq rfl (cons_congr (by rw [f]; rfl)))
      rw [tp_two w h, hk]; rfl
    | succ i =>
      refine plus_of (mSplit3SS i k (tp (tl (tl w))) (tp b)) (cfg_eq ?_ rfl) (cfg_eq rfl (cons_congr ?_))
      · rw [tp_two w h, hk, g]; rfl
      · rw [f, ← rep_near1]; rfl

/-- The tape right of C when the block at the head is r. -/
theorem right_is (b : List Nat) {r : Nat} (h : hd b = r) : tp b = rep r [true] (cons false (tp (tl b))) := by
  rw [tp_eq b, h]

theorem line_merge (x : Nat) (w b : List Nat) (h : hd b = 0) :
    Pl (cfg (.C x w b)) (cfg (.E w ((x + hd (tl b)) :: add3 (tl (tl b))))) := by
  have e : ∀ n, hd (tl b) = n → tp b = cons false (rep n [true] (cons false (tp (tl (tl b))))) := by
    intro n hn; rw [right_is b h, right_is (tl b) hn]; rfl
  have f : ∀ n, tp (n :: add3 (tl (tl b))) =
      rep n [true] (cons false (cons true (cons true (cons true (tp (tl (tl b))))))) := by
    intro n; show rep n [true] (cons false (tp (add3 (tl (tl b))))) = _; rw [tp_add3]
  match hb : hd (tl b) with
  | 0 =>
    cases x with
    | zero => exact plus_of (mMerge0Z (tp w) (tp (tl (tl b)))) (cfg_eq rfl (e 0 hb)) (cfg_eq rfl (cons_congr (by rw [f]; rfl)))
    | succ x => exact plus_of (mMerge0S x (tp w) (tp (tl (tl b)))) (cfg_eq rfl (e 0 hb)) (cfg_eq rfl (cons_congr (by rw [f]; rfl)))
  | 1 =>
    refine plus_of (mMergePZ x (tp w) (tp (tl (tl b)))) (cfg_eq rfl (e 1 hb)) (cfg_eq rfl (cons_congr ?_))
    rw [f]; rfl
  | a + 2 =>
    refine plus_of (mMergePS a x (tp w) (tp (tl (tl b)))) (cfg_eq rfl (e (a + 2) hb)) (cfg_eq rfl (cons_congr ?_))
    rw [f, ones_add]; rfl

theorem line_stop (x a : Nat) (w b : List Nat) (h : hd b = 1) (hb : hd (tl b) = a + 1) :
    Pl (cfg (.C x w b)) (cfg (.E ((x + 1) :: w) (a :: add3 (tl (tl b))))) := by
  have e : tp b = cons true (cons false (rep (a + 1) [true] (cons false (tp (tl (tl b)))))) := by
    rw [right_is b h, right_is (tl b) hb]; rfl
  have f : ∀ n, tp (n :: add3 (tl (tl b))) =
      rep n [true] (cons false (cons true (cons true (cons true (tp (tl (tl b))))))) := by
    intro n; show rep n [true] (cons false (tp (add3 (tl (tl b))))) = _; rw [tp_add3]
  match a, e with
  | 0, e => exact plus_of (mStop1 (rep x [true] (cons false (tp w))) (tp (tl (tl b)))) (cfg_eq rfl e) (cfg_eq rfl (cons_congr (by rw [f]; rfl)))
  | 1, e => exact plus_of (mStop2 (rep x [true] (cons false (tp w))) (tp (tl (tl b)))) (cfg_eq rfl e) (cfg_eq rfl (cons_congr (by rw [f]; rfl)))
  | a + 2, e => exact plus_of (mStop3 a (rep x [true] (cons false (tp w))) (tp (tl (tl b)))) (cfg_eq rfl e) (cfg_eq rfl (cons_congr (by rw [f]; rfl)))

theorem line_edge (x : Nat) (w b : List Nat) (h : hd b = 1) (hb : hd (tl b) = 0) (hc : hd (tl (tl b)) = 0) :
    Pl (cfg (.C x w b)) (cfg (.C 1 (0 :: (x + 1) :: w) (tl (tl (tl b))))) := by
  refine plus_of (mEdge (rep (x + 1) [true] (cons false (tp w))) (tp (tl (tl (tl b))))) (cfg_eq rfl ?_) rfl
  rw [right_is b h, right_is (tl b) hb, right_is (tl (tl b)) hc]; rfl

theorem line_halt (x c : Nat) (w b : List Nat) (h : hd b = 1) (hb : hd (tl b) = 0) (hc : hd (tl (tl b)) = c + 1) :
    Halts trans (cfg (.C x w b)) := by
  have e : cfg (.C x w b) = ⟨cons false (rep (x + 1) [true] (cons false (tp w))),
      cons true (cons false (cons false (cons true (rep c [true] (cons false (tp (tl (tl (tl b))))))))), .C⟩ := by
    refine cfg_eq rfl ?_
    rw [right_is b h, right_is (tl b) hb, right_is (tl (tl b)) hc]; rfl
  rw [e]
  exact ⟨3, _, rfl, rfl⟩

theorem line_cross (x : Nat) (w b : List Nat) (h : hd b = 2) :
    Pl (cfg (.C x w b)) (cfg (.C 0 (0 :: (x + 1) :: w) (tl b))) :=
  plus_of (mCross (rep (x + 1) [true] (cons false (tp w))) (tp (tl b))) (cfg_eq rfl (right_is b h)) rfl

theorem line_pair (x r : Nat) (w b : List Nat) (h : hd b = r + 3) :
    Pl (cfg (.C x w b)) (cfg (.C 0 ((x + 1) :: w) ((r + 1) :: tl b))) :=
  plus_of (mPair (rep (x + 1) [true] (cons false (tp w))) (rep r [true] (cons false (tp (tl b)))))
    (cfg_eq rfl (right_is b h)) rfl

/-- Every state lands where `next` says, or halts where `next` stops. -/
theorem lands (s : S) : Lands trans (fun s c => c = cfg s) (cfg s) (next s) := by
  cases s with
  | E w b =>
    rw [next_E]
    match h : hd w with
    | 0 => exact ⟨_, line_open w b h, rfl⟩
    | 1 => exact ⟨_, line_pop w b h, rfl⟩
    | 2 => exact ⟨_, line_split w b h, rfl⟩
    | j + 3 => exact ⟨_, line_split3 j w b h, rfl⟩
  | C x w b =>
    rw [next_C]
    cases h : hd b with
    | zero => exact ⟨_, line_merge x w b h, rfl⟩
    | succ r => cases r with
      | zero =>
        cases hb : hd (tl b) with
        | succ a => rw [sweep_stop x w (tl b) hb]; exact ⟨_, line_stop x a w b h hb, rfl⟩
        | zero =>
          cases hc : hd (tl (tl b)) with
          | zero => rw [sweep_edge x w (tl b) hb hc]; exact ⟨_, line_edge x w b h hb hc, rfl⟩
          | succ c => rw [sweep_halt x w (tl b) hb hc]; exact line_halt x c w b h hb hc
      | succ r => cases r with
        | zero => exact ⟨_, line_cross x w b h, rfl⟩
        | succ r => exact ⟨_, line_pair x r w b h, rfl⟩

theorem start33 : steps 33 init = some (cfg (.E [] [3, 3])) := by
  have h : (match fsteps 33 (FCfg.blank .A) with
      | some c => decide (stripF c.l = []) && decide (stripF c.r = [false, true, true, true, false, true, true, true]) &&
          decide (c.st = .E)
      | none => false) = true := by decide +kernel
  split at h
  · rename_i c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hr⟩, hq⟩ := h
    refine (blank_reaches trans hc).trans (congrArg some ?_)
    have e : (⟨app c.l blank, app c.r blank, c.st⟩ : Config) =
        ⟨blank, app [false, true, true, true, false, true, true, true] blank, .E⟩ := by
      rw [← app_stripF c.l, ← app_stripF c.r, hl, hr, hq]; rfl
    refine e.trans (cfg_eq rfl ?_)
    show _ = cons false (rep 3 [true] (cons false (rep 3 [true] (cons false blank))))
    rw [cons_false_blank]; rfl
  · cases h

/-- **The machine halts from blank tape if and only if the map stops**, started from the runs 3, 3 (step 33). -/
theorem halts_iff : HaltsFromBlank ↔ ∃ n, orbit next (.E [] [3, 3]) n = none :=
  halts_iff_orbit (Rel := fun s c => c = cfg s) ⟨33, cfg (.E [] [3, 3]), start33, rfl⟩ (fun s _ h => h ▸ lands s)

/-- The same from any state of the map. -/
theorem halts_iff_from (s : S) : Halts trans (cfg s) ↔ ∃ n, orbit next s n = none :=
  halts_iff_orbit (Rel := fun s c => c = cfg s) ⟨0, _, rfl, rfl⟩ (fun s _ h => h ▸ lands s)

/-- The map stops only here: a sweep reads a run of 1 with exactly one empty run behind it. -/
theorem next_none_iff (s : S) :
    next s = none ↔ ∃ x w c b, s = .C x w b ∧ hd b = 1 ∧ hd (tl b) = 0 ∧ hd (tl (tl b)) = c + 1 := by
  constructor
  · intro h
    cases s with
    | E w b => cases h
    | C x w b =>
      rw [next_C] at h
      cases hr : hd b with
      | zero => rw [hr] at h; cases h
      | succ r => cases r with
        | succ r => rw [hr] at h; cases r <;> cases h
        | zero =>
          rw [hr] at h
          cases hb : hd (tl b) with
          | succ a => rw [sweep_stop x w (tl b) hb] at h; cases h
          | zero =>
            cases hc : hd (tl (tl b)) with
            | zero => rw [sweep_edge x w (tl b) hb hc] at h; cases h
            | succ c => exact ⟨x, w, c, b, rfl, hr, hb, hc⟩
  · rintro ⟨x, w, c, b, rfl, h1, h2, h3⟩
    rw [next_C, h1]; exact sweep_halt x w (tl b) h2 h3

/-! ## Both other ends are possible

A halt, and a round that never ends, both happen from some tapes with full blocks.  So no proof can rest on the shape of
a round start alone. -/

/-- `n` steps of the map, for the kernel to run. -/
def go : Nat → S → Option S
  | 0, s => some s
  | n + 1, s => (next s).bind (go n)

theorem orbit_go (n : Nat) : ∀ {m : Nat} {s₀ s : S}, orbit next s₀ m = some s → orbit next s₀ (m + n) = go n s := by
  induction n with
  | zero => intro m s₀ s h; exact h
  | succ n ih =>
    intro m s₀ s h
    have h1 : orbit next s₀ (m + 1) = next s := by simp [orbit, h]
    rw [show m + (n + 1) = m + 1 + n by omega]
    cases e : next s with
    | some t => rw [ih (h1.trans e)]; simp [go, e]
    | none =>
      have : ∀ i, orbit next s₀ (m + 1 + i) = none := by
        intro i
        induction i with
        | zero => exact h1.trans e
        | succ i ihi => show (orbit next s₀ (m + 1 + i)).bind next = none; rw [ihi]; rfl
      rw [this n]; simp [go, e]

/-- Once the map has stopped it stays stopped. -/
theorem orbit_none {s₀ : S} {n : Nat} (h : orbit next s₀ n = none) (m : Nat) (hm : n ≤ m) : orbit next s₀ m = none := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction i with
  | zero => exact h
  | succ i ih => show (orbit next s₀ (n + i)).bind next = none; rw [ih (by omega)]; rfl

/-- From the runs 10, 8, 39 (a round start of 59 cells) the machine halts. -/
theorem some_tape_halts : Halts trans (cfg (.E [] [10, 8, 39])) :=
  (halts_iff_from _).2 ⟨0 + 423, (orbit_go 423 (m := 0) rfl).trans (by decide +kernel)⟩

/-- The endless round: with 1, 1 and an empty run on the left and 6, 24, 6 on the right, the map comes back to the same
right side with two more runs on the left, whatever lies further left. -/
theorem endless_step (w : List Nat) :
    go 34 (.E (0 :: 1 :: 1 :: w) [6, 24, 6]) = some (.E (0 :: 1 :: 1 :: 2 :: 1 :: w) [6, 24, 6]) := rfl

theorem endless (w : List Nat) : ¬ Halts trans (cfg (.E (0 :: 1 :: 1 :: w) [6, 24, 6])) := by
  rw [halts_iff_from]
  rintro ⟨n, hn⟩
  have h : ∀ i, ∃ v, orbit next (.E (0 :: 1 :: 1 :: w) [6, 24, 6]) (34 * i) = some (.E (0 :: 1 :: 1 :: v) [6, 24, 6]) := by
    intro i
    induction i with
    | zero => exact ⟨w, rfl⟩
    | succ i ih =>
      obtain ⟨v, hv⟩ := ih
      exact ⟨2 :: 1 :: v, (orbit_go 34 hv).trans (endless_step v)⟩
  obtain ⟨v, hv⟩ := h n
  rw [orbit_none hn (34 * n) (by omega)] at hv
  cases hv

/-- From the runs 8, 3 the machine gets into the endless round and never halts. -/
theorem some_tape_never_ends_its_round : ¬ Halts trans (cfg (.E [] [8, 3])) := by
  intro h
  obtain ⟨n, hn⟩ := (halts_iff_from _).1 h
  have h100 : orbit next (.E [] [8, 3]) (0 + 100) = some (.E [0, 1, 1] [6, 24, 6]) :=
    (orbit_go 100 (m := 0) rfl).trans (by decide +kernel)
  refine endless [] ((halts_iff_from _).2 ⟨n, ?_⟩)
  have h1 := orbit_go n h100
  rw [orbit_none hn _ (by omega)] at h1
  have h2 := orbit_go n (m := 0) (s₀ := .E [0, 1, 1] [6, 24, 6]) rfl
  rw [Nat.zero_add] at h2
  exact h2.trans h1.symm

end H25624
