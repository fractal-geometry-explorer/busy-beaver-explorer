import Table

/-!
# The jump rule in general

`Trip X Y`: one trip of the machine turns the tape `X` into `Y`, along the edges of `Table.lean`.  `trip_sound`: this is a run
of the machine.

`jump_general`: take a tape written with blocks `w^(a + x i)`, `w` one of the eleven words `W`, and suppose that `k` trips lead
from it to some tape, for **one** choice of the sizes `x`.  If every block has `a > 4 k`, then the same `k` trips are made for
**every** choice of the sizes, and the tape they lead to is again written with the same blocks: each `w^(a + x i)` has become
`v^(a' + x i)` with `v` in `W` and `a' + 4 k ≥ a`, and everything else is the same.

The words of `W` are `11110100` and its rotations, `11111111`, and `01010101`, `10101010`, which a run of 1s can turn into on
the way.  A run of `n` 1s is `11111111` taken `n / 8` times and `n % 8` single 1s.  So a jump depends on the length of a run of 1s only
modulo 8, and on the length of a block of 8-cell words not at all.

The reason is `word_check`: when a trip crosses a block of `W`, after at most 4 words the crossing sequence repeats from word to
word, until at most 4 words before the end.
-/

namespace H152108
namespace General

open TM

/-! ## The table is right -/

def seq (k : Nat) : List St := seqs.getD k []

def E (k : Nat) (b : Bool) : List (Nat × Bool) :=
  match edges.getD k ([], []) with
  | (e0, e1) => if b then e1 else e0

/-- Follow the head on one cell that holds `v`, in state `s`.  `c` is what is left of the crossing sequence at the left border,
`o` that at the right border; at the end the cell must hold `w`. -/
def chk : Nat → Bool → St → List St → List St → Bool → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, v, s, c, o, w =>
    match trans s v with
    | none => false
    | some (v', .R, s') =>
      match o with
      | s₁ :: r :: o' => decide (s₁ = s') && chk f v' r c o' w
      | _ => false
    | some (v', .L, s') =>
      match c with
      | [l] => decide (l = s') && decide (o = []) && decide (v' = w)
      | l :: r :: c' => decide (l = s') && chk f v' r c' o w
      | [] => false

/-- The tape `R` to the right of a border answers the crossing sequence `c` and becomes `R'`. -/
def Resp : Tape → List St → Tape → Prop
  | R, [], R' => R = R'
  | _, [_], _ => False
  | R, r :: l :: c, R' => ∃ R₁, (∀ L : Tape, ∃ n, steps n ⟨L, R, r⟩ = some ⟨tail L, cons (L 0) R₁, l⟩) ∧ Resp R₁ c R'

theorem chk_sound : ∀ (f : Nat) (v : Bool) (s : St) (c o : List St) (w : Bool) (R R' : Tape), chk f v s c o w = true →
    Resp R o R' → Resp (cons v R) (s :: c) (cons w R') := by
  intro f
  induction f with
  | zero => intro v s c o w R R' h; simp [chk] at h
  | succ f ih =>
    intro v s c o w R R' h hR
    unfold chk at h
    split at h
    · cases h
    · rename_i v' s' ht
      split at h
      · rename_i s₁ r o'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨R₁, h1, h2⟩ := hR
        have h3 := ih v' r c o' w R₁ R' h h2
        match c, h3 with
        | l :: c', h3 =>
          obtain ⟨R₂, h4, h5⟩ := h3
          refine ⟨R₂, fun L => ?_, h5⟩
          obtain ⟨n, hn⟩ := h1 (cons v' L)
          obtain ⟨m, hm⟩ := h4 L
          have e : steps 1 ⟨L, cons v R, s⟩ = some ⟨cons v' L, R, s₁⟩ := by
            simp [steps, TM.steps, TM.step, ht]
          exact ⟨1 + n + m, steps_seq trans (steps_seq trans e hn) hm⟩
      · cases h
    · rename_i v' s' ht
      have e : ∀ L : Tape, steps 1 ⟨L, cons v R, s⟩ = some ⟨tail L, cons (L 0) (cons v' R), s'⟩ := by
        intro L; simp [steps, TM.steps, TM.step, ht]
      split at h
      · rename_i l
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        cases hR
        exact ⟨_, fun L => ⟨1, e L⟩, rfl⟩
      · rename_i l r c'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, h⟩ := h
        exact ⟨_, fun L => ⟨1, e L⟩, ih v' r c' o w R R' h hR⟩
      · cases h

def edgeOK (k : Nat) (b : Bool) (e : Nat × Bool) : Bool :=
  match seq k with
  | [] => decide (seq e.1 = []) && decide (e.2 = b)
  | s :: c => chk 60 b s c (seq e.1) e.2

def tableOK : Bool :=
  (List.range seqs.size).all fun k => [false, true].all fun b => (E k b).all (edgeOK k b)

theorem table_ok : tableOK = true := by decide +kernel

theorem size_eq : edges.size = seqs.size := by decide +kernel

theorem E_lt {k : Nat} {b : Bool} {e : Nat × Bool} (h : e ∈ E k b) : k < seqs.size := by
  rcases Nat.lt_or_ge k seqs.size with hk | hk
  · exact hk
  · rw [← size_eq] at hk
    simp [E, Nat.not_lt.mpr hk] at h

theorem seq_zero : seq 0 = [] := by decide +kernel

theorem seq_ends : ends.map (fun p => seq p.1) = [[.E, .B], [.E, .D], [.E, .F]] := by decide +kernel

attribute [irreducible] seq E

theorem edge_sound {k : Nat} {b : Bool} {e : Nat × Bool} (h : e ∈ E k b) {R R' : Tape} (hR : Resp R (seq e.1) R') :
    Resp (cons b R) (seq k) (cons e.2 R') := by
  have hk := E_lt h
  have ht := table_ok
  simp only [tableOK, List.all_eq_true] at ht
  have h1 := ht k (List.mem_range.mpr hk) b (by cases b <;> simp) e h
  unfold edgeOK at h1
  split at h1
  · rename_i h0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rw [h1.1] at hR
    have hR : R = R' := hR
    rw [h0, h1.2, hR]
    exact Eq.refl (cons b R')
  · rename_i s c h0
    rw [h0]
    exact chk_sound 60 b s c (seq e.1) e.2 R R' h1 hR

/-! ## Paths and trips -/

/-- The table reads the word `xs` from state `c` to state `o` and writes `ys`. -/
def Path : Nat → List Bool → Nat → List Bool → Prop
  | c, [], o, ys => c = o ∧ ys = []
  | c, b :: xs, o, ys => ∃ e ∈ E c b, ∃ ys', ys = e.2 :: ys' ∧ Path e.1 xs o ys'

theorem path_sound {o : Nat} {R R' : Tape} (hR : Resp R (seq o) R') : ∀ (xs : List Bool) (c : Nat) (ys : List Bool),
    Path c xs o ys → Resp (app xs R) (seq c) (app ys R')
  | [], c, ys, h => by obtain ⟨rfl, rfl⟩ := h; exact hR
  | b :: xs, c, ys, h => by
    obtain ⟨e, he, ys', rfl, h⟩ := h
    exact edge_sound he (path_sound hR xs _ _ h)

theorem path_append {c m o : Nat} : ∀ {xs xs' ys ys' : List Bool}, Path c xs m ys → Path m xs' o ys' →
    Path c (xs ++ xs') o (ys ++ ys') := by
  intro xs
  induction xs generalizing c with
  | nil => intro xs' ys ys' h h'; obtain ⟨rfl, rfl⟩ := h; exact h'
  | cons b xs ih =>
    intro xs' ys ys' h h'
    obtain ⟨e, he, zs, rfl, h⟩ := h
    exact ⟨e, he, zs ++ ys', rfl, ih h h'⟩

theorem path_split {o : Nat} : ∀ {xs xs' : List Bool} {c : Nat} {zs : List Bool}, Path c (xs ++ xs') o zs →
    ∃ m ys ys', zs = ys ++ ys' ∧ Path c xs m ys ∧ Path m xs' o ys'
  | [], _, c, zs, h => ⟨c, [], zs, rfl, ⟨rfl, rfl⟩, h⟩
  | b :: xs, xs', c, zs, h => by
    obtain ⟨e, he, ws, rfl, h⟩ := h
    obtain ⟨m, ys, ys', rfl, h1, h2⟩ := path_split h
    exact ⟨m, e.2 :: ys, ys', rfl, ⟨e, he, ys, rfl, h1⟩, h2⟩

/-- One trip along the table: `X` with some blank cells behind it becomes `Y`. -/
def Trip (X Y : List Bool) : Prop :=
  ∃ z, ∃ p ∈ ends, ∃ ys, Path p.1 (X ++ List.replicate z false) 0 ys ∧ Y = p.2 ++ ys

theorem app_zeros (X : List Bool) (z : Nat) : app (X ++ List.replicate z false) blank = app X blank := by
  rw [← app_app]; congr 1
  induction z with
  | zero => rfl
  | succ z ih => rw [List.replicate_succ, app_cons, ih, cons_false_blank]

/-- A trip along the table is a run of the machine, from `E` on the leftmost cell to `E` on the new leftmost cell. -/
theorem trip_sound {X Y : List Bool} (h : Trip X Y) :
    ∃ n, steps n ⟨blank, app X blank, .E⟩ = some ⟨blank, app Y blank, .E⟩ := by
  obtain ⟨z, p, hp, ys, h, rfl⟩ := h
  have h0 : Resp blank (seq 0) blank := by rw [seq_zero]; rfl
  have h1 := path_sound h0 _ _ _ h
  rw [app_zeros] at h1
  have he := seq_ends
  simp only [ends, List.map_cons, List.map_nil, List.cons.injEq, and_true] at he
  simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · simp only [he.1] at h1
    obtain ⟨R₁, h2, h3⟩ := h1
    cases h3
    obtain ⟨n, hn⟩ := h2 blank
    exact ⟨n + 2, steps_seq trans hn rfl⟩
  · simp only [he.2.1] at h1
    obtain ⟨R₁, h2, h3⟩ := h1
    cases h3
    obtain ⟨n, hn⟩ := h2 blank
    exact ⟨n + 3, steps_seq trans hn rfl⟩
  · simp only [he.2.2] at h1
    obtain ⟨R₁, h2, h3⟩ := h1
    cases h3
    obtain ⟨n, hn⟩ := h2 blank
    exact ⟨n + 4, steps_seq trans hn rfl⟩

/-! ## The words of the blocks -/

def bits (s : String) : List Bool := s.toList.map (· == '1')

def W : List (List Bool) :=
  ["11110100", "11101001", "11010011", "10100111", "01001111", "10011110", "00111101", "01111010", "11111111", "01010101",
    "10101010"].map bits

/-- All ways to read a word from a state. -/
def reads : Nat → List Bool → List (Nat × List Bool)
  | c, [] => [(c, [])]
  | c, b :: xs => (E c b).flatMap fun e => (reads e.1 xs).map fun r => (r.1, e.2 :: r.2)

theorem mem_reads {o : Nat} : ∀ {xs : List Bool} {c : Nat} {ys : List Bool}, Path c xs o ys → (o, ys) ∈ reads c xs
  | [], c, ys, h => by obtain ⟨rfl, rfl⟩ := h; simp [reads]
  | b :: xs, c, ys, h => by
    obtain ⟨e, he, ys', rfl, h⟩ := h
    simp only [reads, List.mem_flatMap, List.mem_map]
    exact ⟨e, he, (o, ys'), mem_reads h, rfl⟩

/-- The longest way through the word `w` without a repeat, up to `f`. -/
def rk (w : List Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, c => ((reads c w).filter (·.1 != c)).foldl (fun m r => max m (rk w f r.1 + 1)) 0

/-- No repeat can follow. -/
def dead (w : List Bool) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, c => (reads c w).all fun r => r.1 != c && dead w f r.1

def lp (w : List Bool) (c : Nat) : List Bool := (((reads c w).filter (·.1 == c)).headD (0, [])).2

def wordOK (w : List Bool) (c : Nat) : Bool :=
  decide (rk w 7 c ≤ 4) &&
  (reads c w).all fun r =>
    if r.1 = c then decide (r.2 = lp w c) && W.contains r.2 && (reads c w).all (fun r' => r'.1 == c || dead w 7 r'.1)
    else decide (rk w 7 r.1 < rk w 7 c) && (!dead w 7 c || dead w 7 r.1)

theorem word_check : (W.all fun w => (List.range seqs.size).all (wordOK w)) = true := by decide +kernel

theorem reads_path {o : Nat} : ∀ {xs : List Bool} {c : Nat} {ys : List Bool}, (o, ys) ∈ reads c xs → Path c xs o ys
  | [], c, ys, h => by simp [reads] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | b :: xs, c, ys, h => by
    simp only [reads, List.mem_flatMap, List.mem_map] at h
    obtain ⟨e, he, ⟨r1, r2⟩, hr, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨e, he, r2, rfl, reads_path hr⟩

theorem W_ne {w : List Bool} (h : w ∈ W) : w ≠ [] := by
  have : (W.all fun w => decide (w ≠ [])) = true := by decide +kernel
  simpa using List.all_eq_true.mp this w h

/-- What `word_check` says about one copy of `w`. -/
theorem word_step {w : List Bool} (hw : w ∈ W) {c o : Nat} {ys : List Bool} (h : Path c w o ys) :
    rk w 7 c ≤ 4 ∧
    (o = c → ys = lp w c ∧ ys ∈ W ∧ dead w 7 c = false ∧
      ∀ o' ys', Path c w o' ys' → o' ≠ c → dead w 7 o' = true) ∧
    (o ≠ c → rk w 7 o < rk w 7 c ∧ (dead w 7 c = true → dead w 7 o = true)) := by
  have hc : c < seqs.size := by
    match w, W_ne hw, h with
    | b :: _, _, ⟨e, he, _⟩ => exact E_lt he
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp word_check w hw) c (List.mem_range.mpr hc)
  simp only [wordOK, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨h1, h2⟩ := h1
  have h3 := List.all_eq_true.mp h2 _ (mem_reads h)
  refine ⟨h1, fun e => ?_, fun e => ?_⟩
  · subst e
    simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq] at h3
    obtain ⟨⟨h4, h5⟩, h6⟩ := h3
    refine ⟨h4, by simpa using h5, ?_, fun o' ys' hp hne => ?_⟩
    · cases hd : dead w 7 o with
      | false => rfl
      | true =>
        simp only [dead] at hd
        have := List.all_eq_true.mp hd _ (mem_reads h)
        simp at this
    · have := List.all_eq_true.mp h6 _ (mem_reads hp)
      simpa [hne] using this
  · simp only [ite_eq_right e, Bool.and_eq_true, decide_eq_true_eq] at h3
    refine ⟨h3.1, fun hd => ?_⟩
    have := h3.2
    rw [hd] at this
    simpa using this

/-! ## Blocks -/

/-- `n` copies of `w`. -/
def rp : Nat → List Bool → List Bool
  | 0, _ => []
  | n + 1, w => w ++ rp n w

theorem rp_add (w : List Bool) (m : Nat) : ∀ n, rp (n + m) w = rp n w ++ rp m w
  | 0 => by simp [rp]
  | n + 1 => by rw [show n + 1 + m = (n + m) + 1 by omega, rp, rp_add w m n, rp, List.append_assoc]

theorem loop_run {q : Nat} {w v : List Bool} (h : Path q w q v) : ∀ n, Path q (rp n w) q (rp n v)
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => path_append h (loop_run h n)

/-- From a state after which nothing repeats, only a few copies can be read. -/
theorem dead_path {w : List Bool} (hw : w ∈ W) {o : Nat} : ∀ (n : Nat) (c : Nat) (zs : List Bool), dead w 7 c = true →
    Path c (rp n w) o zs → n ≤ rk w 7 c
  | 0, _, _, _, _ => Nat.zero_le _
  | n + 1, c, zs, hd, h => by
    obtain ⟨m, ys, ys', _, h1, h2⟩ := path_split h
    obtain ⟨_, ha, hb⟩ := word_step hw h1
    by_cases e : m = c
    · have := (ha e).2.2.1; rw [hd] at this; cases this
    · have h3 := dead_path hw n m ys' ((hb e).2 hd) h2
      have := (hb e).1; omega

/-- From a state that repeats: it repeats, and then at most four copies follow. -/
theorem loop_path {w v : List Bool} (hw : w ∈ W) {c o : Nat} (hl : Path c w c v) : ∀ (n : Nat) (zs : List Bool),
    Path c (rp n w) o zs → ∃ L j y, n = L + j ∧ j ≤ rk w 7 c ∧ zs = rp L v ++ y ∧ Path c (rp j w) o y
  | 0, zs, h => ⟨0, 0, zs, rfl, Nat.zero_le _, rfl, h⟩
  | n + 1, zs, h => by
    obtain ⟨m, ys, ys', rfl, h1, h2⟩ := path_split h
    have hv := (word_step hw hl).2.1 rfl
    by_cases e : m = c
    · subst e
      have hy := (word_step hw h1).2.1 rfl
      obtain ⟨L, j, y, rfl, hj, rfl, h3⟩ := loop_path hw hl n ys' h2
      refine ⟨L + 1, j, y, by omega, hj, ?_, h3⟩
      rw [hy.1, ← hv.1, rp, List.append_assoc]
    · have hd := hv.2.2.2 m ys h1 e
      have h3 := dead_path hw n m ys' hd h2
      have h4 := ((word_step hw h1).2.2 e).1
      exact ⟨0, n + 1, ys ++ ys', by omega, by omega, rfl, h⟩

/-- Reading a block: at most four copies in all before and after a stretch in which every copy is read the same way. -/
theorem block_path {w : List Bool} (hw : w ∈ W) {o : Nat} : ∀ (n c : Nat) (zs : List Bool), Path c (rp n w) o zs →
    ∃ i L j q x y v, n = i + L + j ∧ i + j ≤ rk w 7 c ∧ zs = x ++ (rp L v ++ y) ∧ Path c (rp i w) q x ∧
      Path q (rp j w) o y ∧ (0 < L → Path q w q v ∧ v ∈ W)
  | 0, c, zs, h => ⟨0, 0, 0, c, [], zs, [], rfl, Nat.zero_le _, rfl, ⟨rfl, rfl⟩, h, by omega⟩
  | n + 1, c, zs, h => by
    obtain ⟨m, ys, ys', rfl, h1, h2⟩ := path_split h
    by_cases e : m = c
    · subst e
      obtain ⟨L, j, y, hn, hj, hz, h3⟩ := loop_path hw h1 (n + 1) _ h
      exact ⟨0, L, j, m, [], y, ys, by omega, by omega, hz, ⟨rfl, rfl⟩, h3, fun _ => ⟨h1, ((word_step hw h1).2.1 rfl).2.1⟩⟩
    · obtain ⟨i, L, j, q, x, y, v, rfl, hij, rfl, h3, h4, h5⟩ := block_path hw n m ys' h2
      have h6 := ((word_step hw h1).2.2 e).1
      exact ⟨i + 1, L, j, q, ys ++ x, y, v, by omega, by omega, by simp, path_append h1 h3, h4, h5⟩

theorem rk_le {w : List Bool} (hw : w ∈ W) {c o n : Nat} {zs : List Bool} (h : Path c (rp (n + 1) w) o zs) :
    rk w 7 c ≤ 4 := by
  obtain ⟨m, ys, ys', _, h1, _⟩ := path_split h
  exact (word_step hw h1).1

/-! ## Tapes with blocks of open sizes -/

inductive Sh where
  | lit (u : List Bool)
  | blk (w : List Bool) (a i : Nat)

/-- The tape, when block number `i` has `x i` words more than its base `a`. -/
def cells (x : Nat → Nat) : List Sh → List Bool
  | [] => []
  | .lit u :: S => u ++ cells x S
  | .blk w a i :: S => rp (a + x i) w ++ cells x S

theorem cells_append (x : Nat → Nat) (T : List Sh) : ∀ S, cells x (S ++ T) = cells x S ++ cells x T
  | [] => rfl
  | .lit u :: S => by simp [cells, cells_append x T S]
  | .blk w a i :: S => by simp [cells, cells_append x T S]

/-- The blocks alone. -/
def blocks : List Sh → List (List Bool × Nat × Nat)
  | [] => []
  | .lit _ :: S => blocks S
  | .blk w a i :: S => (w, a, i) :: blocks S

theorem blocks_append (T : List Sh) : ∀ S, blocks (S ++ T) = blocks S ++ blocks T
  | [] => rfl
  | .lit u :: S => by simp [blocks, blocks_append T S]
  | .blk w a i :: S => by simp [blocks, blocks_append T S]

/-- Every block has a word of `W` and a base above `m`. -/
def Big (m : Nat) (S : List Sh) : Prop := ∀ p ∈ blocks S, p.1 ∈ W ∧ m < p.2.1

/-- The same blocks in the same order, with new words of `W`, and at most `d` words less in the base. -/
def Same (d : Nat) : List (List Bool × Nat × Nat) → List (List Bool × Nat × Nat) → Prop
  | [], [] => True
  | (_, a, i) :: S, (v, a', i') :: T => v ∈ W ∧ i' = i ∧ a' ≤ a ∧ a ≤ a' + d ∧ Same d S T
  | _, _ => False

theorem Same.trans {d d' : Nat} : ∀ {S T U : List (List Bool × Nat × Nat)}, Same d S T → Same d' T U → Same (d + d') S U
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨_, h2, h3, h4, h5⟩, ⟨g1, g2, g3, g4, g5⟩ =>
    ⟨g1, g2.trans h2, Nat.le_trans g3 h3, by omega, h5.trans g5⟩

theorem Same.big {m d : Nat} : ∀ {S T : List (List Bool × Nat × Nat)}, Same d S T → (∀ p ∈ S, p.1 ∈ W ∧ m + d < p.2.1) →
    ∀ p ∈ T, p.1 ∈ W ∧ m < p.2.1
  | [], [], _, _ => by simp
  | (w, a, i) :: S, (v, a', i') :: T, ⟨h1, _, _, h4, h5⟩, h => by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · have := (h _ (List.mem_cons_self ..)).2
      exact ⟨h1, by simp only at this ⊢; omega⟩
    · exact h5.big (fun q hq => h q (List.mem_cons_of_mem _ hq)) p hp

/-- One reading of a tape with long blocks, for one choice of the sizes, gives the reading for every choice. -/
theorem shape_path (x₀ : Nat → Nat) {o : Nat} : ∀ (S : List Sh) (c : Nat) (zs : List Bool), Big 4 S →
    Path c (cells x₀ S) o zs →
    ∃ T, zs = cells x₀ T ∧ Same 4 (blocks S) (blocks T) ∧ ∀ x, Path c (cells x S) o (cells x T)
  | [], c, zs, _, h => by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, trivial, fun _ => ⟨rfl, rfl⟩⟩
  | .lit u :: S, c, zs, hb, h => by
    obtain ⟨m, ys, ys', rfl, h1, h2⟩ := path_split h
    obtain ⟨T, rfl, h3, h4⟩ := shape_path x₀ S m ys' hb h2
    exact ⟨.lit ys :: T, rfl, h3, fun x => path_append h1 (h4 x)⟩
  | .blk w a i :: S, c, zs, hb, h => by
    obtain ⟨m, ys, ys', rfl, h1, h2⟩ := path_split h
    obtain ⟨T, rfl, h3, h4⟩ := shape_path x₀ S m ys' (fun p hp => hb p (List.mem_cons_of_mem _ hp)) h2
    obtain ⟨hw, ha⟩ := hb _ (List.mem_cons_self ..)
    simp only at hw ha
    have hr : rk w 7 c ≤ 4 := by
      rw [show a + x₀ i = (a + x₀ i - 1) + 1 by omega] at h1
      exact rk_le hw h1
    obtain ⟨k, L, j, q, u, y, v, hn, hk, rfl, h5, h6, h7⟩ := block_path hw _ c ys h1
    obtain ⟨h7, h8⟩ := h7 (by omega)
    refine ⟨.lit u :: .blk v (a - k - j) i :: .lit y :: T, ?_, ⟨h8, rfl, by omega, by omega, h3⟩, fun x => ?_⟩
    · simp only [cells]
      rw [show a - k - j + x₀ i = L by omega]; simp
    · have h9 := path_append h5 (path_append (loop_run h7 (a - k - j + x i)) h6)
      rw [← rp_add, ← rp_add, show k + (a - k - j + x i + j) = a + x i by omega] at h9
      have := path_append h9 (h4 x)
      simpa [cells] using this

/-! ## The theorem -/

/-- `k` trips along the table. -/
def Trips : Nat → List Bool → List Bool → Prop
  | 0, X, Y => X = Y
  | k + 1, X, Y => ∃ Z, Trip X Z ∧ Trips k Z Y

theorem trips_run : ∀ {k : Nat} {X Y : List Bool}, Trips k X Y →
    ∃ n, steps n ⟨blank, app X blank, .E⟩ = some ⟨blank, app Y blank, .E⟩
  | 0, _, _, rfl => ⟨0, rfl⟩
  | k + 1, X, Y, ⟨Z, h, h'⟩ => by
    obtain ⟨m, hm⟩ := trip_sound h
    obtain ⟨n, hn⟩ := trips_run h'
    exact ⟨m + n, steps_seq trans hm hn⟩

theorem trip_general (x₀ : Nat → Nat) (S : List Sh) (Y : List Bool) (hb : Big 4 S) (h : Trip (cells x₀ S) Y) :
    ∃ T, Y = cells x₀ T ∧ Same 4 (blocks S) (blocks T) ∧ ∀ x, Trip (cells x S) (cells x T) := by
  obtain ⟨z, p, hp, ys, h, rfl⟩ := h
  have e : ∀ x, cells x (S ++ [.lit (List.replicate z false)]) = cells x S ++ List.replicate z false := by
    intro x; simp [cells_append, cells]
  have eb : blocks (S ++ [.lit (List.replicate z false)]) = blocks S := by simp [blocks_append, blocks]
  rw [← e] at h
  obtain ⟨T, rfl, h1, h2⟩ := shape_path x₀ _ _ _ (by unfold Big; rw [eb]; exact hb) h
  rw [eb] at h1
  refine ⟨.lit p.2 :: T, rfl, h1, fun x => ⟨z, p, hp, _, ?_, rfl⟩⟩
  rw [← e]; exact h2 x

/-- **The jump rule.**  If `k` trips lead from a tape with blocks to some tape for one choice `x₀` of the sizes, and every block
has a base above `4 k`, then for every choice `x` of the sizes `k` trips lead to the same tape with the sizes changed in the
same way. -/
theorem jump_general (x₀ : Nat → Nat) : ∀ (k : Nat) (S : List Sh) (Y : List Bool), Big (4 * k) S →
    Trips k (cells x₀ S) Y →
    ∃ T, Y = cells x₀ T ∧ Same (4 * k) (blocks S) (blocks T) ∧ ∀ x, Trips k (cells x S) (cells x T)
  | 0, S, Y, hb, h => by
    refine ⟨S, h.symm, ?_, fun _ => rfl⟩
    have : ∀ L : List (List Bool × Nat × Nat), (∀ p ∈ L, p.1 ∈ W) → Same (4 * 0) L L := by
      intro L
      induction L with
      | nil => intro _; trivial
      | cons p L ih =>
        intro h
        exact ⟨h p (List.mem_cons_self ..), rfl, Nat.le_refl _, by omega, ih fun q hq => h q (List.mem_cons_of_mem _ hq)⟩
    exact this _ fun p hp => (hb p hp).1
  | k + 1, S, Y, hb, ⟨Z, h, h'⟩ => by
    obtain ⟨T, rfl, h1, h2⟩ := trip_general x₀ S Z (fun p hp => ⟨(hb p hp).1, by have := (hb p hp).2; omega⟩) h
    have hb' : Big (4 * k) T := h1.big fun p hp => ⟨(hb p hp).1, by have := (hb p hp).2; omega⟩
    obtain ⟨U, rfl, h3, h4⟩ := jump_general x₀ k T Y hb' h'
    refine ⟨U, rfl, ?_, fun x => ⟨_, h2 x, h4 x⟩⟩
    have := h1.trans h3
    rw [show 4 + 4 * k = 4 * (k + 1) by omega] at this
    exact this

/-- The same for the machine. -/
theorem jump_run (x₀ : Nat → Nat) (k : Nat) (S : List Sh) (Y : List Bool) (hb : Big (4 * k) S)
    (h : Trips k (cells x₀ S) Y) :
    ∃ T, Y = cells x₀ T ∧ Same (4 * k) (blocks S) (blocks T) ∧
      ∀ x, ∃ n, steps n ⟨blank, app (cells x S) blank, .E⟩ = some ⟨blank, app (cells x T) blank, .E⟩ := by
  obtain ⟨T, h1, h2, h3⟩ := jump_general x₀ k S Y hb h
  exact ⟨T, h1, h2, fun x => trips_run (h3 x)⟩

theorem ones_rp (n : Nat) : List.replicate n true = rp (n / 8) (bits "11111111") ++ List.replicate (n % 8) true := by
  have h : ∀ q r : Nat, List.replicate (8 * q + r) true = rp q (bits "11111111") ++ List.replicate r true := by
    intro q
    induction q with
    | zero => intro r; simp [rp]
    | succ q ih =>
      intro r
      rw [show 8 * (q + 1) + r = (8 * q + r) + 8 by omega, rp, List.append_assoc, ← ih r]
      rfl
  have := h (n / 8) (n % 8)
  rwa [Nat.div_add_mod] at this

/-- **Runs of 1s matter modulo 8.**  If `k` trips lead from `A 1^n B` to `Y`, with `n / 8 > 4 k`, then there are `A'`, `B'`, a word
`v` of `W` and a number `d ≤ 4 k` such that for every `m` with `m / 8 > 4 k` and the same remainder mod 8, `k` trips lead from
`A 1^m B` to `A' v^(m / 8 - d) B'`; and `Y` is that tape for `m = n`. -/
theorem ones_mod_eight (k n : Nat) (A B Y : List Bool) (hn : 4 * k < n / 8)
    (h : Trips k (A ++ List.replicate n true ++ B) Y) :
    ∃ A' B' v d, v ∈ W ∧ d ≤ 4 * k ∧ Y = A' ++ rp (n / 8 - d) v ++ B' ∧
      ∀ m, 4 * k < m / 8 → m % 8 = n % 8 →
        Trips k (A ++ List.replicate m true ++ B) (A' ++ rp (m / 8 - d) v ++ B') := by
  let S : List Sh := [.lit A, .blk (bits "11111111") (4 * k + 1) 0, .lit (List.replicate (n % 8) true ++ B)]
  have e : ∀ m, 4 * k < m / 8 → m % 8 = n % 8 →
      A ++ List.replicate m true ++ B = cells (fun _ => m / 8 - (4 * k + 1)) S := by
    intro m h1 h2
    simp only [S, cells]
    rw [show 4 * k + 1 + (m / 8 - (4 * k + 1)) = m / 8 by omega, ones_rp m, h2]; simp
  rw [e n hn rfl] at h
  have hW : bits "11111111" ∈ W := by decide +kernel
  obtain ⟨T, rfl, h1, h2⟩ := jump_general _ k S Y (by
    intro p hp
    simp only [S, blocks, List.mem_singleton] at hp
    subst hp; exact ⟨hW, by simp⟩) h
  -- a tape with one block
  have one : ∀ (T : List Sh) (v : List Bool) (a : Nat), blocks T = [(v, a, 0)] →
      ∃ A' B', ∀ x, cells x T = A' ++ rp (a + x 0) v ++ B' := by
    have none : ∀ T : List Sh, blocks T = [] → ∃ B', ∀ x, cells x T = B' := by
      intro T
      induction T with
      | nil => intro _; exact ⟨[], fun _ => rfl⟩
      | cons t T ih =>
        intro h
        cases t with
        | lit u => obtain ⟨B', h'⟩ := ih h; exact ⟨u ++ B', fun x => by simp [cells, h' x]⟩
        | blk w a i => cases h
    intro T v a
    induction T with
    | nil => intro h; cases h
    | cons t T ih =>
      intro h
      cases t with
      | lit u => obtain ⟨A', B', h'⟩ := ih h; exact ⟨u ++ A', B', fun x => by simp [cells, h' x]⟩
      | blk w b i =>
        simp only [blocks, List.cons.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl, rfl⟩, h⟩ := h
        obtain ⟨B', h'⟩ := none T h
        exact ⟨[], B', fun x => by simp [cells, h' x]⟩
  simp only [S, blocks] at h1
  match hT : blocks T, h1 with
  | [(v, a, i)], h1 =>
    obtain ⟨hv, rfl, ha, ha', _⟩ := h1
    obtain ⟨A', B', h3⟩ := one T v a hT
    refine ⟨A', B', v, 4 * k + 1 - a, hv, by omega, ?_, fun m h4 h5 => ?_⟩
    · rw [h3, show a + (n / 8 - (4 * k + 1)) = n / 8 - (4 * k + 1 - a) by omega]
    · have := h2 fun _ => m / 8 - (4 * k + 1)
      rw [← e m h4 h5, h3, show a + (m / 8 - (4 * k + 1)) = m / 8 - (4 * k + 1 - a) by omega] at this
      exact this

#print axioms jump_general
#print axioms jump_run
#print axioms ones_mod_eight
end General
end H152108
