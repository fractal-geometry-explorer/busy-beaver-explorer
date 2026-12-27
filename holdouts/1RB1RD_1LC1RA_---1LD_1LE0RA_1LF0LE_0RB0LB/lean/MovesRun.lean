import Moves
import TM.Fin

/-!
# 1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB: the rule of `Moves.lean` as a program

The bits are taken 8 at a time, as numbers below 256, and a table gives what a move does to such a chunk. A chunk comes back to
its value after some repeats of the same row of moves (`cycle`), so the row sent on repeats too, and the first chunks need not be
followed again: `far` composes these repeats and then runs the rest. `no_halt` turns the answer into steps of the machine.
-/

namespace H44742

open TM

theorem bitRow_append (x v w) :
    bitRow x (v ++ w) = ((bitRow (bitRow x v).1 w).1, (bitRow x v).2 ++ (bitRow (bitRow x v).1 w).2) := by
  induction v generalizing x with
  | nil => rfl
  | cons q v ih => simp only [List.cons_append, bitRow, ih, List.append_assoc]

theorem row_append (c v w) :
    row c (v ++ w) = ((row (row c v).1 w).1, (row c v).2 ++ (row (row c v).1 w).2) := by
  induction c generalizing v w with
  | nil => rfl
  | cons x c ih => simp only [row, bitRow_append, ih]

/-! ## Chunks and the table -/

/-- the `k` lowest binary digits, lowest first -/
def bits : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => (n % 2 == 1) :: bits k (n / 2)

def num : List Bool → Nat
  | [] => 0
  | x :: c => x.toNat + 2 * num c

theorem bits_num (c : List Bool) : bits c.length (num c) = c := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    have h : (x.toNat + 2 * num c) / 2 = num c := by cases x <;> simp <;> omega
    simp only [List.length_cons, bits, num, h, ih, List.cons.injEq, and_true]
    cases x <;> simp <;> omega

theorem row_length (c w) : (row c w).1.length = c.length := by
  induction c generalizing w with
  | nil => rfl
  | cons x c ih => simp only [row, List.length_cons, ih]

theorem bits_length (k n) : (bits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [bits, List.length_cons, ih]

def Mv.ix : Mv → Nat | .b => 0 | .d => 1 | .e => 2
def mvs : Nat → Mv | 0 => .b | 1 => .d | _ => .e

/-- the table entry of chunk `i / 3` and move `i % 3` -/
def entry (i : Nat) : Nat × Array Mv :=
  let r := row (bits 8 (i / 3)) [mvs (i % 3)]
  (num r.1, r.2.toArray)

def table : Array (Nat × Array Mv) := (Array.range 768).map entry

def look (c : Nat) (q : Mv) : Nat × Array Mv :=
  if h : 3 * c + q.ix < table.size then table[3 * c + q.ix] else entry (3 * c + q.ix)

theorem look_eq (c q) : (bits 8 (look c q).1, (look c q).2.toList) = row (bits 8 c) [q] := by
  have e : look c q = entry (3 * c + q.ix) := by unfold look; split <;> simp [table]
  have hq : (3 * c + q.ix) / 3 = c ∧ mvs ((3 * c + q.ix) % 3) = q := by
    cases q <;> simp only [Mv.ix] <;> refine ⟨by omega, ?_⟩
    · rw [show (3 * c + 0) % 3 = 0 by omega]; rfl
    · rw [show (3 * c + 1) % 3 = 1 by omega]; rfl
    · rw [show (3 * c + 2) % 3 = 2 by omega]; rfl
  rw [e]; unfold entry; rw [hq.1, hq.2]
  have := bits_num (row (bits 8 c) [q]).1
  rw [row_length, bits_length] at this
  simp only [this]

/-- one move on a chunk, by a table `lk` -/
@[inline] def one (lk : Nat → Mv → Nat × Array Mv) (s : Nat × Array Mv) (q : Mv) : Nat × Array Mv :=
  match s with
  | (c, out) => match lk c q with
    | (c', o) => (c', o.foldl (fun a x => a.push x) out)

/-- a row of moves on a chunk, adding what it sends on to `out` -/
@[inline] def chunkBy (lk : Nat → Mv → Nat × Array Mv) (c : Nat) (out w : Array Mv) : Nat × Array Mv := w.foldl (one lk) (c, out)

def chunk (c : Nat) (out w : Array Mv) : Nat × Array Mv := chunkBy look c out w

theorem push_all (o out : Array Mv) : (o.foldl (fun a x => a.push x) out).toList = out.toList ++ o.toList := by
  rw [← Array.foldl_toList]
  generalize o.toList = l
  induction l generalizing out with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih]; simp

theorem row_nil (c) : row c [] = (c, []) := by induction c with | nil => rfl | cons x c ih => simp only [row, bitRow, ih]

theorem chunkBy_eq {lk} (h : ∀ c q, (bits 8 (lk c q).1, (lk c q).2.toList) = row (bits 8 c) [q]) (c out) (w : Array Mv) :
    bits 8 (chunkBy lk c out w).1 = (row (bits 8 c) w.toList).1 ∧
    (chunkBy lk c out w).2.toList = out.toList ++ (row (bits 8 c) w.toList).2 := by
  unfold chunkBy
  rw [← Array.foldl_toList]
  generalize w.toList = l
  induction l generalizing c out with
  | nil => simp [row_nil]
  | cons q l ih =>
    have h1 : bits 8 (one lk (c, out) q).1 = (row (bits 8 c) [q]).1 := by rw [← h]; rfl
    have h2 : (one lk (c, out) q).2.toList = out.toList ++ (row (bits 8 c) [q]).2 := by rw [← h]; exact push_all _ _
    obtain ⟨g1, g2⟩ := ih (one lk (c, out) q).1 (one lk (c, out) q).2
    rw [show q :: l = [q] ++ l from rfl, row_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact ⟨by rw [g1, h1], by rw [g2, h2, h1, List.append_assoc]⟩

theorem chunk_eq (c out) (w : Array Mv) : bits 8 (chunk c out w).1 = (row (bits 8 c) w.toList).1 ∧
    (chunk c out w).2.toList = out.toList ++ (row (bits 8 c) w.toList).2 := chunkBy_eq look_eq c out w

/-! ## Many repeats -/

def flat : List Nat → List Bool
  | [] => []
  | c :: cs => bits 8 c ++ flat cs

/-- one row through a list of chunks; it has to end inside -/
def pass : List Nat → Array Mv → Option (List Nat)
  | cs, w => if w.isEmpty then some cs else match cs with
    | [] => none
    | c :: cs => match chunk c #[] w with
      | (c', out) => (pass cs out).map (c' :: ·)

theorem pass_ok {cs w cs'} (h : pass cs w = some cs') (r) : Acts w.toList (flat cs ++ r) (flat cs' ++ r) := by
  induction cs generalizing w cs' with
  | nil =>
    unfold pass at h; split at h
    · rename_i e; cases h; rw [show w.toList = [] by simpa using e]; exact .nil
    · cases h
  | cons c cs ih =>
    unfold pass at h; split at h
    · rename_i e; cases h; rw [show w.toList = [] by simpa using e]; exact .nil
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ds, h, rfl⟩ := h
      obtain ⟨e1, e2⟩ := chunk_eq c #[] w
      have := ih h
      rw [e2] at this
      have := row_ok (c := bits 8 c) this
      rw [← e1] at this
      simpa only [flat, List.append_assoc] using this

/-- the same row `k` times -/
def passes : Nat → List Nat → Array Mv → Option (List Nat)
  | 0, cs, _ => some cs
  | k + 1, cs, w => match pass cs w with
    | none => none
    | some cs => passes k cs w

theorem passes_ok {k cs w cs'} (h : passes k cs w = some cs') (r) :
    Acts (rpt k w.toList) (flat cs ++ r) (flat cs' ++ r) := by
  induction k generalizing cs with
  | zero => cases h; exact .nil
  | succ k ih =>
    unfold passes at h; split at h
    · cases h
    · rename_i h1; exact (pass_ok h1 r).append (ih h)

/-- repeats `w` on the chunk until it is `c` again: how often, and the row sent on -/
def cycle (c : Nat) (w : Array Mv) : Nat → Nat → Nat → Array Mv → Option (Nat × Array Mv)
  | 0, _, _, _ => none
  | fuel + 1, i, cur, out => match chunk cur out w with
    | (cur, out) => if cur = c then some (i + 1, out) else cycle c w fuel (i + 1) cur out

theorem cycle_ok {c w fuel i cur out p o} (h : cycle c w fuel i cur out = some (p, o))
    (hi : row (bits 8 c) (rpt i w.toList) = (bits 8 cur, out.toList)) : row (bits 8 c) (rpt p w.toList) = (bits 8 c, o.toList) := by
  induction fuel generalizing i cur out with
  | zero => cases h
  | succ fuel ih =>
    unfold cycle at h
    have e : row (bits 8 c) (rpt (i + 1) w.toList) = (bits 8 (chunk cur out w).1, (chunk cur out w).2.toList) := by
      obtain ⟨e1, e2⟩ := chunk_eq cur out w
      rw [rpt_add, row_append, hi, e1, e2]; simp [rpt]
    dsimp only at h
    split at h
    · rename_i hc; cases h; rw [e, hc]
    · exact ih h e

/-- `m` chunks are followed through one cycle each, the rest is run `k` times: the number of repeats of `w` done -/
def far (k : Nat) : Nat → List Nat → Array Mv → Option Nat
  | 0, cs, w => (passes k cs w).map fun _ => k
  | _ + 1, [], _ => none
  | m + 1, c :: cs, w => match cycle c w 256 0 c #[] with
    | none => none
    | some (p, o) => (far k m cs o).map (· * p)

theorem far_ok {k m cs w N} (h : far k m cs w = some N) (r) : ∃ ys, Acts (rpt N w.toList) (flat cs ++ r) ys := by
  induction m generalizing cs w N with
  | zero =>
    simp only [far, Option.map_eq_some_iff] at h
    obtain ⟨cs', h, rfl⟩ := h
    exact ⟨_, passes_ok h r⟩
  | succ m ih =>
    cases cs with
    | nil => cases h
    | cons c cs =>
      simp only [far] at h
      split at h
      · cases h
      · rename_i p o hc
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨M, h, rfl⟩ := h
        obtain ⟨ys, g⟩ := ih h
        have hp := cycle_ok hc (by simp [rpt, row_nil])
        have : row (bits 8 c) (rpt (M * p) w.toList) = (bits 8 c, rpt M o.toList) := by
          rw [rpt_mul]
          clear h g
          induction M with
          | zero => simp only [rpt, row_nil]
          | succ M ihM => simp only [rpt, row_append, hp, ihM]
        rw [← show (row (bits 8 c) (rpt (M * p) w.toList)).2 = rpt M o.toList by rw [this]] at g
        have := row_ok g
        exact ⟨_, by simpa only [flat, List.append_assoc] using this⟩

/-! ## From blank tape -/

/-- a left tape read as bits with a 1 behind each, and what is left over -/
def pairs : List Bool → List Bool × List Bool
  | x :: true :: t => (x :: (pairs t).1, (pairs t).2)
  | t => ([], t)

theorem pairs_ok (t) : app t blank = lt (pairs t).1 (app (pairs t).2 blank) := by
  fun_induction pairs t with
  | case1 x t ih => simp only [app, lt, ih]
  | case2 => rfl

/-- the first bits of a list as chunks -/
def toChunks : Nat → List Bool → List Nat
  | 0, _ => []
  | m + 1, xs => num (xs.take 8) :: toChunks m (xs.drop 8)

/-- After `s` steps the tape is a visit with one word `0100`; from there `4 N` visits do not halt, and `T` steps have passed. -/
def check (s chunks m k T : Nat) : Bool :=
  match TM.fsteps trans s (.blank .A) with
  | some ⟨true :: l, r, .B⟩ => r.all (· == false) &&
    match (pairs l).1 with
    | false :: true :: false :: false :: xs =>
      let cs := toChunks chunks xs
      (flat cs ++ xs.drop (8 * chunks) == xs) &&
      match far k m cs four.toArray with
      | some N => T ≤ s + 40 * (N * N) + 80 * N - 40 * N
      | none => false
    | _ => false
  | _ => false

theorem app_false {r : List Bool} (h : r.all (· == false)) : app r blank = blank := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [app_cons, ih h.2, h.1, cons_false_blank]

theorem no_halt {s chunks m k T} (h : check s chunks m k T = true) : ∃ c, steps T init = some c := by
  unfold check at h
  split at h
  · rename_i l r hs
    rw [Bool.and_eq_true] at h
    obtain ⟨hr, h⟩ := h
    split at h
    · rename_i xs hx
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hf, h⟩ := h
      split at h
      · rename_i N hN
        obtain ⟨ys, g⟩ := far_ok hN (xs.drop (8 * chunks))
        rw [hf] at g
        obtain ⟨n, hn, g⟩ := periods g 1 (app (pairs l).2 blank)
        have h0 := blank_reaches trans hs
        have e : (⟨true :: l, r, .B⟩ : FCfg St).toCfg = vis (blk 1 xs) (app (pairs l).2 blank) := by
          simp only [FCfg.toCfg, vis, app_cons, app_false hr, pairs_ok l, hx, blk]
        rw [e] at h0
        have := steps_seq trans h0 g
        have hT : T ≤ s + n := by have := of_decide_eq_true h; omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hT
        rw [hd] at this
        exact steps_le trans this
      · cases h
    · cases h
  · cases h

end H44742
#print axioms H44742.no_halt
