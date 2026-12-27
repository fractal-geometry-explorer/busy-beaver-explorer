import BitModel

/-!
# 1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA: the word map, 16 bits at a time

`next` (BitModel.lean) rewrites a word bit by bit.  Here the word is kept as a list of 16-bit numbers (the irregular
zone), then `n` copies of one number `w` (the periodic block), then fewer than 16 bits.  One pass looks up each number
of the zone in a table; as soon as the automaton leaves `w` in the state it entered in, it does so for every further
copy, and the block is done in one move (`peel`).

* `stepF_sound`: a step of the fast program is a step of `next` on the word it stands for.
* `lap_steps`: a round trip that ends with the word `v` takes at least `2 |v|` steps (the way back alone), and `v` is
  at least two bits longer than the word before.
* `far`: if the fast program makes `L` passes, the machine runs at least `2 L ^ 2` steps from blank tape without a halt.

The table is checked entry by entry with `native_decide` (`table_ok`).
-/

namespace H98995

open TM

/-! ## The automaton on a piece of the word -/

/-- The next state. -/
def nx : MS → Bool → MS
  | .X, false => .P
  | .X, true => .X
  | .P, false => .X
  | .P, true => .Y
  | .Y, false => .X
  | .Y, true => .Q
  | .Q, _ => .Y

/-- The bit written. -/
def wb : MS → Bool → Bool
  | .X, b => !b
  | .P, b => !b
  | .Y, b => b
  | .Q, b => b

def runS : MS → List Bool → MS
  | s, [] => s
  | s, b :: l => runS (nx s b) l

def runO : MS → List Bool → List Bool
  | _, [] => []
  | s, b :: l => wb s b :: runO (nx s b) l

theorem res_cons (s : MS) (b : Bool) (u : List Bool) :
    res s (b :: u) = (res (nx s b) u).map ([wb s b] ++ ·) := by
  cases s <;> cases b <;> rfl

theorem res_append (a : List Bool) : ∀ (s : MS) (u : List Bool),
    res s (a ++ u) = (res (runS s a) u).map (runO s a ++ ·) := by
  induction a with
  | nil => intro s u; simp [runS, runO]
  | cons b a ih =>
    intro s u
    rw [List.cons_append, res_cons, ih]
    cases h : res (runS (nx s b) a) u <;> simp [runS, runO, h]

theorem runS_append (a b : List Bool) (s : MS) : runS s (a ++ b) = runS (runS s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons x a ih => exact ih _

theorem runO_append (a b : List Bool) (s : MS) : runO s (a ++ b) = runO s a ++ runO (runS s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons x a ih => simp [runO, runS, ih]

theorem runO_length (a : List Bool) (s : MS) : (runO s a).length = a.length := by
  induction a generalizing s with
  | nil => rfl
  | cons x a ih => simp [runO, ih]

/-! ## The table -/

/-- The 16 bits of a number, lowest first. -/
def bits (n : Nat) : List Bool := (List.range 16).map n.testBit

/-- The number with these bits. -/
def num : List Bool → Nat
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * num l

def dec : Nat → MS
  | 0 => .X
  | 1 => .P
  | 2 => .Y
  | _ => .Q

def cod : MS → Nat
  | .X => 0
  | .P => 1
  | .Y => 2
  | .Q => 3

/-- Entry `4 n + state`: four times the number written, plus the state at the end. -/
def table : Array Nat := Array.ofFn (n := 262144) fun i =>
  4 * num (runO (dec (i.val % 4)) (bits (i.val / 4))) + cod (runS (dec (i.val % 4)) (bits (i.val / 4)))

/-- The entry for state `c` and number `w` (0 outside the table). -/
@[inline] def look (c w : Nat) : Nat := table.getD (4 * w + c) 0

/-- The entry `i` says what the automaton does. -/
def entryOk (i : Nat) : Bool :=
  let e := table.getD i 0
  bits (e / 4) == runO (dec (i % 4)) (bits (i / 4)) && e % 4 == cod (runS (dec (i % 4)) (bits (i / 4))) &&
    decide (e / 4 < 65536)

theorem table_ok : ∀ i, i < 262144 → entryOk i = true := by
  have h : (List.range 262144).all entryOk = true := by native_decide
  intro i hi
  exact List.all_eq_true.1 h i (List.mem_range.2 hi)

theorem dec_cod (s : MS) : dec (cod s) = s := by cases s <;> rfl

theorem look_ok {c w : Nat} (hc : c < 4) (hw : w < 65536) :
    bits (look c w / 4) = runO (dec c) (bits w) ∧ dec (look c w % 4) = runS (dec c) (bits w) ∧
      look c w / 4 < 65536 := by
  have h := table_ok (4 * w + c) (by omega)
  have e1 : (4 * w + c) % 4 = c := by omega
  have e2 : (4 * w + c) / 4 = w := by omega
  simp only [entryOk, e1, e2, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, by rw [show look c w = table.getD (4 * w + c) 0 from rfl, h.1.2, dec_cod], h.2⟩

/-! ## Words as lists of numbers -/

/-- The word of a list of numbers. -/
def flat (z : List Nat) : List Bool := z.flatMap bits

theorem flat_append (a b : List Nat) : flat (a ++ b) = flat a ++ flat b := by simp [flat]

def Small (z : List Nat) : Prop := ∀ x ∈ z, x < 65536

/-- The pass over the zone: the numbers written, last one first, and the state. -/
def pas : List Nat → Nat → List Nat → List Nat × Nat
  | [], c, acc => (acc, c)
  | w :: z, c, acc => let e := look c w; pas z (e % 4) (e / 4 :: acc)

theorem pas_ok : ∀ (z : List Nat) (c : Nat) (acc : List Nat), c < 4 → Small z → Small acc →
    flat (pas z c acc).1.reverse = flat acc.reverse ++ runO (dec c) (flat z) ∧
    dec (pas z c acc).2 = runS (dec c) (flat z) ∧ (pas z c acc).2 < 4 ∧ Small (pas z c acc).1 := by
  intro z
  induction z with
  | nil => intro c acc hc _ ha; exact ⟨by simp [pas, flat, runO], rfl, hc, ha⟩
  | cons w z ih =>
    intro c acc hc hz ha
    obtain ⟨h1, h2, h3⟩ := look_ok hc (hz w (by simp))
    obtain ⟨i1, i2, i3, i4⟩ := ih (look c w % 4) (look c w / 4 :: acc) (by omega)
      (fun x hx => hz x (by simp [hx]))
      (fun x hx => by
        rcases List.mem_cons.1 hx with e | e
        · omega
        · exact ha x e)
    refine ⟨?_, ?_, i3, i4⟩
    · show flat (pas z (look c w % 4) (look c w / 4 :: acc)).1.reverse = _
      rw [i1, h2, List.reverse_cons, flat_append, show flat [look c w / 4] = bits (look c w / 4) by simp [flat], h1,
        show flat (w :: z) = bits w ++ flat z from rfl, runO_append, List.append_assoc]
    · show dec (pas z (look c w % 4) (look c w / 4 :: acc)).2 = _
      rw [i2, h2, show flat (w :: z) = bits w ++ flat z from rfl, runS_append]

/-- The pass over `n` copies of `w`: copies are done one by one until the state comes back to itself; the number of
copies left is returned with them. -/
def peel (w : Nat) : Nat → Nat → List Nat → List Nat × Nat × Nat
  | 0, c, acc => (acc, c, 0)
  | n + 1, c, acc =>
    let e := look c w
    if e % 4 = c then (acc, c, n + 1) else peel w n (e % 4) (e / 4 :: acc)

/-- What is left of the block is written as copies of this number. -/
theorem copies_ok {c w : Nat} (hc : c < 4) (hw : w < 65536) (he : look c w % 4 = c) (n : Nat) :
    runO (dec c) (flat (List.replicate n w)) = flat (List.replicate n (look c w / 4)) ∧
    runS (dec c) (flat (List.replicate n w)) = dec c := by
  obtain ⟨h1, h2, _⟩ := look_ok hc hw
  rw [he] at h2
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    constructor
    · rw [List.replicate_succ, show flat (w :: List.replicate n w) = bits w ++ flat (List.replicate n w) from rfl,
        runO_append, ← h2, ih.1, ← h1]; rfl
    · rw [List.replicate_succ, show flat (w :: List.replicate n w) = bits w ++ flat (List.replicate n w) from rfl,
        runS_append, ← h2, ih.2]

theorem peel_ok {w : Nat} (hw : w < 65536) : ∀ (n c : Nat) (acc : List Nat), c < 4 → Small acc →
    ∀ acc' c' m, peel w n c acc = (acc', c', m) →
    flat acc'.reverse ++ flat (List.replicate m (look c' w / 4)) =
      flat acc.reverse ++ runO (dec c) (flat (List.replicate n w)) ∧
    dec c' = runS (dec c) (flat (List.replicate n w)) ∧ c' < 4 ∧ Small acc' := by
  intro n
  induction n with
  | zero =>
    intro c acc hc ha acc' c' m h
    simp only [peel, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp [flat, runO], rfl, hc, ha⟩
  | succ n ih =>
    intro c acc hc ha acc' c' m h
    unfold peel at h
    by_cases he : look c w % 4 = c
    · simp only [he, ite_true, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨k1, k2⟩ := copies_ok hc hw he (n + 1)
      exact ⟨by rw [k1], k2.symm, hc, ha⟩
    · simp only [he, ite_false] at h
      obtain ⟨h1, h2, h3⟩ := look_ok hc hw
      obtain ⟨i1, i2, i3, i4⟩ := ih (look c w % 4) (look c w / 4 :: acc) (by omega)
        (fun x hx => by
          rcases List.mem_cons.1 hx with e | e
          · omega
          · exact ha x e) acc' c' m h
      refine ⟨?_, ?_, i3, i4⟩
      · rw [i1, h2, List.reverse_cons, flat_append, show flat [look c w / 4] = bits (look c w / 4) by simp [flat], h1,
          List.replicate_succ, show flat (w :: List.replicate n w) = bits w ++ flat (List.replicate n w) from rfl,
          runO_append, List.append_assoc]
      · rw [i2, h2, List.replicate_succ,
          show flat (w :: List.replicate n w) = bits w ++ flat (List.replicate n w) from rfl, runS_append]

/-! ## One pass of the fast program -/

/-- The word `flat z`, then `n` copies of `w`, then the bits `r`. -/
structure FS where
  z : List Nat
  w : Nat
  n : Nat
  r : List Bool

def FS.word (f : FS) : List Bool := flat f.z ++ (flat (List.replicate f.n f.w) ++ f.r)

def FS.Ok (f : FS) : Prop := Small f.z ∧ f.w < 65536

/-- The bits added at the end of the pass, with the last 0. -/
def tl : MS → Option (List Bool)
  | .P => some [true, false]
  | .Y => some [true, true, false]
  | _ => none

/-- Put the bits `r` behind a word; 16 or more of them make a new number. -/
def pack (a : List Nat) (w n : Nat) (r : List Bool) : Option FS :=
  if r.length < 16 then some ⟨a.reverse, w, n, r⟩ else
    let v := num (r.take 16)
    if bits v = r.take 16 ∧ v < 65536 then
      if n = 0 then some ⟨a.reverse, v, 1, r.drop 16⟩
      else if v = w then some ⟨a.reverse, w, n + 1, r.drop 16⟩
      else some ⟨a.reverse ++ List.replicate n w, v, 1, r.drop 16⟩
    else none

theorem flat_rep_succ (n w : Nat) : flat (List.replicate (n + 1) w) = flat (List.replicate n w) ++ bits w := by
  rw [List.replicate_succ', flat_append]; simp [flat]

theorem pack_ok {a : List Nat} {w n : Nat} {r : List Bool} {f : FS} (ha : Small a) (hw : w < 65536)
    (h : pack a w n r = some f) :
    f.word = flat a.reverse ++ (flat (List.replicate n w) ++ r) ∧ f.Ok := by
  have har : Small a.reverse := fun x hx => ha x (List.mem_reverse.1 hx)
  unfold pack at h
  split at h
  · obtain rfl := Option.some.inj h
    exact ⟨rfl, har, hw⟩
  · simp only at h
    split at h
    · rename_i hv
      have e : bits (num (r.take 16)) ++ r.drop 16 = r := by rw [hv.1]; exact List.take_append_drop 16 r
      split at h
      · rename_i hn
        obtain rfl := Option.some.inj h
        subst hn
        refine ⟨?_, har, hv.2⟩
        show flat a.reverse ++ (flat (List.replicate 1 _) ++ r.drop 16) = _
        rw [show flat (List.replicate 1 (num (r.take 16))) = bits (num (r.take 16)) by simp [flat], e]; rfl
      · split at h
        · rename_i hvw
          obtain rfl := Option.some.inj h
          refine ⟨?_, har, hw⟩
          show flat a.reverse ++ (flat (List.replicate (n + 1) w) ++ r.drop 16) = _
          rw [flat_rep_succ, List.append_assoc, ← hvw, e]
        · obtain rfl := Option.some.inj h
          refine ⟨?_, fun x hx => ?_, hv.2⟩
          · show flat (a.reverse ++ List.replicate n w) ++ (flat (List.replicate 1 _) ++ r.drop 16) = _
            rw [show flat (List.replicate 1 (num (r.take 16))) = bits (num (r.take 16)) by simp [flat], e,
              flat_append, List.append_assoc]
          · rcases List.mem_append.1 hx with h1 | h1
            · exact har x h1
            · rw [(List.mem_replicate.1 h1).2]; exact hw
    · exact absurd h (by simp)

/-- One pass. -/
def stepF (f : FS) : Option FS :=
  let (a, c) := pas f.z 0 []
  let (a', c', m) := peel f.w f.n c a
  match tl (runS (dec c') f.r) with
  | none => none
  | some t => pack a' (look c' f.w / 4) m (runO (dec c') f.r ++ t)

theorem next_eq (u : List Bool) : next u = (tl (runS .X u)).map (runO .X u ++ ·) := by
  have h := res_append u .X []
  rw [List.append_nil] at h
  unfold next
  rw [h]
  cases runS .X u <;> simp [res, tl]

/-- A pass of the fast program is a round trip of the word map. -/
theorem stepF_sound {f g : FS} (hf : f.Ok) (h : stepF f = some g) : next f.word = some g.word ∧ g.Ok := by
  unfold stepF at h
  obtain ⟨p1, p2, p3, p4⟩ := pas_ok f.z 0 [] (by omega) hf.1 (fun x hx => by simp at hx)
  generalize pas f.z 0 [] = q at h p1 p2 p3 p4
  obtain ⟨a, c⟩ := q
  simp only at h p1 p2 p3 p4
  have hp := peel_ok hf.2 f.n c a p3 p4
  generalize hq : peel f.w f.n c a = q at h hp
  obtain ⟨a', c', m⟩ := q
  obtain ⟨k1, k2, k3, k4⟩ := hp a' c' m rfl
  simp only at h
  cases ht : tl (runS (dec c') f.r) with
  | none => rw [ht] at h; exact absurd h (by simp)
  | some t =>
    rw [ht] at h
    obtain ⟨g1, g2⟩ := pack_ok k4 (look_ok k3 hf.2).2.2 h
    refine ⟨?_, g2⟩
    have p1' : flat a.reverse = runO .X (flat f.z) := by
      have : flat ([] : List Nat).reverse = [] := rfl
      rw [this, List.nil_append] at p1; exact p1
    have hs : runS .X f.word = runS (dec c') f.r := by
      rw [FS.word, runS_append, runS_append, k2, p2]; rfl
    have ho : runO .X f.word = runO .X (flat f.z) ++
        (runO (dec c) (flat (List.replicate f.n f.w)) ++ runO (dec c') f.r) := by
      rw [FS.word, runO_append, runO_append, k2, p2]; rfl
    rw [next_eq, hs, ht, Option.map_some, g1, ho]
    congr 1
    rw [← List.append_assoc (flat a'.reverse), k1, p1']
    simp only [List.append_assoc]

/-! ## Steps -/

theorem sweep_steps (v : List Bool) : ∀ (b c : Bool) (L R : Tape),
    ∃ n, 2 * (v.length + 1) ≤ n ∧
      steps n ⟨wr (b :: v) L, cons c R, .C⟩ = some ⟨L, cons b (enc (v ++ [c]) R), .C⟩ := by
  have rule : ∀ (b c : Bool) (L R : Tape),
      steps 2 ⟨cons true (cons b L), cons c R, .C⟩ = some ⟨L, cons b (cons c (cons true R)), .C⟩ := by
    intro b c L R
    cases c <;> rfl
  induction v with
  | nil => intro b c L R; exact ⟨2, by simp, rule b c L R⟩
  | cons b' v ih =>
    intro b c L R
    obtain ⟨n, hn, h⟩ := ih b' c (cons true (cons b L)) R
    refine ⟨n + 2, by simp only [List.length_cons] at *; omega, ?_⟩
    exact steps_seq trans h (rule b b' L (enc (v ++ [c]) R))

theorem next_length {u v : List Bool} (h : next u = some v) : u.length + 2 ≤ v.length := by
  rw [next_eq] at h
  cases hs : runS .X u <;> rw [hs] at h <;> simp only [tl, Option.map_some, Option.map_none, reduceCtorEq] at h
  all_goals
    obtain rfl := Option.some.inj h
    simp [runO_length]

/-- A round trip takes at least two steps for every bit of the word it leaves. -/
theorem lap_steps {u v : List Bool} (h : next u = some v) :
    ∃ n, 2 * v.length ≤ n ∧ steps n (Turn u) = some (Turn v) := by
  have s0 : Star trans (Turn u) ⟨wr [false] blank, enc u blank, .E⟩ := ⟨2, rfl⟩
  have hp := (pass u).1 (wr [false] blank)
  unfold next at h
  cases e : res .X u with
  | none => rw [e] at h; exact absurd h (by simp)
  | some o =>
    rw [e] at h hp
    obtain rfl := Option.some.inj h
    have h' : Star trans ⟨wr [false] blank, enc u blank, .E⟩ ⟨wr (false :: o) blank, cons false blank, .C⟩ := by
      rw [cons_false_blank]
      exact hp
    obtain ⟨n1, h1⟩ := s0.trans h'
    obtain ⟨n2, hn, h2⟩ := sweep_steps o false false blank blank
    have h3 : steps 1 ⟨blank, cons false (enc (o ++ [false]) blank), .C⟩ = some (Turn (o ++ [false])) := rfl
    refine ⟨n1 + n2 + 1, ?_, steps_seq trans (steps_seq trans h1 h2) h3⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- `L` passes. -/
def go : Nat → FS → Option FS
  | 0, f => some f
  | L + 1, f => match stepF f with
    | none => none
    | some g => go L g

theorem go_steps : ∀ (L : Nat) (f g : FS), f.Ok → go L f = some g →
    ∃ n, 2 * L * f.word.length + 2 * L * L ≤ n ∧ steps n (Turn f.word) = some (Turn g.word) := by
  intro L
  induction L with
  | zero => intro f g _ h; obtain rfl := Option.some.inj h; exact ⟨0, by simp, rfl⟩
  | succ L ih =>
    intro f g hf h
    unfold go at h
    cases hs : stepF f with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some f' =>
      rw [hs] at h
      obtain ⟨hn, hf'⟩ := stepF_sound hf hs
      obtain ⟨n1, b1, r1⟩ := lap_steps hn
      obtain ⟨n2, b2, r2⟩ := ih f' g hf' h
      refine ⟨n1 + n2, ?_, steps_seq trans r1 r2⟩
      have hl := next_length hn
      have e : 2 * L * (f.word.length + 2) ≤ 2 * L * f'.word.length := Nat.mul_le_mul_left _ hl
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at e ⊢
      omega

/-- The word `0 1` of the first turn (step 15). -/
def f0 : FS := ⟨[], 0, 0, [false, true]⟩

/-- **`L` passes of the fast program are at least `2 L ^ 2` steps from blank tape without a halt.** -/
theorem far {L : Nat} (h : (go L f0).isSome = true) : ∃ c, steps (2 * L * L) init = some c := by
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨n, hn, hs⟩ := go_steps L f0 g ⟨fun x hx => by simp [f0] at hx, by decide⟩ hg
  have h1 : steps (15 + n) init = some (Turn g.word) := steps_seq trans start hs
  exact steps_le trans (b := 15 + n - 2 * L * L) (by rw [show 2 * L * L + (15 + n - 2 * L * L) = 15 + n by omega]; exact h1)

end H98995
