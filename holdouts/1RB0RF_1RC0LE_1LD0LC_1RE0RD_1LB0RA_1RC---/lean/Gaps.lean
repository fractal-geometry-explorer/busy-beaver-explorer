import Source

/-!
# 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---: how the stored side is built up, and the last stored word

Written by hand, on top of `Fork.lean`, `Both.lean` and `Source.lean`.

Read the stored side towards the head as a list of *gaps*: the number of `0`s after each `1`.  `Clean` says that no two
gaps in a row are 0 and that a gap 0 is not followed by a gap of 2 or more.  Here the rest of the description is added:

* no gap is longer than 3, apart from the one that the head is just writing (up to 5) and the blank end of the tape;
* a gap of 3 is never buried: it is always one of the topmost gaps, and `Built` says how far down it can be.

With this, two of the four sources of `Source.lean` cannot occur, because `10000010` has a gap of 5.  What remains is the
word `11010010`, that is the gaps 0, 1, 2, 1.

* `round`: from every configuration of the eight classes in `marks`, with the stored side built up as described, the
  unread side clean and nothing on the watch list, the machine comes to such a configuration again, or to a source.
* `halt_needs_word`: if the machine halts from blank tape, it comes to one of the two `sources` before.
* `never_halts_without_word`: if the run from blank tape has none, the machine never halts.

That the run has no source is measured, not proved.  The twin 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- has the same
theorems in a mirror.
-/

namespace H112382.Gaps

open TM Fork Both

set_option maxRecDepth 20000

/-- The two sources that remain: `11010010` stored (nearest cell first here), in state C at `01101` or in state D at `10010`. -/
def sources : List Cls :=
  [(.C, [false, true, false, false, true, false, true, true], [false, true, true, false, true]), (.D, [false, true, false, false, true, false, true, true], [true, false, false, true, false])]

def Source (c : Config) : Prop := ∃ p ∈ sources, Source.At p c

/-! ## The stored side -/

/-- The tape from place `i` on. -/
def shift (i : Nat) (L : Tape) : Tape := fun j => L (i + j)

/-- Forbidden words on the stored side, nearest cell first, each with the place from which on it is forbidden.  The place
for a gap of 3 depends on the class. -/
def forb (o : Nat) : List (Nat × List Bool) :=
  [(0, [true, true, true]), (0, [false, false, true, true]), (o, [false, false, false, true]), (1, [false, false, false, false, false, true])]

/-- The stored side is built up as described: no forbidden word from its place on. -/
def Built (o : Nat) (L : Tape) : Prop := ∀ f ∈ forb o, ∀ i, f.1 ≤ i → ∀ X, shift i L ≠ app f.2 X

/-- The same for the known cells. -/
def built (o : Nat) (l : List Bool) : Bool :=
  (forb o).all fun f => (List.range l.length).all fun i => decide (i < f.1) || !isPre f.2 (l.drop i)

theorem shift_app : ∀ (i : Nat) (l : List Bool) (L : Tape), i ≤ l.length → shift i (app l L) = app (l.drop i) L
  | 0, l, L, _ => by funext j; simp [shift]
  | i + 1, [], _, h => by simp at h
  | i + 1, a :: l, L, h => by
    rw [List.drop_succ_cons, ← shift_app i l L (by simpa using h)]
    funext j
    have : i + 1 + j = (i + j) + 1 := by omega
    simp [shift, this]

theorem shift_shift (i j : Nat) (L : Tape) : shift i (shift j L) = shift (j + i) L := by
  funext k; simp [shift, Nat.add_assoc]

/-- Only the words that end at the last known cell: enough when one more cell has been looked at. -/
def fresh (o : Nat) (l : List Bool) : Bool :=
  (forb o).all fun f => !Nat.ble f.1 (l.length - f.2.length) || !isPre f.2 (l.drop (l.length - f.2.length))

theorem Built.fresh {o : Nat} {l : List Bool} {L : Tape} (h : Built o (app l L)) : fresh o l = true := by
  simp only [Gaps.fresh, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  intro f hf
  cases hm : Nat.ble f.1 (l.length - f.2.length) with
  | false => exact .inl rfl
  | true =>
    refine .inr ?_
    cases hp : isPre f.2 (l.drop (l.length - f.2.length)) with
    | false => rfl
    | true =>
      obtain ⟨q, hq⟩ := isPre_spec hp
      refine absurd ?_ (h f hf _ (Nat.le_of_ble_eq_true hm) (app q L))
      rw [shift_app _ l L (by omega), hq, app_app]

theorem app_long : ∀ {w l : List Bool} {X Y : Tape}, app l X = app w Y → w.length ≤ l.length → isPre w l = true
  | [], _, _, _, _, _ => rfl
  | a :: w, b :: l, X, Y, h, hl => by
    have e0 : b = a := congrFun h 0
    have e1 : app l X = app w Y := by funext i; exact congrFun h (i + 1)
    simp only [isPre, Bool.and_eq_true, beq_iff_eq]
    exact ⟨e0.symm, app_long e1 (by simpa using hl)⟩
  | _ :: _, [], _, _, _, hl => by simp at hl

theorem forb_len {o : Nat} : ∀ f ∈ forb o, f.2.length ≤ 6 := by
  intro f hf
  simp only [forb, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> simp

theorem forb_same {o o' : Nat} : ∀ f ∈ forb o', ∃ m, (m, f.2) ∈ forb o ∧ m ≤ max o 1 := by
  intro f hf
  simp only [forb, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨0, by simp [forb], by omega⟩
  · exact ⟨0, by simp [forb], by omega⟩
  · exact ⟨o, by simp [forb], by omega⟩
  · exact ⟨1, by simp [forb], by omega⟩

/-- `l` is built up well for the place `o'` and still has the last five known cells of `l₀`, which lie deep enough. -/
def keptL (o o' : Nat) (l₀ l : List Bool) : Bool :=
  decide (5 ≤ l.length) && decide (max o 1 + 5 ≤ l₀.length) && l.drop (l.length - 5) == l₀.drop (l₀.length - 5) && built o' l

theorem keptL_built {o o' : Nat} {l₀ l : List Bool} (h : keptL o o' l₀ l = true) {L : Tape} (hL : Built o (app l₀ L)) :
    Built o' (app l L) := by
  simp only [keptL, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩ := h
  intro f hf i hi X e
  by_cases hk : i + f.2.length ≤ l.length
  · rw [shift_app i l L (by omega)] at e
    have hp := app_long e (by rw [List.length_drop]; omega)
    simp only [Gaps.built, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h8
    have h0 : 0 < f.2.length := by
      simp only [forb, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp
    rcases h8 f hf i (by omega) with h9 | h9
    · omega
    · rw [hp] at h9; cases h9
  · have h6' := forb_len f hf
    obtain ⟨m, hm, hm1⟩ := forb_same (o := o) f hf
    have e1 : i = (l.length - 5) + (i - (l.length - 5)) := by omega
    refine hL (m, f.2) hm ((l₀.length - 5) + (i - (l.length - 5))) (by simp only; omega) X ?_
    rw [← shift_shift, shift_app _ l₀ L (by omega), ← h7, ← shift_app _ l L (by omega), shift_shift, ← e1]
    exact e

theorem built_blank (o : Nat) : Built o blank := by
  intro f hf i _ X e
  simp only [forb, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (congrFun e 0)
  · exact Bool.noConfusion (congrFun e 2)
  · exact Bool.noConfusion (congrFun e 3)
  · exact Bool.noConfusion (congrFun e 5)

/-! ## The classes and the check -/

/-- The marks `k` and `K`, the mark `P` with 3, 4 or 5 zeros stored since the last `1` or on the blank end, and the two ways
the head can stand while it moves out.  The number is the place from which on no gap of 3 is allowed. -/
def marks : List (Cls × Nat) :=
  [((.C, [], [false, true, true, false]), 3),
   ((.C, [], [true, true, true, false]), 0),
   ((.C, [false, false, false, true], []), 5),
   ((.C, [false, false, false, false, true], []), 6),
   ((.C, [false, false, false, false, false, true], []), 7),
   ((.C, [false, false, false, false, false, false], []), 0),
   ((.D, [false], [true, false, false, true, false]), 1),
   ((.A, [false], [true, false, true, false, false, false]), 0)]

/-- What must not be at a mark: the dangerous forks and what leads to them, and what would bury a gap of 3. -/
def watch : List Cls :=
  [(.C, [false, true, true], [true, true, true, false, true, false, false, false, true]),
   (.C, [false, true, true], [true, true, true, false, true, false, false, true, false, true]),
   (.C, [false, true, true], [true, true, true, false, true, false, true, false, true]),
   (.C, [false, true, true], [true, true, true, false, true, false, true, true, false, true]),
   (.C, [false, true, true], [true, true, true, false, true, true, false, true]),
   (.C, [false, false, true], [true, true, true, false, false, false, false, false, true]),
   (.C, [false, false, true], [true, true, true, false, false, false, false, true, false, true]),
   (.C, [false, false, true], [true, true, true, false, false, false, true, false, true]),
   (.C, [false, false, true], [true, true, true, false, false, false, true, true, false, true]),
   (.C, [false, false, true], [true, true, true, false, false, true, false, true]),
   (.C, [false, false, true], [false, true, true, false, true, false, false, false, true]),
   (.C, [false, false, true], [false, true, true, false, true, false, false, true, false, true]),
   (.C, [false, false, true], [false, true, true, false, true, false, true, false, true]),
   (.C, [false, false, true], [false, true, true, false, true, false, true, true, false, true]),
   (.C, [false, false, true], [false, true, true, false, true, true, false, true]),
   (.C, [false, false, false, true], [true, true, false, false, false, false, false, true]),
   (.C, [false, false, false, true], [true, true, false, false, false, false, true, false, true]),
   (.C, [false, false, false, true], [true, true, false, false, false, true, false, true]),
   (.C, [false, false, false, true], [true, true, false, false, false, true, true, false, true]),
   (.C, [false, false, false, true], [true, true, false, false, true, false, true]),
   (.C, [false, false, false, false, true], [true, false, false, false, false, false, true]),
   (.C, [false, false, false, false, true], [true, false, false, false, false, true, false, true]),
   (.C, [false, false, false, false, true], [true, false, false, false, true, false, true]),
   (.C, [false, false, false, false, true], [true, false, false, false, true, true, false, true]),
   (.C, [false, false, false, false, true], [true, false, false, true, false, true]),
   (.C, [false, false, false, false, false, true], [false, false, false, false, false, true]),
   (.C, [false, false, false, false, false, true], [false, false, false, false, true, false, true]),
   (.C, [false, false, false, false, false, true], [false, false, false, true, false, true]),
   (.C, [false, false, false, false, false, true], [false, false, false, true, true, false, true]),
   (.C, [false, false, false, false, false, true], [false, false, true, false, true]),
   (.C, [false, false, true], [true, true, true, false, true, false, true]),
   (.C, [false, false, true], [true, true, true, false, true, true, false, true]),
   (.C, [false, false, false, false, true], [true, true]),
   (.C, [false, false, false, false, false, true], [true]),
   (.C, [false, false, false, true, false, false, false, true], [true, true, false, true]),
   (.C, [false, false, false, false, true, false, false, false, true], [true, false, true]),
   (.C, [false, false, false, true], [true, true, false, true, false, true]),
   (.C, [false, false, false, true], [true, true, false, true, true, false, true]),
   (.C, [false, false, false, false, true], [true, false, true, false, true]),
   (.C, [false, false, false, false, true], [true, false, true, true, false, true]),
   (.C, [false, false, false, false, false, true], [false, true, false, true]),
   (.C, [false, false, false, false, false, true], [false, true, true, false, true]),
   (.C, [false, false, false, false, false, true], [false, true, true, false]),
   (.C, [false, false, false, false, false, true, false, false, false, true], [false, true]),
   (.C, [false, false, false, true, false, false, false, true], [false, true]),
   (.C, [false, false, false, true, false, false, false, true], [true, false, true]),
   (.C, [false, false, false, false, true, false, false, false, true], [false, true])]

/-- Equality of states, in a form that the kernel computes quickly. -/
def is : St → St → Bool
  | .A, .A => true | .B, .B => true | .C, .C => true | .D, .D => true | .E, .E => true | .F, .F => true
  | _, _ => false

theorem is_eq (s t : St) : is s t = (s == t) := by cases s <;> cases t <;> rfl

/-- Nothing on the watch list. -/
def Free (s : St) (L R : Tape) : Prop :=
  ∀ p ∈ watch, p.1 = s → ¬ ∃ L' R', L = app p.2.1 L' ∧ R = app p.2.2 R'

def free (s : St) (l r : List Bool) : Bool :=
  watch.all fun p => !is p.1 s || Source.clash p.2.1 l || Source.clash p.2.2 r

theorem free_spec {s : St} {l r : List Bool} (h : free s l r = true) (L R : Tape) : Free s (app l L) (app r R) := by
  intro p hp hs ⟨L', R', e, e'⟩
  have := List.all_eq_true.1 h p hp
  simp only [is_eq, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at this
  rcases this with (n | h1) | h2
  · exact n hs
  · exact Source.clash_spec h1 _ _ e
  · exact Source.clash_spec h2 _ _ e'

/-- The known cells lie in a class, the stored side is built up well, the unread side is clean, and nothing is on the
watch list. -/
def arrived (o : Nat) (s : St) (l₀ l r₀ r : List Bool) : Bool :=
  marks.any (fun q => is q.1.1 s && isPre q.1.2.1 l && isPre q.1.2.2 r &&
    (keptL o q.2 l₀ l && kept r₀ (r.drop (off q.1)))) && free s l r

/-- The known cells show one of the listed patterns. -/
def sees (ps : List Cls) (s : St) (l r : List Bool) : Bool :=
  ps.any fun p => is p.1 s && isPre p.2.1 l && isPre p.2.2 r

theorem sees_shows (ps : List Cls) (s : St) (l r : List Bool) : sees ps s l r = Source.shows ps s l r := by
  unfold sees Source.shows
  congr 1
  funext p
  rw [is_eq]

/-- Which unknown cell to look at next, if any (`true` for the stored side).  Only a guide, as in `Fork.lean`. -/
def ask (o : Nat) (first : Bool) (s : St) (l₀ l r₀ r : List Bool) : Option Bool :=
  let side := fun (ps : List Cls) =>
    match ps.find? fun p => is p.1 s && !Source.clash p.2.1 l && !Source.clash p.2.2 r && !(isPre p.2.1 l && isPre p.2.2 r) with
    | none => none
    | some p => some (isPre p.2.2 r)
  if first then side (watch ++ sources)
  else
    match (marks.map (·.1)).find? fun p =>
        is p.1 s && !Source.clash p.2.1 l && !Source.clash p.2.2 r && !(isPre p.2.1 l) && isPre p.2.2 r with
    | some _ => some true
    | none =>
      if sees (marks.map (·.1)) s l r then
        if !(decide (5 ≤ l.length) && decide (max o 1 + 5 ≤ l₀.length) && l.drop (l.length - 5) == l₀.drop (l₀.length - 5)) then
          some true
        else if !(decide (4 ≤ r.length) && (low r₀).length == 3 && low r == low r₀) then some false
        else if marks.any (fun q => is q.1.1 s && isPre q.1.2.1 l && isPre q.1.2.2 r && built q.2 l && clean (r.drop (off q.1)))
            && !sees watch s l r then side watch
        else none
      else none

/-- Like `Source.follow`, with the stored side built up well for the place `o` at the start. -/
def follow (o : Nat) : Nat → Bool → St → List Bool → List Bool → List Bool → List Bool → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, first, s, l₀, l, r₀, r =>
    let left := fun (_ : Unit) =>
      [false, true].all fun b => !fresh o (l₀ ++ [b]) || follow o n first s (l₀ ++ [b]) (l ++ [b]) r₀ r
    let right := fun (_ : Unit) =>
      [false, true].all fun b => !clean (r₀ ++ [b]) || follow o n first s l₀ l (r₀ ++ [b]) (r ++ [b])
    if !first && arrived o s l₀ l r₀ r then true
    else if first && sees watch s l r then true
    else if sees sources s l r then true
    else match ask o first s l₀ l r₀ r with
    | some true => left ()
    | some false => right ()
    | none =>
      match r with
      | [] => right ()
      | a :: r' =>
        match tr s a with
        | none => false
        | some (w, true, t) => follow o n false t l₀ (w :: l) r₀ r'
        | some (w, false, t) =>
          match l with
          | [] => left ()
          | b :: l' => follow o n false t l₀ l' r₀ (b :: w :: r')

/-- In a class, with the stored side built up well, the unread side clean and nothing on the watch list. -/
def Inv (c : Config) : Prop :=
  ∃ q ∈ marks, ∃ L R, c = view q.1.1 (app q.1.2.1 L) (app q.1.2.2 R) ∧ Built q.2 (app q.1.2.1 L) ∧
    Clean (app (q.1.2.2.drop (off q.1)) R) ∧ Free q.1.1 (app q.1.2.1 L) (app q.1.2.2 R)

/-- From `c` the machine comes to a source, or to a class (after a step, if `first`). -/
def Goes (first : Bool) (c : Config) : Prop :=
  (∃ n c', steps n c = some c' ∧ Source c') ∨ ∃ n c', steps n c = some c' ∧ Inv c' ∧ (first = true → 0 < n)

theorem Goes.step {first : Bool} {c c' : Config} (h : step c = some c') (g : Goes false c') : Goes first c := by
  have h1 : steps 1 c = some c' := steps_succ_of_step trans 0 h
  rcases g with ⟨n, d, e, b⟩ | ⟨n, d, e, i, _⟩
  · exact .inl ⟨1 + n, d, steps_seq trans h1 e, b⟩
  · exact .inr ⟨1 + n, d, steps_seq trans h1 e, i, fun _ => by omega⟩

theorem off_le : ∀ q ∈ marks, off q.1 ≤ q.1.2.2.length := by decide

theorem arrived_inv {o : Nat} {s : St} {l₀ l r₀ r : List Bool} (h : arrived o s l₀ l r₀ r = true) (L R : Tape)
    (hL : Built o (app l₀ L)) (hR : Clean (app r₀ R)) : Inv (view s (app l L) (app r R)) := by
  simp only [arrived, is_eq, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨q, hq, ⟨⟨hs, h1⟩, h2⟩, h3, h4⟩, hf⟩ := h
  have cl := keptL_built h3 hL
  have cr := kept_clean h4 hR
  have fr := free_spec hf L R
  obtain ⟨p, hp⟩ := isPre_spec h1
  obtain ⟨p', hp'⟩ := isPre_spec h2
  refine ⟨q, hq, app p L, app p' R, ?_, ?_, ?_, ?_⟩
  · rw [app_app, app_app, ← hp, ← hp', hs]
  · rw [app_app, ← hp]; exact cl
  · rw [app_app, ← List.drop_append_of_le_length (off_le q hq), ← hp']; exact cr
  · rw [app_app, app_app, ← hp, ← hp', hs]; exact fr

theorem follow_sound (o : Nat) : ∀ (n : Nat) (first : Bool) (s : St) (l₀ l r₀ r : List Bool), follow o n first s l₀ l r₀ r = true →
    ∀ L R, Built o (app l₀ L) → Clean (app r₀ R) → (first = true → Free s (app l L) (app r R)) →
      Goes first (view s (app l L) (app r R))
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, first, s, l₀, l, r₀, r, h => by
    intro L R hL hR hF
    have left : ([false, true].all fun b => !fresh o (l₀ ++ [b]) || follow o n first s (l₀ ++ [b]) (l ++ [b]) r₀ r) = true →
        Goes first (view s (app l L) (app r R)) := by
      intro h
      have hb := List.all_eq_true.1 h (L 0) (by cases L 0 <;> simp)
      rw [← app_snoc l₀ L] at hL
      rw [hL.fresh, Bool.not_true, Bool.false_or] at hb
      have g := follow_sound o n _ _ _ _ _ _ hb (tail L) R hL hR (by rw [app_snoc]; exact hF)
      rwa [app_snoc] at g
    have right : ([false, true].all fun b => !clean (r₀ ++ [b]) || follow o n first s l₀ l (r₀ ++ [b]) (r ++ [b])) = true →
        Goes first (view s (app l L) (app r R)) := by
      intro h
      have hb := List.all_eq_true.1 h (R 0) (by cases R 0 <;> simp)
      rw [← app_snoc r₀ R] at hR
      rw [hR.clean, Bool.not_true, Bool.false_or] at hb
      have g := follow_sound o n _ _ _ _ _ _ hb L (tail R) hL hR (by rw [app_snoc]; exact hF)
      rwa [app_snoc] at g
    have no : ∀ {p : Prop}, false = true → p := fun h => by cases h
    simp only [follow] at h
    split at h
    · rename_i ha
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
      exact .inr ⟨0, _, rfl, arrived_inv ha.2 L R hL hR, fun hf => by rw [ha.1] at hf; cases hf⟩
    · split at h
      · rename_i hw
        simp only [Bool.and_eq_true] at hw
        obtain ⟨p, hp, hs, e⟩ := Source.shows_spec (sees_shows .. ▸ hw.2) L R
        exact absurd e (hF hw.1 p hp hs)
      · split at h
        · rename_i hb
          obtain ⟨p, hp, hs, L', R', e, e'⟩ := Source.shows_spec (sees_shows .. ▸ hb) L R
          exact .inl ⟨0, _, rfl, p, hp, L', R', by rw [e, e', hs]⟩
        · split at h
          · exact left h
          · exact right h
          · cases r with
            | nil => exact right h
            | cons a r' =>
              cases ht : tr s a with
              | none => simp [ht] at h
              | some x =>
                obtain ⟨w, d, t⟩ := x
                cases d with
                | true =>
                  simp only [ht] at h
                  exact .step (step_push ht (app l L) (app r' R)) (follow_sound o n _ _ _ _ _ _ h L R hL hR no)
                | false =>
                  cases l with
                  | nil => simp only [ht] at h; exact left h
                  | cons b l' =>
                    simp only [ht] at h
                    exact .step (step_pop ht b (app l' L) (app r' R)) (follow_sound o n _ _ _ _ _ _ h L R hL hR no)

/-- The check of one class. -/
def checks (q : Cls × Nat) : Bool :=
  follow q.2 400 true q.1.1 q.1.2.1 q.1.2.1 (q.1.2.2.drop (off q.1)) q.1.2.2

theorem ok0 : checks ((.C, [], [false, true, true, false]), 3) = true := by decide +kernel
theorem ok1 : checks ((.C, [], [true, true, true, false]), 0) = true := by decide +kernel
theorem ok2 : checks ((.C, [false, false, false, true], []), 5) = true := by decide +kernel
theorem ok3 : checks ((.C, [false, false, false, false, true], []), 6) = true := by decide +kernel
theorem ok4 : checks ((.C, [false, false, false, false, false, true], []), 7) = true := by decide +kernel
theorem ok5 : checks ((.C, [false, false, false, false, false, false], []), 0) = true := by decide +kernel
theorem ok6 : checks ((.D, [false], [true, false, false, true, false]), 1) = true := by decide +kernel
theorem ok7 : checks ((.A, [false], [true, false, true, false, false, false]), 0) = true := by decide +kernel

/-- The check of all classes, by the kernel. -/
theorem marks_ok : ∀ q ∈ marks, checks q = true := by
  intro q hq
  simp only [marks, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7

/-! ## The theorems -/

/-- **One round.**  From a class, with the stored side built up well, the unread side clean and nothing on the watch list, the machine comes to a source, or,
after at least one step, to such a configuration again. -/
theorem round {c : Config} (h : Inv c) : Goes true c := by
  obtain ⟨q, hq, L, R, rfl, hL, hR, hF⟩ := h
  exact follow_sound _ _ _ _ _ _ _ _ (marks_ok q hq) L R hL hR (fun _ => hF)

/-- From such a configuration the machine never halts if it never comes to a source. -/
theorem never_halts_of_inv {c : Config} (h : Inv c) (hf : ∀ n c', steps n c = some c' → ¬ Source c') :
    ¬ Halts trans c := by
  refine not_halts_of_forall trans (forall_of_unbounded trans (fun m => ∃ d, steps m c = some d) (fun k => ?_)
    (fun _ hm => hm))
  have : ∃ m, k ≤ m ∧ ∃ d, steps m c = some d ∧ Inv d := by
    induction k with
    | zero => exact ⟨0, Nat.le_refl _, c, rfl, h⟩
    | succ k ih =>
      obtain ⟨m, hm, d, e, i⟩ := ih
      rcases round i with ⟨n, d', e', b⟩ | ⟨n, d', e', i', hn⟩
      · exact absurd b (hf _ _ (steps_seq trans e e'))
      · exact ⟨m + n, by have := hn rfl; omega, d', steps_seq trans e e', i'⟩
  obtain ⟨m, hm, d, e, _⟩ := this
  exact ⟨m, hm, d, e⟩

theorem blank6 : blank = app [false, false, false, false, false, false] blank := by simp [cons_false_blank]

/-- After two steps from blank tape the machine is in a class, with the stored side built up well, the unread side clean and nothing on the watch list. -/
theorem init_inv : ∃ m c, steps m init = some c ∧ Inv c := by
  refine ⟨2, view .C blank (app [false, true, true, false, false, false, false, false] blank), ?_, ((.C, [false, false, false, false, false, false], []), 0), by decide, blank,
    app [false, true, true, false, false, false, false, false] blank, ?_, ?_, ?_, ?_⟩
  · change some _ = some _
    congr 1 <;> simp only [view, Cfg.mk.injEq, and_true]
    all_goals first
      | trivial
      | (constructor <;> funext i <;> rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl)
      | (funext i; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl)
  · exact congrArg (fun X => view .C X (app [false, true, true, false, false, false, false, false] blank)) blank6
  · exact blank6 ▸ built_blank 0
  · intro i
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl
  · exact free_spec (l := [false, false, false, false, false, false]) (r := [false, true, true, false, false, false, false, false]) (by decide) blank blank

/-- **If the run from blank tape has no source, the machine never halts.** -/
theorem never_halts_without_word (h : ∀ n c, steps n init = some c → ¬ Source c) : ¬ HaltsFromBlank := by
  obtain ⟨m, c, e, i⟩ := init_inv
  exact fun hh => never_halts_of_inv i (fun n c' e' => h (m + n) c' (steps_seq trans e e'))
    ((halts_iff_of_steps' trans e).1 hh)

/-- **A halt needs a source**: if the machine halts from blank tape, it is at a source at some time. -/
theorem halt_needs_word (h : HaltsFromBlank) : ∃ n c, steps n init = some c ∧ Source c :=
  Classical.byContradiction fun hn => never_halts_without_word (fun n c e d => hn ⟨n, c, e, d⟩) h

end H112382.Gaps
