import Pass
import TM.RLE

/-!
# Walls that merge: groups of up to two close walls never halt while the next wall is far

`Pass.lean` treats walls with a long enough run between them.  Here two walls may come arbitrarily close.  A *group*
is a finite word standing between two runs of `w`; `cert` is a list of 191 words that contains the ten walls and all
pairs of walls with 0 or 1 block between them, and it is closed: when the head visits a group of `cert`, with at least
2 blocks on its left, then the group becomes one or more groups of `cert` with at least 2 blocks between them, and its
left run loses at most one block (`cert_ok`, evaluated by the kernel).

* `sweep_groups`: a sweep over any list of groups of `cert`, with any tape `Y` beyond them, turns at one of them and
  gives such a list again, or gets the head past all of them; it does not halt;
* `halt_needs_crowd`: if the machine halts from such a record, then before that the head gets past all the groups, or
  a record is reached where two groups have exactly one block between them and are together no word of `cert`.  Two
  single walls never do this (`pair_mem`), so at least three walls stand close together there, unless the group is
  next to `Y`.

The left end of the tape, and with it the births of walls, are outside this file (`Y` is arbitrary).
-/

namespace H66058

open TM

abbrev Word := List Bool
abbrev Groups := List (Word × Nat)

/-- `n` copies of `w` as a list. -/
def wn : Nat → Word
  | 0 => []
  | n + 1 => wL ++ wn n

theorem app_wn (n : Nat) (s : Tape) : app (wn n) s = rep n wL s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wn, ← app_app, ih]; rfl

/-- The tape left of the groups' runs: groups nearest first, each followed (to its left) by its run, then `Y`. -/
def gtape : Groups → Tape → Tape
  | [], Y => Y
  | (X, n) :: gs, Y => app X (rep n wL (gtape gs Y))

/-- Add blocks to the last run. -/
def addLast : Groups → Nat → Groups
  | [], _ => []
  | [(X, n)], m => [(X, n + m)]
  | p :: q :: gs, m => p :: addLast (q :: gs) m

/-- The cells of a list of groups. -/
def flat : Groups → Word
  | [] => []
  | (X, n) :: gs => X ++ (wn n ++ flat gs)

theorem gtape_addLast : ∀ (ps : Groups) (m : Nat) (gs : Groups) (Y : Tape), ps ≠ [] →
    gtape (addLast ps m ++ gs) Y = app (flat ps) (rep m wL (gtape gs Y))
  | [], _, _, _, h => absurd rfl h
  | [(X, n)], m, gs, Y, _ => by
    simp only [addLast, List.cons_append, List.nil_append, gtape, flat, List.append_nil]
    rw [← app_app, app_wn, ← rep_add]
  | (X, n) :: q :: ps, m, gs, Y, _ => by
    have ih := gtape_addLast (q :: ps) m gs Y (List.cons_ne_nil _ _)
    simp only [addLast, List.cons_append, gtape]
    rw [ih]
    show _ = app (X ++ (wn n ++ flat (q :: ps))) _
    rw [← app_app, ← app_app, app_wn]

/-! ## A visit to one group -/

/-- What a visit does: `turn o ps`: the head comes back, with `o` blocks and then the groups `ps` in place of the group
and 2 blocks; `thru C o ps`: it goes on to the left and leaves the converted cells `C`, and on the way back over `C` it
leaves `o` blocks and `ps`. -/
inductive Visit where
  | turn (o : Nat) (ps : Groups)
  | thru (C : Word) (o : Nat) (ps : Groups)
deriving DecidableEq

/-- Unverified: cut `n` steps after which the head has left the piece on the right in state B, or stands in state F at
its left end with a converted block behind it. -/
def findV : Nat → Nat → List Bool × List Bool × St → Option (Nat × Bool)
  | 0, _, _ => none
  | f + 1, acc, c =>
    match c with
    | (_, [], _) => some (acc, true)
    | ([], false :: r, .F) => if r.take 7 = cR ∧ acc ≠ 0 then some (acc, false) else
        match bstep trans c with
        | some c' => findV f (acc + 1) c'
        | none => none
    | _ =>
      match bstep trans c with
      | some c' => findV f (acc + 1) c'
      | none => none

/-- Unverified: the whole copies of `w` in front. -/
def lead : Nat → Word → Nat × Word
  | 0, x => (0, x)
  | f + 1, x => if x.take 7 = wL then let q := lead f (x.drop 7); (q.1 + 1, q.2) else (0, x)

/-- Unverified: cut a word at its first run of at least 2 blocks (or at blocks up to its end). -/
def cutG : Nat → Word → Word → Groups
  | 0, a, x => [(a.reverse ++ x, 0)]
  | f + 1, a, x =>
    let q := lead 64 x
    if q.2 = [] then [(a.reverse, q.1)]
    else if 2 ≤ q.1 then (a.reverse, q.1) :: cutG f [] q.2
    else match x with
      | b :: x' => cutG f (b :: a) x'
      | [] => []

/-- The cells `l`, read as `010111`, some blocks and groups; checked. -/
def parse (l : Word) : Option (Nat × Groups) :=
  let q := lead 64 (l.drop 6)
  let ps := cutG 400 [] q.2
  if l = t6 ++ (wn q.1 ++ flat ps) ∧ ps ≠ [] then some (q.1, ps) else none

/-- A visit to the group `X` with 2 blocks on its left, by a bounded run. -/
def visit (X : Word) : Option Visit :=
  match findV 2000 0 (X ++ wn 2, false :: cR, .F) with
  | none => none
  | some (s, true) =>
    match bsteps trans s (X ++ wn 2, false :: cR, .F) with
    | some (l, [], .B) =>
      match parse l with
      | some (o, ps) => some (.turn o ps)
      | none => none
    | _ => none
  | some (s, false) =>
    match bsteps trans s (X ++ wn 2, false :: cR, .F) with
    | some ([], false :: r, .F) =>
      if r = cR ++ r.drop 7 then
        match findV 2000 0 (t6, r.drop 7, .B) with
        | some (s2, true) =>
          match bsteps trans s2 (t6, r.drop 7, .B) with
          | some (l, [], .B) =>
            match parse l with
            | some (o, ps) => some (.thru (r.drop 7) o ps)
            | none => none
          | _ => none
        | _ => none
      else none
    | _ => none

theorem parse_spec {l : Word} {o : Nat} {ps : Groups} (h : parse l = some (o, ps)) :
    ps ≠ [] ∧ ∀ Y : Tape, app l Y = app t6 (rep o wL (app (flat ps) Y)) := by
  simp only [parse] at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hc.2, fun Y => ?_⟩
    conv => lhs; rw [hc.1]
    rw [← app_app, ← app_app, app_wn]
  · cases h

theorem visit_turn {X : Word} {o : Nat} {ps : Groups} (h : visit X = some (.turn o ps)) :
    ps ≠ [] ∧ ∃ s, ∀ Y R : Tape, steps s ⟨app X (rep 2 wL Y), cons false (app cR R), .F⟩ =
      some ⟨app t6 (rep o wL (app (flat ps) Y)), R, .B⟩ := by
  unfold visit at h
  split at h
  · cases h
  · rename_i s _
    split at h
    · rename_i l hb
      split at h
      · rename_i o' ps' hp
        simp only [Option.some.injEq, Visit.turn.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := parse_spec hp
        refine ⟨h1, s, fun Y R => ?_⟩
        have := bsteps_spec trans s hb Y R
        rw [← app_app, app_wn, h2] at this
        exact this
      · cases h
    · cases h
  · split at h
    · split at h
      · split at h
        · split at h
          · split at h
            · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

theorem visit_thru {X C : Word} {o : Nat} {ps : Groups} (h : visit X = some (.thru C o ps)) :
    ps ≠ [] ∧ (∃ s, ∀ Y R : Tape, steps s ⟨app X (rep 2 wL Y), cons false (app cR R), .F⟩ =
      some ⟨Y, cons false (app cR (app C R)), .F⟩) ∧
    ∃ s, ∀ Y R : Tape, steps s ⟨app t6 Y, app C R, .B⟩ = some ⟨app t6 (rep o wL (app (flat ps) Y)), R, .B⟩ := by
  unfold visit at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · cases h
    · cases h
  · rename_i s _
    split at h
    · rename_i r hb
      split at h
      · rename_i hr
        split at h
        · rename_i s2 _
          split at h
          · rename_i l hb2
            split at h
            · rename_i o' ps' hp
              simp only [Option.some.injEq, Visit.thru.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              obtain ⟨h1, h2⟩ := parse_spec hp
              refine ⟨h1, ⟨s, fun Y R => ?_⟩, s2, fun Y R => ?_⟩
              · have := bsteps_spec trans s hb Y R
                rw [← app_app, app_wn] at this
                rw [app_app, ← hr]
                exact this
              · have := bsteps_spec trans s2 hb2 Y R
                rw [h2] at this
                exact this
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

/-! ## The closed list -/

/-- A word, as written on the tape (left to right). -/
def rd (s : String) : Word := (s.toList.map (· == '1')).reverse

/-- The closed list of groups, as tape words. -/
def certS : List String := ["", "0", "1", "01", "11", "001", "010", "011", "101", "111", "0101", "0111", "1011", "1101", "1111", "01001",
  "01011", "01101", "01111", "10101", "11011", "11111", "010101", "010111", "011011", "011101", "011111",
  "101011", "101111", "110101", "111101", "111111", "0101011", "0101101", "0101111", "0110101", "0111101",
  "0111111", "1011111", "1101011", "1101111", "1111011", "01010101", "01011011", "01011101", "01011111",
  "01101011", "01101111", "01111011", "01111101", "01111111", "10101101", "11011111", "11110101", "11111111",
  "010101011", "010101101", "010101111", "010110101", "010110111", "010111111", "011011111", "011110101",
  "011111011", "011111111", "101011111", "110101101", "111101011", "111101111", "0101011111", "0101101011",
  "0101101111", "0110101101", "0111101011", "0111101111", "0111110101", "0111111111", "1010111101", "1010111111",
  "1101011111", "1111011111", "01010101101", "01010111101", "01010111111", "01011010101", "01011011111",
  "01011101111", "01101011111", "01111011111", "01111101011", "01111101111", "10101111011", "11010111101",
  "11010111111", "11110101101", "010101011111", "010101111011", "010110101011", "010110101101", "010110101111",
  "011010111101", "011010111111", "011110101101", "011111011111", "101011110101", "101011111111", "110101111011",
  "111101011111", "0101010111101", "0101010111111", "0101011110101", "0101011111111", "0101101011111",
  "0110101111011", "0111101011111", "0111110101101", "1010111101011", "1010111101111", "1101011110101",
  "1101011111111", "1111010111101", "1111010111111", "01010101111011", "01010111101011", "01010111101111",
  "01011010101101", "01011010111101", "01011010111111", "01101011110101", "01101011111111", "01111010111101",
  "01111010111111", "01111101011111", "10101111011111", "11010111101011", "11010111101111", "11110101111011",
  "010101011110101", "010101011111111", "010101111011111", "010110101011111", "010110101111011",
  "011010111101011", "011010111101111", "011110101111011", "011111010111101", "011111010111111",
  "101011110101101", "110101111011111", "111101011110101", "111101011111111", "0101010111101011",
  "0101010111101111", "0101011110101101", "0101101010111101", "0101101010111111", "0101101011110101",
  "0101101011111111", "0110101111011111", "0111101011110101", "0111101011111111", "0111110101111011",
  "1101011110101101", "1111010111101011", "1111010111101111", "01010101111011111", "01011010101111011",
  "01011010111101011", "01011010111101111", "01101011110101101", "01111010111101011", "01111010111101111",
  "01111101011110101", "01111101011111111", "11110101111011111", "010101011110101101", "010110101011110101",
  "010110101011111111", "010110101111011111", "011110101111011111", "011111010111101011", "011111010111101111",
  "111101011110101101", "0101101010111101011", "0101101010111101111", "0101101011110101101",
  "0111101011110101101", "0111110101111011111", "01011010101111011111", "01111101011110101101",
  "010110101011110101101"]

def cert : List Word := certS.map rd

/-- One visit to `X` stays in `cert`: the runs inside have at least 2 blocks, the last one at least 1
(unless the walls have cancelled and nothing but blocks is left). -/
def okV (X : Word) : Bool :=
  match visit X with
  | some (.turn _ ps) => okP ps
  | some (.thru _ _ ps) => okP ps
  | none => false
where
  okP : Groups → Bool
    | [] => true
    | [(Z, n)] => cert.contains Z && (decide (Z = []) || decide (1 ≤ n))
    | (Z, n) :: p :: ps => cert.contains Z && decide (2 ≤ n) && okP (p :: ps)

theorem cert_ok : cert.all okV = true := by decide +kernel

/-- Two single walls with 0 or 1 block between them are a word of `cert`. -/
theorem pair_mem : ((List.range 10).all fun s => (List.range 10).all fun t =>
    cert.contains (wlit s) && cert.contains (wlit s ++ wlit t) && cert.contains (wlit s ++ (wL ++ wlit t))) = true := by
  decide +kernel

/-- Groups of `cert` with at least `k` blocks on the left of each; a group that has cancelled may have fewer. -/
def Good (k : Nat) (gs : Groups) : Prop := ∀ p ∈ gs, p.1 ∈ cert ∧ k ≤ p.2
def Good0 (gs : Groups) : Prop := ∀ p ∈ gs, p.1 ∈ cert ∧ (p.1 = [] ∨ 1 ≤ p.2)

theorem okP_good : ∀ (ps : Groups) (m : Nat), okV.okP ps = true → Good0 (addLast ps m)
  | [], _, _ => fun _ hp => by cases hp
  | [(Z, n)], m, h => by
    simp only [okV.okP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
    intro p hp
    simp only [addLast, List.mem_singleton] at hp
    subst hp
    exact ⟨h.1, h.2.imp id fun h => by omega⟩
  | (Z, n) :: q :: ps, m, h => by
    simp only [okV.okP, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
    intro p hp
    simp only [addLast, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨h.1.1, Or.inr (by have := h.1.2; omega)⟩
    · exact okP_good (q :: ps) m h.2 p (by simpa only [List.mem_cons] using hp)

/-! ## A sweep over a list of groups -/

theorem groups_visit : ∀ (gs : Groups) (Y : Tape), Good 2 gs →
    (∃ o gs', Good0 gs' ∧ ∀ R : Tape, ∃ S, steps S ⟨gtape gs Y, cons false (app cR R), .F⟩ =
      some ⟨app t6 (rep o wL (gtape gs' Y)), R, .B⟩) ∨
    (∃ C : Word, ∀ R : Tape, ∃ S, steps S ⟨gtape gs Y, cons false (app cR R), .F⟩ =
      some ⟨Y, cons false (app C R), .F⟩) := by
  intro gs Y
  induction gs with
  | nil => intro _; exact Or.inr ⟨cR, fun R => ⟨0, rfl⟩⟩
  | cons p gs ih =>
    intro hg
    obtain ⟨X, n⟩ := p
    obtain ⟨hX, hn⟩ := hg (X, n) (List.mem_cons_self ..)
    simp only at hX hn
    have hv := List.all_eq_true.mp cert_ok X hX
    obtain ⟨a, rfl⟩ : ∃ a, n = 2 + a := ⟨n - 2, by omega⟩
    have eg : gtape ((X, 2 + a) :: gs) Y = app X (rep 2 wL (rep a wL (gtape gs Y))) := by
      simp only [gtape, rep_add]
    rw [eg]
    unfold okV at hv
    split at hv
    · rename_i o ps he
      obtain ⟨hne, s, hs⟩ := visit_turn he
      left
      refine ⟨o, addLast ps a ++ gs, ?_, fun R => ⟨s, ?_⟩⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact okP_good ps a hv p hp
        · obtain ⟨h1, h2⟩ := hg p (List.mem_cons_of_mem _ hp)
          exact ⟨h1, Or.inr (by omega)⟩
      · rw [gtape_addLast ps a gs Y hne]
        exact hs _ R
    · rename_i C o ps he
      obtain ⟨hne, ⟨s1, hs1⟩, s2, hs2⟩ := visit_thru he
      have hin : ∀ R : Tape, steps (s1 + 7 * a) ⟨app X (rep 2 wL (rep a wL (gtape gs Y))), cons false (app cR R), .F⟩ =
          some ⟨gtape gs Y, cons false (app cR (rep a cR (app C R))), .F⟩ := by
        intro R
        have h2 := lm a (gtape gs Y) (app cR (app C R))
        have e : rep a cR (app cR (app C R)) = app cR (rep a cR (app C R)) := by rw [rep_app_comm]; rfl
        rw [e] at h2
        exact steps_seq trans (hs1 _ R) h2
      rcases ih (fun p hp => hg p (List.mem_cons_of_mem _ hp)) with ⟨o', gs', hg', h⟩ | ⟨C', h⟩
      · left
        refine ⟨o, addLast ps (a + o') ++ gs', ?_, fun R => ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact okP_good ps _ hv p hp
          · exact hg' p hp
        · obtain ⟨S, h⟩ := h (rep a cR (app C R))
          have h3 := rm a (rep o' wL (gtape gs' Y)) (app C R)
          have h4 := hs2 (rep a wL (rep o' wL (gtape gs' Y))) R
          rw [gtape_addLast ps _ gs' Y hne, rep_add]
          exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (hin R) h) h3) h4⟩
      · right
        refine ⟨C' ++ ((List.replicate a cR).flatten ++ C), fun R => ?_⟩
        obtain ⟨S, h⟩ := h (rep a cR (app C R))
        rw [← app_app, ← app_app, ← rep_eq]
        exact ⟨_, steps_seq trans (hin R) h⟩
    · cases hv

/-- The record with `n0` blocks at the right end, then the groups, then any tape `Y`. -/
def recG (n0 : Nat) (gs : Groups) (Y : Tape) : Config := ⟨app t6 (rep n0 wL (gtape gs Y)), blank, .B⟩

/-- **One sweep** over groups of `cert` with at least 2 blocks between them: it turns and leaves groups of `cert`, or it
gets past all of them. -/
theorem sweep_groups (n0 : Nat) (gs : Groups) (Y : Tape) (hg : Good 2 gs) :
    (∃ o gs', Good0 gs' ∧ ReachGe trans (recG n0 gs Y) (recG (n0 + o) gs' Y) 1) ∨
    (∃ R : Tape, ReachGe trans (recG n0 gs Y) ⟨Y, cons false R, .F⟩ 1) := by
  have h0 := right_end (rep n0 wL (gtape gs Y))
  have h1 := lm n0 (gtape gs Y) (app cR blank)
  have e : rep n0 cR (app cR blank) = app cR (rep n0 cR blank) := by rw [rep_app_comm]; rfl
  rw [e] at h1
  rcases groups_visit gs Y hg with ⟨o, gs', hg', h⟩ | ⟨C, h⟩
  · obtain ⟨S, h2⟩ := h (rep n0 cR blank)
    have h3 := rm n0 (rep o wL (gtape gs' Y)) blank
    have h := steps_seq trans (steps_seq trans (steps_seq trans h0 h1) h2) h3
    rw [← rep_add] at h
    exact Or.inl ⟨o, gs', hg', _, by omega, h⟩
  · obtain ⟨S, h2⟩ := h (rep n0 cR blank)
    exact Or.inr ⟨_, _, by omega, steps_seq trans (steps_seq trans h0 h1) h2⟩

/-! ## Tidying a list: cancelled groups go, two close groups that form a word of `cert` become one -/

def clean : Groups → Nat × Groups
  | [] => (0, [])
  | (X, n) :: gs => if X = [] then (n + (clean gs).1, (clean gs).2) else (0, (X, n + (clean gs).1) :: (clean gs).2)

theorem clean_tape : ∀ (gs : Groups) (Y : Tape), gtape gs Y = rep (clean gs).1 wL (gtape (clean gs).2 Y)
  | [], _ => rfl
  | (X, n) :: gs, Y => by
    simp only [clean]
    split
    · rename_i h
      subst h
      simp only [gtape, app_nil, clean_tape gs Y, rep_add]
    · simp only [gtape, rep_zero, clean_tape gs Y, rep_add]

theorem clean_good : ∀ (gs : Groups), Good0 gs → Good 1 (clean gs).2
  | [], _ => fun _ hp => by cases hp
  | (X, n) :: gs, h => by
    have ih := clean_good gs fun p hp => h p (List.mem_cons_of_mem _ hp)
    obtain ⟨h1, h2⟩ := h (X, n) (List.mem_cons_self ..)
    simp only [clean]
    split
    · exact ih
    · rename_i hX
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨h1, ?_⟩
        rcases h2 with h2 | h2
        · exact absurd h2 hX
        · simp only at h2 ⊢; omega
      · exact ih p hp

/-- Put `(X, n)` in front, joined with the next group if there is one block between them and the word is in `cert`. -/
def joinC (X : Word) (n : Nat) : Groups → Groups
  | (Z, m) :: r => if n = 1 ∧ 2 ≤ m ∧ X ++ (wL ++ Z) ∈ cert then (X ++ (wL ++ Z), m) :: r else (X, n) :: (Z, m) :: r
  | [] => [(X, n)]

def join : Groups → Groups
  | [] => []
  | (X, n) :: gs => joinC X n (join gs)

theorem join_tape : ∀ (gs : Groups) (Y : Tape), gtape (join gs) Y = gtape gs Y
  | [], _ => rfl
  | (X, n) :: gs, Y => by
    have ih := join_tape gs Y
    simp only [join, gtape]
    rw [← ih]
    generalize join gs = J
    unfold joinC
    split
    · split
      · rename_i h
        obtain ⟨rfl, _⟩ := h
        simp only [gtape, ← app_app, rep_one]
      · rfl
    · rfl

/-- A crowd: somewhere one block stands between a group and the next one, and the two together are no word of `cert`; or
one block stands between the last group and `Y`. -/
def Crowd (gs : Groups) : Prop :=
  ∃ a X b, gs = a ++ (X, 1) :: b ∧ (b = [] ∨ ∃ Z m r, b = (Z, m) :: r ∧ X ++ (wL ++ Z) ∉ cert)

theorem join_good : ∀ (gs : Groups), Good 1 gs → Good 1 (join gs) ∧ (Good 2 (join gs) ∨ Crowd (join gs))
  | [], _ => ⟨(fun _ hp => by cases hp), Or.inl (fun _ hp => by cases hp)⟩
  | (X, n) :: gs, h => by
    obtain ⟨h1, h2⟩ := join_good gs fun p hp => h p (List.mem_cons_of_mem _ hp)
    obtain ⟨hX, hn⟩ := h (X, n) (List.mem_cons_self ..)
    simp only at hX hn
    simp only [join]
    generalize join gs = J at h1 h2
    unfold joinC
    -- a list with one more group in front
    have put : (n = 1 → J = [] ∨ Crowd J ∨ ∃ Z m r, J = (Z, m) :: r ∧ X ++ (wL ++ Z) ∉ cert) →
        Good 1 ((X, n) :: J) ∧ (Good 2 ((X, n) :: J) ∨ Crowd ((X, n) :: J)) := by
      intro hc
      refine ⟨fun p hp => ?_, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hX, hn⟩
        · exact h1 p hp
      · by_cases h1n : n = 1
        · subst h1n
          rcases hc rfl with hc | ⟨a, X', b, e, hb⟩ | hc
          · exact Or.inr ⟨[], X, J, rfl, Or.inl hc⟩
          · exact Or.inr ⟨(X, 1) :: a, X', b, by rw [e]; rfl, hb⟩
          · exact Or.inr ⟨[], X, J, rfl, Or.inr hc⟩
        · rcases h2 with h2 | ⟨a, X', b, e, hb⟩
          · left
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact ⟨hX, by simp only; omega⟩
            · exact h2 p hp
          · exact Or.inr ⟨(X, n) :: a, X', b, by rw [e]; rfl, hb⟩
    split
    · rename_i Z m r
      split
      · rename_i hj
        obtain ⟨_, hm⟩ := h1 (Z, m) (List.mem_cons_self ..)
        refine ⟨fun p hp => ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hj.2.2, hm⟩
          · exact h1 p (List.mem_cons_of_mem _ hp)
        · rcases h2 with h2 | ⟨a, X', b, e, hb⟩
          · left
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact ⟨hj.2.2, (h2 (Z, m) (List.mem_cons_self ..)).2⟩
            · exact h2 p (List.mem_cons_of_mem _ hp)
          · right
            cases a with
            | nil =>
              simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at e
              have := hj.2.1
              omega
            | cons q a =>
              simp only [List.cons_append, List.cons.injEq] at e
              obtain ⟨_, rfl⟩ := e
              exact ⟨(_, m) :: a, X', b, rfl, hb⟩
      · rename_i hj
        refine put fun h1n => Or.inr ?_
        by_cases h2m : 2 ≤ m
        · exact Or.inr ⟨Z, m, r, rfl, fun hc => hj ⟨h1n, h2m, hc⟩⟩
        · rcases h2 with h2 | h2
          · exact absurd (h2 (Z, m) (List.mem_cons_self ..)).2 h2m
          · exact Or.inl h2
    · exact put fun _ => Or.inl rfl

/-! ## Halting needs a crowd -/

/-- From a record with groups of `cert` at least 2 blocks apart, for every `k`: such a record is reached after at least
`k` steps, or a crowd is reached, or the head gets past all the groups. -/
theorem goes_on (n0 : Nat) (gs : Groups) (Y : Tape) (hg : Good 2 gs) : ∀ k : Nat,
    (∃ n0' gs', Good 2 gs' ∧ ReachGe trans (recG n0 gs Y) (recG n0' gs' Y) k) ∨
    (∃ n0' gs', Good 1 gs' ∧ Crowd gs' ∧ ReachGe trans (recG n0 gs Y) (recG n0' gs' Y) 0) ∨
    (∃ R : Tape, ReachGe trans (recG n0 gs Y) ⟨Y, cons false R, .F⟩ 0)
  | 0 => Or.inl ⟨n0, gs, hg, ReachGe.refl trans _⟩
  | k + 1 => by
    rcases goes_on n0 gs Y hg k with ⟨n1, g1, h1, r1⟩ | h | h
    · rcases sweep_groups n1 g1 Y h1 with ⟨o, g2, h2, r2⟩ | ⟨R, r2⟩
      · have hj := join_good _ (clean_good g2 h2)
        have e : recG (n1 + o) g2 Y = recG (n1 + o + (clean g2).1) (join (clean g2).2) Y := by
          unfold recG
          rw [join_tape, clean_tape g2 Y, ← rep_add]
        rw [e] at r2
        rcases hj.2 with hj2 | hj2
        · exact Or.inl ⟨_, _, hj2, r1.trans trans r2⟩
        · exact Or.inr (Or.inl ⟨_, _, hj.1, hj2, (r1.trans trans r2).mono trans (Nat.zero_le _)⟩)
      · exact Or.inr (Or.inr ⟨R, (r1.trans trans r2).mono trans (Nat.zero_le _)⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem no_more : ∀ (N : Nat) (c d : Config), TM.steps trans N c = some d → TM.step trans d = none →
    TM.steps trans (N + 1) c = none
  | 0, c, d, h, hd => by
    simp only [TM.steps, Option.some.injEq] at h
    subst h
    simp only [TM.steps, hd]
  | N + 1, c, d, h, hd => by
    cases e : TM.step trans c with
    | none => simp only [TM.steps, e] at h; cases h
    | some c' =>
      rw [steps_succ_of_step trans _ e] at h ⊢
      exact no_more N c' d h hd

/-- **A halt needs a crowd.**  If the machine halts from a record whose groups are in `cert` and at least 2 blocks apart,
then it reaches a crowd or gets past all the groups before. -/
theorem halt_needs_crowd (n0 : Nat) (gs : Groups) (Y : Tape) (hg : Good 2 gs)
    (hh : Halts trans (recG n0 gs Y)) :
    (∃ n0' gs', Good 1 gs' ∧ Crowd gs' ∧ ∃ S, steps S (recG n0 gs Y) = some (recG n0' gs' Y)) ∨
    (∃ (R : Tape) (S : Nat), steps S (recG n0 gs Y) = some ⟨Y, cons false R, .F⟩) := by
  obtain ⟨N, d, h1, h2⟩ := hh
  rcases goes_on n0 gs Y hg (N + 1) with ⟨_, _, _, r⟩ | ⟨a, b, h, h', S, _, r⟩ | ⟨R, S, _, r⟩
  · obtain ⟨e, he⟩ := r.runs trans
    rw [no_more N _ _ h1 h2] at he
    cases he
  · exact Or.inl ⟨a, b, h, h', S, r⟩
  · exact Or.inr ⟨R, S, r⟩

/-- Two single walls are never the pair that makes a crowd. -/
theorem crowd_not_two {X Z : Word} (h : X ++ (wL ++ Z) ∉ cert) :
    ¬ ∃ s < 10, ∃ t < 10, X = wlit s ∧ Z = wlit t := by
  rintro ⟨s, hs, t, ht, rfl, rfl⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp pair_mem s (List.mem_range.mpr hs)) t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true, List.contains_iff_mem] at this
  exact h this.2

/-- A list of single walls at least 2 blocks apart is such a record. -/
theorem walls_good (ws : List (Nat × Nat)) (h : ∀ p ∈ ws, p.1 < 10 ∧ 2 ≤ p.2) :
    Good 2 (ws.map fun p => (wlit p.1, p.2)) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  obtain ⟨h1, h2⟩ := h p hp
  have := List.all_eq_true.mp (List.all_eq_true.mp pair_mem p.1 (List.mem_range.mpr h1)) 0 (by decide)
  simp only [Bool.and_eq_true, List.contains_iff_mem] at this
  exact ⟨this.1.1, h2⟩

end H66058

#print axioms H66058.halt_needs_crowd
