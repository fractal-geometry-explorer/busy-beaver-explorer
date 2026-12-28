import QueueMap

/-!
# Many visits to a word of walls at once

The tape right of the head is cut into words of walls, with settled tokens behind each.  A word is a list of cells.  What
the rest of the tape does while the head visits it is written as a stream: `0` is one visit, `x + 1` is a token `x` that the
rest then shows (`Flow s Z Z'`: the rest `Z` gives the stream `s` and is `Z'` in the end).

* `visitW`, `frontW`: one visit to a word, and one wall that is sent into it, by running the machine on the cells.  The head may
  pass the word to the right only at its edge, as into a row of tokens; the third number counts these visits to the rest.
* `Does w s t out w'`: while the rest gives the stream `s` and then gets `t` visits more, the word `w` gives the stream `out`
  and is `w'` in the end.  `Does.comp` puts two of these one after the other, so `n` copies of a stream can be done by doubling.
* `next_det`: what a visit leaves is determined by the tape.
-/

namespace H124153.Far

open TM

/-! ## Streams -/

/-- A stream: `0` is a visit, `x + 1` the token `x`. -/
abbrev Pat := List Nat

/-- Visits in a stream. -/
def nv (s : Pat) : Nat := s.count 0

/-- Tokens in a stream. -/
def toc : Pat → List Nat
  | [] => []
  | 0 :: s => toc s
  | (x + 1) :: s => x :: toc s

def syms (e : List Nat) : Pat := e.map (· + 1)

/-- The tape `Z` gives the stream `s` and is `Z'` then. -/
def Flow : Pat → Tape → Tape → Prop
  | [], Z, Z' => Z = Z'
  | 0 :: s, Z, Z' => ∃ Z1, Next Z Z1 ∧ Flow s Z1 Z'
  | (x + 1) :: s, Z, Z' => ∃ Z1, Z = app (tk x) Z1 ∧ Flow s Z1 Z'

@[simp] theorem nv_nil : nv [] = 0 := rfl
@[simp] theorem nv_zero (s : Pat) : nv (0 :: s) = nv s + 1 := by simp [nv]
@[simp] theorem nv_succ (x : Nat) (s : Pat) : nv ((x + 1) :: s) = nv s := by simp [nv]
@[simp] theorem nv_append (a b : Pat) : nv (a ++ b) = nv a + nv b := by simp [nv]

theorem toc_append : ∀ a b : Pat, toc (a ++ b) = toc a ++ toc b
  | [], _ => rfl
  | 0 :: a, b => toc_append a b
  | (x + 1) :: a, b => congrArg (x :: ·) (toc_append a b)

theorem flow_append : ∀ {a b : Pat} {Z Z' : Tape}, Flow (a ++ b) Z Z' ↔ ∃ Y, Flow a Z Y ∧ Flow b Y Z'
  | [], b, Z, Z' => ⟨fun h => ⟨Z, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩
  | 0 :: a, b, Z, Z' => by
    constructor
    · rintro ⟨Z1, h, h'⟩
      obtain ⟨Y, h1, h2⟩ := flow_append.mp h'
      exact ⟨Y, ⟨Z1, h, h1⟩, h2⟩
    · rintro ⟨Y, ⟨Z1, h, h1⟩, h2⟩
      exact ⟨Z1, h, flow_append.mpr ⟨Y, h1, h2⟩⟩
  | (x + 1) :: a, b, Z, Z' => by
    constructor
    · rintro ⟨Z1, h, h'⟩
      obtain ⟨Y, h1, h2⟩ := flow_append.mp h'
      exact ⟨Y, ⟨Z1, h, h1⟩, h2⟩
    · rintro ⟨Y, ⟨Z1, h, h1⟩, h2⟩
      exact ⟨Z1, h, flow_append.mpr ⟨Y, h1, h2⟩⟩

theorem on_tokens (a b : List Nat) (Z : Tape) : app (tT (a ++ b)) Z = app (tT a) (app (tT b) Z) := by
  rw [tT_append, ← app_app]

theorem token_on (x : Nat) (l : List Nat) (Z : Tape) : app (tT (x :: l)) Z = app (tk x) (app (tT l) Z) := by
  rw [tT, ← app_app]

/-- All visits of a stream can be made first; then its tokens are there. -/
theorem flow_first : ∀ {s : Pat} {Z Z' : Tape}, Flow s Z Z' → Nexts (nv s) Z (app (tT (toc s)) Z')
  | [], _, _, h => by cases h; exact .zero _
  | 0 :: s, _, _, ⟨_, h, h'⟩ => by rw [nv_zero]; exact .succ h (flow_first h')
  | (x + 1) :: s, _, _, ⟨_, h, h'⟩ => by
    subst h
    rw [nv_succ, toc, token_on]
    have := nexts_tokens [x] (flow_first h')
    simpa only [tT, List.append_nil] using this

/-- Tokens alone are a stream. -/
theorem flow_tokens : ∀ {s : Pat}, nv s = 0 → ∀ Z, Flow s (app (tT (toc s)) Z) Z
  | [], _, _ => rfl
  | 0 :: s, h, _ => by simp at h
  | (x + 1) :: s, h, Z => ⟨_, token_on x _ Z, flow_tokens (by simpa using h) Z⟩

theorem nv_syms : ∀ e, nv (syms e) = 0
  | [] => rfl
  | x :: e => by rw [syms, List.map_cons, nv_succ]; exact nv_syms e

theorem toc_syms : ∀ e, toc (syms e) = e
  | [] => rfl
  | x :: e => congrArg (x :: ·) (toc_syms e)

theorem flow_syms (e : List Nat) (Z : Tape) : Flow (syms e) (app (tT e) Z) Z := by
  have := flow_tokens (nv_syms e) Z
  rwa [toc_syms] at this

/-- The first `k` visits taken out of a stream. -/
def dropV : Nat → Pat → Pat
  | _, [] => []
  | 0, x :: s => x :: s
  | k + 1, 0 :: s => dropV k s
  | k + 1, (x + 1) :: s => (x + 1) :: dropV (k + 1) s

theorem flow_drop : ∀ (k : Nat) {s : Pat} {Z Z' : Tape}, k ≤ nv s → Flow s Z Z' → ∃ Y, Nexts k Z Y ∧ Flow (dropV k s) Y Z'
  | 0, [], _, _, _, h => ⟨_, .zero _, h⟩
  | 0, _ :: _, _, _, _, h => ⟨_, .zero _, h⟩
  | k + 1, [], _, _, hk, _ => by simp at hk
  | k + 1, 0 :: s, _, _, hk, ⟨_, h, h'⟩ => by
    obtain ⟨Y, h1, h2⟩ := flow_drop k (by simpa using hk) h'
    exact ⟨Y, .succ h h1, h2⟩
  | k + 1, (x + 1) :: s, _, _, hk, ⟨_, h, h'⟩ => by
    subst h
    obtain ⟨Y, h1, h2⟩ := flow_drop (k + 1) (by simpa using hk) h'
    refine ⟨app (tk x) Y, ?_, Y, rfl, h2⟩
    have := nexts_tokens [x] h1
    simpa only [tT, List.append_nil] using this

theorem Nexts.split : ∀ {a b : Nat} {R S : Tape}, Nexts (a + b) R S → ∃ T, Nexts a R T ∧ Nexts b T S
  | 0, b, R, S, h => ⟨R, .zero _, by rwa [Nat.zero_add] at h⟩
  | a + 1, b, R, S, h => by
    rw [Nat.add_right_comm] at h
    cases h with
    | succ h h' =>
      obtain ⟨T, h1, h2⟩ := Nexts.split h'
      exact ⟨T, .succ h h1, h2⟩

/-- `n` copies of a stream. -/
def pwr : Nat → Pat → Pat
  | 0, _ => []
  | n + 1, p => p ++ pwr n p

theorem pwr_add (a b : Nat) (p : Pat) : pwr (a + b) p = pwr a p ++ pwr b p := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.add_right_comm, pwr, ih, pwr, List.append_assoc]

theorem nv_pwr (n : Nat) (p : Pat) : nv (pwr n p) = n * nv p := by
  induction n with
  | zero => simp [pwr]
  | succ n ih => rw [pwr, nv_append, ih, Nat.succ_mul, Nat.add_comm]

/-! ## Words of cells -/

/-- Cells as the binary digits of a number, the first cell lowest. -/
structure Word where
  n : Nat
  len : Nat
  deriving DecidableEq

instance : Hashable Word := ⟨fun w => mixHash (UInt64.ofNat (w.n % 2147483629)) (UInt64.ofNat w.len)⟩

namespace Word

def cells (w : Word) : List Bool := (List.range w.len).map w.n.testBit

def on (w : Word) (Y : Tape) : Tape := app w.cells Y

def ofList (l : List Bool) : Word := ⟨l.foldr (fun b n => 2 * n + b.toNat) 0, l.length⟩

def append (a b : Word) : Word := ⟨(a.n % 2 ^ a.len) ||| (b.n <<< a.len), a.len + b.len⟩

/-- A token as a word. -/
def tok : Nat → Word
  | 0 => ⟨10, 5⟩
  | 1 => ⟨682, 11⟩
  | 2 => ⟨43690, 17⟩
  | x => ofList (tk x)

def push (w : Word) (x : Nat) : Word := w.append (tok x)

theorem cells_ofList (l : List Bool) : (ofList l).cells = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [cells, ofList, List.length_cons, List.foldr_cons, List.range_succ_eq_map, List.map_cons, List.map_map] at ih ⊢
    have e0 : (2 * List.foldr (fun b n => 2 * n + b.toNat) 0 l + b.toNat).testBit 0 = b := by
      cases b <;> simp [Nat.testBit_zero] <;> omega
    rw [e0]
    congr 1
    conv => rhs; rw [← ih]
    apply List.map_congr_left
    intro i _
    show Nat.testBit _ (i + 1) = _
    rw [Nat.testBit_succ]
    congr 1
    cases b <;> simp <;> omega

theorem cells_append (a b : Word) : (a.append b).cells = a.cells ++ b.cells := by
  simp only [cells, append, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi := List.mem_range.mp hi
    rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    simp [hi, Nat.not_le.mpr hi]
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    simp [Nat.not_lt.mpr (Nat.le_add_right a.len i)]

theorem cells_tok : ∀ x, (tok x).cells = tk x
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | _ + 3 => cells_ofList _

theorem on_append (a b : Word) (Y : Tape) : (a.append b).on Y = a.on (b.on Y) := by
  rw [on, cells_append, ← app_app]; rfl

theorem on_push (w : Word) (x : Nat) (Y : Tape) : (w.push x).on Y = w.on (app (tk x) Y) := by
  rw [push, on_append]; exact congrArg w.on (by rw [on, cells_tok])

theorem on_ofList (l : List Bool) (Y : Tape) : (ofList l).on Y = app l Y := by rw [on, cells_ofList]

theorem on_empty {w : Word} (h : w.len = 0) (Y : Tape) : w.on Y = Y := by simp [on, cells, h]

end Word

/-! ## One visit to a word -/

/-- The cells between the word and the rest: a rest that has been visited begins with `010`. -/
def edge : Nat → List Bool
  | 0 => []
  | _ + 1 => [false, true, false]

/-- The machine on the cells of a word (`l` left of the head, nearest first; `r` from the head on), until it leaves them on the left in state A.  At the
right edge behind `011` in state A it visits the rest; `t` counts these visits. -/
def vrun : Nat → List Bool → List Bool → St → Nat → Option (List Bool × Nat)
  | 0, _, _, _, _ => none
  | f + 1, l, r, q, t =>
    if q = .A ∧ r = edge t ∧ l.take 3 = cT then
      match l.drop 3 with
      | [] => some ([], t + 1)
      | c :: l => vrun f l [c] .A (t + 1)
    else match r with
      | [] => none
      | a :: r => match trans q a with
        | none => none
        | some (w, .R, q) => vrun f (w :: l) r q t
        | some (w, .L, q) => match l with
          | c :: l => vrun f l (c :: w :: r) q t
          | [] => if q = .A then some (w :: r, t) else none

theorem one_step {c c' : Config} (h : step c = some c') : steps 1 c = some c' := steps_succ_of_step trans 0 h

/-- `X` is the rest `Y`, up to the cells of `edge`. -/
def Rest (t : Nat) (Y X : Tape) : Prop := Y = app (edge t) X

theorem vrun_sound : ∀ (f : Nat) {l r : List Bool} {q : St} {t : Nat} {r' : List Bool} {t' : Nat}, vrun f l r q t = some (r', t') →
    ∃ k, t' = t + k ∧ ∀ {Y Y' X : Tape}, Rest t Y X → Nexts k Y Y' → ∃ n X', Rest t' Y' X' ∧
      ∀ L, steps n ⟨app l L, app r X, q⟩ = some (lcfg L (app r' X') .A)
  | 0, _, _, _, _, _, _, h => by cases h
  | f + 1, l, r, q, t, r', t', h => by
    unfold vrun at h
    split at h
    · rename_i c
      obtain ⟨rfl, rfl, e⟩ := c
      have visit : ∀ {Y Y1 X : Tape}, Rest t Y X → Next Y Y1 → ∃ n Q, Rest (t + 1) Y1 Q ∧
          ∀ L, steps n ⟨app l L, app (edge t) X, .A⟩ = some (lcfg (app (l.drop 3) L) Q .A) := by
        rintro Y Y1 X hX ⟨Q, ⟨n, h⟩, rfl⟩
        refine ⟨n, Q, rfl, fun L => ?_⟩
        rw [← hX]
        have e' : app l L = app cT (app (l.drop 3) L) := by rw [app_app, ← e, List.take_append_drop]
        rw [e']
        exact h _
      split at h
      · rename_i e3
        cases h
        refine ⟨1, rfl, fun {Y Y' X} hX hY => ?_⟩
        cases hY with
        | succ h1 h2 =>
          cases h2
          obtain ⟨n, Q, hQ, h⟩ := visit hX h1
          rw [e3] at h
          exact ⟨n, Q, hQ, h⟩
      · rename_i c l' e3
        obtain ⟨k, rfl, ih⟩ := vrun_sound f h
        refine ⟨k + 1, by omega, fun {Y Y' X} hX hY => ?_⟩
        cases hY with
        | succ h1 h2 =>
          obtain ⟨n, Q, hQ, h⟩ := visit hX h1
          obtain ⟨n', X', hX', h'⟩ := ih hQ h2
          rw [e3] at h
          exact ⟨n + n', X', hX', fun L => steps_seq trans (h L) (h' L)⟩
    · split at h
      · cases h
      · rename_i a r
        split at h
        · cases h
        · rename_i w q' ht
          obtain ⟨k, e, ih⟩ := vrun_sound f h
          refine ⟨k, e, fun hX hY => ?_⟩
          obtain ⟨n, X', hX', h⟩ := ih hX hY
          refine ⟨1 + n, X', hX', fun L => steps_seq trans (one_step ?_) (h L)⟩
          simp only [TM.step, app_cons, cons_zero, ht]
          rfl
        · rename_i w q' ht
          split at h
          · obtain ⟨k, e, ih⟩ := vrun_sound f h
            refine ⟨k, e, fun hX hY => ?_⟩
            obtain ⟨n, X', hX', h⟩ := ih hX hY
            refine ⟨1 + n, X', hX', fun L => steps_seq trans (one_step ?_) (h L)⟩
            simp only [TM.step, app_cons, cons_zero, ht]
            rfl
          · split at h
            · rename_i hq
              cases h
              subst hq
              refine ⟨0, rfl, fun {Y Y' X} hX hY => ?_⟩
              cases hY
              refine ⟨1, X, hX, fun L => one_step ?_⟩
              simp only [TM.step, app_cons, cons_zero, ht]
              rfl
            · cases h

/-- The cells `010` of `edge` cut off at the end. -/
def strip (t : Nat) (r : List Bool) : Option (List Bool) :=
  let r0 := r.take (r.length - (edge t).length)
  if r0 ++ edge t = r then some r0 else none

theorem strip_sound {t : Nat} {r r' : List Bool} (h : strip t r = some r') {Y X : Tape} (hX : Rest t Y X) : app r X = app r' Y := by
  unfold strip at h
  dsimp only at h
  split at h
  · rename_i e
    cases h
    rw [hX, app_app, e]
  · cases h

/-- How often the cells begin with `01`. -/
def pairs01 : List Bool → Nat × List Bool
  | false :: true :: s => ((pairs01 s).1 + 1, (pairs01 s).2)
  | s => (0, s)

/-- The settled tokens at the beginning, and the other cells. -/
def cutl : Nat → List Bool → List Nat × List Bool
  | 0, s => ([], s)
  | f + 1, s =>
    match pairs01 s with
    | (k, false :: s') =>
      if k % 3 = 2 ∧ (s' = [] ∨ s'.take 3 = [false, true, false]) then
        let a := cutl f s'
        (k / 3 :: a.1, a.2)
      else ([], s)
    | _ => ([], s)

/-- The cells as tokens and a word. -/
def cutW (r : List Bool) : Option (List Nat × Word) :=
  let a := cutl r.length r
  if tT a.1 ++ a.2 = r then some (a.1, .ofList a.2) else none

theorem cutW_sound {r : List Bool} {e : List Nat} {w : Word} (h : cutW r = some (e, w)) (Y : Tape) : app r Y = app (tT e) (w.on Y) := by
  unfold cutW at h
  dsimp only at h
  split at h
  · rename_i c
    cases h
    rw [Word.on_ofList, app_app, c]
  · cases h

/-- One visit: the tokens in front, the word, and the visits to the rest. -/
def visitW (w : Word) : Option (List Nat × Word × Nat) :=
  match vrun 100000000 cT w.cells .A 0 with
  | none => none
  | some (r, t) => match strip t ([false, true, false] ++ r) with
    | none => none
    | some r => (cutW r).map fun a => (a.1, a.2, t)

theorem visitW_sound {w w' : Word} {e : List Nat} {t : Nat} (h : visitW w = some (e, w', t)) {Y Y' : Tape} (hY : Nexts t Y Y') :
    Next (w.on Y) (app (tT e) (w'.on Y')) := by
  unfold visitW at h
  split at h
  · cases h
  · rename_i r t' h1
    split at h
    · cases h
    · rename_i r2 h2
      obtain ⟨⟨e', w2⟩, h3, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      obtain ⟨k, e, hr⟩ := vrun_sound _ h1
      rw [Nat.zero_add] at e
      subst e
      obtain ⟨n, X', hX', h⟩ := hr (rfl : Rest 0 Y Y) hY
      refine ⟨app r X', ⟨n, h⟩, ?_⟩
      rw [← cutW_sound h3, ← strip_sound h2 hX', ← app_app]

/-- One wall sent into a word. -/
def frontW (w : Word) : Option (List Nat × Word × Nat) :=
  match vrun 100000000 cN w.cells .A 0 with
  | none => none
  | some (r, t) => if r.take 4 = cN then
      match strip t (r.drop 4) with
      | none => none
      | some r => (cutW r).map fun a => (a.1, a.2, t)
    else none

theorem frontW_sound {w w' : Word} {e : List Nat} {t : Nat} (h : frontW w = some (e, w', t)) {Y Y' : Tape} (hY : Nexts t Y Y') :
    Front (w.on Y) (app (tT e) (w'.on Y')) := by
  unfold frontW at h
  split at h
  · cases h
  · rename_i r t' h1
    split at h
    · rename_i hr4
      split at h
      · cases h
      · rename_i r2 h2
        obtain ⟨⟨e', w2⟩, h3, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        obtain ⟨k, e, hr⟩ := vrun_sound _ h1
        rw [Nat.zero_add] at e
        subst e
        obtain ⟨n, X', hX', h⟩ := hr (rfl : Rest 0 Y Y) hY
        refine ⟨n, fun L => (h L).trans ?_⟩
        rw [← cutW_sound h3, ← strip_sound h2 hX']
        show _ = some (lcfg L (app cN _) St.A)
        rw [← hr4, app_app, List.take_append_drop]
    · cases h

/-! ## A word while the rest gives a stream -/

/-- While the rest gives `s` and then gets `t` visits more, the word `w` gives `out` and is `w'` then. -/
def Does (w : Word) (s : Pat) (t : Nat) (out : Pat) (w' : Word) : Prop :=
  ∀ Z Z1 Y : Tape, Flow s Z Z1 → Nexts t Z1 Y → Flow out (w.on Z) (w'.on Y)

theorem Does.refl (w : Word) : Does w [] 0 [] w := by
  intro Z Z1 Y h h'; cases h; cases h'; rfl

theorem Does.visit {w w' : Word} {e : List Nat} {t : Nat} (h : visitW w = some (e, w', t)) : Does w [] t (0 :: syms e) w' := by
  intro Z Z1 Y h1 h2
  cases h1
  exact ⟨_, visitW_sound h h2, flow_syms e _⟩

theorem Does.push {w w' : Word} {x t : Nat} {s out : Pat} (h : Does (w.push x) s t out w') : Does w ((x + 1) :: s) t out w' := by
  rintro Z Z1 Y ⟨Z2, rfl, h1⟩ h2
  rw [← Word.on_push]
  exact h _ _ _ h1 h2

theorem Does.comp {w w1 w2 : Word} {s s' o o' : Pat} {t t' : Nat} (h : Does w s t o w1) (h' : Does w1 s' t' o' w2)
    (c : t = 0 ∨ nv s' = 0) : Does w (s ++ s') (t + t') (o ++ o') w2 := by
  intro Z Z1 Y h1 h2
  obtain ⟨Y1, h1, h3⟩ := flow_append.mp h1
  obtain ⟨Y2, h2, h4⟩ := Nexts.split h2
  rw [flow_append]
  rcases c with rfl | c
  · cases h2
    exact ⟨_, h _ _ _ h1 (.zero _), h' _ _ _ h3 h4⟩
  · have e := flow_first h3
    rw [c] at e
    cases e
    exact ⟨_, h _ _ _ h1 (nexts_tokens _ h2), h' _ _ _ (flow_tokens c _) h4⟩

/-- The visits that the word makes come out of the stream. -/
theorem Does.inner {w w1 w2 : Word} {s o o' : Pat} {t t' : Nat} (h : Does w [] t o w1) (h' : Does w1 (dropV t s) t' o' w2)
    (c : t ≤ nv s) : Does w s t' (o ++ o') w2 := by
  intro Z Z1 Y h1 h2
  obtain ⟨Y1, h3, h4⟩ := flow_drop t c h1
  exact flow_append.mpr ⟨_, h _ _ _ (rfl : Flow [] Z Z) h3, h' _ _ _ h4 h2⟩

/-- A word takes tokens in. -/
def pushAll (w : Word) : Pat → Word
  | [] => w
  | 0 :: s => pushAll w s
  | (x + 1) :: s => pushAll (w.push x) s

theorem on_pushAll : ∀ (s : Pat) (w : Word) (Z : Tape), (pushAll w s).on Z = w.on (app (tT (toc s)) Z)
  | [], _, _ => rfl
  | 0 :: s, w, Z => on_pushAll s w Z
  | (x + 1) :: s, w, Z => by rw [pushAll, on_pushAll s, Word.on_push, toc, token_on]

theorem Does.tokens (w : Word) {s : Pat} (h : nv s = 0) : Does w s 0 [] (pushAll w s) := by
  intro Z Z1 Y h1 h2
  cases h2
  have e := flow_first h1
  rw [h] at e
  cases e
  exact (on_pushAll s w Z1).symm

/-! ## A visit is determined by the tape -/

/-- Left of the head on this word the machine halts after 31 steps and does not come back. -/
def dead : List Bool := [true, true, true, false, false, true, false, true, true, false]

def look (c : Config) : St × List Bool := (c.st, (List.range 12).map c.l)

theorem dead_steps (Q : Tape) : steps 32 (lcfg (app dead blank) Q .A) = none := rfl

theorem dead_away (Q : Tape) : ∀ d, d < 31 →
    (steps (d + 1) (lcfg (app dead blank) Q .A)).map look ≠ some (look (lcfg (app dead blank) blank .A)) := by
  have h : (List.range 31).all (fun d => (steps (d + 1) (lcfg (app dead blank) Q .A)).map look
      != some (look (lcfg (app dead blank) blank .A))) = true := rfl
  intro d hd
  have := List.all_eq_true.mp h d (List.mem_range.mpr hd)
  simpa using this

theorem steps_add (b : Nat) : ∀ (a : Nat) (c : Config), steps (a + b) c = (steps a c).bind (steps b)
  | 0, c => by rw [Nat.zero_add]; rfl
  | a + 1, c => by
    rw [Nat.add_right_comm]
    cases e : step c with
    | none =>
      have h : ∀ n, steps (n + 1) c = none := fun n => by simp only [TM.steps, e]
      rw [h, h]; rfl
    | some c' =>
      have h : ∀ n, steps (n + 1) c = steps n c' := fun n => steps_succ_of_step trans n e
      rw [h, h]; exact steps_add b a c'

theorem next_det {R S T : Tape} (h : Next R S) (h' : Next R T) : S = T := by
  obtain ⟨Q, ⟨n, h⟩, rfl⟩ := h
  obtain ⟨Q', ⟨m, h'⟩, rfl⟩ := h'
  have key : ∀ {n m : Nat} {Q Q' : Tape}, n ≤ m → steps n ⟨app [true, true, false] (app dead blank), R, .A⟩ = some (lcfg (app dead blank) Q .A) →
      steps m ⟨app [true, true, false] (app dead blank), R, .A⟩ = some (lcfg (app dead blank) Q' .A) → Q = Q' := by
    intro n m Q Q' hnm h h'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hd : steps d (lcfg (app dead blank) Q .A) = some (lcfg (app dead blank) Q' .A) := by
      rw [steps_add, h] at h'
      exact h'
    cases d with
    | zero =>
      have e := congrArg Cfg.r (Option.some.inj hd)
      exact congrArg tail e
    | succ d =>
      exfalso
      by_cases c : d < 31
      · exact dead_away Q d c (by rw [hd]; rfl)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp c)
        have hd := (steps_congr trans (show 31 + k + 1 = 32 + k by omega) hd).symm.trans (steps_add k 32 _)
        rw [dead_steps] at hd
        cases hd
  rcases Nat.le_total n m with c | c
  · rw [key c (h _) (h' _)]
  · rw [key c (h' _) (h _)]

theorem nexts_det : ∀ {n : Nat} {R S T : Tape}, Nexts n R S → Nexts n R T → S = T
  | 0, _, _, _, .zero _, .zero _ => rfl
  | n + 1, _, _, _, .succ h h1, .succ h' h1' => by cases next_det h h'; exact nexts_det h1 h1'

/-- Tapes with equally long words in front. -/
theorem app_cancel : ∀ {u v : List Bool} {S T : Tape}, u.length = v.length → app u S = app v T → S = T
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, e, h => app_cancel (Nat.succ.inj e) (congrArg tail h)

#print axioms next_det
#print axioms Does.visit

end H124153.Far
