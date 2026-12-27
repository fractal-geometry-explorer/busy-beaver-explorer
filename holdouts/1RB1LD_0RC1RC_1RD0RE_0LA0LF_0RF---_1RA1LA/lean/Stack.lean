import Round

/-!
# The zones 1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA can reach, up to a bound on the cells a round reads

A round rewrites the right end of the zone, so the zone (blocks, the nearest first) is a stack, and `n mod 4` is all a round keeps
of the length of the body.  An automaton `A` accepts zones: node 0 is the blank left end, node `1 + c` the right end of a zone with
`n = c mod 4`.  `check D A = some cuts` says: for every zone `A` accepts and every `n ≥ 168` that goes with it, the round either
reads more than `D` cells of the zone, which then starts with a word of `cuts`, or ends in a zone that `A` accepts again.
So a halt needs a round that reads more than `D` cells (`Good.halts`).  `build D` finds such an automaton; nothing about it is
proved, its result is checked.
-/

namespace H179721
namespace Rd

open TM

/-- `A[q]`: the pairs (block, next node). -/
abbrev Aut := Array (List (Nat × Nat))

def Acc (A : Aut) : Nat → List Nat → Prop
  | q, [] => q = 0
  | q, x :: t => q ≠ 0 ∧ ∃ p, (x, p) ∈ A.getD q [] ∧ Acc A p t

/-- A round starts with the zone `ws` and `n ≥ 168` units, and `A` accepts. -/
def Good (A : Aut) (n : Nat) (ws : List Nat) : Prop := N ≤ n ∧ Acc A (1 + n % 4) ws

/-- Is there a path from `p` to `q` along `u`? -/
def path (A : Aut) (q : Nat) : Nat → List Nat → Bool
  | p, [] => p == q
  | p, x :: t => p != 0 && (A.getD p []).any fun e => e.1 == x && path A q e.2 t

theorem path_acc (A : Aut) (q : Nat) (ws : List Nat) (h : Acc A q ws) :
    ∀ (u : List Nat) (p : Nat), path A q p u = true → Acc A p (u ++ ws)
  | [], p, hp => by simp only [path, beq_iff_eq] at hp; subst hp; exact h
  | x :: t, p, hp => by
    simp only [path, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq] at hp
    obtain ⟨h0, ⟨y, p'⟩, he, hx, hp'⟩ := hp
    simp only at hx hp'; subst hx
    exact ⟨h0, p', he, path_acc A q ws h t p' hp'⟩

abbrev Cuts := List (Nat × List Nat)

/-- The round on the whole zone `s`. -/
def botOk (A : Aut) (r : Nat) (s : List Nat) : Bool :=
  match (round true s r).val with
  | .inr (u, a) => decide (N ≤ a) && path A 0 (1 + a % 4) u
  | .inl _ => false

/-- The rounds with `n = r mod 8` on zones that start with `s` and go on from a node of `Q`. -/
def explore (D : Nat) (A : Aut) (r : Nat) : Nat → List Nat → List Nat → Option Cuts
  | 0, _, _ => none
  | f + 1, s, Q =>
    if D < (cells s).length then some [(r, s)] else
    if !(!Q.contains 0 || botOk A r s) then none else
      let Q1 := Q.filter (· != 0)
      if Q1.isEmpty then some [] else
      match (round false s r).val with
      | .inr (u, a) => if decide (N ≤ a) && Q1.all fun q => path A q (1 + a % 4) u then some [] else none
      | .inl _ =>
        let es := Q1.flatMap fun q => A.getD q []
        (es.map Prod.fst).eraseDups.foldr (fun x acc =>
          match acc, explore D A r f (s ++ [x]) ((es.filter fun e => e.1 == x).map Prod.snd).eraseDups with
          | some a, some b => some (b ++ a)
          | _, _ => none) (some [])

/-- What a check gives for a round. -/
def Concl (A : Aut) (C : Cuts) (n : Nat) (ws : List Nat) : Prop :=
  (∃ p, (n % 8, p) ∈ C ∧ p <+: ws) ∨
  ∃ t n' ws', 1 ≤ t ∧ steps t (start n (app (cells ws) blank)) = some (start n' (app (cells ws') blank)) ∧ Good A n' ws'

theorem Concl.mono {A : Aut} {C C' : Cuts} {n ws} (h : ∀ x ∈ C, x ∈ C') : Concl A C n ws → Concl A C' n ws
  | .inl ⟨p, hp, h'⟩ => .inl ⟨p, h _ hp, h'⟩
  | .inr h' => .inr h'

theorem cells_append (a b : List Nat) : cells (a ++ b) = cells a ++ cells b := by
  induction a with
  | nil => rfl
  | cons x t ih => simp [cells, ih]

theorem foldr_some {α : Type} (g : α → Option Cuts) : ∀ (l : List α) (C : Cuts),
    l.foldr (fun x acc => match acc, g x with
      | some a, some b => some (b ++ a)
      | _, _ => none) (some []) = some C → ∀ x ∈ l, ∃ c, g x = some c ∧ ∀ y ∈ c, y ∈ C
  | [], _, _, x, hx => by cases hx
  | a :: l, C, h, x, hx => by
    simp only [List.foldr_cons] at h
    split at h
    · rename_i a' b' ha hb
      injection h with h; subst h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b', hb, fun y hy => List.mem_append_left _ hy⟩
      · obtain ⟨c, h1, h2⟩ := foldr_some g l a' ha x hx
        exact ⟨c, h1, fun y hy => List.mem_append_right _ (h2 y hy)⟩
    · cases h

theorem explore_sound (D : Nat) (A : Aut) (r : Nat) (hr : r < 8) : ∀ (f : Nat) (s Q : List Nat) (C : Cuts),
    explore D A r f s Q = some C → ∀ (x q : Nat) (ws : List Nat), q ∈ Q → Acc A q ws → Concl A C (N + r + 8 * x) (s ++ ws)
  | 0, _, _, _, h => by cases h
  | f + 1, s, Q, C, h => by
    intro x q ws hq hacc
    have hmod : (N + r + 8 * x) % 8 = r := by simp only [N]; omega
    unfold explore at h
    by_cases hD : D < (cells s).length
    · rw [ite_eq_left hD] at h
      injection h with h; subst h
      exact .inl ⟨s, by rw [hmod]; exact List.mem_singleton.mpr rfl, List.prefix_append _ _⟩
    rw [ite_eq_right hD] at h
    by_cases hbot : (!(!Q.contains 0 || botOk A r s)) = true
    · rw [ite_eq_left hbot] at h; cases h
    rw [ite_eq_right hbot] at h
    by_cases h0 : q = 0
    · subst h0
      have hws : ws = [] := by
        cases ws with
        | nil => rfl
        | cons y t => exact absurd rfl hacc.1
      subst hws
      rw [List.contains_iff_mem.mpr hq] at hbot
      simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.not_eq_false] at hbot
      unfold botOk at hbot
      split at hbot
      · rename_i u a e
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbot
        obtain ⟨t, h1, ht⟩ := round_ok e x blank (fun _ => rfl)
        have ha : (a + 12 * x) % 4 = a % 4 := by omega
        refine .inr ⟨t, a + 12 * x, u, h1, by simpa using ht, by omega, ?_⟩
        rw [ha]; simpa using path_acc A 0 [] rfl u _ hbot.2
      · cases hbot
    · have hq1 : q ∈ Q.filter (· != 0) := List.mem_filter.mpr ⟨hq, by simpa using h0⟩
      simp only at h
      by_cases he : (Q.filter (· != 0)).isEmpty = true
      · rw [List.isEmpty_iff.mp he] at hq1; cases hq1
      rw [ite_eq_right he] at h
      cases e : (round false s r).val with
      | inr p =>
        obtain ⟨u, a⟩ := p
        rw [e] at h
        simp only at h
        by_cases hc : (decide (N ≤ a) && (Q.filter (· != 0)).all fun q => path A q (1 + a % 4) u) = true
        case neg => rw [ite_eq_right hc] at h; cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
        obtain ⟨t, h1, ht⟩ := round_ok e x (app (cells ws) blank) (fun h => by cases h)
        have ha : (a + 12 * x) % 4 = a % 4 := by omega
        refine .inr ⟨t, a + 12 * x, u ++ ws, h1, ?_, by omega, ?_⟩
        · rw [cells_append, cells_append, ← app_app, ← app_app]; exact ht
        · rw [ha]; exact path_acc A q ws hacc u _ (hc.2 q hq1)
      | inl w =>
        rw [e] at h
        simp only at h
        cases ws with
        | nil => exact absurd hacc h0
        | cons y t =>
          obtain ⟨_, p, hp, hacc'⟩ := hacc
          have hmem : (y, p) ∈ (Q.filter (· != 0)).flatMap fun q => A.getD q [] := List.mem_flatMap.mpr ⟨q, hq1, hp⟩
          obtain ⟨c, h1, h2⟩ := foldr_some (fun x => explore D A r f (s ++ [x])
            ((((Q.filter (· != 0)).flatMap fun q => A.getD q []).filter fun e => e.1 == x).map Prod.snd).eraseDups) _ C h y
            (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨(y, p), hmem, rfl⟩))
          have := explore_sound D A r hr f _ _ c h1 x p t
            (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨(y, p), List.mem_filter.mpr ⟨hmem, by simp⟩, rfl⟩)) hacc'
          rw [List.append_assoc] at this
          exact this.mono h2

/-- A halting run goes through every configuration it reaches. -/
theorem halt_after : ∀ (t T : Nat) {a b c : Config}, steps t a = some b → steps T a = some c → step c = none →
    ∃ T', T = t + T' ∧ steps T' b = some c
  | 0, T, a, b, c, h, hT, _ => by
    simp only [TM.steps_zero, Option.some.injEq] at h; subst h; exact ⟨T, by omega, hT⟩
  | t + 1, 0, a, b, c, h, hT, hc => by
    simp only [TM.steps_zero, Option.some.injEq] at hT; subst hT
    have := steps_halt trans (a := 0) rfl hc t
    rw [show 0 + (t + 1) = t + 1 by omega] at this
    rw [show steps (t + 1) a = none from this] at h; cases h
  | t + 1, T + 1, a, b, c, h, hT, hc => by
    cases e : step a with
    | none =>
      have := steps_halt trans (a := 0) rfl e t
      rw [show 0 + (t + 1) = t + 1 by omega] at this
      rw [show steps (t + 1) a = none from this] at h; cases h
    | some a' =>
      have h1 : steps t a' = some b := (steps_succ_of_step trans t e).symm.trans h
      have h2 : steps T a' = some c := (steps_succ_of_step trans T e).symm.trans hT
      obtain ⟨T', hT', h3⟩ := halt_after t T h1 h2 hc
      exact ⟨T', by omega, h3⟩

/-- All eight remainders. -/
def check (D : Nat) (A : Aut) : Option Cuts :=
  (List.range 8).foldr (fun r acc =>
    match acc, explore D A r (D + 2) [] [1 + r % 4] with
    | some a, some b => some (b ++ a)
    | _, _ => none) (some [])

/-- The same, the remainders in parallel. -/
def checkP (D : Nat) (A : Aut) : Option Cuts :=
  ((List.range 8).map fun r => Task.spawn fun _ => explore D A r (D + 2) [] [1 + r % 4]).foldr (fun t acc =>
    match acc, t.get with
    | some a, some b => some (b ++ a)
    | _, _ => none) (some [])

theorem checkP_eq (D : Nat) (A : Aut) : checkP D A = check D A := by
  unfold checkP check; rw [List.foldr_map]; rfl

theorem check_sound {D : Nat} {A : Aut} {C : Cuts} (h : check D A = some C) {n : Nat} {ws : List Nat} (hg : Good A n ws) :
    Concl A C n ws := by
  obtain ⟨hn, hacc⟩ := hg
  have hr : n % 8 < 8 := Nat.mod_lt _ (by decide)
  obtain ⟨c, h1, h2⟩ := foldr_some (fun r => explore D A r (D + 2) [] [1 + r % 4]) _ C h (n % 8) (List.mem_range.mpr hr)
  obtain ⟨x, hx⟩ : ∃ x, n = N + n % 8 + 8 * x := ⟨(n - N) / 8, by simp only [N] at *; omega⟩
  have := explore_sound D A (n % 8) hr _ _ _ c h1 x (1 + n % 4) ws (by
    rw [show n % 8 % 4 = n % 4 by omega]; exact List.mem_singleton.mpr rfl) hacc
  rw [← hx] at this
  exact this.mono h2

/-- If the machine halts from an accepted zone, it first comes to an accepted zone that starts with a word of `C`. -/
theorem Good.halts {D : Nat} {A : Aut} {C : Cuts} (h : check D A = some C) : ∀ (T n : Nat) (ws : List Nat) (c : Config),
    Good A n ws → steps T (start n (app (cells ws) blank)) = some c → step c = none →
    ∃ t n' ws' p, steps t (start n (app (cells ws) blank)) = some (start n' (app (cells ws') blank)) ∧ Good A n' ws' ∧
      (n' % 8, p) ∈ C ∧ p <+: ws' := by
  intro T
  induction T using Nat.strongRecOn with
  | _ T ih =>
    intro n ws c hg hT hc
    rcases check_sound h hg with ⟨p, hp, hpre⟩ | ⟨t, n', ws', h1, ht, hg'⟩
    · exact ⟨0, n, ws, p, rfl, hg, hp, hpre⟩
    · obtain ⟨T', rfl, hT'⟩ := halt_after t T ht hT hc
      obtain ⟨t', n'', ws'', p, h2, h3⟩ := ih T' (by omega) n' ws' c hg' hT' hc
      exact ⟨t + t', n'', ws'', p, steps_seq trans ht h2, h3⟩

/-! ## Finding the automaton (nothing here needs a proof) -/

structure Bd where
  ids : Std.HashMap (Nat × List Nat) Nat := {}
  aut : Aut := #[]
  wait : Array (List (List Nat × Nat)) := #[]   -- at each node, the words that need another block, with `r`
  seen : Std.HashSet (Nat × List Nat × Nat) := {}
  todo : List (Nat × List Nat × Nat) := []
  memo : Std.HashMap (Bool × List Nat × Nat) (String ⊕ (List Nat × Nat)) := {}

def Bd.push (b : Bd) (i : Nat × List Nat × Nat) : Bd :=
  if b.seen.contains i then b else { b with seen := b.seen.insert i, todo := i :: b.todo }

def Bd.edge (b : Bd) (q x p : Nat) : Bd :=
  if (b.aut.getD q []).contains (x, p) then b else
  let b := { b with aut := b.aut.modify q ((x, p) :: ·) }
  (b.wait.getD q []).foldl (fun b w => b.push (p, w.1 ++ [x], w.2)) b

/-- The node after the blocks `u` of a zone with `n = c mod 4`. -/
def Bd.node (c : Nat) : List Nat → List Nat → Nat → Bd → Nat × Bd
  | _, [], q, b => (q, b)
  | d, x :: t, q, b =>
    let k := (c, d ++ [x])
    match b.ids.get? k with
    | some p => Bd.node c (d ++ [x]) t p b
    | none =>
      let p := b.aut.size
      let b := { b with ids := b.ids.insert k p, aut := b.aut.push [], wait := b.wait.push [] }
      Bd.node c (d ++ [x]) t p (b.edge q x p)

def Bd.path (b : Bd) (c : Nat) (u : List Nat) (q : Nat) : Bd :=
  match u.getLast? with
  | none => b
  | some x => let (p, b) := Bd.node c [] u.dropLast (1 + c) b; b.edge p x q

/-- One word: its round is in `memo`. -/
def Bd.item (b : Bd) (q : Nat) (s : List Nat) (r : Nat) : Bd :=
  match b.memo.get? (q == 0, s, r) with
  | some (.inr (u, a)) => b.path (a % 4) u q
  | _ =>
    if q == 0 then b else
    let b := { b with wait := b.wait.modify q ((s, r) :: ·) }
    (b.aut.getD q []).foldl (fun b e => b.push (e.2, s ++ [e.1], r)) b

/-- All waiting words, their rounds first (in parallel), until there are none. -/
partial def Bd.go (D : Nat) (b : Bd) : Bd :=
  let l := b.todo.filter fun i => decide ((cells i.2.1).length ≤ D)
  if l.isEmpty then b else
  let new := (l.foldl (fun (h : Std.HashSet (Bool × List Nat × Nat)) i =>
    let k := (i.1 == 0, i.2); if b.memo.contains k then h else h.insert k) {}).toArray
  let ts := (List.range ((new.size + 63) / 64)).map fun j => Task.spawn fun _ =>
    (new.extract (64 * j) (64 * j + 64)).map fun k => (k, (round k.1 k.2.1 k.2.2).val)
  let memo := ts.foldl (fun m t => t.get.foldl (fun m kv => m.insert kv.1 kv.2) m) b.memo
  (l.foldl (fun (b : Bd) i => b.item i.1 i.2.1 i.2.2) { b with todo := [], memo := memo }).go D

/-- The automaton for the bound `D`, from the zones `3` and `6 3` with `n = 2 mod 4`. -/
def build (D : Nat) : Aut :=
  let b : Bd := { aut := #[[], [], [], [], []], wait := #[[], [], [], [], []] }
  let b := (List.range 8).foldl (fun b r => b.push (1 + r % 4, [], r)) b
  (((b.path 2 [3] 0).path 2 [3, 6] 0).go D).aut

/-- The run from blank tape has the zone `3 2 3` with 178 units at step 375,088. -/
abbrev ws₀ : List Nat := [3, 2, 3]

def firstOk (K : Nat) : Bool :=
  match fsteps K (FCfg.blank .A) with
  | some c => decide (c.st = .A) && dropBlank c.r == [] && dropBlank c.l == dropBlank ([true, false] ++ RS.flat 178 U ++ cells ws₀)
  | none => false

theorem first {K : Nat} (h : firstOk K = true) : steps K init = some (start 178 (app (cells ws₀) blank)) := by
  unfold firstOk at h
  split at h
  · rename_i c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine (blank_reaches trans hc).trans ?_
    unfold FCfg.toCfg
    rw [← app_dropBlank c.l, ← app_dropBlank c.r, h1, h2, h3, app_dropBlank]
    simp only [start, ← app_app, RS.app_flat, app_nil]
  · cases h

/-- Everything there is to evaluate, for the bound `D`. -/
def allOk (D : Nat) : Bool :=
  let A := build D
  firstOk 375088 && path A 0 (1 + 178 % 4) ws₀ && match checkP D A with
    | some C => C.all fun p => decide (D < (cells p.2).length)
    | none => false

/-- If the machine halts from blank tape, then some round starts with a zone whose first `D + 1` cells or more it reads. -/
theorem halts_deep {D : Nat} (h : allOk D = true) (hH : HaltsFromBlank) :
    ∃ t n ws s C, steps t init = some (start n (app (cells ws) blank)) ∧ Good (build D) n ws ∧ check D (build D) = some C ∧
      (n % 8, s) ∈ C ∧ s <+: ws ∧ D < (cells s).length := by
  unfold allOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  split at h3
  case h_2 => cases h3
  rename_i C hC
  rw [checkP_eq] at hC
  obtain ⟨T, c, hT, hc⟩ := hH
  obtain ⟨K, h0⟩ : ∃ K, steps K init = some (start 178 (app (cells ws₀) blank)) := ⟨_, first h1⟩
  have hg : Good (build D) 178 ws₀ := ⟨by decide, by simpa using path_acc _ 0 [] rfl ws₀ _ h2⟩
  obtain ⟨T', rfl, hT'⟩ := halt_after K T h0 hT hc
  obtain ⟨t, n, ws, s, h4, h5, h6, h7⟩ := Good.halts hC _ _ _ _ hg hT' hc
  exact ⟨_, n, ws, s, C, steps_seq trans h0 h4, h5, hC, h6, h7, by simpa using List.all_eq_true.mp h3 _ h6⟩

/-- The words for the bound `D`, each with the remainder of `n` mod 8. -/
def cuts (D : Nat) : Cuts := (check D (build D)).getD []

/-- If the machine halts from blank tape, then some round starts on a zone whose right end is one of the finitely many words
`cuts D`, all longer than `D` cells, with `n` of the remainder that belongs to the word. -/
theorem halts_cuts {D : Nat} (h : allOk D = true) (hH : HaltsFromBlank) :
    ∃ t n ws s, steps t init = some (start n (app (cells ws) blank)) ∧ N ≤ n ∧ Acc (build D) (1 + n % 4) ws ∧
      (n % 8, s) ∈ cuts D ∧ s <+: ws ∧ D < (cells s).length := by
  obtain ⟨t, n, ws, s, C, h1, h2, h3, h4, h5, h6⟩ := halts_deep h hH
  exact ⟨t, n, ws, s, h1, h2.1, h2.2, by rw [cuts, h3]; exact h4, h5, h6⟩

/-- The bound 30, evaluated without compiled code (`Stack160.lean` has 160). -/
theorem ok_30 : allOk 30 = true := by native_decide

end Rd
end H179721
