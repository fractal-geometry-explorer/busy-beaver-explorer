import FrontLead
import TM.RuleTable

/-!
# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---: checking a stretch of the front for all lengths at once

The front is written as a list of runs with linear forms as counts (`SSide` of `TM.RuleTable`), so one check is good for
all lengths.  A `Piece` is the run from one visit of the head to the part behind the front to the next; its hints are
steps and sweeps, checked by `runOps`.  A `Loop` is a piece that only moves its counts and is made again and again.
`path` puts pieces and loops one after the other and collects the operations on the part behind: groups of `k` words
off and `t` visits, with the marker between them.
-/

namespace H104920

open TM
open TM.RT (LF ev dot add smul subst ev_add ev_smul ev_subst SSide sden sden_nil sden_cons same same_ok Fam Sweep runOps runOps_ok)

/-- Forms put into the counts of a side. -/
def put (Xs : List LF) (s : SSide) : SSide := s.map fun r => (r.1, subst Xs r.2)

theorem sden_put (x : List Nat) (Z : Tape) (Xs : List LF) : ∀ s : SSide, sden x Z (put Xs s) = sden (Xs.map (ev x)) Z s
  | [] => rfl
  | (u, n) :: s => by
    have := sden_put x Z Xs s
    simp only [put, List.map_cons, sden_cons] at this ⊢
    rw [this, ev_subst]

theorem sden_append (x : List Nat) (Z : Tape) (t : SSide) : ∀ s : SSide, sden x Z (s ++ t) = sden x (sden x Z t) s
  | [] => rfl
  | (u, n) :: s => by rw [List.cons_append, sden_cons, sden_cons, sden_append x Z t s]

/-- How a piece ends: a visit; a visit that takes one more word of the part behind; a visit with the marker. -/
inductive Kind
  | visit | word | mark
  deriving DecidableEq

def Kind.start : Kind → List Bool
  | .word => [true, true, false, true, false, false, false, true, false, false, false]
  | _ => [true, true, false, true, false, false, false]

def Kind.stop : Kind → List Bool
  | .mark => [false, false, true, false, true, false, false, false]
  | _ => [false, false, true, false, false, false]

def Kind.ops : Kind → List Op
  | .visit => [.block 0 0 1 0]
  | .word => [.block 0 1 1 0]
  | .mark => [.mark, .block 0 1 0 0]

/-- The run from one visit to the next.  With `e` there is blank tape left of `src`. -/
structure Piece where
  kind : Kind
  e : Bool
  src : SSide
  dst : SSide
  ops : List RT.Op

/-- Do the hints lead from the family `c` to the left side `L` with a 1 in front, the head in state B on the cells `r`? -/
def leads (e : Bool) (sw : List (Sweep St)) (ops : List RT.Op) (c : Fam St) (L : SSide) (r : List Bool) : Bool :=
  match runOps trans e false sw ops c [] with
  | some (c', _) => c'.q = .B && same e 100000 c'.l c'.L [true] L && same false 100000 c'.r c'.R r []
  | none => false

theorem leads_ok {e : Bool} {sw : List (Sweep St)} (hs : ∀ s ∈ sw, s.ok trans = true) {ops : List RT.Op} {c : Fam St}
    {L : SSide} {r : List Bool} (h : leads e sw ops c L r = true) (x : List Nat) {Y : Tape} (hY : e = true → Y = blank)
    (R : Tape) : ∃ n, steps n (c.den x Y R) = some ⟨cons true (sden x Y L), app r R, .B⟩ := by
  unfold leads at h
  split at h
  · next c' t hr =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hq, hl⟩, hr'⟩ := h
    refine ⟨_, (runOps_ok hY (fun h => by cases h) hs x ops c c' [] t rfl hr).trans ?_⟩
    have h1 := same_ok x hY _ _ _ _ _ hl
    have h2 := same_ok x (Z := R) (cl := false) (fun h => by cases h) _ _ _ _ _ hr'
    simp only [Fam.den, h1, h2, hq]
    rfl
  · cases h

def Piece.ok (sw : List (Sweep St)) (p : Piece) : Bool :=
  leads p.e sw p.ops ⟨p.src, [], p.kind.start, [], .C⟩ p.dst p.kind.stop

theorem Piece.lead {sw : List (Sweep St)} (hs : ∀ s ∈ sw, s.ok trans = true) {p : Piece} (h : p.ok sw = true) (x : List Nat)
    {Y : Tape} (hY : p.e = true → Y = blank) : Lead (sc (sden x Y p.src)) (sc (sden x Y p.dst)) p.kind.ops := by
  have key := leads_ok hs h x hY
  obtain ⟨k, e, src, dst, ops⟩ := p
  cases k with
  | visit => exact lead_visit key
  | word => exact lead_word key
  | mark => exact lead_mark key

/-- A piece that is made again and again: its shape has the counts `x₀, x₁, …`, and the piece leads from `x₁ + q` to
`x₀ + p`, the other counts as they are. -/
structure Loop where
  shape : SSide
  p : Nat
  q : Nat
  ops : List RT.Op

/-- The counts of the shape with `i` more in the first and `j` more in the second one. -/
def Loop.at (l : Loop) (i j : Nat) : SSide := put [[i, 1], [j, 0, 1], [0, 0, 0, 1]] l.shape

def Loop.piece (l : Loop) : Piece := ⟨.visit, false, l.at 0 l.q, l.at l.p 0, l.ops⟩

theorem Loop.lead {sw : List (Sweep St)} (hs : ∀ s ∈ sw, s.ok trans = true) {l : Loop} (h : l.piece.ok sw = true)
    (m j a b : Nat) (Y : Tape) :
    Lead (sc (sden [a, b + l.q * j, m] Y l.shape)) (sc (sden [a + l.p * j, b, m] Y l.shape)) [.block 0 0 j 0] := by
  refine lead_loop (f := fun a b => sc (sden [a, b, m] Y l.shape)) l.p l.q (fun a b => ?_) j rfl rfl
  have := Piece.lead hs h [a, b, m] (Y := Y) (fun h => by cases h)
  simp only [Loop.piece, Loop.at, sden_put] at this
  simpa [ev, dot, Nat.add_comm, Kind.ops] using this

/-! ## Paths -/

/-- A part of a path: piece number `i` or loop number `i` made `j` times, with the forms put for its counts, and the runs left
of it. -/
inductive Seg
  | piece (i : Nat) (Xs : List LF) (rest : SSide)
  | loop (i : Nat) (a b m : LF) (j : LF) (rest : SSide)

/-- Groups of `k` words off and `t` visits. -/
abbrev Groups := List (Nat × LF)

/-- The operations of some groups: the marker comes between them. -/
def groupOps (x : List Nat) : Groups → List Op
  | [] => []
  | [(k, t)] => [.block 0 k (ev x t) 0]
  | (k, t) :: g :: gs => .block 0 k (ev x t) 0 :: .mark :: groupOps x (g :: gs)

def addTo (k : Nat) (t : LF) : Groups → Groups
  | [] => []
  | (k', t') :: gs => (k + k', add t t') :: gs

def Kind.groups : Kind → Groups → Groups
  | .visit, gs => addTo 0 [1] gs
  | .word, gs => addTo 1 [1] gs
  | .mark, gs => (0, []) :: addTo 1 [] gs

/-- Check a path from the left side `S`: where it ends, and the groups.  With `cl` there is blank tape left of `S`. -/
def path (cl : Bool) (ps : List Piece) (ls : List Loop) : List Seg → SSide → Option (SSide × Groups)
  | [], S => some (S, [(0, [])])
  | .piece i Xs rest :: gs, S =>
    match ps[i]? with
    | none => none
    | some p =>
      if (!p.e || (cl && rest.isEmpty)) && same cl 100000 [] S [] (put Xs p.src ++ rest) then
        match path cl ps ls gs (put Xs p.dst ++ rest) with
        | none => none
        | some (E, g) => some (E, p.kind.groups g)
      else none
  | .loop i a b m j rest :: gs, S =>
    match ls[i]? with
    | none => none
    | some l =>
      if same cl 100000 [] S [] (put [a, add b (smul l.q j), m] l.shape ++ rest) then
        match path cl ps ls gs (put [add a (smul l.p j), b, m] l.shape ++ rest) with
        | none => none
        | some (E, g) => some (E, addTo 0 j g)
      else none

theorem block_split {k t k' t' : Nat} {os : List Op} {W W' : Tape} {m : Nat}
    (h : Run (.block 0 (k + k') (t + t') 0 :: os) W W' m) : Run (.block 0 k t 0 :: .block 0 k' t' 0 :: os) W W' m := by
  obtain ⟨V, m₁, m₂, ⟨Z, Z', _, n₂, hz, ⟨e, rfl⟩, hv, rfl, rfl⟩, h, rfl⟩ := h
  obtain ⟨U, p₁, p₂, h1, h2, rfl⟩ := hv.split
  subst e
  refine ⟨rep k' w U, p₁, p₂ + m₂, ⟨rep k' w Z, rep k' w U, 0, p₁, zz_words _ hz, ⟨(rep_add ..).symm, rfl⟩, h1.frames _, rfl,
    by omega⟩, ⟨_, p₂, m₂, ⟨U, _, 0, p₂, h1.zz hz, ⟨rfl, rfl⟩, h2, rfl, by omega⟩, h, rfl⟩, by omega⟩

theorem Lead.add {f g h : Tape → Config} {k t : Nat} {T : LF} {x : List Nat} (hT : ev x T = t) (h1 : Lead f g [.block 0 k t 0]) :
    ∀ {gs : Groups}, gs ≠ [] → Lead g h (groupOps x gs) → Lead f h (groupOps x (addTo k T gs))
  | [], hn, _ => absurd rfl hn
  | [(k', t')], _, h2 => by
    intro W W' m hz hr
    simp only [addTo, groupOps, ev_add, hT] at hr
    exact (h1.trans h2) _ _ _ hz (block_split hr)
  | (k', t') :: g' :: gs, _, h2 => by
    intro W W' m hz hr
    simp only [addTo, groupOps, ev_add, hT] at hr
    exact (h1.trans h2) _ _ _ hz (block_split hr)

theorem run_nothing {os : List Op} {W W' : Tape} {m : Nat} (hz : ZZ W) (h : Run os W W' m) : Run (.block 0 0 0 0 :: os) W W' m :=
  ⟨W, 0, m, ⟨W, W, 0, 0, hz, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, h, by omega⟩

theorem addTo_ne {k : Nat} {t : LF} : ∀ {gs : Groups}, gs ≠ [] → addTo k t gs ≠ []
  | [], h => absurd rfl h
  | _ :: _, _ => by simp [addTo]

theorem Lead.mark {f g h : Tape → Config} {x : List Nat} (h1 : Lead f g [.mark, .block 0 1 0 0]) {gs : Groups} (hn : gs ≠ [])
    (h2 : Lead g h (groupOps x gs)) : Lead f h (groupOps x ((0, []) :: addTo 1 [] gs)) := by
  match gs, hn with
  | (k', t') :: gs, _ =>
    intro W W' m hz hr
    refine (h1.trans h2) _ _ _ hz ?_
    cases gs <;>
    · obtain ⟨V, m₁, m₂, ⟨Z, Z', _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, ⟨U, p₁, p₂, hm, hr, rfl⟩, rfl⟩ := hr
      simp only [groupOps, ev_add] at hr
      exact ⟨U, p₁, p₂, hm, block_split hr, by simp⟩

theorem path_ok {ps : List Piece} {ls : List Loop} {sw : List (Sweep St)} (hs : ∀ s ∈ sw, s.ok trans = true)
    (hp : ∀ p ∈ ps, p.ok sw = true) (hl : ∀ l ∈ ls, l.piece.ok sw = true) (x : List Nat)
    {cl : Bool} {Z : Tape} (hZ : cl = true → Z = blank) :
    ∀ (gs : List Seg) {S E : SSide} {g : Groups}, path cl ps ls gs S = some (E, g) →
      g ≠ [] ∧ Lead (sc (sden x Z S)) (sc (sden x Z E)) (groupOps x g)
  | [], S, E, g, h => by
    cases h
    refine ⟨by simp, fun _ _ _ _ hr => ?_⟩
    obtain ⟨rfl, rfl⟩ := run_visits hr
    exact ⟨0, by omega, rfl⟩
  | .piece i Xs rest :: gs, S, E, g, h => by
    simp only [path] at h
    split at h
    · cases h
    · next p hi =>
      split at h
      · next hc =>
        split at h
        · cases h
        · next E' g' hg =>
          cases h
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hc
          obtain ⟨hn, h2⟩ := path_ok hs hp hl x hZ gs hg
          have h1 := Piece.lead hs (hp p (List.mem_of_getElem? hi)) (Xs.map (ev x)) (Y := sden x Z rest)
            (fun he => by
              rcases hc.1 with h | h
              · rw [he] at h; cases h
              · rw [h.2]; exact hZ h.1)
          have e := same_ok x (Z := Z) hZ _ _ _ _ _ hc.2
          rw [app_nil, app_nil, sden_append, sden_put] at e
          rw [sden_append, sden_put] at h2
          rw [e]
          cases hk : p.kind <;> rw [hk] at h1
          · exact ⟨addTo_ne hn, Lead.add rfl h1 hn h2⟩
          · exact ⟨addTo_ne hn, Lead.add rfl h1 hn h2⟩
          · exact ⟨by simp [Kind.groups], Lead.mark h1 hn h2⟩
      · cases h
  | .loop i a b m j rest :: gs, S, E, g, h => by
    simp only [path] at h
    split at h
    · cases h
    · next l hi =>
      split at h
      · next hc =>
        split at h
        · cases h
        · next E' g' hg =>
          cases h
          obtain ⟨hn, h2⟩ := path_ok hs hp hl x hZ gs hg
          have h1 := Loop.lead hs (hl l (List.mem_of_getElem? hi)) (ev x m) (ev x j) (ev x a) (ev x b) (sden x Z rest)
          have e := same_ok x (Z := Z) hZ _ _ _ _ _ hc
          rw [app_nil, app_nil, sden_append, sden_put] at e
          rw [sden_append, sden_put] at h2
          simp only [List.map_cons, List.map_nil, ev_add, ev_smul] at e h2
          rw [e]
          exact ⟨addTo_ne hn, Lead.add rfl h1 hn h2⟩
      · cases h

end H104920
