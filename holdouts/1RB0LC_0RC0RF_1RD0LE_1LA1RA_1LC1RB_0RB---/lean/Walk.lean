import FrontPath

/-!
# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---: one visit to several gates, for all lengths at once

`Vis` says what a visit does to the part on the right.  Here the first gates of this part are run lists with linear forms as
counts, and the rest behind them is unknown.  A `Walk` is one visit: an entry up to the first visit to the rest, a path of
pieces and loops (`FrontPath.lean`) between the visits, and an exit.  A visit that does not reach the rest is one stretch.
Whatever stands left of the head is not touched.
-/

namespace H104920

open TM
open TM.RT (LF ev SSide sden same same_ok Fam Sweep runOps runOps_ok)

/-- The two blank cells with which the rest starts. -/
def zz : SSide := [([false, false], [1])]

/-- Do the hints lead from the family `c` to the family `c'`? -/
def reach (sw : List (Sweep St)) (ops : List RT.Op) (c c' : Fam St) : Bool :=
  match runOps trans false false sw ops c [] with
  | some (d, _) => d.q = c'.q && same false 100000 d.l d.L c'.l c'.L && same false 100000 d.r d.R c'.r c'.R
  | none => false

theorem reach_ok {sw : List (Sweep St)} (hs : ∀ s ∈ sw, s.ok trans = true) {ops : List RT.Op} {c c' : Fam St}
    (h : reach sw ops c c' = true) (x : List Nat) (Y Z : Tape) : ∃ n, steps n (c.den x Y Z) = some (c'.den x Y Z) := by
  unfold reach at h
  split at h
  · next d t hr =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hq, hl⟩, hr'⟩ := h
    refine ⟨_, (runOps_ok (fun h => by cases h) (fun h => by cases h) hs x ops c d [] t rfl hr).trans ?_⟩
    simp only [Fam.den, same_ok x (Z := Y) (cl := false) (fun h => by cases h) _ _ _ _ _ hl,
      same_ok x (Z := Z) (cl := false) (fun h => by cases h) _ _ _ _ _ hr', hq]
  · cases h

/-- From the left end of the part up to the first visit to the rest (or the marker's first visit). -/
structure Entry where
  kind : Kind
  src : SSide
  dst : SSide
  ops : List RT.Op

/-- From the last visit back out of the part, or all of a visit that does not reach the rest. -/
structure Exit where
  src : SSide
  dst : SSide
  ops : List RT.Op

def Entry.ok (sw : List (Sweep St)) (e : Entry) : Bool :=
  e.kind != .word && reach sw e.ops ⟨[([true], [1])], [], [], e.src ++ zz, .B⟩ ⟨e.dst, [true], e.kind.stop, [], .B⟩

def Exit.ok (sw : List (Sweep St)) (e : Exit) : Bool :=
  reach sw e.ops ⟨e.src, [], [true, true, false, true, false, false, false], [], .C⟩ ⟨[], [], [true, true], e.dst ++ zz, .C⟩

def Exit.still (sw : List (Sweep St)) (e : Exit) : Bool :=
  reach sw e.ops ⟨[([true], [1])], [], [], e.src ++ zz, .B⟩ ⟨[], [], [true, true], e.dst ++ zz, .C⟩

/-- The head comes to the part `X` from the left. -/
def comes (L X : Tape) : Config := ⟨cons true L, X, .B⟩

/-- The head goes back, and leaves `X` behind two 1s. -/
def goes (L X : Tape) : Config := ⟨L, cons true (cons true X), .C⟩

theorem Entry.lead {sw : List (Sweep St)} (hs : ∀ s ∈ sw, s.ok trans = true) {e : Entry} (h : e.ok sw = true) (x : List Nat)
    (L : Tape) : Lead (fun U => comes L (sden x U e.src)) (sc (sden x L e.dst)) e.kind.ops := by
  simp only [Entry.ok, Bool.and_eq_true] at h
  have key := reach_ok hs h.2 x L
  obtain ⟨k, src, dst, ops⟩ := e
  simp only [Fam.den, sden_append] at key
  cases k with
  | visit => exact lead_visit key
  | word => exact absurd h.1 (by simp)
  | mark => exact lead_mark key

theorem Exit.lead {sw : List (Sweep St)} (hs : ∀ s ∈ sw, s.ok trans = true) {e : Exit} (h : e.ok sw = true) (x : List Nat)
    (L : Tape) : Lead (sc (sden x L e.src)) (fun U => goes L (sden x U e.dst)) [] := by
  have key := reach_ok hs h x L
  simp only [Fam.den, sden_append] at key
  exact lead_end key

theorem Exit.vis {sw : List (Sweep St)} (hs : ∀ s ∈ sw, s.ok trans = true) {e : Exit} (h : e.still sw = true) (x : List Nat)
    {U : Tape} (hU : ZZ U) (h1 : ZZ (sden x U e.src)) (h2 : ZZ (cons false (sden x U e.dst))) :
    Vis 0 (sden x U e.src) (cons false (sden x U e.dst)) := by
  refine ⟨h1, h2, fun L => ?_⟩
  obtain ⟨R, rfl⟩ := hU
  have key := reach_ok hs h x L R
  simp only [Fam.den, sden_append] at key
  obtain ⟨n, hn⟩ := key
  exact ⟨n, Nat.zero_le _, hn⟩

/-- One visit: entry number `i`, the path, exit number `j`, and the groups that the rest gets. -/
structure Walk where
  i : Nat
  Xs : List LF
  segs : List Seg
  j : Nat
  Ys : List LF
  gs : Groups

def Walk.ok (es : List Entry) (xs : List Exit) (ps : List Piece) (ls : List Loop) (w : Walk) : Bool :=
  match es[w.i]?, xs[w.j]? with
  | some e, some o =>
    match path false ps ls w.segs (put w.Xs e.dst) with
    | some (E, g) => same false 100000 [] E [] (put w.Ys o.src) && decide (e.kind.groups g = w.gs)
    | none => false
  | _, _ => false

def Walk.src (es : List Entry) (w : Walk) (x : List Nat) (U : Tape) : Tape :=
  match es[w.i]? with
  | some e => sden (w.Xs.map (ev x)) U e.src
  | none => U

/-- What the walk leaves, with the first cell. -/
def Walk.dst (xs : List Exit) (w : Walk) (x : List Nat) (U : Tape) : Tape :=
  match xs[w.j]? with
  | some o => cons false (sden (w.Ys.map (ev x)) U o.dst)
  | none => U

theorem Walk.vis {sw : List (Sweep St)} {es : List Entry} {xs : List Exit} {ps : List Piece} {ls : List Loop}
    (hs : ∀ s ∈ sw, s.ok trans = true) (he : ∀ e ∈ es, e.ok sw = true) (ho : ∀ e ∈ xs, e.ok sw = true)
    (hp : ∀ p ∈ ps, p.ok sw = true) (hl : ∀ l ∈ ls, l.piece.ok sw = true) {w : Walk} (h : w.ok es xs ps ls = true)
    (x : List Nat) {U U' : Tape} {m : Nat} (hU : ZZ U) (hr : Run (groupOps x w.gs) U U' m)
    (h1 : ZZ (w.src es x U)) (h2 : ZZ (w.dst xs x U')) : Vis m (w.src es x U) (w.dst xs x U') := by
  refine ⟨h1, h2, fun L => ?_⟩
  unfold Walk.src Walk.dst
  unfold Walk.ok at h
  split at h
  · next e o hi hj =>
    split at h
    · next E g hpath =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hE, hg⟩ := h
      obtain ⟨hn, l2⟩ := path_ok hs hp hl x (cl := false) (Z := L) (fun h => by cases h) _ hpath
      have l1 := Entry.lead hs (he e (List.mem_of_getElem? hi)) (w.Xs.map (ev x)) L
      have l3 := Exit.lead hs (ho o (List.mem_of_getElem? hj)) (w.Ys.map (ev x)) L
      have e1 := same_ok x (Z := L) (cl := false) (fun h => by cases h) _ _ _ _ _ hE
      rw [app_nil, app_nil, sden_put] at e1
      rw [sden_put] at l2
      rw [← e1] at l3
      have l4 := l2.trans l3
      rw [List.append_nil] at l4
      have l5 : Lead (fun U => comes L (sden (w.Xs.map (ev x)) U e.src)) (fun U => goes L (sden (w.Ys.map (ev x)) U o.dst))
          (groupOps x w.gs) := by
        rw [← hg]
        have ek := (he e (List.mem_of_getElem? hi))
        simp only [Entry.ok, Bool.and_eq_true] at ek
        cases hk : e.kind <;> rw [hk] at l1 ek
        · exact Lead.add rfl l1 hn l4
        · exact absurd ek.1 (by decide)
        · exact Lead.mark l1 hn l4
      obtain ⟨n, hn, hs⟩ := l5 U U' m hU hr
      rw [hi, hj]
      exact ⟨n, hn, hs⟩
    · cases h
  · cases h

end H104920
