import Fusion

/-! # The run as a map on digits and timers

Machine: 1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---.  A state is the lead block, the digits with their timers (lowest first) and
the end word.  `bulk` makes any number of ordinary counts at once; the events (`Fusion.lean` and the end rules) are closed
forms. -/

namespace Q175626
open H175626 TM

/-- A digit and its timer. -/
abbrev Dg := Nat × Nat

def dgp (x : Dg) : Chunk := dg x.1 x.2

/-- The end words: 0 `01`, 1 `010101`, 2 `01101`, 3 `011`, otherwise none. -/
def endW : Nat → List Chunk
  | 0 => [([false, true], 0)]
  | 1 => [([false, true, false, true, false, true], 0)]
  | 2 => [([false, true, true, false, true], 0)]
  | 3 => [([false, true, true], 0)]
  | _ => []

/-- Lead block `p + 2`, digits `ds`, end word `e`. -/
structure St where
  p : Nat
  ds : List Dg
  e : Nat

def St.cs (s : St) : List Chunk := ([], s.p + 2) :: s.ds.map dgp ++ endW s.e

/-! ## Ordinary counts -/

/-- `t` counts on the digits: digit `d` with timer `N` becomes `(d + t) % 4` and loses `(d + t) / 4`, which go on to the next
digit.  `none` if a timer would run out or the count would reach the end (a count of 0 changes nothing). -/
def bulk : List Dg → Nat → Option (List Dg)
  | [], t => if t = 0 then some [] else none
  | (d, N) :: r, t =>
    if t = 0 then some ((d, N) :: r) else
    if d < 4 ∧ (d + t) / 4 + 2 ≤ N then
      match bulk r ((d + t) / 4) with
      | some r' => some (((d + t) % 4, N - (d + t) / 4) :: r')
      | none => none
    else none

theorem bulk_sound : ∀ (ds : List Dg) (t : Nat) (ds' : List Dg), bulk ds t = some ds' →
    Incs t (ds.map dgp) (ds'.map dgp)
  | [], t, ds', h => by
    simp only [bulk] at h
    split at h
    · cases h; subst t; exact .zero _
    · cases h
  | (d, N) :: r, t, ds', h => by
    simp only [bulk] at h
    split at h
    · cases h; rename_i ht; subst ht; exact .zero _
    split at h
    · rename_i _ hc
      split at h
      · rename_i r' hr
        cases h
        have ih := bulk_sound r _ r' hr
        exact count hc.1 ih rfl hc.2
      · cases h
    · cases h

/-! ## Splitting off the digits 3 at the bottom -/

def span3 : List Dg → List Nat × List Dg
  | (3, N) :: r => ((span3 r).1.cons N, (span3 r).2)
  | r => ([], r)

theorem span3_spec : ∀ ds : List Dg, (span3 ds).1.map (fun N => ((3 : Nat), N)) ++ (span3 ds).2 = ds
  | [] => rfl
  | (d, N) :: r => by
    by_cases h : d = 3
    · subst h; simp [span3, span3_spec r]
    · have : span3 ((d, N) :: r) = ([], (d, N) :: r) := by
        unfold span3; split
        · rename_i heq; simp at heq; omega
        · rfl
      rw [this]; rfl

theorem map_dgp3 (Ns : List Nat) : (Ns.map (fun N => ((3 : Nat), N))).map dgp = Ns.map (dg 3) := by
  simp [dgp, Function.comp_def]

theorem map_dgp0 (Ns : List Nat) : (Ns.map (fun N => ((0 : Nat), N))).map dgp = Ns.map (dg 0) := by
  simp [dgp, Function.comp_def]

def bigB (j : Nat) : List Nat → Bool
  | [] => true
  | N :: Ms => decide (j * 4 ^ Ms.length + 2 ≤ N) && bigB j Ms

theorem big_of (j : Nat) : ∀ Ns : List Nat, bigB j Ns = true → Big j Ns
  | [], _ => trivial
  | N :: Ms, h => by
    simp only [bigB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, big_of j Ms h.2⟩

/-! ## Fusions as moves of the state -/

/-- The timers below `p` after a fusion: all digits 0. -/
def lowAfter (low : List Nat) : List Dg := (sub 5 (low.map (· - 1))).map (fun N => (0, N))

/-- Add `b` copies to the last digit. -/
def mergeLast (b : Nat) : List Dg → List Dg
  | [] => []
  | [(d, x)] => [(d, x + b)]
  | x :: y :: r => x :: mergeLast b (y :: r)

def LastOk : List Dg → Prop
  | [] => False
  | [(d, x)] => off d ≤ x
  | _ :: y :: r => LastOk (y :: r)

theorem mergeLast_eqv (b : Nat) (r : List Chunk) : ∀ xs : List Dg, LastOk xs →
    Eqv (xs.map dgp ++ ([], b) :: r) ((mergeLast b xs).map dgp ++ r)
  | [], h => absurd h id
  | [(d, x)], h => fun R => by
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, mergeLast, blk, dgp, dg, app]
    simp only [LastOk] at h
    rw [show x + b - off d = (x - off d) + b by omega, rep_add]
  | x :: y :: r', h => fun R => by
    have := mergeLast_eqv b r (y :: r') h R
    simp only [List.map_cons, List.cons_append, mergeLast, blk] at this ⊢
    rw [this]

def Ok3 (low : List Nat) : Bool := low.all (fun N => decide (3 ≤ N)) && bigB 5 (low.map (· - 1))

theorem ok3_spec {low : List Nat} (h : Ok3 low = true) : (∀ N ∈ low, 3 ≤ N) ∧ Big 5 (low.map (· - 1)) := by
  simp only [Ok3, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, big_of 5 _ h.2⟩

/-- Fusion T2 as a move. -/
def fuse2E (s : St) (low : List Nat) (M : Nat) (rest : List Dg) : Option St :=
  if Ok3 low ∧ 2 ≤ M then
    some ⟨s.p + 1 + 5 * 4 ^ low.length, lowAfter low ++ (0, M - 1) :: rest, s.e⟩
  else none

theorem fuse2E_sound {s s' : St} {low : List Nat} {M : Nat} {rest : List Dg}
    (hs : s.ds = low.map (fun N => (3, N)) ++ (2, 2) :: (2, M) :: rest) (h : fuse2E s low M rest = some s') :
    Run 1 s.cs s'.cs := by
  simp only [fuse2E] at h
  split at h
  · rename_i hc
    cases h
    obtain ⟨h3, hB⟩ := ok3_spec hc.1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hc.2
    have r := fuse2 s.p m low h3 hB (rest.map dgp ++ endW s.e)
    simp only [St.cs, hs, lowAfter, List.map_append, map_dgp3, map_dgp0, List.map_cons, List.append_assoc,
      List.cons_append]
    simp only [dgp] at r ⊢
    rw [show s.p + 1 + 5 * 4 ^ low.length + 2 = s.p + 3 + 5 * 4 ^ low.length by omega,
      show 2 + m - 1 = m + 1 by omega, show 2 + m = m + 2 by omega]
    simpa using r
  · cases h

def fuse1E (s : St) (low : List Nat) (M : Nat) (rest : List Dg) : Option St :=
  if Ok3 low ∧ 2 ≤ M then
    some ⟨0, (1, s.p + 2 + 5 * 4 ^ low.length) :: lowAfter low ++ (1, M - 1) :: rest, s.e⟩
  else none

theorem fuse1E_sound {s s' : St} {low : List Nat} {M : Nat} {rest : List Dg}
    (hs : s.ds = low.map (fun N => (3, N)) ++ (2, 2) :: (1, M) :: rest) (h : fuse1E s low M rest = some s') :
    Run 1 s.cs s'.cs := by
  simp only [fuse1E] at h
  split at h
  · rename_i hc
    cases h
    obtain ⟨h3, hB⟩ := ok3_spec hc.1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hc.2
    have r := fuse1 s.p m low h3 hB (rest.map dgp ++ endW s.e)
    simp only [St.cs, hs, lowAfter, List.map_append, map_dgp3, map_dgp0, List.map_cons, List.append_assoc,
      List.cons_append]
    simp only [dgp] at r ⊢
    rw [show 2 + m - 1 = m + 1 by omega, show 2 + m = m + 2 by omega]
    simpa using r
  · cases h

/-- After fusion T0 the copies of the two lost digits join the block below: the last digit, or the lead. -/
def absorb (a : Nat) (L : List Dg) (b : Nat) : Nat × List Dg :=
  if L = [] then (a + b, []) else (a, mergeLast b L)

theorem absorb_eqv (a b : Nat) (L : List Dg) (hL : L ≠ [] → LastOk L) (r : List Chunk) :
    Eqv (([], a) :: L.map dgp ++ ([], b) :: r) (([], (absorb a L b).1) :: (absorb a L b).2.map dgp ++ r) := by
  unfold absorb
  split
  · rename_i h; subst h
    intro R; simp [blk, app, rep_add]
  · rename_i h
    exact Eqv.app (x := [([], a)]) (y := [([], a)]) Eqv.rfl (mergeLast_eqv b r L (hL h))

theorem lastOk_zeros : ∀ L : List Nat, L ≠ [] → LastOk (L.map (fun N => ((0 : Nat), N)))
  | [], h => absurd rfl h
  | [x], _ => by simp [LastOk, off]
  | x :: y :: r, _ => by
    have := lastOk_zeros (y :: r) (by simp)
    simpa [LastOk] using this

def fuse0E (s : St) (low : List Nat) (M : Nat) (rest : List Dg) : Option St :=
  if Ok3 low ∧ 1 ≤ M then
    let ab := absorb (s.p + 3 + 5 * 4 ^ low.length) (lowAfter low) M
    some ⟨ab.1 - 2, ab.2 ++ rest, s.e⟩
  else none

theorem fuse0E_sound {s s' : St} {low : List Nat} {M : Nat} {rest : List Dg}
    (hs : s.ds = low.map (fun N => (3, N)) ++ (2, 2) :: (0, M) :: rest) (h : fuse0E s low M rest = some s') :
    Run 1 s.cs s'.cs := by
  simp only [fuse0E] at h
  split at h
  · rename_i hc
    cases h
    obtain ⟨h3, hB⟩ := ok3_spec hc.1
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    have r := fuse0 s.p m low h3 hB (rest.map dgp ++ endW s.e)
    have e := absorb_eqv (s.p + 3 + 5 * 4 ^ low.length) (m + 1) (lowAfter low)
      (fun hL => by unfold lowAfter at hL ⊢; exact lastOk_zeros _ (by simpa using hL)) (rest.map dgp ++ endW s.e)
    have ge : 2 ≤ (absorb (s.p + 3 + 5 * 4 ^ low.length) (lowAfter low) (m + 1)).1 := by
      unfold absorb; split <;> simp <;> omega
    simp only [St.cs, hs, List.map_append, map_dgp3, List.map_cons, List.append_assoc, List.cons_append]
    rw [Nat.sub_add_cancel ge]
    refine (r.to ?_).of ?_
    · simp only [lowAfter, map_dgp0] at e
      simpa [lowAfter, map_dgp0] using e
    · exact Eqv.rfl
  · cases h

theorem lastOk_cons1 (b : Nat) (hb : 1 ≤ b) (L : List Nat) : LastOk ((1, b) :: L.map (fun N => ((0 : Nat), N))) := by
  cases L with
  | nil => simp [LastOk, off]; omega
  | cons x r =>
    have := lastOk_zeros (x :: r) (by simp)
    simpa [LastOk] using this

/-- Fusion T3 (case a) as a move. -/
def fuse3aE (s : St) (low : List Nat) (M U : Nat) (Us : List Nat) (d K : Nat) (rest : List Dg) : Option St :=
  if Ok3 low ∧ 3 ≤ M ∧ 3 ≤ U ∧ Us.all (fun N => decide (3 ≤ N)) ∧ d < 3 ∧ 2 ≤ K then
    some ⟨0, mergeLast (M - 1) ((1, s.p + 2 + 5 * 4 ^ low.length) :: lowAfter low) ++ (1, U - 1) ::
      (Us.map (· - 1)).map (fun N => (0, N)) ++ (d + 1, K) :: rest, s.e⟩
  else none

theorem fuse3aE_sound {s s' : St} {low : List Nat} {M U : Nat} {Us : List Nat} {d K : Nat} {rest : List Dg}
    (hs : s.ds = low.map (fun N => (3, N)) ++ (2, 2) :: (3, M) :: (3, U) :: Us.map (fun N => (3, N)) ++ (d, K) :: rest)
    (h : fuse3aE s low M U Us d K rest = some s') : Run 1 s.cs s'.cs := by
  simp only [fuse3aE] at h
  split at h
  · rename_i hc
    obtain ⟨hl, hM, hU, hUs, hd, hK⟩ := hc
    cases h
    obtain ⟨h3, hB⟩ := ok3_spec hl
    simp only [List.all_eq_true, decide_eq_true_eq] at hUs
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 3 := ⟨M - 3, by omega⟩
    have r := fuse3a s.p m U K d hd hK low Us h3 hB hU hUs (rest.map dgp ++ endW s.e)
    have e := mergeLast_eqv (m + 2)
      (((1, U - 1) :: (Us.map (· - 1)).map (fun N => (0, N)) ++ (d + 1, K) :: rest).map dgp ++ endW s.e)
      ((1, s.p + 2 + 5 * 4 ^ low.length) :: lowAfter low) (by unfold lowAfter; exact lastOk_cons1 _ (by omega) _)
    have e' := Eqv.app (x := [([], 2)]) (y := [([], 2)]) Eqv.rfl e
    refine Run.of ?_ (r.to ?_)
    · simp only [St.cs, hs, List.map_append, map_dgp3, List.map_cons, List.append_assoc, List.cons_append]
      simpa [dgp] using Eqv.rfl
    · simp only [St.cs, show m + 3 - 1 = m + 2 by omega]
      simp only [lowAfter, List.map_append, List.map_cons, map_dgp0, List.append_assoc, List.cons_append,
        List.nil_append] at e' ⊢
      simpa [dgp, Function.comp_def] using e'
  · cases h

/-- Fusion T3 (cases b, c) as a move: above the digit 3 comes `d < 3`; `Vs`, `(e, J)`, `rest'` describe the counter above
after the first carry (`(d + 1, K) :: rest0 = Vs ++ (e, J) :: rest'` with `Vs` all 3). -/
def fuse3bcE (s : St) (low : List Nat) (M d K : Nat) (Vs : List Nat) (e J : Nat) (rest' : List Dg) : Option St :=
  if Ok3 low ∧ 3 ≤ M ∧ d < 3 ∧ 2 ≤ K ∧ Vs.all (fun N => decide (3 ≤ N)) ∧ e < 3 ∧ 2 ≤ J then
    some ⟨0, mergeLast (M - 1) ((1, s.p + 2 + 5 * 4 ^ low.length) :: lowAfter low) ++
      (Vs.map (· - 1)).map (fun N => (0, N)) ++ (e + 1, J) :: rest', s.e⟩
  else none

theorem fuse3bcE_sound {s s' : St} {low : List Nat} {M d K : Nat} {rest0 : List Dg} {Vs : List Nat} {e J : Nat}
    {rest' : List Dg}
    (hs : s.ds = low.map (fun N => (3, N)) ++ (2, 2) :: (3, M) :: (d, K) :: rest0)
    (hshape : (d + 1, K) :: rest0 = Vs.map (fun N => (3, N)) ++ (e, J) :: rest')
    (h : fuse3bcE s low M d K Vs e J rest' = some s') : Run 1 s.cs s'.cs := by
  simp only [fuse3bcE] at h
  split at h
  · rename_i hc
    obtain ⟨hl, hM, hd, hK, hVs, he, hJ⟩ := hc
    cases h
    obtain ⟨h3, hB⟩ := ok3_spec hl
    simp only [List.all_eq_true, decide_eq_true_eq] at hVs
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 3 := ⟨M - 3, by omega⟩
    have hsh : dg (d + 1) K :: (rest0.map dgp ++ endW s.e) = Vs.map (dg 3) ++ dg e J :: (rest'.map dgp ++ endW s.e) := by
      have := congrArg (fun l => l.map dgp ++ endW s.e) hshape
      simpa [dgp, Function.comp_def] using this
    have r := fuse3bc s.p m d K e J hd hK he hJ low Vs h3 hB hVs (rest0.map dgp ++ endW s.e) (rest'.map dgp ++ endW s.e) hsh
    have e1 := mergeLast_eqv (m + 2)
      (((Vs.map (· - 1)).map (fun N => (0, N)) ++ (e + 1, J) :: rest').map dgp ++ endW s.e)
      ((1, s.p + 2 + 5 * 4 ^ low.length) :: lowAfter low) (by unfold lowAfter; exact lastOk_cons1 _ (by omega) _)
    have e' := Eqv.app (x := [([], 2)]) (y := [([], 2)]) Eqv.rfl e1
    refine Run.of ?_ (r.to ?_)
    · simp only [St.cs, hs, List.map_append, map_dgp3, List.map_cons, List.append_assoc, List.cons_append]
      simpa [dgp] using Eqv.rfl
    · simp only [St.cs, show m + 3 - 1 = m + 2 by omega]
      simp only [lowAfter, List.map_append, List.map_cons, map_dgp0, List.append_assoc, List.cons_append,
        List.nil_append] at e' ⊢
      simpa [dgp, Function.comp_def] using e'
  · cases h

/-! ## The ends of the tape -/

def zeros (Ns : List Nat) : List Dg := (Ns.map (· - 1)).map (fun N => (0, N))

/-- Every digit is 3: the carry runs into the end word. -/
def overE (s : St) (Ns : List Nat) : Option St :=
  if Ns.all (fun N => decide (3 ≤ N)) then
    match s.e with
    | 0 => some ⟨0, (1, s.p + 2) :: zeros Ns, 0⟩
    | 1 => some ⟨0, (1, s.p + 2) :: zeros Ns ++ [(0, 1)], 0⟩
    | 2 => some ⟨s.p + 1, zeros Ns ++ [(0, 1)], 4⟩
    | 3 => some ⟨s.p + 1, zeros Ns, 4⟩
    | _ => some ⟨s.p + 1, zeros Ns, 0⟩
  else none

theorem overE_sound {s s' : St} {Ns : List Nat} (hs : s.ds = Ns.map (fun N => (3, N))) (h : overE s Ns = some s') :
    Run 1 s.cs s'.cs := by
  simp only [overE] at h
  split at h
  · rename_i hc
    simp only [List.all_eq_true, decide_eq_true_eq] at hc
    have c3 : (s.ds.map dgp) = carryA (car Ns) := by rw [hs, map_dgp3, car_eq _ hc]
    have o := out_eq Ns hc
    have hL := fun r => run1 (g_L s.p r)
    obtain ⟨p, ds, e⟩ := s
    simp only at hs c3 h
    rcases e with _ | _ | _ | _ | e
    · cases h
      have g := run1 (g_E_01 p (car Ns))
      have t := g.tr (hL _) rfl
      simp only [St.cs, c3, zeros, map_dgp0, endW] at t ⊢
      simp only [H175626.rotL, o] at t
      simpa [dgp, dg, sep, off, Function.comp_def] using t.le (d := 1) (by omega)
    · cases h
      have g := run1 (g_E_010101 p (car Ns))
      have t := g.tr (hL _) rfl
      simp only [St.cs, c3, zeros, map_dgp0, endW] at t ⊢
      simp only [H175626.rotL, o] at t
      simpa [dgp, dg, sep, off, Function.comp_def] using t.le (d := 1) (by omega)
    · cases h
      have g := run1 (g_E_01101 p (car Ns))
      simp only [St.cs, c3, zeros, map_dgp0, endW] at g ⊢
      simp only [stdL, o] at g
      simpa [dgp, dg, sep, off, Function.comp_def, show p + 1 + 2 = p + 3 by omega] using g
    · cases h
      have g := run1 (g_E_011 p (car Ns))
      simp only [St.cs, c3, zeros, map_dgp0, endW] at g ⊢
      simp only [stdL, o] at g
      simpa [dgp, dg, sep, off, Function.comp_def, show p + 1 + 2 = p + 3 by omega] using g
    · cases h
      have g := run1 (g_E_none p (car Ns))
      simp only [St.cs, c3, zeros, map_dgp0, endW] at g ⊢
      simp only [stdL, o] at g
      simpa [dgp, dg, sep, off, Function.comp_def, show p + 1 + 2 = p + 3 by omega] using g
  · cases h

/-- The top digit's block runs out: its separator joins the end word. -/
def topE (s : St) (Ns : List Nat) (d N : Nat) : Option St :=
  if Ns.all (fun N => decide (3 ≤ N)) then
    if d = 2 ∧ N = 2 ∧ s.e = 0 then some ⟨s.p + 1, zeros Ns, 1⟩
    else if d = 0 ∧ N = 1 ∧ s.e = 0 then some ⟨s.p + 1, zeros Ns, 2⟩
    else if d = 0 ∧ N = 1 ∧ s.e = 4 then some ⟨s.p + 1, zeros Ns, 3⟩
    else none
  else none

theorem topE_sound {s s' : St} {Ns : List Nat} {d N : Nat} (hs : s.ds = Ns.map (fun N => (3, N)) ++ [(d, N)])
    (h : topE s Ns d N = some s') : Run 1 s.cs s'.cs := by
  simp only [topE] at h
  split at h
  · rename_i hc
    simp only [List.all_eq_true, decide_eq_true_eq] at hc
    have o := out_eq Ns hc
    obtain ⟨p, ds, e⟩ := s
    simp only at hs h
    subst hs
    split at h
    · rename_i h1; obtain ⟨rfl, rfl, rfl⟩ := h1; cases h
      have g := run1 (g_T_00 p 0 (car Ns) (endW 0))
      have g' := Run.merge (a := stdL p (car Ns)) (r := []) (by simpa [endW] using g)
      simp only [St.cs, List.map_append, map_dgp3, car_eq _ hc, zeros, endW] at g' ⊢
      simp only [stdL, o] at g'
      simpa [dgp, dg, sep, off, Function.comp_def, show p + 1 + 2 = p + 3 by omega] using g'
    split at h
    · rename_i _ h1; obtain ⟨rfl, rfl, rfl⟩ := h1; cases h
      have g := run1 (g_T_0 p 0 (car Ns) (endW 0))
      have g' := Run.merge (a := stdL p (car Ns)) (r := []) (by simpa [endW] using g)
      simp only [St.cs, List.map_append, map_dgp3, car_eq _ hc, zeros, endW] at g' ⊢
      simp only [stdL, o] at g'
      simpa [dgp, dg, sep, off, Function.comp_def, show p + 1 + 2 = p + 3 by omega] using g'
    split at h
    · rename_i _ _ h1; obtain ⟨rfl, rfl, rfl⟩ := h1; cases h
      have g := run1 (g_T_0 p 0 (car Ns) [])
      simp only [St.cs, List.map_append, map_dgp3, car_eq _ hc, zeros, endW] at g ⊢
      simp only [stdL, o] at g
      simpa [dgp, dg, sep, off, Function.comp_def, show p + 1 + 2 = p + 3 by omega] using g
    · cases h
  · cases h

/-! ## Fusion T3 whose carry runs off the top (first near 10^5142 steps) -/

def fuseTop0E (s : St) (low : List Nat) (M : Nat) : Option St :=
  if Ok3 low ∧ 3 ≤ M ∧ 3 * 4 ^ low.length ≤ s.p ∧ s.e = 0 then
    some ⟨16 * 4 ^ low.length - 1, (0, s.p + 2 - 3 * 4 ^ low.length) :: lowAfter low ++ [(0, M)], 0⟩
  else none

theorem fuseTop0E_sound {s s' : St} {low : List Nat} {M : Nat}
    (hs : s.ds = low.map (fun N => (3, N)) ++ [(2, 2), (3, M)]) (h : fuseTop0E s low M = some s') :
    Run 1 s.cs s'.cs := by
  simp only [fuseTop0E] at h
  split at h
  · rename_i hc
    obtain ⟨hl, hM, hp, he⟩ := hc
    cases h
    obtain ⟨h3, hB⟩ := ok3_spec hl
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 3 := ⟨M - 3, by omega⟩
    have r := fuseTop0 s.p m low h3 hB hp
    have X1 : 1 ≤ 4 ^ low.length := Nat.one_le_pow _ _ (by omega)
    simp only [St.cs, hs, he, endW, lowAfter, List.map_append, map_dgp3, map_dgp0, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append]
    rw [show 16 * 4 ^ low.length - 1 + 2 = 16 * 4 ^ low.length + 1 by omega]
    simpa [dgp] using r
  · cases h

def fuseTop1E (s : St) (low : List Nat) (M U : Nat) (Us : List Nat) : Option St :=
  if Ok3 low ∧ 3 ≤ M ∧ 3 * 4 ^ low.length ≤ s.p ∧ s.e = 0 ∧ 3 ≤ U ∧ Us.all (fun N => decide (3 ≤ N)) then
    some ⟨0, mergeLast (M - 1) ((1, 16 * 4 ^ low.length) :: (0, s.p + 2 - 3 * 4 ^ low.length) :: lowAfter low) ++
      (1, U - 1) :: (Us.map (· - 1)).map (fun N => (0, N)), 0⟩
  else none

theorem fuseTop1E_sound {s s' : St} {low : List Nat} {M U : Nat} {Us : List Nat}
    (hs : s.ds = low.map (fun N => (3, N)) ++ (2, 2) :: (3, M) :: (3, U) :: Us.map (fun N => (3, N)))
    (h : fuseTop1E s low M U Us = some s') : Run 1 s.cs s'.cs := by
  simp only [fuseTop1E] at h
  split at h
  · rename_i hc
    obtain ⟨hl, hM, hp, he, hU, hUs⟩ := hc
    cases h
    obtain ⟨h3, hB⟩ := ok3_spec hl
    simp only [List.all_eq_true, decide_eq_true_eq] at hUs
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 3 := ⟨M - 3, by omega⟩
    have X1 : 1 ≤ 4 ^ low.length := Nat.one_le_pow _ _ (by omega)
    have r := fuseTop1 s.p m U low Us h3 hB hp hU hUs
    have e := mergeLast_eqv (m + 2)
      (((1, U - 1) :: (Us.map (· - 1)).map (fun N => (0, N))).map dgp ++ endW 0)
      ((1, 16 * 4 ^ low.length) :: (0, s.p + 2 - 3 * 4 ^ low.length) :: lowAfter low)
      (by
        have := lastOk_cons1 (16 * 4 ^ low.length) (by omega) ((s.p + 2 - 3 * 4 ^ low.length) :: sub 5 (low.map (· - 1)))
        simpa [lowAfter] using this)
    have e' := Eqv.app (x := [([], 2)]) (y := [([], 2)]) Eqv.rfl e
    refine Run.of ?_ (r.to ?_)
    · simp only [St.cs, hs, he, List.map_append, map_dgp3, List.map_cons, List.append_assoc, List.cons_append]
      simpa [dgp, endW] using Eqv.rfl
    · simp only [St.cs, he, show m + 3 - 1 = m + 2 by omega]
      simp only [lowAfter, List.map_append, List.map_cons, map_dgp0, List.append_assoc, List.cons_append,
        List.nil_append] at e' ⊢
      simpa [dgp, endW, Function.comp_def] using e'
  · cases h

end Q175626
