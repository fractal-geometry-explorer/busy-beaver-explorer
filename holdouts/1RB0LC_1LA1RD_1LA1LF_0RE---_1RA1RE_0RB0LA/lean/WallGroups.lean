import WallWords
import Std.Data.DHashMap
import Std.Data.HashMap

/-!
# A fast run of the queue map, every result with its proof

The tape right of the head is a chain of groups (`G`): a word of walls, the settled tokens `q` behind it, and the rest, which is again a chain.
The rest is worked out ahead of time: `fut` is the stream that it gives in its next visits, and `rest` is the chain after these.  So a group can make thousands of
visits at a time, and long runs of equal visits are done by doubling (`mac`).  When a word needs cells behind its last token before the next visit, the next group
touches it, and the two become one word (`feed`).  The next group is needed as it is now and not as it is after the stream, so `old` is the chain
`t` visits ago; it is run once more for these `t` visits (`next_det` says that this gives the same tape).

`Den g T`: the chain `g` stands for the tape `T`.  `Runs g s g'`: a tape of `g` gives the stream `s` and is a tape of `g'` then.  The functions return
their results together with proofs of this, also out of the tables, so nothing has to be proved about the tables.  How far to work ahead, and what to double,
is chosen by code about which nothing is claimed: a bad choice makes the run slow or stops it.

`WallWalk.lean` puts the left end in front of such a chain and counts steps.
-/

namespace H124153.Far

open TM

/-! ## Streams with repeats -/

/-- A stream repeated so many times. -/
abbrev It := Pat × Nat

def flat : List It → Pat
  | [] => []
  | (p, n) :: s => pwr n p ++ flat s

theorem flat_append : ∀ a b : List It, flat (a ++ b) = flat a ++ flat b
  | [], _ => rfl
  | (p, n) :: a, b => by rw [List.cons_append, flat, flat_append a b, flat, List.append_assoc]

theorem flat_one (i : It) : flat [i] = pwr i.2 i.1 := List.append_nil _

/-- One more item at the end of a list that is kept in reverse. -/
def pushR (a : It) : List It → List It
  | [] => [a]
  | (p, n) :: s => if p = a.1 then (p, n + a.2) :: s else a :: (p, n) :: s

theorem flat_pushR (a : It) (s : List It) : flat (pushR a s).reverse = flat s.reverse ++ pwr a.2 a.1 := by
  unfold pushR
  split
  · exact flat_one a
  · split
    · rename_i p n s e
      subst e
      rw [List.reverse_cons, flat_append, flat_one, List.reverse_cons, flat_append, flat_one, pwr_add, List.append_assoc]
    · rw [List.reverse_cons, flat_append, flat_one]

def pushRs (s acc : List It) : List It := s.foldl (fun acc i => pushR i acc) acc

theorem flat_pushRs : ∀ (s acc : List It), flat (pushRs s acc).reverse = flat acc.reverse ++ flat s
  | [], _ => (List.append_nil _).symm
  | (p, n) :: s, acc => by
    show flat (pushRs s (pushR (p, n) acc)).reverse = _
    rw [flat_pushRs s, flat_pushR, List.append_assoc]; rfl

def cat (a b : List It) : List It := (pushRs b a.reverse).reverse

theorem flat_cat (a b : List It) : flat (cat a b) = flat a ++ flat b := by
  rw [cat, flat_pushRs, List.reverse_reverse]

def nvI : List It → Nat
  | [] => 0
  | (p, n) :: s => n * nv p + nvI s

theorem nvI_eq : ∀ s, nvI s = nv (flat s)
  | [] => rfl
  | (p, n) :: s => by rw [nvI, flat, nv_append, nv_pwr, nvI_eq s]

/-- A sum over the tokens of a stream. -/
def sumP (c : Nat → Nat) : Pat → Nat
  | [] => 0
  | 0 :: s => sumP c s
  | (x + 1) :: s => c x + sumP c s

def sumI (c : Nat → Nat) : List It → Nat
  | [] => 0
  | (p, n) :: s => n * sumP c p + sumI c s

theorem sumP_append (c : Nat → Nat) : ∀ a b, sumP c (a ++ b) = sumP c a + sumP c b
  | [], _ => (Nat.zero_add _).symm
  | 0 :: a, b => sumP_append c a b
  | (x + 1) :: a, b => by rw [List.cons_append, sumP, sumP_append c a b, sumP, Nat.add_assoc]

theorem sumP_pwr (c : Nat → Nat) (n : Nat) (p : Pat) : sumP c (pwr n p) = n * sumP c p := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih => rw [pwr, sumP_append, ih, Nat.succ_mul, Nat.add_comm]

theorem sumI_eq (c : Nat → Nat) : ∀ s, sumI c s = sumP c (flat s)
  | [] => rfl
  | (p, n) :: s => by rw [sumI, flat, sumP_append, sumP_pwr, sumI_eq c s]

theorem sumP_toc (c : Nat → Nat) : ∀ s, sumP c s = ((toc s).map c).sum
  | [] => rfl
  | 0 :: s => sumP_toc c s
  | (x + 1) :: s => by rw [sumP, sumP_toc c s]; rfl

/-- Cells of a token. -/
def cellsOf (x : Nat) : Nat := 6 * x + 5

theorem tk_length (x : Nat) : (tk x).length = cellsOf x := by
  induction x with
  | zero => rfl
  | succ x ih => simp only [tk, pw, List.length_append, w6, List.length_cons, List.length_nil, cellsOf] at ih ⊢; omega

theorem tT_length : ∀ l : List Nat, (tT l).length = (l.map cellsOf).sum
  | [] => rfl
  | x :: l => by rw [tT, List.length_append, tT_length l, tk_length]; rfl

theorem sum_cells (s : Pat) : sumP cellsOf s = (tT (toc s)).length := by rw [sumP_toc, tT_length]

/-- A stream cut behind the `k`-th visit and the tokens after it. -/
def cutP : Nat → Pat → Pat × Pat
  | _, [] => ([], [])
  | 0, 0 :: s => ([], 0 :: s)
  | 0, (x + 1) :: s => ((x + 1) :: (cutP 0 s).1, (cutP 0 s).2)
  | k + 1, 0 :: s => (0 :: (cutP k s).1, (cutP k s).2)
  | k + 1, (x + 1) :: s => ((x + 1) :: (cutP (k + 1) s).1, (cutP (k + 1) s).2)

theorem cutP_eq : ∀ k s, (cutP k s).1 ++ (cutP k s).2 = s
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, 0 :: _ => rfl
  | 0, (x + 1) :: s => congrArg ((x + 1) :: ·) (cutP_eq 0 s)
  | k + 1, 0 :: s => congrArg (0 :: ·) (cutP_eq k s)
  | k + 1, (x + 1) :: s => congrArg ((x + 1) :: ·) (cutP_eq (k + 1) s)

theorem cutP_nv : ∀ k s, k ≤ nv s → nv (cutP k s).1 = k
  | 0, [], _ => rfl
  | _ + 1, [], h => by simp at h
  | 0, 0 :: _, _ => rfl
  | 0, (x + 1) :: s, _ => by rw [cutP, nv_succ]; exact cutP_nv 0 s (Nat.zero_le _)
  | k + 1, 0 :: s, h => by rw [cutP, nv_zero, cutP_nv k s (by simpa using h)]
  | k + 1, (x + 1) :: s, h => by rw [cutP, nv_succ]; exact cutP_nv (k + 1) s (by simpa using h)

def cutV : Nat → List It → Option (List It × List It)
  | k, [] => if k = 0 then some ([], []) else none
  | k, (p, n) :: s =>
    let c := nv p
    if c * n ≤ k then
      match cutV (k - c * n) s with
      | none => none
      | some a => some ((p, n) :: a.1, a.2)
    else if k = 0 then some ([], (p, n) :: s)
    else
      let j := k / c
      let r := k % c
      if r = 0 then some ([(p, j)], (p, n - j) :: s)
      else some ([(p, j), ((cutP r p).1, 1)], ((cutP r p).2, 1) :: (p, n - j - 1) :: s)

theorem cutV_sound : ∀ {k : Nat} {s a b : List It}, cutV k s = some (a, b) → flat s = flat a ++ flat b ∧ nv (flat a) = k
  | k, [], a, b, h => by
    unfold cutV at h
    split at h
    · rename_i e; cases h; exact ⟨rfl, e.symm⟩
    · cases h
  | k, (p, n) :: s, a, b, h => by
    unfold cutV at h
    dsimp only at h
    split at h
    · rename_i c
      split at h
      · cases h
      · rename_i a' h1
        obtain ⟨a1, b1⟩ := a'
        cases h
        obtain ⟨e, e'⟩ := cutV_sound h1
        refine ⟨by rw [flat, e, flat, List.append_assoc], ?_⟩
        rw [flat, nv_append, nv_pwr, e', Nat.mul_comm n]
        omega
    · rename_i c
      split at h
      · rename_i e; cases h; exact ⟨rfl, e.symm⟩
      · have hp : 0 < nv p := by
          rcases Nat.eq_zero_or_pos (nv p) with e | e
          · rw [e, Nat.zero_mul] at c; omega
          · exact e
        have hk := Nat.div_add_mod k (nv p)
        have hj : k / nv p < n := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.mul_comm n]; omega)
        split at h
        · rename_i e
          cases h
          refine ⟨?_, ?_⟩
          · conv => lhs; rw [flat, show n = k / nv p + (n - k / nv p) by omega, pwr_add, List.append_assoc]
            rw [flat_one]; rfl
          · rw [flat_one, nv_pwr]
            show k / nv p * nv p = k
            rw [Nat.mul_comm]; omega
        · cases h
          have hr := Nat.mod_lt k hp
          refine ⟨?_, ?_⟩
          · conv => lhs; rw [flat, show n = k / nv p + (1 + (n - k / nv p - 1)) by omega, pwr_add, pwr_add]
            have e1 : ∀ p : Pat, pwr 1 p = p := fun p => List.append_nil p
            have e2 := cutP_eq (k % nv p) p
            simp only [flat, e1, List.append_nil, List.append_assoc]
            generalize pwr (n - k / nv p - 1) p = X
            generalize pwr (k / nv p) p = Y
            rw [← List.append_assoc (cutP _ p).1, e2]
          · simp only [flat, nv_append, nv_pwr, cutP_nv _ p (Nat.le_of_lt hr), nv_nil, Nat.one_mul]
            rw [Nat.mul_comm]; omega

/-! ## Settled tokens, a list with two ends -/

structure Qu where
  f : List It
  b : List It
  deriving DecidableEq

namespace Qu

def items (q : Qu) : List It := q.f ++ q.b.reverse

/-- The tokens. -/
def toks (q : Qu) : List Nat := toc (flat q.items)

end Qu

theorem toc_pwr_two (x n : Nat) : toc (pwr (2 * n) [x + 1]) = toc (pwr n [x + 1, x + 1]) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, pwr, pwr, pwr, toc_append, toc_append, toc_append, ih]; rfl

theorem toc_filter : ∀ s : Pat, toc (s.filter (· != 0)) = toc s
  | [] => rfl
  | 0 :: s => toc_filter s
  | (x + 1) :: s => by
    rw [List.filter_cons_of_pos (by simp), toc, toc, toc_filter s]

theorem toc_pwr_congr {p p' : Pat} (h : toc p = toc p') (n : Nat) : toc (pwr n p) = toc (pwr n p') := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pwr, pwr, toc_append, toc_append, h, ih]

/-- The tokens of an item. -/
def tokI (i : It) : It :=
  match i.1.filter (· != 0) with
  | [x + 1, y + 1] => if x = y then ([x + 1], 2 * i.2) else ([x + 1, y + 1], i.2)
  | p => (p, i.2)

theorem tokI_eq (i : It) : toc (pwr (tokI i).2 (tokI i).1) = toc (pwr i.2 i.1) := by
  have h := toc_filter i.1
  unfold tokI
  split
  · rename_i x y e
    rw [e] at h
    split
    · rename_i c
      subst c
      rw [toc_pwr_two]; exact toc_pwr_congr h _
    · exact toc_pwr_congr h _
  · exact toc_pwr_congr h _

namespace Qu

def push (q : Qu) (i : It) : Qu :=
  let i := tokI i
  if i.1 = [] ∨ i.2 = 0 then q else ⟨q.f, pushR i q.b⟩

def pushAll (q : Qu) (s : List It) : Qu := s.foldl push q

theorem toks_push (q : Qu) (i : It) : (q.push i).toks = q.toks ++ toc (pwr i.2 i.1) := by
  rw [← tokI_eq]
  unfold push
  dsimp only
  split
  · rename_i h
    have : toc (pwr (tokI i).2 (tokI i).1) = [] := by
      rcases h with h | h
      · rw [h]; exact (toc_pwr_congr rfl _).trans (by generalize (tokI i).2 = n; induction n with | zero => rfl | succ n ih => rw [pwr]; exact ih)
      · rw [h]; rfl
    rw [this, List.append_nil]
  · rw [toks, toks, items, items, flat_append, flat_pushR, ← List.append_assoc, toc_append, ← flat_append]

theorem toks_pushAll : ∀ (s : List It) (q : Qu), (q.pushAll s).toks = q.toks ++ toc (flat s)
  | [], _ => (List.append_nil _).symm
  | i :: s, q => by
    show ((q.push i).pushAll s).toks = _
    rw [toks_pushAll s, toks_push, List.append_assoc, ← toc_append]; rfl

def norm (q : Qu) : Qu := match q.f with
  | [] => ⟨q.b.reverse, []⟩
  | _ => q

theorem toks_norm (q : Qu) : q.norm.toks = q.toks := by
  unfold norm
  split
  · rename_i e; rw [toks, toks, items, items, e, List.reverse_nil, List.append_nil]; rfl
  · rfl

def isEmpty (q : Qu) : Bool := q.f.isEmpty && q.b.isEmpty

theorem toks_empty {q : Qu} (h : q.isEmpty = true) : q.toks = [] := by
  obtain ⟨f, b⟩ := q
  simp only [isEmpty, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

/-- The first token. -/
def pop (q : Qu) : Option (Nat × Qu) :=
  match q.norm with
  | ⟨((x + 1) :: p, n + 1) :: s, b⟩ =>
    let s := if n = 0 then s else ((x + 1) :: p, n) :: s
    some (x, ⟨if p = [] then s else (p, 1) :: s, b⟩)
  | _ => none

theorem toks_pop {q q' : Qu} {x : Nat} (h : q.pop = some (x, q')) : q.toks = x :: q'.toks := by
  rw [← toks_norm]
  unfold pop at h
  split at h
  · rename_i x p n s b e
    rw [e]
    cases h
    have e1 : ∀ p : Pat, pwr 1 p = p := fun p => List.append_nil p
    have h1 : flat (if n = 0 then s else ((x + 1) :: p, n) :: s) = pwr n ((x + 1) :: p) ++ flat s := by
      split
      · rename_i c; rw [c]; rfl
      · rfl
    have h2 : ∀ s', flat (if p = [] then s' else (p, 1) :: s') = p ++ flat s' := by
      intro s'
      split
      · rename_i c; rw [c]; rfl
      · rw [flat, e1]
    simp only [toks, items, flat_append, h2, h1]
    simp only [flat, pwr, List.append_assoc, List.cons_append]
    rfl
  · cases h

end Qu

/-! ## Chains of groups -/

inductive G
  | edge
  | fin (w : Word)
  | grp (id : Nat) (w : Word) (q : Qu) (fut : List It) (t u sp : Nat) (old rest : G)
  deriving DecidableEq

/-- The tapes of a chain.  The number `id` is only a name for the tables, and `sp` says how far to work ahead; both mean nothing here. -/
def Den : G → Tape → Prop
  | .edge, T => T = E
  | .fin w, T => T = w.on blank
  | .grp _ w q fut t u _ old rest, T => ∃ Z Z' Z0 js, T = w.on (app (tT q.toks) Z) ∧ Flow (flat fut) Z Z' ∧ Den rest Z' ∧
      Den old Z0 ∧ Nexts t Z0 (app (tT js) Z) ∧ (tT js).length = u

def Runs (g : G) (s : Pat) (g' : G) : Prop := ∀ T, Den g T → ∃ T', Flow s T T' ∧ Den g' T'

theorem Runs.refl (g : G) : Runs g [] g := fun _ h => ⟨_, rfl, h⟩

theorem Runs.trans {g g1 g2 : G} {s s' : Pat} (h : Runs g s g1) (h' : Runs g1 s' g2) : Runs g (s ++ s') g2 := by
  intro T hT
  obtain ⟨T1, h1, hT⟩ := h _ hT
  obtain ⟨T2, h2, hT⟩ := h' _ hT
  exact ⟨T2, flow_append.mpr ⟨T1, h1, h2⟩, hT⟩

theorem Runs.silent {g0 g g1 : G} {s : Pat} (h : Runs g0 s g) (h' : Runs g [] g1) : Runs g0 s g1 := by
  have := h.trans h'
  rwa [List.append_nil] at this

/-- **Many visits to the first word**, which takes the first tokens `s` and makes `k` visits to the rest. -/
theorem runs_fire {i i' : Nat} {w w' : Word} {q q' : Qu} {fut a b : List It} {t u sp sp' k : Nat} {old rest : G} {s out : Pat} {r : List Nat}
    (h : Does w s k out w') (hs : nv s = 0) (hq : q.toks = toc s ++ r) (hf : flat fut = flat a ++ flat b) (ha : nv (flat a) = k)
    (hq' : q'.toks = r ++ toc (flat a)) :
    Runs (.grp i w q fut t u sp old rest) out (.grp i' w' q' b (t + k) (u + sumI cellsOf a) sp' old rest) := by
  rintro T ⟨Z, Z', Z0, js, rfl, hZ, hr, ho, ht, hu⟩
  rw [hf] at hZ
  obtain ⟨Y, h1, h2⟩ := flow_append.mp hZ
  have n1 := flow_first h1
  rw [ha] at n1
  refine ⟨_, ?_, Y, Z', Z0, js ++ toc (flat a), rfl, h2, hr, ho, ?_, ?_⟩
  · rw [hq, on_tokens, hq', on_tokens]
    exact h _ _ _ (flow_tokens hs _) (nexts_tokens r n1)
  · rw [on_tokens]
    exact ht.trans (nexts_tokens js n1)
  · rw [tT_append, List.length_append, hu, sumI_eq, sum_cells]

/-- The same when no token is left in front of the stream. -/
theorem runs_fire' {i i' : Nat} {w w' : Word} {q q' : Qu} {fut b : List It} {t u sp sp' : Nat} {old rest : G} {s out : Pat}
    (h : Does w s 0 out w') (hq : q.toks = []) (hf : flat fut = s ++ flat b) (hq' : q'.toks = []) :
    Runs (.grp i w q fut t u sp old rest) out (.grp i' w' q' b (t + nv s) (u + sumP cellsOf s) sp' old rest) := by
  rintro T ⟨Z, Z', Z0, js, rfl, hZ, hr, ho, ht, hu⟩
  rw [hf] at hZ
  obtain ⟨Y, h1, h2⟩ := flow_append.mp hZ
  refine ⟨_, ?_, Y, Z', Z0, js ++ toc s, rfl, h2, hr, ho, ?_, ?_⟩
  · rw [hq, hq']
    exact h _ _ _ h1 (.zero _)
  · rw [on_tokens]
    exact ht.trans (nexts_tokens js (flow_first h1))
  · rw [tT_append, List.length_append, hu, sum_cells]

/-- A word without cells: the head goes through to the rest. -/
theorem runs_through {i i' : Nat} {w : Word} {q q' : Qu} {fut a b : List It} {t u sp sp' k : Nat} {old rest : G}
    (hw : w.len = 0) (hs : nv (flat q.items) = 0) (hf : flat fut = flat a ++ flat b) (ha : nv (flat a) = k) (hq' : q'.toks = []) :
    Runs (.grp i w q fut t u sp old rest) (flat q.items ++ flat a) (.grp i' w q' b (t + k) (u + sumI cellsOf a) sp' old rest) := by
  rintro T ⟨Z, Z', Z0, js, rfl, hZ, hr, ho, ht, hu⟩
  rw [hf] at hZ
  obtain ⟨Y, h1, h2⟩ := flow_append.mp hZ
  have n1 := flow_first h1
  rw [ha] at n1
  refine ⟨Y, ?_, Y, Z', Z0, js ++ toc (flat a), ?_, h2, hr, ho, ?_, ?_⟩
  · rw [Word.on_empty hw]
    exact flow_append.mpr ⟨Z, flow_tokens hs Z, h1⟩
  · rw [Word.on_empty hw, hq']; rfl
  · rw [on_tokens]
    exact ht.trans (nexts_tokens js n1)
  · rw [tT_append, List.length_append, hu, sumI_eq, sum_cells]

theorem runs_edge (n : Nat) : Runs .edge (pwr n [0, 2]) .edge := by
  rintro T rfl
  refine ⟨E, ?_, rfl⟩
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨_, next_end, E, rfl, ih⟩

/-- Blank cells at the end left out. -/
def trim : List Bool → List Bool
  | [] => []
  | a :: s => if trim s = [] ∧ a = false then [] else a :: trim s

theorem trim_on : ∀ s, app (trim s) blank = app s blank
  | [] => rfl
  | a :: s => by
    have ih := trim_on s
    unfold trim
    split
    · rename_i c
      rw [c.1] at ih
      rw [app_cons, ← ih, c.2]; exact cons_false_blank.symm
    · rw [app_cons, app_cons, ih]

/-- One visit to the last word. -/
def visitE (w : Word) : Option (List Nat × Word) := (runEnd 100000000 cT w.cells .A).bind fun r => cutW (trim (false :: true :: false :: r))

theorem runs_fin {w w' : Word} {e : List Nat} (h : visitE w = some (e, w')) : Runs (.fin w) (0 :: syms e) (.fin w') := by
  rintro T rfl
  obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n, h1⟩ := runEnd_sound _ _ _ _ _ h1
  refine ⟨_, ⟨_, ⟨_, ⟨n, h1⟩, rfl⟩, ?_⟩, rfl⟩
  have e1 := (cutW_sound h2 blank).symm.trans (trim_on _)
  rw [show app [false, true, false] (app r blank) = app (false :: true :: false :: r) blank from rfl, ← e1]
  exact flow_syms e _

/-! ## Tables -/

structure VRes (w : Word) where
  em : Pat
  w' : Word
  t : Nat
  ok : Does w [] t em w'

structure FRes (w : Word) where
  left : List Nat
  w' : Word
  t : Nat
  ok : ∀ Y Y', Nexts t Y Y' → Front (w.on Y) (app (tT left) (w'.on Y'))

/-- Word, stream, and the number of doublings. -/
abbrev MKey := Word × Pat × Nat

structure MRes (k : MKey) where
  t : Nat
  out : List It
  v : Nat
  w' : Word
  ok : Does k.1 (pwr (2 ^ k.2.2) k.2.1) t (flat out) w'

structure RRes (g : G) where
  s : List It
  g' : G
  ok : Runs g (flat s) g'

structure Kept where
  g : G
  r : RRes g

structure Tab where
  vis : Std.DHashMap Word (fun w => Option (VRes w)) := {}
  fro : Std.DHashMap Word (fun w => Option (FRes w)) := {}
  mac : Std.DHashMap MKey (fun k => Option (MRes k)) := {}
  /-- Runs of chains, by name and number of visits, and older ones. -/
  cur : Std.HashMap (Nat × Nat) Kept := {}
  prev : Std.HashMap (Nat × Nat) Kept := {}
  size : Nat := 0
  next : Nat := 1

abbrev M := StateM Tab

/-- One visit; `none`: the word has to be longer. -/
def ask (w : Word) : M (Option (VRes w)) := do
  match (← get).vis.get? w with
  | some r => return r
  | none =>
    let r : Option (VRes w) := match h : visitW w with
      | none => none
      | some (e, w', t) => some ⟨0 :: syms e, w', t, Does.visit h⟩
    modify fun s => { s with vis := s.vis.insert w r }
    return r

def askF (w : Word) : M (Option (FRes w)) := do
  match (← get).fro.get? w with
  | some r => return r
  | none =>
    let r : Option (FRes w) := match h : frontW w with
      | none => none
      | some (e, w', t) => some ⟨e, w', t, fun _ _ => frontW_sound h⟩
    modify fun s => { s with fro := s.fro.insert w r }
    return r

structure BRes (w : Word) (s : Pat) where
  t : Nat
  out : List It
  v : Nat
  w' : Word
  ok : Does w s t (flat out) w'

theorem flat_cons_cat (e : Pat) (o : List It) : flat (cat [(e, 1)] o) = e ++ flat o := by
  rw [flat_cat, flat_one]; exact congrArg (· ++ flat o) (List.append_nil e)

/-- A word through a short stream, visit by visit.  `hasV`: the visits to the rest all come out of the stream. -/
def base (hasV : Bool) : Nat → (w : Word) → (s : Pat) → M (Option (BRes w s))
  | 0, _, _ => return none
  | f + 1, w, s => do
    if e : s = [] then return some ⟨0, [], 0, w, by subst e; exact Does.refl w⟩
    if e : hasV = true ∧ nv s = 0 then return some ⟨0, [], 0, pushAll w s, Does.tokens w e.2⟩
    if w.len > 4000 then return none
    match ← ask w with
    | none => match hs : s with
      | (x + 1) :: s' =>
        match ← base hasV f (w.push x) s' with
        | none => return none
        | some r => return some ⟨r.t, r.out, r.v, r.w', by rw [hs]; exact r.ok.push⟩
      | _ => return none
    | some r =>
      if r.w'.len = 0 then return none
      if c : r.t ≤ nv s then
        match ← base hasV f r.w' (dropV r.t s) with
        | none => return none
        | some r2 => return some ⟨r2.t, cat [(r.em, 1)] r2.out, r2.v + 1, r2.w', by rw [flat_cons_cat]; exact r.ok.inner r2.ok c⟩
      else if c : nv s = 0 then
        match ← base hasV f r.w' s with
        | none => return none
        | some r2 => return some ⟨r.t + r2.t, cat [(r.em, 1)] r2.out, r2.v + 1, r2.w', by rw [flat_cons_cat]; exact r.ok.comp r2.ok (.inr c)⟩
      else return none

def lookM (k : MKey) (go : M (Option (MRes k))) : M (Option (MRes k)) := do
  match (← get).mac.get? k with
  | some r => return r
  | none =>
    let r ← go
    modify fun s => { s with mac := s.mac.insert k r }
    return r

/-- A word through a stream repeated `2 ^ e` times. -/
def mac (p : Pat) : (e : Nat) → (w : Word) → M (Option (MRes (w, p, e)))
  | 0, w => lookM _ do
    match ← base (nv p != 0) 200 w p with
    | none => return none
    | some r => return some ⟨r.t, r.out, r.v, r.w', by
        show Does w (p ++ []) _ _ _
        rw [List.append_nil]; exact r.ok⟩
  | e + 1, w => lookM _ do
    match ← mac p e w with
    | none => return none
    | some a => match ← mac p e a.w' with
      | none => return none
      | some b =>
        if c : (a.t = 0 ∨ nv p = 0) ∧ a.out.length + b.out.length < 500 then
          return some ⟨a.t + b.t, cat a.out b.out, a.v + b.v, b.w', by
            show Does w (pwr (2 ^ (e + 1)) p) _ _ _
            rw [flat_cat, show 2 ^ (e + 1) = 2 ^ e + 2 ^ e by omega, pwr_add]
            exact a.ok.comp b.ok (c.1.imp_right fun h => by show nv (pwr (2 ^ e) p) = 0; rw [nv_pwr, h, Nat.mul_zero])⟩
        else return none

/-! ## The run -/

abbrev Sil (g : G) := {g' : G // Runs g [] g'}

/-- A word with a chain right behind it. -/
def joinW (w : Word) (sp : Nat) : G → G
  | .edge => .fin (w.append ⟨10, 5⟩)
  | .fin w2 => .fin (w.append w2)
  | .grp _ w2 q fut t u _ old rest => .grp 0 (w.append w2) q fut t u sp old rest

theorem den_joinW (w : Word) (sp : Nat) : ∀ {g : G} {Z : Tape}, Den g Z → Den (joinW w sp g) (w.on Z)
  | .edge, _, h => by
    cases h
    exact ((Word.on_append w ⟨10, 5⟩ blank).trans (congrArg w.on (by rw [Word.on]; exact congrArg (fun l => app l blank) (Word.cells_tok 0)))).symm
  | .fin w2, _, h => by cases h; exact (Word.on_append w w2 blank).symm
  | .grp _ w2 _ _ _ _ _ _ _, _, ⟨Z, Z', Z0, js, e, h⟩ => ⟨Z, Z', Z0, js, by rw [e, Word.on_append], h⟩

theorem runs_push {i j : Nat} {w : Word} {q q' : Qu} {fut : List It} {t u sp sp' x : Nat} {old rest : G} (h : q.toks = x :: q'.toks) :
    Runs (.grp i w q fut t u sp old rest) [] (.grp j (w.push x) q' fut t u sp' old rest) := by
  rintro T ⟨Z, Z', Z0, js, rfl, h'⟩
  exact ⟨_, rfl, Z, Z', Z0, js, by rw [h, token_on, Word.on_push], h'⟩

theorem runs_join {i : Nat} {w : Word} {q : Qu} {t u sp sp' : Nat} {old rest : G} (hq : q.toks = []) :
    Runs (.grp i w q [] t u sp old rest) [] (joinW w sp' rest) := by
  rintro T ⟨Z, Z', Z0, js, rfl, h, hr, -⟩
  cases h
  exact ⟨_, rfl, by rw [hq]; exact den_joinW w sp' hr⟩

/-- The next group is wanted as it is now: the chain of `t` visits ago is run once more. -/
theorem runs_rejoin {i : Nat} {w : Word} {q : Qu} {fut s : List It} {t u sp sp' : Nat} {old rest g' : G} (hq : q.toks = []) (h : Runs old (flat s) g')
    (ht : nvI s = t) (hu : sumI cellsOf s = u) : Runs (.grp i w q fut t u sp old rest) [] (joinW w sp' g') := by
  rintro T ⟨Z, Z', Z0, js, rfl, -, -, ho, hn, hl⟩
  obtain ⟨Y, h1, hY⟩ := h _ ho
  have h2 := flow_first h1
  rw [← nvI_eq, ht] at h2
  have e : Z = Y := app_cancel (by rw [hl, ← hu, sumI_eq, sum_cells]) (nexts_det hn h2)
  subst e
  exact ⟨_, rfl, by rw [hq]; exact den_joinW w sp' hY⟩

theorem runs_more {i j : Nat} {w : Word} {q : Qu} {fut s : List It} {t u sp sp' : Nat} {old rest g' : G} (h : Runs rest (flat s) g') :
    Runs (.grp i w q fut t u sp old rest) [] (.grp j w q (fut ++ s) t u sp' old g') := by
  rintro T ⟨Z, Z', Z0, js, rfl, hZ, hr, h'⟩
  obtain ⟨Y, h1, hY⟩ := h _ hr
  exact ⟨_, rfl, Z, Y, Z0, js, rfl, by rw [flat_append]; exact flow_append.mpr ⟨_, hZ, h1⟩, hY, h'⟩

theorem runs_first {i j : Nat} {w : Word} {q q' : Qu} {s a b : List It} {t u sp sp' : Nat} {old rest g' : G} (h : Runs rest (flat s) g')
    (hf : flat s = flat a ++ flat b) (ha : nv (flat a) = 0) (hq : q'.toks = q.toks ++ toc (flat a)) :
    Runs (.grp i w q [] t u sp old rest) [] (.grp j w q' b 0 (sumI cellsOf a) sp' rest g') := by
  rintro T ⟨Z, Z', Z0, js, rfl, hZ, hr, -⟩
  cases hZ
  obtain ⟨Y, h1, hY⟩ := h _ hr
  rw [hf] at h1
  obtain ⟨Y1, h1, h2⟩ := flow_append.mp h1
  have e := flow_first h1
  rw [ha] at e
  cases e
  exact ⟨_, rfl, Y1, Y, _, toc (flat a), by rw [hq, on_tokens], h2, hY, hr, .zero _, by rw [sumI_eq, sum_cells]⟩

/-- A rest that begins with a word without cells: its tokens are tokens of the group. -/
theorem runs_gone {i j i2 : Nat} {w w2 : Word} {q q2 q' : Qu} {fut2 : List It} {t u sp sp' t2 u2 sp2 : Nat} {old old2 rest2 : G} (hw : w2.len = 0)
    (hq : q'.toks = q.toks ++ q2.toks) :
    Runs (.grp i w q [] t u sp old (.grp i2 w2 q2 fut2 t2 u2 sp2 old2 rest2)) [] (.grp j w q' fut2 t2 u2 sp' old2 rest2) := by
  rintro T ⟨Z, Z', Z0, js, rfl, hZ, ⟨Y, Y', Y0, js2, rfl, h⟩, -⟩
  cases hZ
  exact ⟨_, rfl, Y, Y', Y0, js2, by rw [Word.on_empty hw, hq, on_tokens], h⟩

section
variable (call : (g : G) → Nat → M (Option (RRes g)))

/-- One token more for the word, or the next group. -/
def feed : (g : G) → M (Option (Sil g))
  | .grp _ w q fut t u sp old rest => do
    match h : q.pop with
    | some (x, q') => return some ⟨.grp 0 (w.push x) q' fut t u sp old rest, runs_push (Qu.toks_pop h)⟩
    | none =>
      if hq : q.isEmpty = true then
        if hf : fut = [] then return some ⟨joinW w sp rest, by subst hf; exact runs_join (Qu.toks_empty hq)⟩
        if h0 : t = 0 ∧ u = 0 then
          return some ⟨joinW w (max 1 (sp / 4)) old, runs_rejoin (s := []) (Qu.toks_empty hq) (Runs.refl old) h0.1.symm h0.2.symm⟩
        match ← call old t with
        | none => return none
        | some r =>
          if c : nvI r.s = t ∧ sumI cellsOf r.s = u then
            return some ⟨joinW w (max 1 (sp / 4)) r.g', runs_rejoin (Qu.toks_empty hq) r.ok c.1 c.2⟩
          else return none
      else return none
  | _ => return none

/-- More visits of the rest are worked out. -/
def ensure (need : Nat) : (g : G) → M (Option (Sil g))
  | .grp _ w q fut t u sp old rest => do
    if hf : fut = [] then
      match hr : rest with
      | .grp i2 w2 q2 fut2 t2 u2 sp2 old2 rest2 =>
        if hw : w2.len = 0 then
          return some ⟨.grp 0 w (q.pushAll q2.items) fut2 t2 u2 sp old2 rest2, by subst hf hr; exact runs_gone hw (Qu.toks_pushAll _ _)⟩
        match ← call (.grp i2 w2 q2 fut2 t2 u2 sp2 old2 rest2) need with
        | none => return none
        | some r => match h : cutV 0 r.s with
          | none => return none
          | some (a, b) => return some ⟨.grp 0 w (q.pushAll a) b 0 (sumI cellsOf a) (2 * sp) (.grp i2 w2 q2 fut2 t2 u2 sp2 old2 rest2) r.g', by
              subst hf hr; exact runs_first r.ok (cutV_sound h).1 (cutV_sound h).2 (Qu.toks_pushAll _ _)⟩
      | _ => match ← call rest need with
        | none => return none
        | some r => match h : cutV 0 r.s with
          | none => return none
          | some (a, b) => return some ⟨.grp 0 w (q.pushAll a) b 0 (sumI cellsOf a) (2 * sp) rest r.g', by
              subst hf; exact runs_first r.ok (cutV_sound h).1 (cutV_sound h).2 (Qu.toks_pushAll _ _)⟩
    match ← call rest need with
    | none => return none
    | some r => return some ⟨.grp 0 w q (fut ++ r.s) t u (2 * sp) old r.g', runs_more r.ok⟩
  | _ => return none

end

/-- The longest run of `2 ^ e` copies that makes some visits, but at most `m`. -/
def tryMac (w : Word) (p : Pat) (m : Nat) : Nat → M (Option ((e : Nat) × MRes (w, p, e)))
  | 0 => return none
  | e + 1 => do
    match ← mac p e w with
    | some r => if r.v ≤ m ∧ r.v ≠ 0 then return some ⟨e, r⟩ else tryMac w p m e
    | none => tryMac w p m e

/-- Equal pointers are equal. -/
instance (priority := high) : DecidableEq G := fun a b => withPtrEqDecEq a b fun _ => instDecidableEqG a b

def G.id : G → Nat
  | .grp i .. => i
  | _ => 0

/-- A run looked up, or made and kept. -/
def memo (g : G) (m : Nat) (go : M (Option (RRes g))) : M (Option (RRes g)) := do
  if g.id = 0 then go else
  let s ← get
  let found : Option (RRes g) := match s.cur[(g.id, m)]?.or s.prev[(g.id, m)]? with
    | some k => if h : k.g = g then some (h ▸ k.r) else none
    | none => none
  match found with
  | some r => return some r
  | none => match ← go with
    | none => return none
    | some r =>
      modify fun s =>
        if s.size > 5000000 then
          { s with prev := s.cur, cur := ({} : Std.HashMap (Nat × Nat) Kept).insert (g.id, m) ⟨g, r⟩, size := r.s.length }
        else { s with cur := s.cur.insert (g.id, m) ⟨g, r⟩, size := s.size + r.s.length }
      return some r

/-- The first `k` copies taken off. -/
def less (p : Pat) (n k : Nat) (s : List It) : List It := if n = k then s else (p, n - k) :: s

theorem flat_less {p : Pat} {n k : Nat} (h : k ≤ n) (s : List It) : flat ((p, n) :: s) = pwr k p ++ flat (less p n k s) := by
  unfold less
  split
  · rename_i e; rw [e]; rfl
  · rw [flat, flat, ← List.append_assoc, ← pwr_add, Nat.add_sub_cancel' h]

theorem runs_word {i j : Nat} {w : Word} {q q' : Qu} {fut : List It} {t u sp sp' : Nat} {old rest : G} {s : Pat} (h : toc s = q.toks) (h' : q'.toks = []) :
    Runs (.grp i w q fut t u sp old rest) [] (.grp j (pushAll w s) q' fut t u sp' old rest) := by
  rintro T ⟨Z, Z', Z0, js, rfl, h2⟩
  exact ⟨_, rfl, Z, Z', Z0, js, by rw [on_pushAll, h, h']; rfl, h2⟩

theorem Runs.rename {g : G} {s : Pat} {i j : Nat} {w : Word} {q : Qu} {fut : List It} {t u sp sp' : Nat} {old rest : G}
    (h : Runs g s (.grp i w q fut t u sp old rest)) : Runs g s (.grp j w q fut t u sp' old rest) := h

theorem Runs.item {g0 g g1 : G} {acc : List It} {e : Pat} (h : Runs g0 (flat acc.reverse) g) (h' : Runs g e g1) :
    Runs g0 (flat (pushR (e, 1) acc).reverse) g1 := by
  rw [flat_pushR, show pwr 1 e = e from List.append_nil e]; exact h.trans h'

theorem Runs.items {g0 g g1 : G} {acc o : List It} (h : Runs g0 (flat acc.reverse) g) (h' : Runs g (flat o) g1) :
    Runs g0 (flat (pushRs o acc).reverse) g1 := by
  rw [flat_pushRs]; exact h.trans h'

/-- `m` visits to the chain `g`; `acc` is the stream since `g0`, in reverse. -/
def loop : Nat → (g0 g : G) → Nat → (acc : List It) → Runs g0 (flat acc.reverse) g → M (Option (RRes g0))
  | 0, _, _, _, _, _ => return none
  | f + 1, g0, g, m, acc, h => do
    let call := fun (g : G) (n : Nat) => memo g n (loop f g g n [] (Runs.refl g))
    if m = 0 then
      match g, h with
      | .grp _ w q fut t u sp old rest, h =>
        let id ← modifyGet fun s => (s.next, { s with next := s.next + 1 })
        return some ⟨acc.reverse, .grp id w q fut t u sp old rest, h.rename⟩
      | g, h => return some ⟨acc.reverse, g, h⟩
    match g, h with
    | .edge, h => return some ⟨(pushR ([0, 2], m) acc).reverse, .edge, by rw [flat_pushR]; exact h.trans (runs_edge m)⟩
    | .fin w, h =>
      if e : w = ⟨10, 4⟩ then loop f g0 .edge m acc (h.silent (by
        subst e
        rintro T rfl
        exact ⟨_, rfl, (app_zeros [false, true, false, true] 1).symm⟩)) else
      match hv : visitE w with
      | none => return none
      | some (e, w') => loop f g0 (.fin w') (m - 1) (pushR (0 :: syms e, 1) acc) (h.item (runs_fin hv))
    | .grp i w q fut t u sp old rest, h =>
      if hw : w.len = 0 then
        let c := min m (nvI fut)
        if c = 0 then
          match ← ensure call m (.grp i w q fut t u sp old rest) with
          | none => return none
          | some g' => loop f g0 g'.1 m acc (h.silent g'.2)
        else match hc : cutV c fut with
          | none => return none
          | some (a, b) =>
            if hq : nvI q.items = 0 then
              loop f g0 (.grp 0 w ⟨[], []⟩ b (t + c) (u + sumI cellsOf a) sp old rest) (m - c) (pushRs a (pushRs q.items acc)) (by
                rw [flat_pushRs, flat_pushRs, List.append_assoc]
                exact h.trans (runs_through hw (by rw [← nvI_eq, hq]) (cutV_sound hc).1 (cutV_sound hc).2 rfl))
            else return none
      else match ← ask w with
      | none => match ← feed call (.grp i w q fut t u sp old rest) with
        | none => return none
        | some g' => loop f g0 g'.1 m acc (h.silent g'.2)
      | some r =>
        let few := decide (4 ≤ m ∧ r.t ≠ 0) && !q.isEmpty && (match fut with | (_, n) :: _ => decide (4 ≤ n) | [] => false) &&
          decide (q.f.length + q.b.length ≤ 12) && decide (sumI (fun _ => 1) q.items ≤ 12)
        if few then
          loop f g0 (.grp 0 (pushAll w (flat q.items)) ⟨[], []⟩ fut t u sp old rest) m acc (h.silent (runs_word rfl rfl))
        else if q.isEmpty ∧ r.t ≠ 0 ∧ fut = [] then
          match ← ensure call (max r.t sp) (.grp i w q fut t u sp old rest) with
          | none => return none
          | some g' => loop f g0 g'.1 m acc (h.silent g'.2)
        else
          let single : M (Option (RRes g0)) := do
            match hc : cutV r.t fut with
            | some (a, b) =>
              loop f g0 (.grp 0 r.w' (q.pushAll a) b (t + r.t) (u + sumI cellsOf a) sp old rest) (m - 1) (pushR (r.em, 1) acc)
                (h.item (runs_fire (r := q.toks) r.ok rfl rfl (cutV_sound hc).1 (cutV_sound hc).2 (Qu.toks_pushAll _ _)))
            | none => match ← ensure call (max r.t sp) (.grp i w q fut t u sp old rest) with
              | none => return none
              | some g' => loop f g0 g'.1 m acc (h.silent g'.2)
          if m < 4 then single else
          if hq : q.isEmpty = true then
            match hf : fut with
            | (p, n) :: fut' =>
              if n < 2 then single else
              match ← tryMac w p m ((min n (4 * m)).log2 + 1) with
              | none => single
              | some ⟨e, r⟩ =>
                if c : r.t = 0 ∧ 2 ^ e ≤ n then
                  loop f g0 (.grp 0 r.w' q (less p n (2 ^ e) fut') (t + 2 ^ e * nv p) (u + 2 ^ e * sumP cellsOf p) sp old rest)
                    (m - r.v) (pushRs r.out acc) (h.items (by
                      rw [← nv_pwr, ← sumP_pwr]
                      have ok := r.ok
                      rw [c.1] at ok
                      exact runs_fire' ok (Qu.toks_empty hq) (by rw [hf]; exact flat_less c.2 _) (Qu.toks_empty hq)))
                else single
            | [] => single
          else match hf : q.norm with
            | ⟨(p, n) :: f', b'⟩ =>
              if n < 2 ∨ nv p ≠ 0 then single else
              match ← tryMac w p m ((min n (4 * m)).log2 + 1) with
              | none => single
              | some ⟨e, r⟩ =>
                if c : nv p = 0 ∧ 2 ^ e ≤ n then
                  match hc : cutV r.t fut with
                  | some (a, b) =>
                    loop f g0 (.grp 0 r.w' (Qu.pushAll ⟨less p n (2 ^ e) f', b'⟩ a) b (t + r.t) (u + sumI cellsOf a) sp old rest)
                      (m - r.v) (pushRs r.out acc) (h.items (runs_fire (r := (⟨less p n (2 ^ e) f', b'⟩ : Qu).toks) r.ok
                        (by show nv (pwr (2 ^ e) p) = 0; rw [nv_pwr, c.1, Nat.mul_zero])
                        (by
                          rw [← Qu.toks_norm, hf, Qu.toks, Qu.toks, ← toc_append]
                          show toc (flat ((p, n) :: (f' ++ b'.reverse))) = _
                          simp only [Qu.items, flat_append, ← List.append_assoc, ← flat_less c.2]
                          simp only [flat, flat_append, List.append_assoc])
                        (cutV_sound hc).1 (cutV_sound hc).2 (Qu.toks_pushAll _ _)))
                  | none => match ← ensure call (max 1 sp) (.grp i w q fut t u sp old rest) with
                    | none => return none
                    | some g' => loop f g0 g'.1 m acc (h.silent g'.2)
                else single
            | _ => single

end H124153.Far
