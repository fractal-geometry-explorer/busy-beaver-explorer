import Queue

/-! # Many cycles of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC, each done on the two ends of the row only

The blocks are kept as keys `size + r`, where `r` is the number of cycles still to do: when a cycle makes every block
one (half) unit larger, the keys stay as they are. With the row go its sum `S` and the sum `P = later` of each size
times the number of blocks after it, which give a lower bound for the steps of a cycle; both are changed only at the
two ends. -/

namespace H29687

open TM

/-! ## The two sums -/

theorem later_append_one : ∀ (l : List Nat) (h : Nat), later (l ++ [h]) = later l + l.sum
  | [], h => by simp [later]
  | a :: l, h => by
    rw [List.cons_append, later, later, later_append_one l h, List.sum_cons, List.length_append, List.length_singleton,
      Nat.mul_add, Nat.mul_one]
    omega

/-- Take the blocks `t` (last block first) off the end of the row. -/
def popS : List Nat → Nat × Nat → Nat × Nat
  | [], w => w
  | h :: t, w => popS t (w.1 - h, w.2 - (w.1 - h))

theorem popS_spec : ∀ (t l : List Nat), popS t ((l ++ t.reverse).sum, later (l ++ t.reverse)) = (l.sum, later l)
  | [], l => by simp [popS]
  | h :: t, l => by
    have ih := popS_spec t l
    rw [popS, List.reverse_cons, ← List.append_assoc, later_append_one, List.sum_append]
    simp only [List.sum_singleton, Nat.add_sub_cancel]
    exact ih

/-- Put the blocks `t` (nearest first) at the end of the row. -/
def pushS : List Nat → Nat × Nat → Nat × Nat
  | [], w => w
  | h :: t, w => pushS t (w.1 + h, w.2 + w.1)

theorem pushS_spec : ∀ (t l : List Nat), pushS t (l.sum, later l) = ((l ++ t).sum, later (l ++ t))
  | [], l => by simp [pushS]
  | h :: t, l => by
    have ih := pushS_spec t (l ++ [h])
    rw [later_append_one, List.sum_append, List.sum_singleton, List.append_assoc] at ih
    exact ih

theorem sum_grow : ∀ l : List Nat, (l.map (· + 1)).sum = l.sum + l.length
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.sum_cons, List.sum_cons, List.length_cons, sum_grow l]; omega

theorem later_grow : ∀ l : List Nat, 2 * later (l.map (· + 1)) = 2 * later l + l.length * (l.length - 1)
  | [] => rfl
  | a :: l => by
    have ih := later_grow l
    rw [List.map_cons, later, later, List.length_map, List.length_cons, Nat.add_sub_cancel, Nat.add_mul a 1, Nat.one_mul,
      Nat.add_mul l.length 1, Nat.one_mul]
    have e : l.length * (l.length - 1) + l.length = l.length * l.length := by
      cases h : l.length with
      | zero => rfl
      | succ n => rw [Nat.add_sub_cancel, Nat.mul_succ (n + 1) n]
    omega

/-! ## The queue -/

/-- `front`: keys of the nearest blocks, nearest first; `back`: keys of the others, last one first; `c`: the number of
blocks; `N`: the counter; `W`: the cells behind the blocks; `w`: the two sums; `n`: steps counted so far. -/
structure Qst where
  front : List Nat
  back : List Nat
  c : Nat
  N : Nat
  W : List Bool
  w : Nat × Nat
  n : Nat

/-- The sizes when `r` cycles are left. -/
def sizes (r : Nat) (l : List Nat) : List Nat := l.map (· - r)

def Qst.row (r : Nat) (s : Qst) : List Nat := sizes r (s.front ++ s.back.reverse)

def Qst.cfg (r : Nat) (s : Qst) : Config := startC s.N (blks (s.row r) (app s.W blank))

structure Qst.Good (r : Nat) (s : Qst) : Prop where
  pos : ∀ k ∈ s.front ++ s.back.reverse, r < k
  hc : s.c = s.front.length + s.back.length
  hw : s.w = ((s.row r).sum, later (s.row r))

/-- Cut the new blocks (last one first) behind the last one of size 0: what stands from there on is kept as cells. -/
def cutZero : List Nat → List Nat × List Nat
  | [] => ([], [])
  | h :: t =>
    match cutZero t with
    | ([], t') => if h = 0 then ([0], t') else ([], h :: t')
    | (z :: zs, t') => (h :: z :: zs, t')

theorem cutZero_spec : ∀ l : List Nat, l = (cutZero l).1 ++ (cutZero l).2 ∧ ∀ e ∈ (cutZero l).2, 0 < e
  | [] => ⟨rfl, by simp [cutZero]⟩
  | h :: t => by
    obtain ⟨h1, h2⟩ := cutZero_spec t
    unfold cutZero
    split
    · next t' e =>
      rw [e] at h1 h2
      split
      · next h0 => subst h0; exact ⟨congrArg (0 :: ·) h1, h2⟩
      · next h0 =>
        refine ⟨congrArg (h :: ·) h1, ?_⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact h2 x hx
    · next z zs t' e =>
      rw [e] at h1 h2
      exact ⟨congrArg (h :: ·) h1, h2⟩

/-- One cycle, with `r + 1` cycles left before it, looking at `g + 1` blocks at the end and the runs of `k` others. -/
def tryQ (r g k : Nat) (s : Qst) : Option Qst :=
  match s.front, s.back.drop g with
  | a :: b :: f1 :: front, p :: rest =>
    let gs := sizes (r + 1) (s.back.take g)
    let kn := sizes (r + 1) (rest.take k)
    let more := rest.drop k
    let i := s.c - 3 - g
    let m := s.N + 2 - 2 * i
    if r + 3 ≤ a ∧ m % 2 = 1 ∧ 3 ≤ m ∧ 2 * i + 3 ≤ s.N + 2 ∧ kn ≠ [] then
      match tailOf 100000 m (kn.map (· + 1)) (p - (r + 2)) gs.reverse s.W with
      | some (l, L) =>
        let z := cutZero l
        let w1 := popS (gs ++ [p - (r + 1)]) s.w
        let w2 := popS kn w1
        let A := a - (r + 1)
        let B := b - (r + 1)
        let j := i - kn.length
        let S := w2.1 - A - B
        let P := w2.2 - A * (j + 1) - B * j
        some ⟨f1 :: front, z.2.map (· + r) ++ more, j + z.2.length, 2 * A + 8 * B + 13,
          cellsBs z.1.reverse ++ L, pushS z.2.reverse (S + j, P + j * (j - 1) / 2), s.n + 24 * w1.2⟩
      | none => none
    else none
  | _, _ => none

/-- Bring blocks to the front when only a few are left there; the last 64 stay. -/
def fill (s : Qst) : Qst :=
  match s.front with
  | _ :: _ :: _ :: _ => s
  | front => { s with front := front ++ (s.back.drop 64).reverse, back := s.back.take 64 }

/-- One cycle, with more and more blocks looked at. -/
def stepQ (r : Nat) (s : Qst) : Option Qst :=
  let s := fill s
  let g := (2 * s.c - s.N) / 2
  match tryQ r g 6 s with
  | some t => some t
  | none =>
    match tryQ r (g + 17) 20 s with
    | some t => some t
    | none => tryQ r (g + 47) 60 s

def runQ : Nat → Qst → Option Qst
  | 0, s => some s
  | r + 1, s =>
    match stepQ r s with
    | some t => runQ r t
    | none => none

theorem fill_row (s : Qst) : (fill s).front ++ (fill s).back.reverse = s.front ++ s.back.reverse := by
  unfold fill
  split
  · rfl
  · rw [List.append_assoc, ← List.reverse_append, List.take_append_drop]

theorem fill_spec (r : Nat) (s : Qst) (h : s.Good r) : (fill s).Good r ∧ (fill s).cfg r = s.cfg r ∧ (fill s).n = s.n := by
  have e := fill_row s
  have e2 : (fill s).row r = s.row r := congrArg (sizes r) e
  have e3 : (fill s).c = s.c ∧ (fill s).N = s.N ∧ (fill s).W = s.W ∧ (fill s).w = s.w ∧ (fill s).n = s.n := by
    unfold fill; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := e3
  refine ⟨⟨by rw [e]; exact h.pos, ?_, by rw [h4, e2]; exact h.hw⟩, ?_, h5⟩
  · rw [h1, h.hc]
    have := congrArg List.length e
    simpa [List.length_append, List.length_reverse] using this.symm
  · unfold Qst.cfg; rw [h2, h3, e2]

theorem sizes_grow (r : Nat) (l : List Nat) (h : ∀ k ∈ l, r + 1 < k) : (sizes (r + 1) l).map (· + 1) = sizes r l := by
  unfold sizes
  rw [List.map_map]
  refine List.map_congr_left fun k hk => ?_
  have := h k hk
  show k - (r + 1) + 1 = k - r
  omega

theorem sizes_add (r : Nat) (l : List Nat) : sizes r (l.map (· + r)) = l := by
  unfold sizes
  rw [List.map_map]
  conv => rhs; rw [← List.map_id l]
  exact List.map_congr_left fun k _ => Nat.add_sub_cancel k r

theorem tryQ_spec {r g k : Nat} {s t : Qst} (hs : s.Good (r + 1)) (h : tryQ r g k s = some t) :
    t.Good r ∧ ∃ d, t.n = s.n + d ∧ ReachGe trans (s.cfg (r + 1)) (t.cfg r) d := by
  unfold tryQ at h
  split at h
  · next a b f1 front p rest hf hb =>
    simp only at h
    split at h
    · next hc =>
      obtain ⟨ha, hm, h3, hi, hkn⟩ := hc
      split at h
      · next l L ht =>
        cases h
        -- the row in pieces
        have hback : s.back = s.back.take g ++ p :: (rest.take k ++ rest.drop k) := by
          rw [List.take_append_drop, ← hb, List.take_append_drop]
        have hg : (s.back.take g).length = g := by
          rw [List.length_take]
          have := congrArg List.length hb
          rw [List.length_drop, List.length_cons] at this
          omega
        have hc := hs.hc
        have hpos := hs.pos
        have hw := hs.hw
        have hcfg : s.cfg (r + 1) = startC s.N (blks (s.row (r + 1)) (app s.W blank)) := rfl
        have hrow : s.row (r + 1) = sizes (r + 1) (s.front ++ s.back.reverse) := rfl
        rw [hf, hback] at hrow hpos hc
        generalize s.back.take g = G at *
        generalize rest.take k = K at *
        generalize rest.drop k = M at *
        generalize s.row (r + 1) = R at *
        have hmem : ∀ x, x ∈ G ∨ x = p ∨ x ∈ K ∨ x ∈ M ∨ x = a ∨ x = b ∨ x ∈ f1 :: front → r + 1 < x := by
          intro x hx
          refine hpos x ?_
          simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hx ⊢
          grind
        have hpp := hmem p (by simp)
        have hbb := hmem b (by simp)
        have hrow2 : R = (a - (r + 1)) :: (b - (r + 1)) :: (sizes (r + 1) (f1 :: front ++ M.reverse) ++ (sizes (r + 1) K).reverse) ++
            (p - (r + 2) + 1) :: (sizes (r + 1) G).reverse := by
          rw [hrow, show p - (r + 2) + 1 = p - (r + 1) by omega]
          simp [sizes]
        have hj : s.c - 3 - g = (sizes (r + 1) (f1 :: front ++ M.reverse) ++ (sizes (r + 1) K).reverse).length := by
          rw [hc]
          simp only [sizes, List.length_append, List.length_map, List.length_reverse, List.length_cons]
          omega
        have hj2 : s.c - 3 - g - (sizes (r + 1) K).length = (sizes (r + 1) (f1 :: front ++ M.reverse)).length := by
          rw [hj, List.length_append, List.length_reverse, Nat.add_sub_cancel]
        have ht' : tailOf 100000 (s.N + 2 - 2 * (s.c - 3 - g)) (((sizes (r + 1) K).reverse).map (· + 1)).reverse
            (p - (r + 2)) (sizes (r + 1) G).reverse s.W = some (l, L) := by
          rw [← ht, List.map_reverse, List.reverse_reverse]
        have hmidpos : ∀ e ∈ sizes (r + 1) (f1 :: front ++ M.reverse) ++ (sizes (r + 1) K).reverse, 0 < e := by
          intro e he
          simp only [sizes, List.mem_append, List.mem_reverse, List.mem_map] at he
          rcases he with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
          · have := hmem x (by rcases hx with hx | hx <;> simp [hx])
            omega
          · have := hmem x (by simp [hx])
            omega
        have hr := cycle_rule (N := s.N) (A := a - (r + 1)) (B := b - (r + 1)) (by omega) (by omega)
          (mid := sizes (r + 1) (f1 :: front ++ M.reverse)) (by simp [sizes]) (kn := (sizes (r + 1) K).reverse)
          (by simpa using hkn) hmidpos hm h3 (by rw [← hj]; omega) ht'
        rw [← hrow2] at hr
        obtain ⟨hz, hz2⟩ := cutZero_spec l
        generalize (cutZero l).1 = z1 at *
        generalize (cutZero l).2 = z2 at *
        -- the new row
        have hnew : sizes r (f1 :: front ++ (z2.map (· + r) ++ M).reverse) =
            (sizes (r + 1) (f1 :: front ++ M.reverse)).map (· + 1) ++ z2.reverse := by
          rw [sizes_grow r _ (fun x hx => hmem x (by
            simp only [List.mem_append, List.mem_reverse] at hx
            rcases hx with hx | hx <;> simp [hx]))]
          conv => rhs; rw [← sizes_add r z2]
          simp [sizes]
        -- the sums
        have hw1 : popS (sizes (r + 1) G ++ [p - (r + 1)]) s.w =
            (((a - (r + 1)) :: (b - (r + 1)) :: (sizes (r + 1) (f1 :: front ++ M.reverse) ++ (sizes (r + 1) K).reverse)).sum,
              later ((a - (r + 1)) :: (b - (r + 1)) :: (sizes (r + 1) (f1 :: front ++ M.reverse) ++ (sizes (r + 1) K).reverse))) := by
          have h1 := popS_spec (sizes (r + 1) G ++ [p - (r + 1)])
            ((a - (r + 1)) :: (b - (r + 1)) :: (sizes (r + 1) (f1 :: front ++ M.reverse) ++ (sizes (r + 1) K).reverse))
          rw [List.reverse_append] at h1
          rw [hw, hrow2, show p - (r + 2) + 1 = p - (r + 1) by omega]
          exact h1
        have hw2 : popS (sizes (r + 1) K)
            (((a - (r + 1)) :: (b - (r + 1)) :: (sizes (r + 1) (f1 :: front ++ M.reverse) ++ (sizes (r + 1) K).reverse)).sum,
              later ((a - (r + 1)) :: (b - (r + 1)) :: (sizes (r + 1) (f1 :: front ++ M.reverse) ++ (sizes (r + 1) K).reverse))) =
            (((a - (r + 1)) :: (b - (r + 1)) :: sizes (r + 1) (f1 :: front ++ M.reverse)).sum,
              later ((a - (r + 1)) :: (b - (r + 1)) :: sizes (r + 1) (f1 :: front ++ M.reverse))) :=
          popS_spec (sizes (r + 1) K) ((a - (r + 1)) :: (b - (r + 1)) :: sizes (r + 1) (f1 :: front ++ M.reverse))
        refine ⟨⟨?_, ?_, ?_⟩, _, rfl, ?_⟩
        · intro x hx
          simp only [List.mem_append, List.mem_reverse, List.mem_map] at hx
          rcases hx with hx | ⟨y, hy, rfl⟩ | hx
          · have := hmem x (by simp [hx]); omega
          · have := hz2 y hy; omega
          · have := hmem x (by simp [hx]); omega
        · show s.c - 3 - g - _ + _ = _
          rw [hj2]
          simp only [sizes, List.length_append, List.length_map, List.length_reverse, List.length_cons]
          omega
        · show pushS _ _ = ((sizes r _).sum, later (sizes r _))
          rw [hnew, hj2, hw1, hw2, ← pushS_spec, sum_grow]
          generalize sizes (r + 1) (f1 :: front ++ M.reverse) = Q
          have hl := later_grow Q
          congr 2
          · simp only [List.sum_cons]; omega
          · simp only [later, List.length_cons]
            generalize (a - (r + 1)) * (Q.length + 1) = x1
            generalize (b - (r + 1)) * Q.length = x2
            omega
        · rw [hw1]
          refine ReachGe.mono trans (b := 24 * _) ?_ (Nat.le_refl _)
          have e : ∀ w' n', Qst.cfg r ⟨f1 :: front, z2.map (· + r) ++ M, s.c - 3 - g - (sizes (r + 1) K).length + z2.length,
              2 * (a - (r + 1)) + 8 * (b - (r + 1)) + 13, cellsBs z1.reverse ++ L, w', n'⟩ =
              startC (2 * (a - (r + 1)) + 8 * (b - (r + 1)) + 13)
                (blks ((sizes (r + 1) (f1 :: front ++ M.reverse)).map (· + 1) ++ l.reverse) (app L blank)) := by
            intro w' n'
            show startC _ (blks (sizes r (f1 :: front ++ (z2.map (· + r) ++ M).reverse)) (app (cellsBs z1.reverse ++ L) blank)) = _
            rw [hnew, app_cellsBs, ← blks_append, List.append_assoc, ← List.reverse_append, ← hz]
          rw [hcfg, e]
          exact ReachGe.mono trans hr (Nat.le_succ _)
      · cases h
    · cases h
  · cases h

theorem stepQ_spec {r : Nat} {s t : Qst} (hs : s.Good (r + 1)) (h : stepQ r s = some t) :
    t.Good r ∧ ∃ d, t.n = s.n + d ∧ ReachGe trans (s.cfg (r + 1)) (t.cfg r) d := by
  obtain ⟨h1, h2, h3⟩ := fill_spec (r + 1) s hs
  rw [← h2, ← h3]
  unfold stepQ at h
  simp only at h
  split at h
  · next ht => cases h; exact tryQ_spec h1 ht
  · split at h
    · next ht => cases h; exact tryQ_spec h1 ht
    · exact tryQ_spec h1 h

/-- The run on the queue follows the machine, and does not count more steps than the machine makes. -/
theorem runQ_spec : ∀ {r : Nat} {s t : Qst}, s.Good r → runQ r s = some t →
    ∃ d, t.n = s.n + d ∧ ReachGe trans (s.cfg r) (t.cfg 0) d
  | 0, s, t, _, h => by cases h; exact ⟨0, rfl, ReachGe.refl trans _⟩
  | r + 1, s, t, hs, h => by
    unfold runQ at h
    split at h
    · next u hu =>
      obtain ⟨h1, d1, e1, r1⟩ := stepQ_spec hs hu
      obtain ⟨d2, e2, r2⟩ := runQ_spec h1 h
      exact ⟨d1 + d2, by omega, ReachGe.trans trans r1 r2⟩
    · cases h

/-! ## From the empty tape -/

/-- Read a cycle start off a configuration of `RoundRun.lean`: the blocks up to the first piece that is not an even
block `(011)^(2h) 0111` with `h > 0`, and the cells behind them; `h` counts the pairs of `011` read so far. -/
def readBlocks : Nat → Nat → List Bool → List Nat × List Bool
  | 0, h, L => ([], (List.replicate h [false, true, true, false, true, true]).flatten ++ L)
  | f + 1, h, false :: true :: true :: true :: L =>
    if h = 0 then ([], false :: true :: true :: true :: L)
    else let p := readBlocks f 0 L; (h :: p.1, p.2)
  | f + 1, h, false :: true :: true :: false :: true :: true :: L => readBlocks f (h + 1) L
  | _, h, L => ([], (List.replicate h [false, true, true, false, true, true]).flatten ++ L)

/-- The queue at a configuration, with `r` cycles to do, if it is a cycle start. -/
def startQ (r : Nat) (s : Rst) : Option Qst :=
  match s.q, s.b, s.L, s.far, readAll (s.R.length + 1) (false :: s.R) with
  | .B, false, true :: true :: true :: L, .none, some ([], N) =>
    let p := readBlocks L.length 0 L
    if cellsBs p.1 ++ p.2 = L ∧ ∀ e ∈ p.1, 0 < e then
      some ⟨[], (p.1.map (· + r)).reverse, p.1.length, N, p.2, (p.1.sum, later p.1), s.n⟩
    else none
  | _, _, _, _, _ => none

theorem startQ_spec {r : Nat} {s : Rst} {t : Qst} (h : startQ r s = some t) : t.Good r ∧ t.cfg r = s.cfg ∧ t.n = s.n := by
  unfold startQ at h
  split at h
  · next L N hq hb hL hf hN =>
    simp only at h
    generalize readBlocks L.length 0 L = p at h
    split at h
    · next hp =>
      obtain ⟨h1, h2⟩ := hp
      cases h
      have e : (Qst.row r ⟨[], (p.1.map (· + r)).reverse, p.1.length, N, p.2, (p.1.sum, later p.1), s.n⟩) = p.1 := by
        unfold Qst.row
        simp only [List.nil_append, List.reverse_reverse]
        exact sizes_add r p.1
      refine ⟨⟨?_, by simp, by rw [e]⟩, ?_, rfl⟩
      · intro x hx
        simp only [List.nil_append, List.reverse_reverse, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have := h2 y hy
        omega
      · unfold Qst.cfg
        rw [e]
        show startC N (blks p.1 (app p.2 blank)) = _
        rw [← app_cellsBs, h1]
        have hr := readAll_spec _ _ _ _ hN
        unfold Rst.cfg startC
        rw [hq, hb, hL, hf]
        simp only [app_cons] at hr ⊢
        show _ = (⟨_, cons false (app s.R blank), .B⟩ : Config)
        rw [hr]
        rfl
    · cases h
  · cases h

/-- The steps counted from the empty tape in state `q`: the run with rounds jumped up to a cycle start at step `goal`,
then `r` cycles on the queue. -/
def countQ (q : St) (goal r : Nat) : Option Nat :=
  match go goal goal (begin q) with
  | some s =>
    match startQ r s with
    | some t => (runQ r t).map (·.n)
    | none => none
  | none => none

theorem countQ_spec {q : St} {goal r n k : Nat} (h : countQ q goal r = some n) (hk : k ≤ n) :
    ∃ c, steps k (blankCfg q) = some c := by
  unfold countQ at h
  split at h
  · next s hs =>
    split at h
    · next t ht =>
      rw [Option.map_eq_some_iff] at h
      obtain ⟨u, hu, rfl⟩ := h
      obtain ⟨a, ha, h1⟩ := go_ok goal goal _ s hs
      obtain ⟨g1, g2, g3⟩ := startQ_spec ht
      obtain ⟨d, hd, h2⟩ := runQ_spec g1 hu
      have hz : (begin q).n = 0 := rfl
      rw [begin_cfg] at h1
      rw [g2] at h2
      have h3 := ReachGe.trans trans (ReachGe.of_steps trans h1) h2
      exact ReachGe.runs trans (ReachGe.mono trans h3 (by omega))
    · cases h
  · cases h

/-- Does the count come to `k` steps or more? -/
def countsTo (q : St) (goal r k : Nat) : Bool :=
  match countQ q goal r with
  | some n => decide (k ≤ n)
  | none => false

theorem countsTo_spec {q : St} {goal r k : Nat} (h : countsTo q goal r k = true) :
    ∃ c, steps k (blankCfg q) = some c := by
  unfold countsTo at h
  split at h
  · next n hn => exact countQ_spec hn (of_decide_eq_true h)
  · cases h

end H29687

#print axioms H29687.countQ_spec
