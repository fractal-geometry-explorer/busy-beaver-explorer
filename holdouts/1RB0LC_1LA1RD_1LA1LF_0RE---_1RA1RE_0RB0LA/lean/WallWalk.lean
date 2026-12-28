import WallGroups

/-!
# The left end, and the run from blank tape

`walk` follows the left end through the chain of groups, one visit at a time, and adds up the steps that every visit takes at least: those through the settled
tokens in front of the first word (`next_count`).  `far_runs`: so many steps are made without a halt.
-/

namespace H124153.Far

open TM

/-- Steps through a token and back. -/
def cost (x : Nat) : Nat := 38 * x + 10

def costs (l : List Nat) : Nat := (l.map cost).sum

theorem costs_append (a b : List Nat) : costs (a ++ b) = costs a + costs b := by simp [costs]

theorem costs_cons (x : Nat) (l : List Nat) : costs (x :: l) = cost x + costs l := by simp [costs]

theorem costs_eq : ∀ l, rcost l + lcost l = costs l
  | [] => rfl
  | x :: l => by rw [rcost, lcost, costs_cons, ← costs_eq l, cost]; omega

/-- A visit that takes at least `c` steps. -/
def NextC (c : Nat) (R R' : Tape) : Prop :=
  ∃ Q n, c ≤ n ∧ (∀ L, steps n ⟨app cT L, R, .A⟩ = some (lcfg L Q .A)) ∧ R' = app [false, true, false] Q

theorem next_count (l : List Nat) {R R' : Tape} (h : Next R R') : NextC (costs l) (app (tT l) R) (app (tT l) R') := by
  obtain ⟨Q, ⟨n, h⟩, rfl⟩ := h
  refine ⟨app (tW l) Q, rcost l + n + lcost l, by rw [← costs_eq]; omega, fun L => ?_, ?_⟩
  · exact steps_seq trans (steps_seq trans (rsweep l L R) (h _)) (lsweep l L Q)
  · rw [app_app, app_app, wt_list]

/-- The left end takes a token, with the steps of the visit. -/
theorem move_none_count {c z : Nat} {R Z : Tape} (h : NextC c R (app (tk z) Z)) :
    ∃ n, c ≤ n ∧ steps n (conf none R) = some (conf (some z) Z) := by
  obtain ⟨Q, n, hc, h, e⟩ := h
  rw [token_cells] at e
  cases app_inj e
  obtain ⟨m, h'⟩ := left_eats z Z
  exact ⟨_, Nat.le_trans hc (Nat.le_add_right _ _), steps_seq trans (h (app [true, true] blank)) h'⟩

theorem move_some_count {c j z : Nat} {R Z V : Tape} (h : NextC c R (app (tk z) Z)) (hV : Fronts j Z V) :
    ∃ n, c ≤ n ∧ steps n (conf (some j) R) = some (match z + j with | 0 => conf none V | x + 1 => conf (some 0) (app (tT [0, x]) V)) := by
  obtain ⟨Q, n, hc, h, e⟩ := h
  rw [token_cells] at e
  cases app_inj e
  obtain ⟨m, h'⟩ := walls_back hV z
  have s : steps (n + m) (conf (some j) R) = _ := steps_seq trans (h (leftTape j)) (h' (app [true] blank))
  cases e : z + j with
  | zero => rw [e] at s; exact ⟨_, by omega, steps_seq trans s (left_zero V)⟩
  | succ x => rw [e] at s; exact ⟨_, by omega, steps_seq trans s (left_succ x V)⟩

/-! ## Walls sent into a chain -/

/-- `j` walls sent into the chain `g` leave the tokens `left` and the chain `g'`. -/
def Sends (j : Nat) (g : G) (left : List Nat) (g' : G) : Prop := ∀ T, Den g T → ∃ T', Fronts j T (app (tT left) T') ∧ Den g' T'

structure Sent (j : Nat) (g : G) where
  left : List Nat
  g' : G
  ok : Sends j g left g'

theorem Sends.silent {j : Nat} {g g1 g' : G} {l : List Nat} (h : Runs g [] g1) (h' : Sends j g1 l g') : Sends j g l g' := by
  intro T hT
  obtain ⟨T1, e, hT⟩ := h _ hT
  cases e
  exact h' _ hT

theorem Sends.more {j sp : Nat} {g g1 g' : G} {l l' : List Nat} (h : Sends 1 g l g1) (h' : Sends j (joinW (.ofList (tT l)) sp g1) l' g') :
    Sends (j + 1) g l' g' := by
  intro T hT
  obtain ⟨T1, h1, hT⟩ := h _ hT
  obtain ⟨T2, h2, hT⟩ := h' _ (den_joinW _ sp hT)
  rw [Word.on_ofList] at h2
  cases h1 with
  | succ h1 h3 => cases h3; exact ⟨T2, .succ h1 h2, hT⟩

theorem sends_group {i i' : Nat} {w : Word} {r : FRes w} {q : Qu} {fut a b : List It} {t u sp sp' : Nat} {old rest : G}
    (h : cutV r.t fut = some (a, b)) :
    Sends 1 (.grp i w q fut t u sp old rest) r.left (.grp i' r.w' (q.pushAll a) b (t + r.t) (u + sumI cellsOf a) sp' old rest) := by
  rintro T ⟨Z, Z', Z0, js, rfl, hZ, hr, ho, ht, hu⟩
  obtain ⟨hf, ha⟩ := cutV_sound h
  rw [hf] at hZ
  obtain ⟨Y, h1, h2⟩ := flow_append.mp hZ
  have n1 := flow_first h1
  rw [ha] at n1
  refine ⟨_, .succ ?_ (.zero _), Y, Z', Z0, js ++ toc (flat a), rfl, h2, hr, ho, ?_, ?_⟩
  · rw [Qu.toks_pushAll, on_tokens]
    exact r.ok _ _ (nexts_tokens q.toks n1)
  · rw [on_tokens]; exact ht.trans (nexts_tokens js n1)
  · rw [tT_append, List.length_append, hu, sumI_eq, sum_cells]

/-- A wall sent into the last word. -/
def frontE (w : Word) : Option (List Nat × Word) :=
  (runEnd 100000000 cN w.cells .A).bind fun r => if r.take 4 = cN then cutW (trim (r.drop 4)) else none

theorem sends_fin {w w' : Word} {e : List Nat} (h : frontE w = some (e, w')) : Sends 1 (.fin w) e (.fin w') := by
  rintro T rfl
  obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  split at h2
  · rename_i hr
    obtain ⟨n, h1⟩ := runEnd_sound _ _ _ _ _ h1
    refine ⟨_, .succ ⟨n, fun L => (h1 L).trans ?_⟩ (.zero _), rfl⟩
    rw [← cutW_sound h2 blank, trim_on]
    show _ = some (lcfg L (app cN _) St.A)
    rw [← hr, app_app, List.take_append_drop]
  · cases h2

section
variable (call : (g : G) → Nat → M (Option (RRes g)))

/-- `j + 1` walls. -/
def sends : Nat → (j : Nat) → (g : G) → M (Option (Sent (j + 1) g))
  | 0, _, _ => return none
  | f + 1, j, .fin w => do
    match h : frontE w with
    | none => return none
    | some (e, w') =>
      match hj : j with
      | 0 => return some ⟨e, .fin w', by subst hj; exact sends_fin h⟩
      | j' + 1 => match ← sends f j' (joinW (.ofList (tT e)) 0 (.fin w')) with
        | none => return none
        | some r => return some ⟨r.left, r.g', by subst hj; exact (sends_fin h).more r.ok⟩
  | _ + 1, _, .edge => return none
  | f + 1, j, .grp i w q fut t u sp old rest => do
    match ← askF w with
    | none => match ← feed call (.grp i w q fut t u sp old rest) with
      | none => return none
      | some g' => match ← sends f j g'.1 with
        | none => return none
        | some r => return some ⟨r.left, r.g', r.ok.silent g'.2⟩
    | some r => match h : cutV r.t fut with
      | none => match ← ensure call (max r.t sp) (.grp i w q fut t u sp old rest) with
        | none => return none
        | some g' => match ← sends f j g'.1 with
          | none => return none
          | some r => return some ⟨r.left, r.g', r.ok.silent g'.2⟩
      | some (a, b) =>
        match hj : j with
        | 0 => return some ⟨r.left, .grp 0 r.w' (q.pushAll a) b (t + r.t) (u + sumI cellsOf a) sp old rest, by subst hj; exact sends_group h⟩
        | j' + 1 =>
          match ← sends f j' (joinW (.ofList (tT r.left)) sp (.grp 0 r.w' (q.pushAll a) b (t + r.t) (u + sumI cellsOf a) sp old rest)) with
          | none => return none
          | some r' => return some ⟨r'.left, r'.g', by subst hj; exact (sends_group h).more r'.ok⟩

end

/-! ## The run -/

/-- The machine comes from blank tape, in `K` steps or more, to the left end `j` before the chain `g`. -/
def Reach (s : St) (K : Nat) (j : Option Nat) (g : G) : Prop := ∃ T n, K ≤ n ∧ steps n (blankCfg s) = some (conf j T) ∧ Den g T

variable {s : St}

/-- One visit from the left end to a chain that begins with settled tokens. -/
theorem visit_top {K i i' : Nat} {j : Option Nat} {w : Word} {q q' : Qu} {fut a b : List It} {t u sp sp' z : Nat} {old rest : G}
    (h : Reach s K j (.grp i w q fut t u sp old rest)) (hw : w.len = 0) (hc : cutV 1 fut = some (a, b)) (hp : (q.pushAll a).pop = some (z, q')) :
    ∃ T n Z, K ≤ n ∧ steps n (blankCfg s) = some (conf j T) ∧ NextC (costs q.toks) T (app (tk z) Z) ∧
      Den (.grp i' w q' b (t + 1) (u + sumI cellsOf a) sp' old rest) Z := by
  obtain ⟨T, n, hK, hn, Z, Z', Z0, js, rfl, hZ, hr, ho, ht, hu⟩ := h
  obtain ⟨hf, ha⟩ := cutV_sound hc
  rw [hf] at hZ
  obtain ⟨Y, h1, h2⟩ := flow_append.mp hZ
  have n1 := flow_first h1
  rw [ha] at n1
  have n0 : Next Z (app (tT (toc (flat a))) Y) := by
    cases n1 with
    | succ h h' => cases h'; exact h
  refine ⟨_, n, app (tT q'.toks) Y, hK, hn, ?_, Y, Z', Z0, js ++ toc (flat a), (Word.on_empty hw _).symm, h2, hr, ho, ?_, ?_⟩
  · rw [Word.on_empty hw, ← token_on, ← Qu.toks_pop hp, Qu.toks_pushAll, on_tokens]
    exact next_count q.toks n0
  · rw [on_tokens]; exact ht.trans (nexts_tokens js n1)
  · rw [tT_append, List.length_append, hu, sumI_eq, sum_cells]

def one (l : List Nat) : List It := l.map fun x => ([x + 1], 1)

theorem toc_one (l : List Nat) (s : List It) : toc (flat (one l ++ s)) = l ++ toc (flat s) := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (x :: ·) ih

def Qu.pre (l : List Nat) (q : Qu) : Qu := ⟨one l ++ q.f, q.b⟩

theorem Qu.toks_pre (l : List Nat) (q : Qu) : (q.pre l).toks = l ++ q.toks := by
  rw [toks, items, pre, List.append_assoc, toc_one]; rfl

/-- The tokens `l` in front of a chain. -/
def front (l : List Nat) (id : Nat) : G → G
  | .grp i w q fut t u sp old rest =>
    if w.len = 0 then .grp i w (q.pre l) fut t u sp old rest
    else .grp 0 ⟨0, 0⟩ ⟨one l, []⟩ [] 0 0 4 (.grp id w q fut t u sp old rest) (.grp id w q fut t u sp old rest)
  | g => .grp 0 ⟨0, 0⟩ ⟨one l, []⟩ [] 0 0 4 g g

theorem den_new {l : List Nat} {g : G} {T : Tape} (h : Den g T) : Den (.grp 0 ⟨0, 0⟩ ⟨one l, []⟩ [] 0 0 4 g g) (app (tT l) T) := by
  refine ⟨T, T, T, [], ?_, rfl, h, h, .zero _, rfl⟩
  rw [Word.on_empty rfl, Qu.toks, Qu.items, List.reverse_nil, toc_one, flat, toc, List.append_nil]

theorem den_front (l : List Nat) (id : Nat) : ∀ {g : G} {T : Tape}, Den g T → Den (front l id g) (app (tT l) T)
  | .edge, _, h => den_new h
  | .fin _, _, h => den_new h
  | .grp i w q fut t u sp old rest, T, h => by
    by_cases hw : w.len = 0
    · rw [front, ite_eq_left hw]
      obtain ⟨Z, Z', Z0, js, rfl, h⟩ := h
      refine ⟨Z, Z', Z0, js, ?_, h⟩
      rw [Word.on_empty hw, Word.on_empty hw, Qu.toks_pre, on_tokens]
    · rw [front, ite_eq_right hw]
      exact den_new (g := .grp id w q fut t u sp old rest) h

theorem costs_items (q : Qu) : sumI cost q.items = costs q.toks := by rw [sumI_eq, sumP_toc]; rfl

/-- More fuel than any run uses. -/
def plenty : Nat := 2 ^ 62

def call (g : G) (n : Nat) : M (Option (RRes g)) := memo g n (loop plenty g g n [] (Runs.refl g))

theorem Reach.silent {K : Nat} {j : Option Nat} {g g' : G} (h : Reach s K j g) (h' : Runs g [] g') : Reach s K j g' := by
  obtain ⟨T, n, hK, hn, hT⟩ := h
  obtain ⟨T', e, hT⟩ := h' _ hT
  cases e
  exact ⟨T, n, hK, hn, hT⟩

/-- The left end after a visit that gave the token `z`, and the tokens that it puts in front. -/
def after (j z : Nat) : Option Nat × List Nat :=
  match z + j with
  | 0 => (none, [])
  | x + 1 => (some 0, [0, x])

theorem reach_some {K c j z n : Nat} {T Z V : Tape} {g : G} (hK : K ≤ n) (hn : steps n (blankCfg s) = some (conf (some j) T))
    (h : NextC c T (app (tk z) Z)) (hV : Fronts j Z V) (hg : Den g (app (tT (after j z).2) V)) : Reach s (K + c) (after j z).1 g := by
  obtain ⟨m, hm, h⟩ := move_some_count h hV
  refine ⟨_, n + m, by omega, (steps_seq trans hn h).trans ?_, hg⟩
  unfold after
  cases z + j <;> rfl

theorem costs_visit {c z : Nat} {q q' : Qu} {a : List It} (hc : c = costs q.toks) (hp : (q.pushAll a).pop = some (z, q')) :
    c + sumI cost a - cost z = costs q'.toks := by
  have e := congrArg costs (Qu.toks_pop hp)
  rw [Qu.toks_pushAll, costs_append, costs_cons] at e
  have e1 : sumI cost a = costs (toc (flat a)) := by rw [sumI_eq, sumP_toc]; rfl
  omega

section
variable {K c i z : Nat} {w : Word} {q q' : Qu} {fut a b : List It} {t u sp : Nat} {old rest : G}
  (hw : w.len = 0) (hc : c = costs q.toks) (ha : cutV 1 fut = some (a, b)) (hp : (q.pushAll a).pop = some (z, q'))
include hw hc ha hp

theorem reach_none (h : Reach s K none (.grp i w q fut t u sp old rest)) :
    Reach s (K + c) (some z) (.grp 0 w q' b (t + 1) (u + sumI cellsOf a) sp old rest) := by
  obtain ⟨T, n, Z, hK, hn, h1, hZ⟩ := visit_top h hw ha hp
  obtain ⟨m, hm, h1⟩ := move_none_count h1
  exact ⟨Z, n + m, by omega, steps_seq trans hn h1, hZ⟩

theorem reach_zero (h : Reach s K (some 0) (.grp i w q fut t u sp old rest)) :
    Reach s (K + c) (after 0 z).1 (.grp 0 w (q'.pre (after 0 z).2) b (t + 1) (u + sumI cellsOf a) sp old rest) := by
  obtain ⟨T, n, Z, hK, hn, h1, hZ⟩ := visit_top (i' := 0) (sp' := sp) h hw ha hp
  rw [← hc] at h1
  refine reach_some hK hn h1 (.zero _) ?_
  have := den_front (after 0 z).2 0 hZ
  rwa [front, ite_eq_left hw] at this

theorem reach_sent {j : Nat} {l : List Nat} {g' : G} (id : Nat) (h : Reach s K (some j) (.grp i w q fut t u sp old rest))
    (hs : Sends j (.grp 0 w q' b (t + 1) (u + sumI cellsOf a) sp old rest) l g') : Reach s (K + c) (after j z).1 (front ((after j z).2 ++ l) id g') := by
  obtain ⟨T, n, Z, hK, hn, h1, hZ⟩ := visit_top (i' := 0) (sp' := sp) h hw ha hp
  rw [← hc] at h1
  obtain ⟨T', hV, hT⟩ := hs _ hZ
  refine reach_some hK hn h1 hV ?_
  rw [← on_tokens]
  exact den_front _ id hT

end

/-- The steps through the settled tokens in front. -/
def Costs (c : Nat) : G → Prop
  | .grp _ _ q .. => c = costs q.toks
  | _ => True

/-- The steps that are made. -/
def Reach.done {K : Nat} {j : Option Nat} {g : G} (h : Reach s K j g) : { K : Nat // ∃ c, steps K (blankCfg s) = some c } := ⟨K, by
  obtain ⟨T, n, hK, hn, _⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  exact steps_le trans hn⟩

/-- Follow the left end for `f` visits; the result is a number of steps that the machine makes. -/
def walk : Nat → (j : Option Nat) → (g : G) → (c K : Nat) → Costs c g → Reach s K j g → M { K : Nat // ∃ c, steps K (blankCfg s) = some c }
  | 0, _, _, _, _, _, h => return h.done
  | f + 1, j, .grp i w q fut t u sp old rest, c, K, hc, h => do
      if hw : w.len = 0 then
        match ha : cutV 1 fut with
        | none => match ← ensure call sp (.grp i w q fut t u sp old rest) with
          | none => return h.done
          | some ⟨.grp i w q fut t u sp old rest, h'⟩ =>
            walk f j (.grp i w q fut t u sp old rest) (sumI cost q.items) K (costs_items q) (h.silent h')
          | some _ => return h.done
        | some (a, b) => match hp : (q.pushAll a).pop with
          | none => return h.done
          | some (z, q') =>
            let c' := c + sumI cost a - cost z
            have hc' : c' = costs q'.toks := costs_visit hc hp
            match j, h with
            | none, h => walk f (some z) (.grp 0 w q' b (t + 1) (u + sumI cellsOf a) sp old rest) c' (K + c) hc' (reach_none hw hc ha hp h)
            | some 0, h =>
              walk f (after 0 z).1 (.grp 0 w (q'.pre (after 0 z).2) b (t + 1) (u + sumI cellsOf a) sp old rest) (costs (after 0 z).2 + c') (K + c)
                (by show _ = costs _; rw [Qu.toks_pre, costs_append, hc']) (reach_zero hw hc ha hp h)
            | some (j + 1), h =>
              match ← sends call 1000000000 j (.grp 0 w q' b (t + 1) (u + sumI cellsOf a) sp old rest) with
              | none => return h.done
              | some r =>
                let id ← modifyGet fun s => (s.next, { s with next := s.next + 1 })
                match hg : front ((after (j + 1) z).2 ++ r.left) id r.g' with
                | .grp i2 w2 q2 fut2 t2 u2 sp2 old2 rest2 =>
                  walk f (after (j + 1) z).1 (.grp i2 w2 q2 fut2 t2 u2 sp2 old2 rest2) (sumI cost q2.items) (K + c) (costs_items q2)
                    (hg ▸ reach_sent hw hc ha hp id h r.ok)
                | _ => return h.done
      else return h.done
  | _ + 1, _, .fin _, _, _, _, h => return h.done
  | _ + 1, _, .edge, _, _, _, h => return h.done

/-- The chain that the table comes to from state `s`: `A`, after 288 steps, or `B`, after 95. -/
def startG (l : List Nat) : G := .grp 0 ⟨0, 0⟩ ⟨one l, []⟩ [] 0 0 4 .edge .edge

theorem start_steps : steps 288 (blankCfg .A) = some startA.on := by
  have h := blank_reaches trans (show fsteps 288 (FCfg.blank St.A) = some ⟨cT ++ [true] ++ [false], tT [0, 1, 0], .A⟩ by decide +kernel)
  refine h.trans ?_
  show some (⟨app (cT ++ [true] ++ List.replicate 1 false) blank, _, _⟩ : Config) = _
  rw [app_zeros]; rfl

theorem reach_A : Reach .A 0 (some 0) (startG [0, 1]) := ⟨_, 288, Nat.zero_le _, start_steps, den_new (l := [0, 1]) rfl⟩

theorem start_steps_B : steps 95 (blankCfg .B) = some startB.on := by
  have h := blank_reaches trans
    (show fsteps 95 (FCfg.blank St.B) = some ⟨cT ++ [true] ++ [false], (tT [0, 0]).dropLast, .A⟩ by decide +kernel)
  refine h.trans ?_
  show some (⟨app (cT ++ [true] ++ [false]) blank, app (tT [0, 0]).dropLast blank, _⟩ : Config) = _
  rw [show app (cT ++ [true] ++ [false]) blank = _ from app_zeros (cT ++ [true]) 1,
    ← show app ((tT [0, 0]).dropLast ++ [false]) blank = _ from app_zeros _ 1]
  rfl

theorem reach_B : Reach .B 0 (some 0) (startG [0]) := ⟨_, 95, Nat.zero_le _, start_steps_B, den_new (l := [0]) rfl⟩

theorem one_toks (l : List Nat) : (Qu.mk (one l) []).toks = l := by
  have h := toc_one l []
  simpa [Qu.toks, Qu.items, flat, toc] using h

/-- Steps from blank tape in the first `f` visits. -/
def far {l : List Nat} (h : Reach s 0 (some 0) (startG l)) (f : Nat) : { K : Nat // ∃ c, steps K (blankCfg s) = some c } :=
  ((walk f (some 0) (startG l) (costs l) 0 (congrArg costs (one_toks l).symm) h).run {}).1

/-- **What the walk gives.** -/
theorem far_runs {l : List Nat} (h : Reach s 0 (some 0) (startG l)) {f K : Nat} (hK : decide (K ≤ (far h f).1) = true) :
    ∃ c, steps K (blankCfg s) = some c := by
  obtain ⟨c, hc⟩ := (far h f).2
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (of_decide_eq_true hK)
  rw [e] at hc
  exact steps_le trans hc

end H124153.Far

/-- The other machine makes the steps that the table makes from state `B`. -/
theorem H107251.runs_of_table {K : Nat} (h : ∃ c, TM.steps H124153.trans K (TM.blankCfg .B) = some c) :
    ∃ c, TM.steps trans K (TM.blankCfg .A) = some c := by
  have hs : ∀ n c, TM.steps trans n (TM.mirrorCfg ren c) = (TM.steps H124153.trans n c).map (TM.mirrorCfg ren) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih =>
      intro c
      simp only [TM.steps, TM.step_mirrorCfg H124153.trans trans ren (by intro q b; cases q <;> cases b <;> rfl) c]
      cases TM.step H124153.trans c with
      | none => rfl
      | some d => exact ih d
  obtain ⟨c, h⟩ := h
  have e := hs K (TM.blankCfg .B)
  rw [TM.mirrorCfg_blank, h] at e
  exact ⟨_, e⟩
