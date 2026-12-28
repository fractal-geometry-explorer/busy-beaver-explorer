import Groups

/-!
# 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: a fast run of the groups, with proved step counts

The first sweep of a round of the groups (`Groups.lean`) crosses all groups, so it takes at least twice as many steps as the
units of the groups are long together. `frun` runs the rounds and adds these numbers up. It keeps the groups in two parts: the
front reaches from the long unit to the last group that holds an `r`; behind it no letter changes a group, so the rest is a
queue, with the sum of its units. `runs_of_frun` turns a run into steps of the machine from blank tape.
-/

namespace H72026.Sweep

open TM

/-! ## The fast rounds -/

/-- The groups behind the front, none of which holds an `r`: `m`, then `r` in reverse order. `w` is the length of all their
units, `l` the left end. -/
structure Back where
  m : List Gr
  r : List Gr
  w : Nat
  l : LE

/-- The length of the two units of a group without an `r`. -/
def Gr.len (g : Gr) : Nat := 6 * g.b + 6 + 9 * g.d

/-- A letter that reaches the queue goes to the left end. -/
def Back.push (z : GL) (q : Back) : Option Back :=
  match lend z q.l with
  | some ([], l) => some { q with l }
  | some ([g], l) => some ⟨q.m, g :: q.r, q.w + g.len, l⟩
  | _ => none

def Back.pop : Back → Option (Gr × Back)
  | ⟨g :: m, r, w, l⟩ => some (g, ⟨m, r, w - g.len, l⟩)
  | ⟨[], r, w, l⟩ =>
    match r.reverse with
    | g :: m => some (g, ⟨m, [], w - g.len, l⟩)
    | [] => none

/-- Puts a group before the front, or into the queue if nothing behind it holds an `r`. -/
def Back.cons (g : Gr) (f : List Gr) (q : Back) : List Gr × Back :=
  if g.h = false ∧ f = [] then ([], ⟨g :: q.m, q.r, q.w + g.len, q.l⟩) else (g :: f, q)

/-- `Send` with a front and a queue; `n` bounds the depth. -/
def fsend : Nat → GL → List Gr → Back → Option (Nat × List Gr × Back)
  | 0, _, _, _ => none
  | _ + 1, .r, [], q =>
    match q.pop with
    | some (g, q) => match q.push .a with
      | some q => some (0, [⟨g.b, g.d, true⟩], q)
      | none => none
    | none => none
  | _ + 1, z, [], q => match q.push z with
    | some q => some (0, [], q)
    | none => none
  | n + 1, .a, ⟨b, d, false⟩ :: f, q => match fsend n .a f q with
    | some (c, f, q) => some (0, q.cons ⟨b, d + c, false⟩ f)
    | none => none
  | n + 1, .b, ⟨b, d, false⟩ :: f, q => match fsend n .b f q with
    | some (_, f, q) => some (0, q.cons ⟨b, d, false⟩ f)
    | none => none
  | n + 1, .r, ⟨b, d, false⟩ :: f, q => match fsend n .a f q with
    | some (c, f, q) => some (0, ⟨b, d + c, true⟩ :: f, q)
    | none => none
  | n + 1, .b, ⟨b, d, true⟩ :: f, q => match fsend n .r f q with
    | some (_, f, q) => some (0, q.cons ⟨b, d, false⟩ f)
    | none => none
  | n + 1, .a, ⟨b + 1, d, true⟩ :: f, q => match fsend n .b f q with
    | some (_, f, q) => match fsend n .r f q with
      | some (_, f, q) => some (0, q.cons ⟨b, d, false⟩ f)
      | none => none
    | none => none
  | n + 1, .a, ⟨0, d, true⟩ :: f, q =>
    if f.isEmpty && q.m.isEmpty && q.r.isEmpty then none else match fsend n .b f q with
    | some (_, f, q) => match fsend n .a f q with
      | some (c, f, q) => some (d + c, f, q)
      | none => none
    | none => none
  | _ + 1, .r, ⟨_, _, true⟩ :: _, _ => none

/-- `First` with a front and a queue. -/
def ffirst : Nat → Nat → List Gr → Back → Option (Nat × List Gr × Back)
  | 0, _, _, _ => none
  | n + 1, x, ⟨b + 1, d, true⟩ :: f, q => match fsend n .b f q with
    | some (_, f, q) => match fsend n .r f q with
      | some (_, f, q) => some (x - 1, ⟨b, d, true⟩ :: f, q)
      | none => none
    | none => none
  | n + 1, x, ⟨0, d, true⟩ :: f, q =>
    if f.isEmpty && q.m.isEmpty && q.r.isEmpty then none else match fsend n .b f q with
    | some (_, f, q) => ffirst n (x + 3 * d) f q
    | none => none
  | n + 1, x, f, q => match fsend n .r f q with
    | some (_, f, q) => some (x - 1, f, q)
    | none => none

/-- `k` rounds; `s` adds up the steps. The depth 1000 is far more than the run needs. -/
def frun : Nat → Nat → List Gr → Back → Nat → Option Nat
  | 0, _, _, _, s => some s
  | k + 1, x, f, q, s =>
    if x = 0 then none else match ffirst 1000 x f q with
    | some (x, f, q') => frun k x f q' (s + 2 * q.w)
    | none => none

def boundF (k n : Nat) : Bool :=
  match frun k groupStart.x groupStart.g ⟨[], [], 0, groupStart.l⟩ 18219 with
  | some s => decide (n ≤ s)
  | none => false

/-! ## The fast rounds are rounds -/

def Back.all (q : Back) : List Gr := q.m ++ q.r.reverse

def Back.Ok (q : Back) : Prop := (∀ g ∈ q.all, g.h = false) ∧ q.w = (q.all.map Gr.len).sum

theorem send_plain {z : GL} {l l' : LE} {n : List Gr} (hl : lend z l = some (n, l')) :
    ∀ {p : List Gr}, (∀ g ∈ p, g.h = false) → Send z p l 0 (p ++ n) l'
  | [], _ => .lend hl
  | ⟨b, d, h⟩ :: p, hp => by
    have h0 : h = false := hp ⟨b, d, h⟩ (by simp)
    subst h0
    have ih := send_plain hl (p := p) fun g hg => hp g (by simp [hg])
    cases z with
    | a => exact .a ih
    | b => exact .b ih
    | r => cases l <;> cases hl

theorem push_ok {z : GL} {q q' : Back} (h : q.push z = some q') (hq : q.Ok) :
    Send z q.all q.l 0 q'.all q'.l ∧ q'.Ok := by
  unfold Back.push at h
  split at h
  · rename_i l hl
    cases h
    have hs := send_plain hl hq.1
    rw [List.append_nil] at hs
    exact ⟨hs, hq⟩
  · rename_i g l hl
    cases h
    have hg : g.h = false := by cases z <;> cases hq' : q.l <;> rw [hq'] at hl <;> cases hl <;> rfl
    have e : Back.all ⟨q.m, g :: q.r, q.w + g.len, l⟩ = q.all ++ [g] := by simp [Back.all]
    refine ⟨by rw [e]; exact send_plain hl hq.1, ?_, ?_⟩
    · intro g' h'
      rw [e, List.mem_append, List.mem_singleton] at h'
      rcases h' with h' | rfl
      · exact hq.1 _ h'
      · exact hg
    · rw [e]; simp [hq.2]
  · cases h

theorem pop_ok {q q' : Back} {g : Gr} (h : q.pop = some (g, q')) (hq : q.Ok) :
    q.all = g :: q'.all ∧ q'.l = q.l ∧ q'.Ok ∧ g.h = false := by
  have key : q.all = g :: q'.all → q'.w = q.w - g.len → q'.Ok ∧ g.h = false := fun e hw =>
    ⟨⟨fun g' h' => hq.1 _ (by simp [e, h']), by rw [hw, hq.2, e]; simp⟩, hq.1 _ (by simp [e])⟩
  obtain ⟨m, r, w, l⟩ := q
  cases m with
  | cons g' m => cases h; exact ⟨rfl, rfl, key rfl rfl⟩
  | nil =>
    simp only [Back.pop] at h
    split at h
    · rename_i g' m hr
      cases h
      have e : Back.all ⟨[], r, w, l⟩ = g :: Back.all ⟨m, [], w - g.len, l⟩ := by simp [Back.all, hr]
      exact ⟨e, rfl, key e rfl⟩
    · cases h

theorem cons_ok {q q' : Back} {g : Gr} {f f' : List Gr} {c c' : Nat} (h : some (c, q.cons g f) = some (c', f', q'))
    (hq : q.Ok) : c' = c ∧ f' ++ q'.all = g :: (f ++ q.all) ∧ q'.l = q.l ∧ q'.Ok := by
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  unfold Back.cons at h
  split at h
  · rename_i hf
    obtain ⟨hg, rfl⟩ := hf
    cases h
    refine ⟨rfl, rfl, rfl, fun g' h' => ?_, ?_⟩
    · rcases List.mem_cons.mp h' with rfl | h'
      · exact hg
      · exact hq.1 _ h'
    · show _ = ((g :: q.all).map Gr.len).sum
      simp [hq.2]; omega
  · cases h; exact ⟨rfl, rfl, rfl, hq⟩

theorem back_ne {f : List Gr} {q : Back} (h : ¬ (f.isEmpty && q.m.isEmpty && q.r.isEmpty) = true) :
    f ++ q.all ≠ [] := by
  intro e
  simp only [Back.all, List.append_eq_nil_iff, List.reverse_eq_nil_iff] at e
  simp [e] at h

theorem fsend_ok : ∀ {n : Nat} {z : GL} {f f' : List Gr} {q q' : Back} {c : Nat},
    fsend n z f q = some (c, f', q') → q.Ok → Send z (f ++ q.all) q.l c (f' ++ q'.all) q'.l ∧ q'.Ok := by
  intro n
  induction n with
  | zero => intro z f f' q q' c h; cases h
  | succ n ih =>
    intro z f f' q q' c h hq
    rcases f with _ | ⟨⟨b, d, k⟩, f⟩
    · have pass : ∀ {z}, (match q.push z with | some q => some (0, [], q) | none => none) = some (c, f', q') →
          Send z ([] ++ q.all) q.l c (f' ++ q'.all) q'.l ∧ q'.Ok := by
        intro z h
        split at h
        · rename_i hp; cases h; exact push_ok hp hq
        · cases h
      cases z with
      | a => exact pass h
      | b => exact pass h
      | r =>
        simp only [fsend] at h
        split at h
        · rename_i g q₁ hp
          obtain ⟨e, el, hq₁, hg⟩ := pop_ok hp hq
          split at h
          · rename_i q₂ hp₂
            cases h
            obtain ⟨hs, hq₂⟩ := push_ok hp₂ hq₁
            obtain ⟨b, d, h'⟩ := g
            simp only at hg; subst hg
            rw [List.nil_append, e, ← el]
            exact ⟨.r hs, hq₂⟩
          · cases h
        · cases h
    · cases k with
      | false =>
        cases z <;> simp only [fsend] at h <;> split at h <;> first | cases h | skip
        · rename_i hs
          obtain ⟨hs, hq₁⟩ := ih hs hq
          obtain ⟨rfl, e, el, ho⟩ := cons_ok h hq₁
          exact ⟨by rw [e, el]; exact .a hs, ho⟩
        · rename_i hs
          obtain ⟨hs, hq₁⟩ := ih hs hq
          obtain ⟨rfl, e, el, ho⟩ := cons_ok h hq₁
          exact ⟨by rw [e, el]; exact .b hs, ho⟩
        · rename_i hs
          obtain ⟨hs, hq₁⟩ := ih hs hq
          exact ⟨.r hs, hq₁⟩
      | true =>
        cases z with
        | r => cases b <;> cases h
        | b =>
          simp only [fsend] at h
          split at h
          · rename_i hs
            obtain ⟨hs, hq₁⟩ := ih hs hq
            obtain ⟨rfl, e, el, ho⟩ := cons_ok h hq₁
            exact ⟨by rw [e, el]; exact .hb hs, ho⟩
          · cases h
        | a =>
          cases b with
          | zero =>
            simp only [fsend] at h
            split at h
            · cases h
            rename_i hn
            split at h
            · rename_i hs
              obtain ⟨hs, hq₁⟩ := ih hs hq
              split at h
              · rename_i hs'
                cases h
                obtain ⟨hs', hq₂⟩ := ih hs' hq₁
                exact ⟨.v (back_ne hn) hs hs', hq₂⟩
              · cases h
            · cases h
          | succ b =>
            simp only [fsend] at h
            split at h
            · rename_i hs
              obtain ⟨hs, hq₁⟩ := ih hs hq
              split at h
              · rename_i hs'
                obtain ⟨hs', hq₂⟩ := ih hs' hq₁
                obtain ⟨rfl, e, el, ho⟩ := cons_ok h hq₂
                exact ⟨by rw [e, el]; exact .ha hs hs', ho⟩
              · cases h
            · cases h

theorem ffirst_ok : ∀ {n x x' : Nat} {f f' : List Gr} {q q' : Back}, ffirst n x f q = some (x', f', q') → q.Ok →
    First ⟨x, f ++ q.all, q.l⟩ ⟨x', f' ++ q'.all, q'.l⟩ ∧ q'.Ok := by
  intro n
  induction n with
  | zero => intro x x' f f' q q' h; cases h
  | succ n ih =>
    intro x x' f f' q q' h hq
    have plain : (∀ b d r, f ++ q.all ≠ ⟨b, d, true⟩ :: r) →
        (match fsend n .r f q with | some (_, f, q) => some (x - 1, f, q) | none => none) = some (x', f', q') →
        First ⟨x, f ++ q.all, q.l⟩ ⟨x', f' ++ q'.all, q'.l⟩ ∧ q'.Ok := by
      intro hp h
      split at h
      · rename_i hs
        cases h
        obtain ⟨hs, hq₁⟩ := fsend_ok hs hq
        revert hs hp
        generalize f ++ q.all = g
        intro hp hs
        rcases g with _ | ⟨⟨b, d, k⟩, g⟩
        · cases hs; rename_i hl; cases hq' : q.l <;> rw [hq'] at hl <;> cases hl
        · cases k with
          | false => exact ⟨.keep hs, hq₁⟩
          | true => exact absurd rfl (hp _ _ _)
      · cases h
    rcases f with _ | ⟨⟨b, d, k⟩, f⟩
    · refine plain (fun b d r e => ?_) h
      have := hq.1 ⟨b, d, true⟩ (by rw [← List.nil_append q.all, e]; simp)
      cases this
    · cases k with
      | false => exact plain (by simp) (by cases b <;> exact h)
      | true =>
        cases b with
        | zero =>
          simp only [ffirst] at h
          split at h
          · cases h
          rename_i hn
          split at h
          · rename_i hs
            obtain ⟨hs, hq₁⟩ := fsend_ok hs hq
            obtain ⟨hf, hq₂⟩ := ih h hq₁
            exact ⟨.gone (back_ne hn) hs hf, hq₂⟩
          · cases h
        | succ b =>
          simp only [ffirst] at h
          split at h
          · rename_i hs
            obtain ⟨hs, hq₁⟩ := fsend_ok hs hq
            split at h
            · rename_i hs'
              cases h
              obtain ⟨hs', hq₂⟩ := fsend_ok hs' hq₁
              exact ⟨.hit hs hs', hq₂⟩
            · cases h
          · cases h

/-! ## Counting steps -/

theorem idist_encs (us : List Nat) (acc : List CU) (e : List Lt) (hT : isT (npof acc e) = false) :
    idist (encs 0 ((us.map fun u => ⟨u, []⟩) ++ acc) e) = 2 * us.sum + us.length + idist (encs 0 acc e) := by
  induction us with
  | nil => simp
  | cons u us ih =>
    have h : isT (npof ((us.map fun u => ⟨u, []⟩) ++ acc) e) = false := by cases us with
      | nil => exact hT
      | cons _ _ => rfl
    simp only [List.map_cons, List.cons_append, encs, pre, off, List.nil_append, citem_nil h, idist, ih,
      List.sum_cons, List.length_cons]
    omega

theorem st_units : ∀ {us : List Nat} {acc : List CU} {e : List Lt}, us ≠ [] →
    ∃ (l : Nat) (vs : List Nat), st us acc e = ⟨⟨.I, l⟩, (vs.map fun u => ⟨u, []⟩) ++ acc, e⟩ ∧ us.sum = l + vs.sum
  | [l], acc, e, _ => ⟨l, [], rfl, by simp⟩
  | u :: v :: r, acc, e, _ => by
    obtain ⟨l, vs, h, hs⟩ := st_units (us := v :: r) (acc := ⟨u, []⟩ :: acc) (e := e) (by simp)
    exact ⟨l, vs ++ [u], by simp [st, h], by simp [hs] at *; omega⟩

/-- The first sweep of a round takes at least twice as many steps as the units left of the long one are long. -/
theorem idist_enc (s : GS) : 2 * (gunits s.g s.l).sum ≤ idist (cenc s.enc) := by
  obtain ⟨l, vs, h, hs⟩ := st_units (acc := [⟨3 * s.x, [.P]⟩]) (e := []) (gunits_ne s.g s.l)
  rw [GS.enc, h, hs]
  simp only [cenc, idist, reduceCtorEq, ite_false]
  rw [idist_encs _ _ _ rfl]
  omega

theorem sum_le (f : List Gr) (q : Back) (hq : q.Ok) (l : LE) : q.w ≤ (gunits (f ++ q.all) l).sum := by
  have h : ∀ p : List Gr, (∀ g ∈ p, g.h = false) → (p.map Gr.len).sum ≤ (gunits p l).sum := by
    intro p
    induction p with
    | nil => simp
    | cons g p ih =>
      intro hp
      have := ih fun g h => hp g (by simp [h])
      have hg := hp g (by simp)
      simp [gunits, Gr.units, Gr.len, hg]; omega
  rw [hq.2]
  induction f with
  | nil => exact h _ hq.1
  | cons g f ih => simp only [List.cons_append, gunits, List.sum_append]; omega

theorem round_steps {s s' : GS} {c : Config} (h : Round s s') (hc : Rep (cenc s.enc) c) :
    ∃ N c', 2 * (gunits s.g s.l).sum ≤ N ∧ steps N c = some c' ∧ Rep (cenc s'.enc) c' := by
  obtain ⟨t, ht, k, hk⟩ := round_ok h
  obtain ⟨N, c₁, h0, h1, h2⟩ := sweep_steps (cstep_ok ht) hc
  obtain ⟨M, c₂, -, h3, h4⟩ := iter_ok (citer_ok hk) h2
  exact ⟨N + M, c₂, by have := idist_enc s; omega, steps_seq trans h1 h3, h4⟩

theorem frun_ok : ∀ {k x s n : Nat} {f : List Gr} {q : Back} {c : Config}, frun k x f q s = some n → q.Ok →
    Rep (cenc (GS.enc ⟨x, f ++ q.all, q.l⟩)) c → ∃ N c', n ≤ s + N ∧ steps N c = some c' := by
  intro k
  induction k with
  | zero => intro x s n f q c h _ _; cases h; exact ⟨0, c, by omega, rfl⟩
  | succ k ih =>
    intro x s n f q c h hq hc
    simp only [frun] at h
    split at h
    · cases h
    rename_i hx
    split at h
    · rename_i hf
      obtain ⟨hf, hq₁⟩ := ffirst_ok hf hq
      obtain ⟨N, c₁, h0, h1, h2⟩ := round_steps ⟨hx, hf⟩ hc
      obtain ⟨M, c₂, h3, h4⟩ := ih h hq₁ h2
      have := sum_le f q hq q.l
      exact ⟨N + M, c₂, by simp only at h0; omega, steps_seq trans h1 h4⟩
    · cases h

/-- If the check `boundF k n` succeeds, the machine runs at least `n` steps from blank tape. -/
theorem runs_of_boundF {k n : Nat} (h : boundF k n = true) : ∃ c, steps n init = some c := by
  unfold boundF at h
  split at h
  · rename_i s hs
    obtain ⟨c₀, h0, hr⟩ := start_ok
    obtain ⟨N₁, c₁, -, h1, hr₁⟩ := iter_ok iter_start hr
    obtain ⟨N₂, c₂, -, h2, hr₂⟩ := iter_ok (citer_ok groupStart_ok) hr₁
    obtain ⟨N₃, c₃, h3, h4⟩ := frun_ok hs ⟨by simp [Back.all], rfl⟩ hr₂
    have h5 := steps_seq trans (steps_seq trans (steps_seq trans h0 h1) h2) h4
    have hn : n ≤ s := by simpa using h
    rw [show 18219 + N₁ + N₂ + N₃ = n + (18219 + N₁ + N₂ + N₃ - n) by omega] at h5
    exact steps_le trans h5
  · cases h

end H72026.Sweep

#print axioms H72026.Sweep.runs_of_boundF
