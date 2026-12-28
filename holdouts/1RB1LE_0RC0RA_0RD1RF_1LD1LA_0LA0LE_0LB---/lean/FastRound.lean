import FastOk

/-!
# Pieces of a word and whole rounds

`go_ok`: if a stream of pieces comes out of `go` without a failure, the machine makes that round.
-/

namespace H103399.Fast

open TM
open RowFast (Row lt_le xor_lt shl_lt shr_lt)

/-- The bits of a piece. -/
def Sg.bits : Sg → List Bool
  | .raw u => u
  | .reg m v => text m v

/-- The number has as many letters as it says. -/
def Sg.ok : Sg → Prop
  | .raw _ => True
  | .reg m v => v < 2 ^ m

def bitsS (l : List Sg) : List Bool := l.flatMap Sg.bits
def okS (l : List Sg) : Prop := ∀ g ∈ l, g.ok

theorem bitsS_append (a b : List Sg) : bitsS (a ++ b) = bitsS a ++ bitsS b := List.flatMap_append
theorem bitsS_cons (g : Sg) (l : List Sg) : bitsS (g :: l) = g.bits ++ bitsS l := rfl
theorem bitsS_rev (g : Sg) (l : List Sg) : bitsS (g :: l).reverse = bitsS l.reverse ++ g.bits := by
  rw [List.reverse_cons, bitsS_append]; simp [bitsS]
theorem okS_cons {g : Sg} {l : List Sg} : okS (g :: l) ↔ g.ok ∧ okS l := by simp [okS]
theorem okS_rev {l : List Sg} : okS l.reverse ↔ okS l := by simp [okS]
theorem okS_append {a b : List Sg} : okS (a ++ b) ↔ okS a ∧ okS b := by
  simp only [okS, List.mem_append]; exact ⟨fun h => ⟨fun g k => h g (.inl k), fun g k => h g (.inr k)⟩, fun h g k => k.elim (h.1 g) (h.2 g)⟩

/-- From the state `s` with `acc` written to `s'` with `acc'`. -/
def Runs (s : S) (acc : List Sg) (c : List X) (u : List Bool) (s' : S) (acc' : List Sg) : Prop :=
  ∃ b o, IC s'.c b ∧ okS acc' ∧ bitsS acc'.reverse = bitsS acc.reverse ++ o ∧ Rd c u o b

theorem Runs.seq {s s' s'' : S} {acc acc' acc'' : List Sg} {c : List X} {u u' : List Bool} (h : Runs s acc c u s' acc')
    (k : ∀ b, IC s'.c b → okS acc' → Runs s' acc' b u' s'' acc'') : Runs s acc c (u ++ u') s'' acc'' := by
  obtain ⟨b, o, h1, h2, h3, h4⟩ := h
  obtain ⟨b', o', k1, k2, k3, k4⟩ := k b h1 h2
  exact ⟨b', o ++ o', k1, k2, by rw [k3, h3, List.append_assoc], h4.seq k4⟩

theorem runL_ok (f : Nat) : ∀ {s : S} {acc : List Sg} {len v : Nat} {s' : S} {acc' : List Sg} {c : List X}, IC s.c c → okS acc →
    v < 2 ^ len → runL f s acc len v = some (s', acc') → Runs s acc c (text len v) s' acc' := by
  induction f with
  | zero => intro s acc len v s' acc' c _ _ _ e; cases e
  | succ f ih =>
    intro s acc len v s' acc' c hc ha hv e
    have split : 64 < len → ∀ s1 : S, IC s1.c c → (match runL f s1 acc (half len) (RowFast.low v (half len)) with
        | none => none
        | some (s, acc) => runL f s acc (len - half len) (v >>> half len)) = some (s', acc') → Runs s acc c (text len v) s' acc' := by
      intro hl s1 hc1 e
      have hh := half_lt hl
      cases h1 : runL f s1 acc (half len) (RowFast.low v (half len)) with
      | none => rw [h1] at e; cases e
      | some p =>
        obtain ⟨s2, acc2⟩ := p
        rw [h1] at e
        have := (ih hc1 ha (RowFast.low_lt _ _) h1).seq fun b hb hk => ih hb hk (shr_lt hv (by omega)) e
        rw [← text_cut, show half len + (len - half len) = len by omega] at this
        exact this
    unfold runL at e
    split at e
    · rename_i h0
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have : s.c = [] := by simpa using h0
      have h0 := hc
      rw [this] at h0
      cases h0
      exact ⟨[], _, hc, okS_cons.2 ⟨hv, ha⟩, bitsS_rev _ _, Rd.nil _⟩
    · simp only at e
      split at e
      · rename_i h1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        exact split h1.1 s hc e
      · split at e
        · rename_i T c' m o hch
          obtain ⟨b, h1, h2, h3⟩ := chain_ok (ca := []) (acc := []) rfl hc hv hch
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          refine ⟨b, text m o, ?_, ?_, ?_, h3⟩
          · split
            · split <;> exact h1
            · exact h1
          · split
            · exact ha
            · exact okS_cons.2 ⟨h2, ha⟩
          · split
            · rename_i h0; subst h0; simp [text]
            · exact bitsS_rev _ _
        · split at e
          · rename_i h1; exact split h1 { s with cap := len / 2, calm := 0 } hc e
          · split at e
            · cases e
            · rename_i T c' o hr
              obtain ⟨b, h1, h3⟩ := raw_ok (ca := []) (acc := []) rfl hc hr
              simp only [Option.some.injEq, Prod.mk.injEq] at e
              obtain ⟨rfl, rfl⟩ := e
              exact ⟨b, o, h1, okS_cons.2 ⟨trivial, ha⟩, bitsS_rev _ _, h3⟩

theorem runR_ok (f : Nat) : ∀ {s : S} {acc : List Sg} {u : List Bool} {s' : S} {acc' : List Sg} {c : List X}, IC s.c c → okS acc →
    runR f s acc u = some (s', acc') → Runs s acc c u s' acc' := by
  induction f with
  | zero => intro s acc u s' acc' c _ _ e; cases e
  | succ f ih =>
    intro s acc u s' acc' c hc ha e
    unfold runR at e
    split at e
    · rename_i h0
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain rfl : u = [] := by simpa using h0
      exact ⟨c, [], hc, ha, by simp, Rd.refl _⟩
    · split at e
      · rename_i h0
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have : s.c = [] := by simpa using h0
        have h0 := hc
        rw [this] at h0
        cases h0
        exact ⟨[], _, hc, okS_cons.2 ⟨trivial, ha⟩, bitsS_rev _ _, Rd.nil _⟩
      · split at e
        · cases e
        · rename_i T c' o hr
          obtain ⟨b, h1, h3⟩ := raw_ok (ca := []) (acc := []) rfl hc hr
          have k : Runs s acc c (u.take 64) { s with T := T, c := c' } (.raw o :: acc) :=
            ⟨b, o, h1, okS_cons.2 ⟨trivial, ha⟩, bitsS_rev _ _, h3⟩
          have := k.seq fun b hb hk => ih hb hk e
          rwa [List.take_append_drop] at this

theorem runG_ok : ∀ {l : List Sg} {s : S} {acc : List Sg} {s' : S} {acc' : List Sg} {c : List X}, IC s.c c → okS acc → okS l →
    runG s acc l = some (s', acc') → Runs s acc c (bitsS l) s' acc' := by
  intro l
  induction l with
  | nil =>
    intro s acc s' acc' c hc ha _ e
    simp only [runG, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨c, [], hc, ha, by simp, Rd.refl _⟩
  | cons g t ih =>
    intro s acc s' acc' c hc ha hl e
    rw [okS_cons] at hl
    rw [bitsS_cons]
    cases g with
    | raw u =>
      unfold runG at e
      split at e
      · cases e
      · rename_i s1 acc1 h1
        exact (runR_ok _ hc ha h1).seq fun b hb hk => ih hb hk hl.2 e
    | reg m v =>
      unfold runG at e
      split at e
      · cases e
      · rename_i s1 acc1 h1
        exact (runL_ok _ hc ha hl.1 h1).seq fun b hb hk => ih hb hk hl.2 e

/-! ## Tidying -/

def bitsP (l : List (Nat × Nat)) : List Bool := l.flatMap fun a => text a.1 a.2
def okP (l : List (Nat × Nat)) : Prop := ∀ a ∈ l, a.2 < 2 ^ a.1

theorem pairs_ok : ∀ l : List (Nat × Nat), okP l → okP (pairs l) ∧ bitsP (pairs l) = bitsP l := by
  intro l
  fun_induction pairs l with
  | case1 a b t ih =>
    intro h
    have ha := h a (by simp); have hb := h b (by simp)
    obtain ⟨i1, i2⟩ := ih fun x hx => h x (by simp [hx])
    have j := join_ok ha hb
    constructor
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact j.1
      · exact i1 x hx
    · simp only [bitsP, List.flatMap_cons] at i2 ⊢
      rw [i2, j.2, List.append_assoc]
  | case2 t => intro h; exact ⟨h, rfl⟩

theorem joinAll_ok (f : Nat) : ∀ l : List (Nat × Nat), okP l → okP (joinAll f l) ∧ bitsP (joinAll f l) = bitsP l := by
  induction f with
  | zero => intro l h; exact ⟨h, rfl⟩
  | succ f ih =>
    intro l h
    unfold joinAll
    split
    · exact ⟨h, rfl⟩
    · exact ⟨h, rfl⟩
    · obtain ⟨p1, p2⟩ := pairs_ok l h
      obtain ⟨i1, i2⟩ := ih _ p1
      exact ⟨i1, i2.trans p2⟩

theorem shut_ok (n : Nat) (st whole : List Bool) (b : Bool) {acc : List Sg} (h : okS acc) :
    okS (shut n st whole acc b).2 ∧ bitsS (shut n st whole acc b).2.reverse ++ (shut n st whole acc b).1.reverse =
      bitsS acc.reverse ++ (st.reverse ++ whole.reverse) := by
  unfold shut
  split
  · split
    · rename_i m v hp
      obtain ⟨p1, p2⟩ := parse_ok hp
      split
      · rename_i hs
        obtain rfl : st = [] := by simpa using hs
        exact ⟨okS_cons.2 ⟨p1, h⟩, by rw [bitsS_rev]; simp [Sg.bits, ← p2]⟩
      · exact ⟨okS_cons.2 ⟨p1, okS_cons.2 ⟨trivial, h⟩⟩, by rw [bitsS_rev, bitsS_rev]; simp [Sg.bits, ← p2]⟩
    · exact ⟨h, by simp⟩
  · exact ⟨h, by simp⟩

theorem scan_ok (follow : Bool) (f : Nat) : ∀ (u st ls : List Bool) (n : Nat) (whole : List Bool) (acc : List Sg), okS acc →
    okS (scan follow f u st ls n whole acc) ∧
      bitsS (scan follow f u st ls n whole acc).reverse = bitsS acc.reverse ++ (st.reverse ++ (whole.reverse ++ u)) := by
  induction f with
  | zero => intro u st ls n whole acc h; exact ⟨okS_cons.2 ⟨trivial, h⟩, bitsS_rev _ _⟩
  | succ f ih =>
    intro u st ls n whole acc h
    have hf := fun b => shut_ok n st whole b h
    unfold scan
    simp only
    split
    · obtain ⟨h1, h2⟩ := hf follow
      split
      · rename_i he
        rw [show (shut n st whole acc follow).1 = [] by simpa using he] at h2
        exact ⟨h1, by simpa using h2⟩
      · exact ⟨okS_cons.2 ⟨trivial, h1⟩, by rw [bitsS_rev, Sg.bits, h2]; simp⟩
    · obtain ⟨i1, i2⟩ := ih _ _ _ _ _ _ h
      exact ⟨i1, by rw [i2]; simp⟩
    · obtain ⟨i1, i2⟩ := ih _ _ _ _ _ _ h
      exact ⟨i1, by rw [i2]; simp⟩
    · obtain ⟨h1, h2⟩ := hf false
      rename_i b t _ _
      obtain ⟨i1, i2⟩ := ih t (b :: (shut n st whole acc false).1) [] 0 [] (shut n st whole acc false).2 h1
      refine ⟨i1, ?_⟩
      rw [i2]
      have : bitsS (shut n st whole acc false).2.reverse ++ ((b :: (shut n st whole acc false).1).reverse ++ ([].reverse ++ t)) =
          (bitsS (shut n st whole acc false).2.reverse ++ (shut n st whole acc false).1.reverse) ++ (b :: t) := by simp
      rw [this, h2]; simp

theorem bitsP_map (l : List (Nat × Nat)) : bitsS (l.map fun a => .reg a.1 a.2) = bitsP l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, bitsS_cons, ih, bitsP, List.flatMap_cons]; rfl

theorem fin_ok {rs : List (Nat × Nat)} {us : List (List Bool)} {acc : List Sg} (hr : okP rs) (ha : okS acc) (h : rs = [] ∨ us = []) :
    okS (tidy.fin rs us acc) ∧ bitsS (tidy.fin rs us acc) = bitsP rs ++ (us.flatten ++ bitsS acc) := by
  unfold tidy.fin
  split
  · rename_i hu
    obtain rfl : us = [] := by simpa using hu
    obtain ⟨j1, j2⟩ := joinAll_ok 64 rs hr
    refine ⟨okS_append.2 ⟨fun g hg => ?_, ha⟩, by rw [bitsS_append, bitsP_map, j2]; rfl⟩
    obtain ⟨a, h1, rfl⟩ := List.mem_map.1 hg
    exact j1 a h1
  · rename_i hu
    obtain rfl : rs = [] := h.resolve_right (by simpa using hu)
    simp only
    have e : okS ([] : List Sg) := by simp [okS]
    refine ⟨okS_append.2 ⟨okS_rev.2 (scan_ok _ _ _ _ _ _ _ _ e).1, ha⟩, ?_⟩
    rw [bitsS_append, (scan_ok _ _ _ _ _ _ _ _ e).2]
    simp [bitsS, bitsP]

theorem tidy_ok : ∀ (l : List Sg) (rs : List (Nat × Nat)) (us : List (List Bool)) (acc : List Sg), okS l → okP rs → okS acc →
    (rs = [] ∨ us = []) →
    okS (tidy l rs us acc) ∧ bitsS (tidy l rs us acc) = bitsS l.reverse ++ (bitsP rs ++ (us.flatten ++ bitsS acc)) := by
  intro l
  induction l with
  | nil => intro rs us acc _ hr ha h; exact ⟨(fin_ok hr ha h).1, by rw [tidy, (fin_ok hr ha h).2]; simp [bitsS]⟩
  | cons g t ih =>
    intro rs us acc hl hr ha h
    rw [okS_cons] at hl
    cases g with
    | reg m v =>
      unfold tidy
      split
      · rename_i hu
        obtain rfl : us = [] := by simpa using hu
        obtain ⟨i1, i2⟩ := ih ((m, v) :: rs) [] acc hl.2 (fun a h => by
          rcases List.mem_cons.1 h with rfl | h
          · exact hl.1
          · exact hr a h) ha (.inr rfl)
        exact ⟨i1, by rw [i2, bitsS_rev]; simp [bitsP, Sg.bits]⟩
      · rename_i hu
        obtain rfl : rs = [] := h.resolve_right (by simpa using hu)
        obtain ⟨f1, f2⟩ := fin_ok hr ha h
        obtain ⟨i1, i2⟩ := ih [(m, v)] [] _ hl.2 (fun a h => by obtain rfl := List.mem_singleton.1 h; exact hl.1) f1 (.inr rfl)
        exact ⟨i1, by rw [i2, f2, bitsS_rev]; simp [bitsP, Sg.bits]⟩
    | raw u =>
      unfold tidy
      split
      · rename_i hu
        obtain rfl : rs = [] := by simpa using hu
        obtain ⟨i1, i2⟩ := ih [] (u :: us) acc hl.2 hr ha (.inl rfl)
        exact ⟨i1, by rw [i2, bitsS_rev]; simp [bitsP, Sg.bits]⟩
      · rename_i hu
        obtain rfl : us = [] := h.resolve_left (by simpa using hu)
        obtain ⟨f1, f2⟩ := fin_ok hr ha h
        obtain ⟨i1, i2⟩ := ih [] [u] _ hl.2 (by simp [okP]) f1 (.inl rfl)
        exact ⟨i1, by rw [i2, f2, bitsS_rev]; simp [bitsP, Sg.bits]⟩

theorem hold_ok (l : List Sg) (h : okS l) : okS (hold l).1 ∧ okS (hold l).2 ∧ bitsS (hold l).2 ++ bitsS (hold l).1 = bitsS l := by
  unfold hold
  split
  · rename_i m v t e
    obtain rfl : l = t.reverse ++ [.reg m v] := by rw [← List.reverse_reverse l, e]; simp
    rw [okS_append] at h
    split
    · exact ⟨h.2, h.1, (bitsS_append _ _).symm⟩
    · exact ⟨by simp [okS], okS_append.2 h, by simp [bitsS]⟩
  · rename_i u t e
    obtain rfl : l = t.reverse ++ [.raw u] := by rw [← List.reverse_reverse l, e]; simp
    rw [okS_append] at h
    exact ⟨h.2, h.1, (bitsS_append _ _).symm⟩
  · rename_i e
    obtain rfl : l = [] := by simpa using e
    exact ⟨h, h, rfl⟩

end H103399.Fast
