import TM.DfaPair

/-!
# Closed sets given by two automata, with exits

`TM/DfaPair.lean` proves that a machine never halts when a set given by two automata is closed and has no halt in it.  Here some
abstract configurations of the set may be *exits*: nothing is asked of what comes after them.  The result is weaker but still says
where a halt has to come from: the machine halts only if its run passes through an exit (`runX_exit`).

The rest of the file turns "the automata are in these states" into a statement about the cells (`Is.unique`, `Dfa.go`, `length_le`).
-/

namespace TM.DfaPair

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) (L R : Dfa) (PL PR : Nat → List (Nat × Bool))
  (mem exit : Q → Bool → Nat → Nat → Bool)

/-- Like `closed`, but nothing is asked of the exits. -/
@[specialize] def closedX (qs : List Q) : Bool :=
  L.ok && R.ok && L.predsOk PL && R.predsOk PR &&
    qs.all fun s => [false, true].all fun h =>
      allBelow (fun ql => allBelow (fun qr =>
        !mem s h ql qr || (exit s h ql qr || okAt δ L R PL PR mem s h ql qr)) R.n) L.n

/-- The configurations of the exits in the set. -/
def Exit (c : Cfg Q) : Prop :=
  ∃ ql qr, Is L c.l ql ∧ Is R (tail c.r) qr ∧ mem c.st (c.r 0) ql qr = true ∧ exit c.st (c.r 0) ql qr = true

variable {δ L R PL PR mem exit}

theorem inv_stepX {qs : List Q} (hqs : ∀ s, s ∈ qs) (H : closedX δ L R PL PR mem exit qs = true) {c : Cfg Q}
    (hc : Inv L R mem c) : Exit L R mem exit c ∨ ∃ c', step δ c = some c' ∧ Inv L R mem c' := by
  obtain ⟨ql, qr, hl, hr, hm⟩ := hc
  simp only [closedX, Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨hL, hR⟩, hPL⟩, hPR⟩, H⟩ := H
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 H c.st (hqs _)) (c.r 0) (by cases c.r 0 <;> simp)
  have h2 := allBelow_spec (allBelow_spec h1 ql (hl.lt hL)) qr (hr.lt hR)
  rw [hm] at h2
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · exact .inl ⟨ql, qr, hl, hr, hm, h2⟩
  refine .inr ?_
  simp only [okAt] at h2
  unfold step
  cases hδ : δ c.st (c.r 0) with
  | none => rw [hδ] at h2; cases h2
  | some t =>
    obtain ⟨w, d, s'⟩ := t
    rw [hδ] at h2
    cases d with
    | R =>
      obtain ⟨p, hp, e⟩ := hr.pop hR
      have h3 := List.all_eq_true.1 h2 (p, tail c.r 0) (e ▸ mem_preds hPR (hp.lt hR) _)
      exact ⟨_, rfl, L.next ql w, p, hl.push w, hp, h3⟩
    | L =>
      obtain ⟨p, hp, e⟩ := hl.pop hL
      have h3 := List.all_eq_true.1 h2 (p, c.l 0) (e ▸ mem_preds hPL (hp.lt hL) _)
      exact ⟨_, rfl, p, R.next qr w, hp, hr.push w, h3⟩

/-- From a configuration of the set, a halt comes only after an exit. -/
theorem halts_exit {qs : List Q} (hqs : ∀ s, s ∈ qs) (H : closedX δ L R PL PR mem exit qs = true) {c : Cfg Q}
    (hc : Inv L R mem c) (hh : Halts δ c) : ∃ n c', steps δ n c = some c' ∧ Exit L R mem exit c' := by
  obtain ⟨m, d, h1, h2⟩ := hh
  induction m generalizing c with
  | zero =>
    simp only [steps_zero, Option.some.injEq] at h1
    subst h1
    rcases inv_stepX hqs H hc with h | ⟨c', h, _⟩
    · exact ⟨0, c, rfl, h⟩
    · rw [h] at h2; cases h2
  | succ m ih =>
    rcases inv_stepX hqs H hc with h | ⟨c', h, hi⟩
    · exact ⟨0, c, rfl, h⟩
    · rw [steps_succ_of_step δ m h] at h1
      obtain ⟨n, e, h3, h4⟩ := ih hi h1
      exact ⟨n + 1, e, by rw [steps_succ_of_step δ n h]; exact h3, h4⟩

/-- Depth-first closure that does not go on from exits; see `saturate`. Unverified. -/
@[specialize] def saturateX (δ : Q → Bool → Option (Bool × Dir × Q)) (L R : Dfa) (PL PR : Array (List (Nat × Bool)))
    (idx : Q → Nat) (st : Nat → Q) (exit : Q → Bool → Nat → Nat → Bool) : Nat → Array Nat → ByteArray → ByteArray
  | 0, _, T => T
  | fuel + 1, todo, T =>
    if h : 0 < todo.size then
      let k := todo[todo.size - 1]
      let todo := todo.pop
      let qr := k % R.n
      let k := k / R.n
      let ql := k % L.n
      let k := k / L.n
      let s := st (k / 2)
      let b := k % 2 == 1
      let add := fun (x : Array Nat × ByteArray) (i : Nat) =>
        if x.2.get! i == 0 then (x.1.push i, x.2.set! i 1) else x
      if exit s b ql qr then saturateX δ L R PL PR idx st exit fuel todo T else
      match δ s b with
      | none => T
      | some (w, .R, s') =>
        let ql' := L.next ql w
        let x := (PR.getD qr []).foldl (fun x e => add x (code idx L.n R.n s' e.2 ql' e.1)) (todo, T)
        saturateX δ L R PL PR idx st exit fuel x.1 x.2
      | some (w, .L, s') =>
        let qr' := R.next qr w
        let x := (PL.getD ql []).foldl (fun x e => add x (code idx L.n R.n s' e.2 e.1 qr')) (todo, T)
        saturateX δ L R PL PR idx st exit fuel x.1 x.2
    else T

/-- The table of the set from the configuration reached after `n` steps from blank tape in state `q`. -/
@[specialize] def tableX (δ : Q → Bool → Option (Bool × Dir × Q)) (L R : Dfa) (qs : List Q) (idx : Q → Nat) (st : Nat → Q)
    (exit : Q → Bool → Nat → Nat → Bool) (q : Q) (n : Nat) : ByteArray :=
  match fsteps δ n (FCfg.blank q) with
  | none => ByteArray.empty
  | some c =>
    let size := 2 * qs.length * L.n * R.n
    let i := code idx L.n R.n c.st (c.r.headD false) (L.cls c.l) (R.cls c.r.tail)
    saturateX δ L R L.predTable R.predTable idx st exit (size + 1) #[i] ((ByteArray.mk (Array.replicate size 0)).set! i 1)

/-- Membership in a table. -/
@[inline] def memT (T : ByteArray) (L R : Dfa) (idx : Q → Nat) (s : Q) (h : Bool) (ql qr : Nat) : Bool :=
  T.get! (code idx L.n R.n s h ql qr) != 0

/-- The test, for any table `T`: the configuration after `n` steps is in the set, the set is closed up to its exits, and `also`,
a further test on the set, holds. -/
@[specialize] def runX (δ : Q → Bool → Option (Bool × Dir × Q)) (L R : Dfa) (qs : List Q) (idx : Q → Nat)
    (exit : Q → Bool → Nat → Nat → Bool) (q : Q) (n : Nat) (also : (Q → Bool → Nat → Nat → Bool) → Bool) (T : ByteArray) : Bool :=
  match fsteps δ n (FCfg.blank q) with
  | none => false
  | some c =>
    let PL := L.predTable
    let PR := R.predTable
    memT T L R idx c.st (c.r.headD false) (L.cls c.l) (R.cls c.r.tail) &&
      closedX δ L R (fun k => PL.getD k []) (fun k => PR.getD k []) (memT T L R idx) exit qs && also (memT T L R idx)

/-- If the machine halts from blank tape, its run passes through an exit after the first `n` steps. -/
theorem runX_exit {qs : List Q} (hqs : ∀ s, s ∈ qs) {idx : Q → Nat} {q : Q} {n : Nat}
    {also : (Q → Bool → Nat → Nat → Bool) → Bool} {T : ByteArray}
    (H : runX δ L R qs idx exit q n also T = true) (hh : Halts δ (blankCfg q)) :
    ∃ m c, n ≤ m ∧ steps δ m (blankCfg q) = some c ∧ Exit L R (memT T L R idx) exit c := by
  unfold runX at H
  cases hc : fsteps δ n (FCfg.blank q) with
  | none => rw [hc] at H; cases H
  | some c =>
    rw [hc] at H
    simp only [Bool.and_eq_true] at H
    have hr := blank_reaches δ hc
    have hI : Inv L R (memT T L R idx) c.toCfg := by
      refine ⟨L.cls c.l, R.cls c.r.tail, ⟨c.l, rfl, rfl⟩, ⟨c.r.tail, ?_, rfl⟩, ?_⟩
      · exact app_tail c.r
      · have e : c.toCfg.r 0 = c.r.headD false := app_head c.r
        rw [e]
        exact H.1.1
    have hN : Halts δ c.toCfg := by
      obtain ⟨m, d, h1, h2⟩ := hh
      by_cases hmn : m < n
      · obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
        rw [steps_halt δ h1 h2 k] at hr
        cases hr
      · obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
        refine ⟨k, d, ?_, h2⟩
        have key : ∀ (a b : Nat) (c c' : Cfg Q), steps δ a c = some c' → steps δ (a + b) c = steps δ b c' := by
          intro a
          induction a with
          | zero => intro b c c' h; simp only [steps_zero, Option.some.injEq] at h; subst h; simp
          | succ a ih =>
            intro b c c' h
            cases hs : step δ c with
            | none => simp [steps, hs] at h
            | some x =>
              rw [steps_succ_of_step δ a hs] at h
              rw [show a + 1 + b = (a + b) + 1 by omega, steps_succ_of_step δ (a + b) hs]
              exact ih b x c' h
        rw [← key n k _ _ hr]
        exact h1
    obtain ⟨k, e, h1, h2⟩ := halts_exit hqs H.1.2 hI hN
    exact ⟨n + k, e, Nat.le_add_right n k, steps_seq δ hr h1, h2⟩

/-- The further test holds. -/
theorem runX_also {qs : List Q} {idx : Q → Nat} {q : Q} {n : Nat} {also : (Q → Bool → Nat → Nat → Bool) → Bool} {T : ByteArray}
    (H : runX δ L R qs idx exit q n also T = true) : also (memT T L R idx) = true := by
  unfold runX at H
  cases hc : fsteps δ n (FCfg.blank q) with
  | none => rw [hc] at H; cases H
  | some c => rw [hc] at H; simp only [Bool.and_eq_true] at H; exact H.2

theorem runX_ok {qs : List Q} {idx : Q → Nat} {q : Q} {n : Nat} {also : (Q → Bool → Nat → Nat → Bool) → Bool} {T : ByteArray}
    (H : runX δ L R qs idx exit q n also T = true) : L.ok = true ∧ R.ok = true := by
  unfold runX at H
  cases hc : fsteps δ n (FCfg.blank q) with
  | none => rw [hc] at H; cases H
  | some c =>
    rw [hc] at H
    simp only [closedX, Bool.and_eq_true] at H
    exact ⟨H.1.2.1.1.1.1, H.1.2.1.1.1.2⟩

/-! ## From states of the automata back to cells -/

/-- The state after further cells `w` (nearest first) in front of a half tape in state `q`. -/
def Dfa.go (A : Dfa) (q : Nat) : List Bool → Nat
  | [] => q
  | b :: w => A.next (A.go q w) b

theorem next_blank {A : Dfa} (hA : A.ok = true) : A.next 0 false = 0 := by
  simp only [Dfa.ok, Bool.and_eq_true, beq_iff_eq] at hA
  exact hA.1.2

theorem cls_blank {A : Dfa} (hA : A.ok = true) : ∀ w, app w blank = blank → A.cls w = 0
  | [], _ => rfl
  | b :: w, h => by
    have hb : b = false := congrFun h 0
    have hw : app w blank = blank := by
      funext n
      exact congrFun h (n + 1)
    show A.next (A.cls w) b = 0
    rw [cls_blank hA w hw, hb, next_blank hA]

/-- The state depends on the half tape only, not on how many blank cells of it are written down. -/
theorem Is.unique {A : Dfa} (hA : A.ok = true) {t : Tape} {p q : Nat} (hp : Is A t p) (hq : Is A t q) : p = q := by
  obtain ⟨v, hv, rfl⟩ := hp
  obtain ⟨w, hw, rfl⟩ := hq
  have key : ∀ v w : List Bool, app v blank = app w blank → A.cls v = A.cls w := by
    intro v
    induction v with
    | nil => intro w h; exact (cls_blank hA w h.symm).symm
    | cons a v ih =>
      intro w h
      cases w with
      | nil => exact cls_blank hA (a :: v) h
      | cons b w =>
        have hb : a = b := congrFun h 0
        have ht : app v blank = app w blank := by
          funext n
          exact congrFun h (n + 1)
        show A.next (A.cls v) a = A.next (A.cls w) b
        rw [ih w ht, hb]
  exact key v w (hv ▸ hw)

theorem Is.go {A : Dfa} {t : Tape} {q : Nat} (h : Is A t q) : ∀ w, Is A (app w t) (A.go q w)
  | [] => h
  | b :: w => (h.go w).push b

/-- What lies beyond the first cells of a half tape is a half tape. -/
theorem Is.drop {A : Dfa} (hA : A.ok = true) : ∀ (w : List Bool) {t : Tape} {q : Nat}, Is A (app w t) q → ∃ p, Is A t p
  | [], _, q, h => ⟨q, h⟩
  | _ :: w, _, _, h => by
    obtain ⟨p, hp, _⟩ := h.pop hA
    exact Is.drop hA w hp

/-- `rank` is 0 on the blank tape and grows by at least one along every other edge, up to the bound `N`. -/
def Dfa.rankOk (A : Dfa) (N : Nat) (rank : Nat → Nat) : Bool :=
  rank 0 == 0 && allBelow (fun q => [false, true].all fun b =>
    (q == 0 && !b) || decide (min N (rank q + 1) ≤ rank (A.next q b))) A.n

/-- A half tape in a state of rank `r` below the bound has at most `r` cells before the blank tape. -/
theorem length_le {A : Dfa} (hA : A.ok = true) {N : Nat} {rank : Nat → Nat} (H : A.rankOk N rank = true) {t : Tape} {q : Nat}
    (h : Is A t q) (hq : rank q < N) : ∃ w, t = app w blank ∧ w.length ≤ rank q := by
  simp only [Dfa.rankOk, Bool.and_eq_true, beq_iff_eq] at H
  obtain ⟨H0, H⟩ := H
  obtain ⟨w, rfl, rfl⟩ := h
  induction w with
  | nil => exact ⟨[], rfl, Nat.zero_le _⟩
  | cons b w ih =>
    have h1 := allBelow_spec H (A.cls w) (cls_lt hA w)
    have h2 := List.all_eq_true.1 h1 b (by cases b <;> simp)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h2
    have e : A.cls (b :: w) = A.next (A.cls w) b := rfl
    rw [e] at hq ⊢
    by_cases hz : A.cls w = 0 ∧ b = false
    · have h0 : A.next (A.cls w) b = A.cls w := by rw [hz.1, hz.2, next_blank hA]
      rw [h0] at hq ⊢
      obtain ⟨v, hv, hl⟩ := ih hq
      have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by rw [hz.1, H0] at hl; omega)
      subst hv0
      refine ⟨[], ?_, Nat.zero_le _⟩
      show cons b (app w blank) = blank
      rw [hv, hz.2]
      exact cons_false_blank
    · have h3 : min N (rank (A.cls w) + 1) ≤ rank (A.next (A.cls w) b) := by
        rcases h2 with h2 | h2
        · exact absurd h2 hz
        · exact h2
      have h4 : rank (A.cls w) < N := by omega
      obtain ⟨v, hv, hl⟩ := ih h4
      refine ⟨b :: v, ?_, ?_⟩
      · show cons b (app w blank) = cons b (app v blank)
        rw [hv]
      · simp only [List.length_cons]
        omega

end TM.DfaPair
