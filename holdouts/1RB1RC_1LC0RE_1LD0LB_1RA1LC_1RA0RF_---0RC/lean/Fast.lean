import Table

/-! # A fast simulator of the counter, proved sound

Ten pairs of the region are one number below 1024 (bit `i` is set for the pair 11).  A visit is one walk of the automaton of
`Table.lean` along these numbers, read off a table (`look`); most walks end in the first or second number.  `run` makes the
visits, `toEvent` runs up to the next event and falls back to
the step-by-step simulator `vstep` when a walk reaches the far end.  Written by hand; the same text for the two machines.
Kernel only (the programs are run in
`Far.lean`; `Period.lean` has the faster one for the time after an event). -/

namespace H181043

open TM

theorem tb_act (s : Nat) (x : Bool) {X Y : Tape} (h : Act (pr (tb s x).1) X Y) :
    Act (pr s) (cons x (cons true X)) (cons (tb s x).2 (cons true Y)) := by
  by_cases h0 : s = 0
  · subst h0
    have h' : X = Y := h
    subst h'; rfl
  by_cases h1 : s < nproc ∧ s ≠ 1
  · exact sect (tb_ok s h1.1 x h0 h1.2) h
  · exfalso
    simp only [nproc] at h1
    have e : tb s x = (1, x) := by
      unfold tb
      split <;> first | rfl | (exfalso; omega)
    rw [e] at h; exact h

/-! ## The counter, pair by pair -/

/-- The pairs `x 1` of a list, then `T`. -/
def pairs (w : List Bool) (T : Tape) : Tape := w.foldr (fun x X => cons x (cons true X)) T

/-- Process `s` walks over the pairs of a list: the process that comes out behind them, and the new pairs. -/
def walk : Nat → List Bool → Nat × List Bool
  | s, [] => (s, [])
  | s, x :: w => let r := tb s x; let q := walk r.1 w; (q.1, r.2 :: q.2)

theorem walk_act : ∀ (w : List Bool) (s : Nat) {X Y : Tape}, Act (pr (walk s w).1) X Y →
    Act (pr s) (pairs w X) (pairs (walk s w).2 Y)
  | [], _, _, _, h => h
  | x :: w, s, _, _, h => tb_act s x (walk_act w (tb s x).1 h)

theorem first_act {X Y : Tape} (h : Act (pr 2) X Y) : Act first (cons false (cons true X)) (cons false (cons true Y)) :=
  sect visit_ok h

/-- A visit whose walk ends within the pairs `w` does not halt and is no event, whatever comes behind them: the block gets
one more pair and the pairs become those of the walk. -/
theorem visit_walk (n : Nat) (w : List Bool) (T : Tape) (h : (walk 2 w).1 = 0) :
    ∃ k, 6 * n ≤ k ∧ steps k (visit (n + 2) (pairs (false :: w) T)) = some (visit (n + 3) (pairs (false :: (walk 2 w).2) T)) :=
  visit_act (first_act (walk_act w 2 (by rw [h]; exact rfl)))

/-! ## Ten pairs at a time -/

/-- `k` pairs, the first one in the lowest bit. -/
def cells : Nat → Nat → Tape → Tape
  | 0, _, X => X
  | k + 1, c, X => cons (c % 2 == 1) (cons true (cells k (c / 2) X))

/-- A process walks over `k` pairs. -/
def sec : Nat → Nat → Nat → Nat × Nat
  | 0, s, _ => (s, 0)
  | k + 1, s, c =>
    let r := tb s (c % 2 == 1)
    let q := sec k r.1 (c / 2)
    (q.1, r.2.toNat + 2 * q.2)

theorem sec_lt : ∀ k s c, (sec k s c).2 < 2 ^ k
  | 0, _, _ => by simp [sec]
  | k + 1, s, c => by
    have h := sec_lt k (tb s (c % 2 == 1)).1 (c / 2)
    have h2 : (tb s (c % 2 == 1)).2.toNat < 2 := Bool.toNat_lt _
    simp only [sec, Nat.pow_succ]; omega

theorem sec_act : ∀ (k s c : Nat) {X Y : Tape}, Act (pr (sec k s c).1) X Y →
    Act (pr s) (cells k c X) (cells k (sec k s c).2 Y)
  | 0, _, _, _, _, h => h
  | k + 1, s, c, X, Y, h => by
    have h1 := tb_act s (c % 2 == 1) (sec_act k (tb s (c % 2 == 1)).1 (c / 2) h)
    have e1 : ((sec (k + 1) s c).2 % 2 == 1) = (tb s (c % 2 == 1)).2 := by
      simp only [sec]
      cases (tb s (c % 2 == 1)).2 <;> simp <;> omega
    have e2 : (sec (k + 1) s c).2 / 2 = (sec k (tb s (c % 2 == 1)).1 (c / 2)).2 := by
      have h2 : (tb s (c % 2 == 1)).2.toNat < 2 := Bool.toNat_lt _
      simp only [sec]; omega
    simp only [cells, e1, e2]
    exact h1

/-- State and number packed in one: `1024 s + c`. -/
def tab : Array Nat := Array.ofFn (n := 16384) fun i =>
  let r := sec 10 (i.val / 1024) (i.val % 1024)
  r.1 * 1024 + r.2

def look (i : Nat) : Nat := tab.getD i 1024

theorem tab_size : tab.size = 16384 := Array.size_ofFn

theorem look_in {i : Nat} (hi : i < 16384) :
    look i = (sec 10 (i / 1024) (i % 1024)).1 * 1024 + (sec 10 (i / 1024) (i % 1024)).2 := by
  have hs : i < tab.size := by rw [tab_size]; exact hi
  unfold look
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs, Option.getD_some]
  exact Array.getElem_ofFn _

theorem look_out {i : Nat} (hi : ¬ i < 16384) : look i = 1024 := by
  unfold look
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [tab_size]; omega), Option.getD_none]

attribute [irreducible] look

theorem look_act {s c : Nat} (hc : c < 1024) {X Y : Tape} (h : Act (pr (look (s * 1024 + c) / 1024)) X Y) :
    Act (pr s) (cells 10 c X) (cells 10 (look (s * 1024 + c) % 1024) Y) := by
  by_cases hi : s * 1024 + c < 16384
  · have e := look_in hi
    rw [show (s * 1024 + c) / 1024 = s by omega, show (s * 1024 + c) % 1024 = c by omega] at e
    have hl := sec_lt 10 s c
    have e1 : look (s * 1024 + c) / 1024 = (sec 10 s c).1 := by rw [e]; omega
    have e2 : look (s * 1024 + c) % 1024 = (sec 10 s c).2 := by rw [e]; omega
    rw [e1] at h; rw [e2]
    generalize 10 = k at h ⊢
    exact sec_act k s c h
  · rw [look_out hi, show 1024 / 1024 = 1 from rfl] at h
    exact False.elim h

/-- The region: numbers, then `T`. -/
def tp : List Nat → Tape → Tape
  | [], T => T
  | c :: cs, T => cells 10 c (tp cs T)

theorem tp_append (cs ds : List Nat) (T : Tape) : tp (cs ++ ds) T = tp cs (tp ds T) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.cons_append, tp, ih]

/-- One walk; `none` if it reaches the end of the list. -/
def pass : Nat → List Nat → Option (List Nat)
  | _, [] => none
  | s, c :: cs =>
    if c < 1024 then
      let r := look (s * 1024 + c)
      if r < 1024 then some (r :: cs) else
      match pass (r / 1024) cs with
      | none => none
      | some ds => some (r % 1024 :: ds)
    else none

theorem pass_act : ∀ (cs : List Nat) (s : Nat) {ds : List Nat}, pass s cs = some ds → ∀ T : Tape,
    Act (pr s) (tp cs T) (tp ds T)
  | [], _, _, h, _ => by simp [pass] at h
  | c :: cs, s, ds, h, T => by
    simp only [pass] at h
    split at h
    · rename_i hc
      split at h
      · rename_i hr
        cases h
        have h0 : look (s * 1024 + c) / 1024 = 0 := by omega
        have := look_act (s := s) hc (X := tp cs T) (Y := tp cs T) (by rw [h0]; exact rfl)
        rwa [Nat.mod_eq_of_lt hr] at this
      · split at h
        · cases h
        · rename_i ds' hd
          cases h
          exact look_act hc (pass_act cs _ hd T)
    · cases h

/-- The region at a visit: the pair 01, two numbers kept apart, the others, `T`. -/
def reg3 (a b : Nat) (cs : List Nat) (T : Tape) : Tape := cons false (cons true (cells 10 a (cells 10 b (tp cs T))))

/-- The machine is at a visit with `n + 2` pairs in the block, after at least `c + 3 n (n - 1)` steps. -/
def G (c n : Nat) (X : Tape) : Prop := ∃ k, c + 3 * (n * n) ≤ k + 3 * n ∧ steps k init = some (visit (n + 2) X)

theorem G.next {c n : Nat} {X Y : Tape} (h : G c n X) (ha : Act first X Y) : G c (n + 1) Y := by
  obtain ⟨k, hk, hs⟩ := h
  obtain ⟨d, hd, hv⟩ := visit_act (n := n) ha
  refine ⟨k + d, ?_, steps_seq trans hs hv⟩
  have : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
  omega

/-- Up to `v` visits; stops before a visit that reaches the end of the list.  Returns the visits left, the block and the region. -/
def run : Nat → Nat → Nat → Nat → List Nat → Nat × Nat × Nat × Nat × List Nat
  | 0, n, a, b, cs => (0, n, a, b, cs)
  | v + 1, n, a, b, cs =>
    if a < 1024 then
      let r := look (2048 + a)
      if r < 1024 then run v (n + 1) r b cs else
      if b < 1024 then
        let q := look (r / 1024 * 1024 + b)
        if q < 1024 then run v (n + 1) (r % 1024) q cs else
        match pass (q / 1024) cs with
        | some ds => run v (n + 1) (r % 1024) (q % 1024) ds
        | none => (v + 1, n, a, b, cs)
      else (v + 1, n, a, b, cs)
    else (v + 1, n, a, b, cs)

theorem run_sound (c : Nat) (T : Tape) : ∀ (v n a b : Nat) (cs : List Nat), G c n (reg3 a b cs T) →
    G c (run v n a b cs).2.1 (reg3 (run v n a b cs).2.2.1 (run v n a b cs).2.2.2.1 (run v n a b cs).2.2.2.2 T)
  | 0, _, _, _, _, h => h
  | v + 1, n, a, b, cs, h => by
    simp only [run]
    split
    · rename_i ha
      split
      · rename_i hr
        refine run_sound c T v _ _ _ _ (h.next (first_act ?_))
        have h0 : look (2 * 1024 + a) / 1024 = 0 := by have : look (2 * 1024 + a) < 1024 := hr; omega
        have := look_act (s := 2) ha (X := cells 10 b (tp cs T)) (Y := cells 10 b (tp cs T)) (by rw [h0]; exact rfl)
        rwa [Nat.mod_eq_of_lt hr] at this
      · split
        · rename_i hb
          split
          · rename_i hq
            refine run_sound c T v _ _ _ _ (h.next (first_act (look_act (s := 2) ha ?_)))
            have h0 : look (look (2 * 1024 + a) / 1024 * 1024 + b) / 1024 = 0 := by
              have : look (look (2 * 1024 + a) / 1024 * 1024 + b) < 1024 := hq
              omega
            have := look_act (s := look (2 * 1024 + a) / 1024) hb (X := tp cs T) (Y := tp cs T) (by rw [h0]; exact rfl)
            rwa [Nat.mod_eq_of_lt hq] at this
          · split
            · rename_i ds hd
              exact run_sound c T v _ _ _ _ (h.next (first_act (look_act (s := 2) ha (look_act hb (pass_act _ _ hd T)))))
            · exact h
        · exact h
    · exact h

theorem cells_zero (k : Nat) (X : Tape) : cells k 0 X = rep k [false, true] X := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [cells, Nat.zero_div, ih]; rfl

/-! ## Up to an event -/

/-- `k` pairs as cells. -/
def cellsL : Nat → Nat → List Bool → List Bool
  | 0, _, X => X
  | k + 1, c, X => (c % 2 == 1) :: true :: cellsL k (c / 2) X

def tpL : List Nat → List Bool → List Bool
  | [], e => e
  | c :: cs, e => cellsL 10 c (tpL cs e)

theorem app_cellsL (k c : Nat) (X : List Bool) (T : Tape) : app (cellsL k c X) T = cells k c (app X T) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => simp only [cellsL, cells, app_cons, ih]

theorem app_tpL (cs : List Nat) (e : List Bool) (T : Tape) : app (tpL cs e) T = tp cs (app e T) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [tpL, tp, app_cellsL, ih]

def reg3L (a b : Nat) (cs : List Nat) (e : List Bool) : List Bool := false :: true :: cellsL 10 a (cellsL 10 b (tpL cs e))

theorem app_reg3L (a b : Nat) (cs : List Nat) (e : List Bool) :
    app (reg3L a b cs e) blank = reg3 a b cs (app e blank) := by
  simp only [reg3L, reg3, app_cons, app_cellsL, app_tpL]

/-- Take off the pairs 11 in front; they belong to the block. -/
def strip : List Bool → Nat × List Bool
  | true :: true :: r => let q := strip r; (q.1 + 1, q.2)
  | r => (0, r)

theorem strip_visit : ∀ (r : List Bool) (n : Nat), visit (n + (strip r).1) (app (strip r).2 blank) = visit n (app r blank)
  | true :: true :: r, n => by
    have h := strip_visit r (n + 1)
    simp only [strip]
    rw [show n + ((strip r).1 + 1) = n + 1 + (strip r).1 by omega, h]
    simp only [visit, rep_add]; rfl
  | [], _ => rfl
  | [true], _ => rfl
  | false :: _, _ => rfl
  | true :: false :: _, _ => rfl

/-- One visit step by step. -/
def slow (n : Nat) (r : List Bool) : Option (List Bool) :=
  match vstep (n + 1) r with
  | none => none
  | some (m, r', d) => if m + (strip r').1 = n + 2 ∧ 6 * n ≤ d then some (strip r').2 else none

theorem slow_sound {n c : Nat} {r r' : List Bool} (h : slow n r = some r') (hg : G c n (app r blank)) :
    G c (n + 1) (app r' blank) := by
  unfold slow at h
  split at h
  · cases h
  · rename_i m r₁ d hv
    split at h
    · rename_i hc
      cases h
      obtain ⟨k, hk, hs⟩ := hg
      have h1 : At m r₁ (k + d) := vstep_sound hv hs
      refine ⟨k + d, ?_, ?_⟩
      · have : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
        omega
      · rw [show n + 1 + 2 = m + 1 + (strip r₁).1 by omega, strip_visit]; exact h1
    · cases h

/-- The region written as numbers (unverified, the result is compared). -/
def num : Nat → List Bool → Nat
  | 0, _ => 0
  | k + 1, x :: _ :: r => x.toNat + 2 * num k r
  | _, _ => 0

def nums : Nat → List Bool → List Nat
  | 0, _ => []
  | k + 1, r => num 10 r :: nums k (r.drop 20)

def parse (r : List Bool) : Option (Nat × Nat × List Nat × List Bool) :=
  let s := r.drop 2
  let k := s.length / 20
  match nums k s with
  | a :: b :: cs => let e := s.drop (20 * k); if reg3L a b cs e = r then some (a, b, cs, e) else none
  | _ => none

theorem parse_sound {r : List Bool} {a b : Nat} {cs : List Nat} {e : List Bool} (h : parse r = some (a, b, cs, e)) :
    reg3L a b cs e = r := by
  unfold parse at h
  simp only at h
  split at h
  · split at h
    · rename_i h1
      cases h; exact h1
    · cases h
  · cases h

/-- Is this visit an event?  The pairs of the block that become the reservoir, and what is behind it. -/
def event? (n : Nat) (r : List Bool) : List Nat → Option (Nat × List Bool)
  | [] => none
  | j :: js =>
    match reg regFuel ⟨pw j ++ [true], r, .A⟩ 0 with
    | some (⟨[], true :: r', .C⟩, _) => if j ≤ n + 1 then some (n + 1 - j, r') else none
    | _ => event? n r js

theorem event?_sound {n m c : Nat} {r r' : List Bool} (hg : G c n (app r blank)) :
    ∀ js : List Nat, event? n r js = some (m, r') → ∃ k, c + 3 * (n * n) ≤ k + 3 * n ∧
      steps k init = some (visit 1 (rep (m + 1) [false, true] (cons false (app r' blank))))
  | [], h => by simp [event?] at h
  | j :: js, h => by
    simp only [event?] at h
    split at h
    · rename_i r₁ k₁ hreg
      split at h
      · rename_i hj
        cases h
        have hw : ∀ L : Tape, steps k₁ ⟨app (pw j ++ [true]) L, app r blank, .A⟩ =
            some ⟨L, cons true (app r' blank), .C⟩ := fun L => by
          obtain ⟨k', hk, h1, -⟩ := reg_sound regFuel _ _ 0 k₁ hreg L
          rw [hk, Nat.zero_add]; exact h1
        obtain ⟨k, hk, hs⟩ := hg
        have hv := visit_event_j (m := n + 1 - j) hw
        rw [show j + (n + 1 - j) + 1 = n + 2 by omega] at hv
        refine ⟨_, ?_, (steps_seq trans hs hv).trans ?_⟩
        · omega
        · have e := rep_rotate (n + 1 - j) [false] [true, false] [false, true] rfl (app r' blank)
          simp only [app_cons, app_nil] at e
          rw [e]; rfl
      · cases h
    · exact event?_sound hg js h

/-- Visits up to the next event, at most `f` of them step by step. -/
def toEvent : Nat → Nat → Nat → Nat → Nat → List Nat → List Bool → Option (Nat × List Bool)
  | 0, _, _, _, _, _, _ => none
  | f + 1, v, n, a, b, cs, e =>
    match run v n a b cs with
    | (v', n', a', b', cs') =>
      let r := reg3L a' b' cs' e
      match event? n' r [0, 1, 2, 3] with
      | some x => some x
      | none =>
        match (slow n' r).bind parse with
        | none => none
        | some (a₁, b₁, cs₁, e₁) => toEvent f v' (n' + 1) a₁ b₁ cs₁ e₁

theorem toEvent_sound (c : Nat) : ∀ (f v n a b : Nat) (cs : List Nat) (e : List Bool) {m : Nat} {r : List Bool},
    toEvent f v n a b cs e = some (m, r) → G c n (reg3 a b cs (app e blank)) →
    ∃ n' k, c + 3 * (n' * n') ≤ k + 3 * n' ∧
      steps k init = some (visit 1 (rep (m + 1) [false, true] (cons false (app r blank))))
  | 0, _, _, _, _, _, _, _, _, h, _ => by simp [toEvent] at h
  | f + 1, v, n, a, b, cs, e, m, r, h, hg => by
    have hs := run_sound c _ v n a b cs hg
    simp only [toEvent] at h
    rw [← app_reg3L] at hs
    split at h
    · rename_i x hx
      cases h
      exact ⟨_, event?_sound hs _ hx⟩
    · split at h
      · cases h
      · rename_i a₁ b₁ cs₁ e₁ hp
        obtain ⟨r', hr, hp⟩ := Option.bind_eq_some_iff.1 hp
        refine toEvent_sound c f _ _ _ _ _ _ h ?_
        rw [← app_reg3L, parse_sound hp]
        exact slow_sound hr hs

/-- `v₀` visits step by step from the first visit, then the fast program up to the next event. -/
def toEventFrom (v₀ : Nat) (r : List Bool) (t f v : Nat) : Option (Nat × List Bool) :=
  match vrun v₀ 0 r t with
  | none => none
  | some (m, r₁, t₁) =>
    match parse (strip r₁).2 with
    | none => none
    | some (a, b, cs, e) =>
      let n := m + (strip r₁).1 - 1
      if m + (strip r₁).1 = n + 1 ∧ 3 * (n * n) ≤ t₁ then toEvent f v n a b cs e else none

theorem toEventFrom_sound {v₀ t f v m : Nat} {r r' : List Bool} (h : toEventFrom v₀ r t f v = some (m, r'))
    (h0 : At 0 r t) : ∃ k, steps k init = some (visit 1 (rep (m + 1) [false, true] (cons false (app r' blank)))) := by
  unfold toEventFrom at h
  split at h
  · cases h
  rename_i m₁ r₁ t₁ hv
  split at h
  · cases h
  rename_i a b cs e hp
  simp only at h
  split at h
  · rename_i hc
    have hA : At m₁ r₁ t₁ := vrun_sound _ hv h0
    have hg : G 0 (m₁ + (strip r₁).1 - 1) (reg3 a b cs (app e blank)) := by
      refine ⟨t₁, by omega, ?_⟩
      rw [← app_reg3L, parse_sound hp,
        show m₁ + (strip r₁).1 - 1 + 2 = m₁ + 1 + (strip r₁).1 by omega, strip_visit]
      exact hA
    obtain ⟨_, k, -, hk⟩ := toEvent_sound 0 _ _ _ _ _ _ _ h hg
    exact ⟨k, hk⟩
  · cases h

theorem G.no_halt {c n N : Nat} {X : Tape} (h : G c n X) (hN : N + 3 * n ≤ c + 3 * (n * n)) : steps N init ≠ none := by
  obtain ⟨k, hk, hs⟩ := h
  intro h0
  obtain ⟨d, rfl⟩ : ∃ d, k = N + d := ⟨k - N, by omega⟩
  obtain ⟨c', h'⟩ := steps_le trans hs
  exact absurd (h0.symm.trans h') (by simp)

end H181043
