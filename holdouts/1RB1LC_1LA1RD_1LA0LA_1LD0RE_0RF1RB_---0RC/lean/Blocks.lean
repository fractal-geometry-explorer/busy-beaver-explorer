import LeftEnd
import Std.Data.DHashMap

/-!
# One round of the machine, computed and proved

At the cut `0 0 V` (state A on the first 0, blank tape on its left) the machine starts a round, and the round ends at the
next such cut.  In between the head goes back and forth a number of times that is exponential in the length of V.  This
file computes the next cut without running the round, and proves that the machine really reaches it.

* **Senders** (`Send`).  Cut the tape at the start of a run.  As long as the head always comes back to the cut in C, what
  lies left of the cut only does one thing: it sends the head on, the `i`-th time in state `S.at i`, with its cells then
  `L i`.  `S` is an eventually periodic word of states (`Str`).
* **A block turns a sender into a sender** (`send_block`).  A run and the 0 behind it, fed by a periodic word of states,
  is a finite machine; `Prof` lists what it goes through until it repeats, `checkProf` checks the list, and `iof` says
  for any number `e`, however large, how often the block has been fed when it sends the head on for the `e`-th time.
* **The last run** (`topRun`) is followed until the head comes back in A.  Then the cells of every block at that
  moment are known (`flat`), and the sweep of the head back to the left end is run on them step by step (`back`).

`epoch_sound` puts it together: if `epoch` gives the word `V'` and the number `t`, then the machine goes from the cut
`0 0 V` to the cut `0 0 V'` in at least `t` steps.  `t` is how often the left end sent the head on.
-/

namespace H148028

open TM

deriving instance Hashable for St
deriving instance Inhabited for St

/-! ## Eventually periodic words of states -/

/-- The states `s` in a row, then again and again from place `k` on. -/
structure Str where
  s : Array St
  k : Nat
  deriving DecidableEq, Hashable, Inhabited

def Str.nxt (S : Str) (p : Nat) : Nat := if p + 1 < S.s.size then p + 1 else S.k
def Str.get (S : Str) (p : Nat) : St := S.s.getD p .B
/-- The place of the `i`-th letter. -/
def Str.pl (S : Str) : Nat → Nat
  | 0 => 0
  | i + 1 => S.nxt (S.pl i)
def Str.at (S : Str) (i : Nat) : St := S.get (S.pl i)

/-- A sender: after the `i`-th sending the cells left of the cut are `L i`; when the head comes back in C it is sent
on in the next state of `S`, and that takes at least `a (i + 1) - a i` steps. -/
def Send (L : Nat → Tape) (S : Str) (a : Nat → Nat) : Prop :=
  ∀ i R, ∃ n, a (i + 1) ≤ a i + n ∧ steps n (lcfg (L i) R .C) = some ⟨L (i + 1), R, S.at (i + 1)⟩

/-! ## A block -/

/-- Feed the block `b` from place `p` of the word until it sends the head on: its cells then (nearest first), the
place, how many further feedings it took, and the state sent on. -/
def arrive (S : Str) (F : Nat) : Nat → List Bool → Nat → Nat → Option (List Bool × Nat × Nat × St)
  | 0, _, _, _ => none
  | f + 1, b, p, c =>
    match MR.lrun trans F 0 [] b (S.get p) with
    | some (.exR _ w x) => some (w, p, c, x)
    | some (.exL _ b' .C) => arrive S F f b' (S.nxt p) (c + 1)
    | _ => none

/-- From one sending of a block to its next. -/
def nextSend (S : Str) (F f : Nat) (w : List Bool) (p : Nat) : Option (List Bool × Nat × Nat × St) :=
  match w with
  | [] => none
  | a :: w' =>
    match MR.lrun trans F 0 w' [a] .C with
    | some (.exR _ w₂ x) => some (w₂, p, 0, x)
    | some (.exL _ b .C) => arrive S F f b (S.nxt p) 1
    | _ => none

theorem arrive_spec {L : Nat → Tape} {S : Str} {a : Nat → Nat} (hS : Send L S a) (F : Nat) :
    ∀ (f : Nat) (b : List Bool) (i c : Nat) (w : List Bool) (p' c' : Nat) (x : St),
      arrive S F f b (S.pl i) c = some (w, p', c', x) →
      ∃ d, c' = c + d ∧ p' = S.pl (i + d) ∧ ∀ R, ∃ n, a (i + d) ≤ a i + n ∧
        steps n ⟨L i, app b R, S.at i⟩ = some ⟨app w (L (i + d)), R, x⟩ := by
  intro f
  induction f with
  | zero => intro b i c w p' c' x h; simp [arrive] at h
  | succ f ih =>
    intro b i c w p' c' x h
    simp only [arrive] at h
    split at h
    · rename_i n w₁ x₁ e
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      refine ⟨0, rfl, rfl, fun R => ⟨n - 0, by simp, ?_⟩⟩
      exact MR.lrun_sound trans F 0 [] b _ _ e (L i) R
    · rename_i n b' e
      obtain ⟨d, h1, h2, h3⟩ := ih b' (i + 1) (c + 1) w p' c' x h
      refine ⟨d + 1, by omega, by rw [h2]; congr 1; omega, fun R => ?_⟩
      obtain ⟨n₃, h4, h5⟩ := h3 R
      obtain ⟨n₂, h6, h7⟩ := hS i (app b' R)
      have h8 := MR.lrun_sound trans F 0 [] b _ _ e (L i) R
      refine ⟨(n - 0) + n₂ + n₃, ?_, ?_⟩
      · rw [show i + (d + 1) = i + 1 + d by omega]; omega
      · rw [show i + (d + 1) = i + 1 + d by omega]
        exact steps_seq trans (steps_seq trans h8 h7) h5
    · cases h

theorem lcfg_app (a : Bool) (w : List Bool) (L R : Tape) (q : St) :
    lcfg (app (a :: w) L) R q = ⟨app w L, app [a] R, q⟩ := rfl

theorem nextSend_spec {L : Nat → Tape} {S : Str} {a : Nat → Nat} (hS : Send L S a) (F f : Nat) (w : List Bool)
    (i : Nat) (w₂ : List Bool) (p' d : Nat) (x : St) (h : nextSend S F f w (S.pl i) = some (w₂, p', d, x)) :
    p' = S.pl (i + d) ∧ ∀ R, ∃ n, a (i + d) ≤ a i + n ∧
      steps n (lcfg (app w (L i)) R .C) = some ⟨app w₂ (L (i + d)), R, x⟩ := by
  cases w with
  | nil => simp [nextSend] at h
  | cons u w =>
    simp only [nextSend] at h
    split at h
    · rename_i n w₁ x₁ e
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      refine ⟨rfl, fun R => ⟨n - 0, by simp, ?_⟩⟩
      exact MR.lrun_sound trans F 0 w [u] _ _ e (L i) R
    · rename_i n b' e
      obtain ⟨d', h1, h2, h3⟩ := arrive_spec hS F f b' (i + 1) 1 w₂ p' d x h
      have hd : i + d = i + 1 + d' := by omega
      refine ⟨by rw [h2, hd], fun R => ?_⟩
      obtain ⟨n₃, h4, h5⟩ := h3 R
      obtain ⟨n₂, h6, h7⟩ := hS i (app b' R)
      have h8 := MR.lrun_sound trans F 0 w [u] _ _ e (L i) R
      refine ⟨(n - 0) + n₂ + n₃, by rw [hd]; omega, ?_⟩
      rw [hd]
      exact steps_seq trans (steps_seq trans h8 h7) h5
    · cases h

/-! ## The list of what a block goes through -/

/-- One sending of a block: its cells while it waits (nearest first), the place in the word that feeds it, how often it
was fed (the first feeding is number 0), the state it sends on. -/
structure Ent where
  w : List Bool
  p : Nat
  i : Nat
  x : St
  deriving DecidableEq, Inhabited

/-- The sendings `0 .. size - 1`; after the last comes the one at place `j` again, with the feeding number `iend`.
`out` is the word sent on, in short form, and `q` the places of `out` that belong to the sendings. -/
structure Prof where
  e : Array Ent
  j : Nat
  iend : Nat
  out : Str
  q : Array Nat
  deriving Inhabited

/-- The place in the list of the `e`-th sending. -/
def Prof.idx (P : Prof) (e : Nat) : Nat := if e < P.j then e else P.j + (e - P.j) % (P.e.size - P.j)
/-- How often the block was fed when it sends for the `e`-th time. -/
def Prof.iof (P : Prof) (e : Nat) : Nat :=
  if e < P.j then P.e[e]!.i
  else P.e[P.j + (e - P.j) % (P.e.size - P.j)]!.i + (e - P.j) / (P.e.size - P.j) * (P.iend - P.e[P.j]!.i)

/-- Entry `B`, with feeding number `ib`, is the sending after entry `A`. -/
def link (S : Str) (F f : Nat) (A B : Ent) (ib : Nat) : Bool :=
  match nextSend S F f A.w A.p with
  | some (w, p, d, x) => decide (w = B.w ∧ p = B.p ∧ x = B.x ∧ A.i + d = ib)
  | none => false

def checkProf (S : Str) (F f : Nat) (b : List Bool) (P : Prof) : Bool :=
  let N := P.e.size
  decide (P.j < N) && decide (P.e[P.j]!.i ≤ P.iend) &&
  (match arrive S F f b 0 0 with
   | some (w, p, d, x) => decide (w = P.e[0]!.w ∧ p = P.e[0]!.p ∧ x = P.e[0]!.x ∧ d = P.e[0]!.i)
   | none => false) &&
  (List.range (N - 1)).all (fun e => link S F f P.e[e]! P.e[e + 1]! P.e[e + 1]!.i) &&
  link S F f P.e[N - 1]! P.e[P.j]! P.iend &&
  decide (P.q[0]! = 0) &&
  (List.range (N - 1)).all (fun e => decide (P.out.nxt P.q[e]! = P.q[e + 1]!)) &&
  decide (P.out.nxt P.q[N - 1]! = P.q[P.j]!) &&
  (List.range N).all (fun e => decide (P.out.get P.q[e]! = P.e[e]!.x))

/-- Going through a list that comes back to place `j`: what holds along the list holds for ever. -/
theorem idx_step (P : Prof) (hj : P.j < P.e.size) (e : Nat) :
    (P.idx e + 1 < P.e.size ∧ P.idx (e + 1) = P.idx e + 1 ∧ (P.e[P.idx e + 1]!.i = P.e[P.idx e]!.i + d →
        P.iof (e + 1) = P.iof e + d)) ∨
    (P.idx e = P.e.size - 1 ∧ P.idx (e + 1) = P.j ∧ (P.e[P.j]!.i ≤ P.iend → P.iend = P.e[P.idx e]!.i + d →
        P.iof (e + 1) = P.iof e + d)) := by
  unfold Prof.idx Prof.iof
  by_cases h1 : e + 1 < P.j
  · left; rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left h1, ite_eq_left (by omega)]
    exact ⟨by omega, rfl, fun h => h⟩
  by_cases h2 : e < P.j
  · left
    have h0 : e + 1 - P.j = 0 := by omega
    have h3 : e + 1 = P.j := by omega
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, h0]
    simp only [Nat.zero_mod, Nat.zero_div, Nat.zero_mul, Nat.add_zero, h3]
    exact ⟨hj, trivial, fun h => h⟩
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
    generalize hm : P.e.size - P.j = m
    have hm0 : 0 < m := by omega
    obtain ⟨t, ht⟩ : ∃ t, t = e - P.j := ⟨_, rfl⟩
    have ht' : e + 1 - P.j = t + 1 := by omega
    rw [← ht, ht']
    have hlt := Nat.mod_lt t hm0
    have hdm := Nat.div_add_mod t m
    by_cases h4 : t % m + 1 < m
    · left
      have e1 : (t + 1) / m = t / m := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.mul_comm]; omega
        · rw [Nat.succ_mul, Nat.mul_comm]; omega
      have e2 : (t + 1) % m = t % m + 1 := by
        have := Nat.div_add_mod (t + 1) m; rw [e1] at this; omega
      rw [e1, e2]
      refine ⟨by omega, by omega, fun h => ?_⟩
      rw [show P.j + (t % m + 1) = P.j + t % m + 1 by omega, h]; omega
    · right
      have e0 : t + 1 = m * (t / m + 1) := by rw [Nat.mul_succ]; omega
      have e1 : (t + 1) / m = t / m + 1 := by rw [e0, Nat.mul_div_cancel_left _ hm0]
      have e2 : (t + 1) % m = 0 := by rw [e0, Nat.mul_mod_right]
      rw [e1, e2]
      refine ⟨by omega, by omega, fun h h' => ?_⟩
      rw [Nat.succ_mul, Nat.add_zero]; omega

/-- The left tape of the sender that the block and what is left of it form. -/
def Prof.tape (P : Prof) (L : Nat → Tape) (e : Nat) : Tape := app P.e[P.idx e]!.w (L (P.iof e))

theorem link_spec {S : Str} {F f : Nat} {A B : Ent} {ib : Nat} (h : link S F f A B ib = true) :
    ∃ d, nextSend S F f A.w A.p = some (B.w, B.p, d, B.x) ∧ ib = A.i + d := by
  unfold link at h
  split at h
  · rename_i w p d x e
    obtain ⟨rfl, rfl, rfl, h4⟩ := of_decide_eq_true h
    exact ⟨d, e, h4.symm⟩
  · cases h

/-- **A block turns a sender into a sender**, and the machine gets to its first sending. -/
theorem send_block {L : Nat → Tape} {S : Str} {a : Nat → Nat} (hS : Send L S a) {F f : Nat} {b : List Bool} {P : Prof}
    (hP : checkProf S F f b P = true) :
    Send (P.tape L) P.out (fun e => a (P.iof e)) ∧
    ∀ R, ∃ n, a (P.iof 0) ≤ a 0 + n ∧ steps n ⟨L 0, app b R, S.at 0⟩ = some ⟨P.tape L 0, R, P.out.at 0⟩ := by
  simp only [checkProf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hP
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hj, hi⟩, h0⟩, hl⟩, he⟩, hq0⟩, hq⟩, hqe⟩, hx⟩ := hP
  have hidx : ∀ e, P.idx e < P.e.size := by
    intro e; unfold Prof.idx; split
    · omega
    · have := Nat.mod_lt (e - P.j) (show 0 < P.e.size - P.j by omega); omega
  have hi0 : P.idx 0 = 0 ∧ P.iof 0 = P.e[0]!.i := by
    unfold Prof.idx Prof.iof
    by_cases h : 0 < P.j
    · simp [h]
    · have : P.j = 0 := by omega
      simp [this]
  split at h0
  case h_2 => cases h0
  rename_i w p d x ea
  obtain ⟨rfl, rfl, rfl, hd⟩ := of_decide_eq_true h0
  obtain ⟨d0, hd0, hp0, h1⟩ := arrive_spec hS F f b 0 0 _ _ _ _ ea
  -- the places of the word sent on
  have hpl : ∀ e, P.out.pl e = P.q[P.idx e]! := by
    intro e
    induction e with
    | zero => rw [hi0.1, hq0]; rfl
    | succ e ih =>
      rw [Str.pl, ih]
      rcases idx_step (d := 0) P hj e with ⟨a1, a2, _⟩ | ⟨a1, a2, _⟩
      · rw [a2]; exact hq _ (by omega)
      · rw [a2, a1]; exact hqe
  have hat : ∀ e, P.out.at e = P.e[P.idx e]!.x := fun e => by rw [Str.at, hpl]; exact hx _ (hidx e)
  have hstep : ∀ e, ∃ d, nextSend S F f P.e[P.idx e]!.w P.e[P.idx e]!.p =
      some (P.e[P.idx (e + 1)]!.w, P.e[P.idx (e + 1)]!.p, d, P.e[P.idx (e + 1)]!.x) ∧ P.iof (e + 1) = P.iof e + d := by
    intro e
    rcases Nat.lt_or_ge (P.idx e + 1) P.e.size with hlt | hge
    · obtain ⟨d, h2, h3⟩ := link_spec (hl (P.idx e) (by omega))
      rcases idx_step (d := d) P hj e with ⟨a1, a2, a3⟩ | ⟨a1, a2, _⟩
      · rw [a2]; exact ⟨d, h2, a3 h3⟩
      · omega
    · have hee : P.idx e = P.e.size - 1 := by have := hidx e; omega
      obtain ⟨d, h2, h3⟩ := link_spec he
      rcases idx_step (d := d) P hj e with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · omega
      · rw [a2, hee]; exact ⟨d, h2, a3 hi (by rw [hee]; exact h3)⟩
  have hpp : ∀ e, P.e[P.idx e]!.p = S.pl (P.iof e) := by
    intro e
    induction e with
    | zero => rw [hi0.1, hi0.2, hp0, ← hd, hd0]
    | succ e ih =>
      obtain ⟨d, h2, h3⟩ := hstep e
      rw [ih] at h2
      rw [h3]; exact (nextSend_spec hS F f _ _ _ _ _ _ h2).1
  constructor
  · intro e R
    obtain ⟨d, h2, h3⟩ := hstep e
    rw [hpp] at h2
    obtain ⟨n, h4, h5⟩ := (nextSend_spec hS F f _ _ _ _ _ _ h2).2 R
    refine ⟨n, by simp only [h3]; exact h4, ?_⟩
    rw [hat]; simp only [Prof.tape, h3]; exact h5
  · intro R
    obtain ⟨n, h2, h3⟩ := h1 R
    have : P.iof 0 = 0 + d0 := by rw [hi0.2, ← hd, hd0]
    refine ⟨n, by rw [this]; exact h2, ?_⟩
    rw [hat, hi0.1, Prof.tape, this, hi0.1]; exact h3

/-! ## The blocks of a word, one after the other -/

/-- A run of `r` 1s and the 0 behind it. -/
def cellsOf : Nat → List Bool
  | 0 => [false]
  | r + 1 => true :: cellsOf r

/-- What the left end sends: always B. -/
def allB : Str := ⟨#[.B], 0⟩

theorem allB_at (i : Nat) : allB.at i = .B := by
  have : ∀ i, allB.pl i = 0 := by
    intro i; induction i with
    | zero => rfl
    | succ i ih => rw [Str.pl, ih]; rfl
  rw [Str.at, this]; rfl

/-- The blocks passed so far, the last one first, each fed by the word that the one before sends on; `S` is the word
that the last one sends on. -/
inductive Stack : List Prof → Str → Prop
  | nil : Stack [] allB
  | cons {st S b F f P} : Stack st S → checkProf S F f b P = true → Stack (P :: st) P.out

/-- Their cells at the `e`-th sending, nearest first, down to the left end. -/
def flat : List Prof → Nat → List Bool
  | [], e => [true, false] ++ dbl (dig (e + 1))
  | P :: st, e => P.e[P.idx e]!.w ++ flat st (P.iof e)
/-- How often the left end has sent the head on by then. -/
def cnt : List Prof → Nat → Nat
  | [], e => e
  | P :: st, e => cnt st (P.iof e)

theorem stack_send {st : List Prof} {S : Str} (h : Stack st S) : Send (fun e => app (flat st e) blank) S (cnt st) := by
  induction h with
  | nil =>
    intro i R
    obtain ⟨n, hn, h⟩ := left_step (dig (i + 1)) R
    exact ⟨n, by simp only [cnt]; omega, by rw [allB_at]; exact h⟩
  | cons h hP ih =>
    have := (send_block ih hP).1
    intro i R
    obtain ⟨n, h1, h2⟩ := this i R
    refine ⟨n, h1, ?_⟩
    simpa only [Prof.tape, app_app, flat] using h2

/-- The words already worked out: the list for a run under a word, with the check that it passed. -/
abbrev Memo (F f : Nat) := Std.DHashMap (Str × Nat) fun k => {P : Prof // checkProf k.1 F f (cellsOf k.2) P = true}

/-- Put an eventually periodic word in short form (only a proposal; `checkProf` checks it). -/
def short (xs : Array St) (j : Nat) : Str := Id.run do
  let v := xs.extract j xs.size
  let m := v.size
  let mut per := m
  for p in [1:m + 1] do
    if m % p == 0 then
      let mut ok := true
      for i in [p:m] do
        if v[i]! != v[i - p]! then ok := false; break
      if ok then per := p; break
  -- roll the period back into the part before it
  let mut k := j
  for _ in [0:j] do
    if k > 0 && xs[k - 1]! == xs[k - 1 + per]! then k := k - 1 else break
  return ⟨xs.extract 0 (k + per), k⟩

/-- Follow a block until it repeats (only a proposal; `checkProf` checks it). -/
def propose (S : Str) (F f : Nat) (b : List Bool) : Option Prof := do
  let (w, p, d, x) ← arrive S F f b 0 0
  let mut es : Array Ent := #[⟨w, p, d, x⟩]
  let mut seen : Std.HashMap (Nat × St × List Bool) Nat := (∅ : Std.HashMap _ _).insert (p, x, w) 0
  for _ in [0:f] do
    let A := es.back!
    let (w, p, d, x) ← nextSend S F f A.w A.p
    match seen[(p, x, w)]? with
    | some j =>
      let out := short (es.map (·.x)) j
      let mut q : Array Nat := #[0]
      for _ in [1:es.size] do q := q.push (out.nxt q.back!)
      return ⟨es, j, A.i + d, out, q⟩
    | none =>
      seen := seen.insert (p, x, w) es.size
      es := es.push ⟨w, p, A.i + d, x⟩
  none

/-- Pass all blocks of a word. -/
def pass (F f : Nat) : List Nat → Memo F f → Str → List Prof → Option (Memo F f × Str × List Prof)
  | [], M, S, st => some (M, S, st)
  | r :: rs, M, S, st =>
    match M.get? (S, r) with
    | some ⟨P, _⟩ => pass F f rs M P.out (P :: st)
    | none =>
      match propose S F f (cellsOf r) with
      | none => none
      | some P => if h : checkProf S F f (cellsOf r) P = true then
          pass F f rs (M.insert (S, r) ⟨P, h⟩) P.out (P :: st) else none

/-- The cells of a word of runs in front of `t`. -/
def wordCells : List Nat → List Bool → List Bool
  | [], t => t
  | r :: rs, t => cellsOf r ++ wordCells rs t

/-- The machine has gone from `c₀` to the first sending of the blocks `st`, with the tape `R` ahead. -/
def Before (c₀ : Config) (st : List Prof) (S : Str) (R : Tape) : Prop :=
  ∃ n, cnt st 0 ≤ n ∧ steps n c₀ = some ⟨app (flat st 0) blank, R, S.at 0⟩

theorem pass_sound (F f : Nat) (c₀ : Config) (t : List Bool) :
    ∀ (rs : List Nat) (M : Memo F f) (S : Str) (st : List Prof) (M' : Memo F f) (S' : Str) (st' : List Prof),
      pass F f rs M S st = some (M', S', st') → Stack st S → Before c₀ st S (app (wordCells rs t) blank) →
      Stack st' S' ∧ Before c₀ st' S' (app t blank) := by
  intro rs
  induction rs with
  | nil =>
    intro M S st M' S' st' h h1 h2
    simp only [pass, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl⟩ := h
    exact ⟨h1, h2⟩
  | cons r rs ih =>
    intro M S st M' S' st' h h1 h2
    have go : ∀ (M₁ : Memo F f) (P : Prof), checkProf S F f (cellsOf r) P = true →
        pass F f rs M₁ P.out (P :: st) = some (M', S', st') → Stack st' S' ∧ Before c₀ st' S' (app t blank) := by
      intro M₁ P hP h
      refine ih M₁ P.out (P :: st) M' S' st' h (.cons h1 hP) ?_
      obtain ⟨n, h3, h4⟩ := h2
      obtain ⟨m, h5, h6⟩ := (send_block (stack_send h1) hP).2 (app (wordCells rs t) blank)
      refine ⟨n + m, by simp only [cnt]; omega, ?_⟩
      rw [wordCells, ← app_app] at h4
      have := steps_seq trans h4 h6
      simpa only [Prof.tape, app_app, flat] using this
    simp only [pass] at h
    split at h
    · rename_i P hP _; exact go M P hP h
    · split at h
      · cases h
      · split at h
        · rename_i P _ hP; exact go _ P hP h
        · cases h

/-! ## The last run -/

/-- Drop the blank cells at the end. -/
def trimR : List Bool → List Bool
  | [] => []
  | b :: l =>
    match trimR l with
    | [] => if b then [true] else []
    | c :: t => b :: c :: t

theorem trimR_blank : ∀ l : List Bool, app (trimR l) blank = app l blank
  | [] => rfl
  | b :: l => by
    have ih := trimR_blank l
    unfold trimR
    split
    · rename_i h
      rw [h] at ih
      cases b
      · simp only [Bool.false_eq_true, ite_false, app_cons, ← ih, app_nil]; exact cons_false_blank.symm
      · simp only [ite_true, app_cons, ← ih]
    · rename_i c t h
      rw [h] at ih
      simp only [app_cons, ← ih]

/-- Twelve blank cells, room for one visit to the blank end. -/
def pad : List Bool := List.replicate 12 false

/-- Feed the last run until the head comes back in A: its cells then and the number of the last feeding. -/
def topRun (S : Str) (F : Nat) : Nat → List Bool → Nat → Nat → Option (List Bool × Nat)
  | 0, _, _, _ => none
  | f + 1, t, p, c =>
    match MR.lrun trans F 0 [] (t ++ pad) (S.get p) with
    | some (.exL _ t' .C) => topRun S F f (trimR t') (S.nxt p) (c + 1)
    | some (.exL _ t' .A) => some (trimR t', c)
    | _ => none

theorem app_pad (t : List Bool) : app (t ++ pad) blank = app t blank := by
  rw [← app_app]; exact congrArg _ (MR.app_replicate_false_blank 12)

theorem topRun_sound {L : Nat → Tape} {S : Str} {a : Nat → Nat} (hS : Send L S a) (F : Nat) (c₀ : Config) :
    ∀ (f : Nat) (t : List Bool) (i : Nat) (t' : List Bool) (e : Nat),
      topRun S F f t (S.pl i) i = some (t', e) →
      (∃ n, a i ≤ n ∧ steps n c₀ = some ⟨L i, app t blank, S.at i⟩) →
      ∃ n, a e ≤ n ∧ steps n c₀ = some (lcfg (L e) (app t' blank) .A) := by
  intro f
  induction f with
  | zero => intro t i t' e h; simp [topRun] at h
  | succ f ih =>
    intro t i t' e h ⟨n, h1, h2⟩
    simp only [topRun] at h
    split at h
    · rename_i m t₁ em
      refine ih (trimR t₁) (i + 1) t' e h ?_
      have h3 := MR.lrun_sound trans F 0 [] (t ++ pad) _ _ em (L i) blank
      rw [app_pad] at h3
      obtain ⟨k, h4, h5⟩ := hS i (app t₁ blank)
      refine ⟨n + (m - 0) + k, by omega, ?_⟩
      rw [trimR_blank]
      exact steps_seq trans (steps_seq trans h2 h3) h5
    · rename_i m t₁ em
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h3 := MR.lrun_sound trans F 0 [] (t ++ pad) _ _ em (L i) blank
      rw [app_pad] at h3
      refine ⟨n + (m - 0), by omega, ?_⟩
      rw [trimR_blank]
      exact steps_seq trans h2 h3
    · cases h

/-! ## The string of the left end, written down -/

/-- The digits of the string number `m`, from the first on; `a`, `b` are the weights of the digit in front and the
one before it, `k` the number of digits still to write, `s` the largest value they can have (only a proposal). -/
def digits : Nat → Nat → Nat → Nat → Nat → Bool → List Bool → List Bool
  | 0, _, _, _, _, _, acc => acc
  | k + 1, a, b, s, m, one, acc =>
    let s' := s - a
    if one && k != 0 && decide (m ≤ s') then digits k b (a - b) s' m false (false :: acc)
    else digits k b (a - b) s' (m - a) true (true :: acc)

/-- How many digits the string number `m` has, with the weights at its first digit. -/
def upTo (m : Nat) : Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | 0, k, a, b, s => (k, a, b, s)
  | f + 1, k, a, b, s => if m ≤ s then (k, a, b, s) else upTo m f (k + 1) (a + b) a (s + (a + b))

/-- The string number `m`, checked. -/
def digC (m : Nat) : Option (List Bool) :=
  let (k, a, b, s) := upTo m (2 * m.log2 + 10) 0 0 1 0
  let d := digits k a b s m false []
  if Ok d && decide (valA 0 1 1 d = m) then some d else none

theorem digC_sound {m : Nat} {d : List Bool} (h : digC m = some d) : dig m = d := by
  simp only [digC] at h
  split at h
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    cases h
    exact dig_eq m _ h1.1 (by have h2 := h1.2; rw [valA_eq, Nat.zero_add] at h2; exact h2)
  · cases h

/-- The cells of all blocks and what reaches the left end, in one pass. -/
def collect : List Prof → Nat → List Bool → List Bool × Nat
  | [], e, acc => (acc, e)
  | P :: st, e, acc => collect st (P.iof e) (P.e[P.idx e]!.w.reverseAux acc)

theorem collect_eq : ∀ (st : List Prof) (e : Nat) (acc : List Bool),
    (collect st e acc).2 = cnt st e ∧
    (collect st e acc).1.reverse ++ ([true, false] ++ dbl (dig (cnt st e + 1))) = acc.reverse ++ flat st e
  | [], e, acc => ⟨rfl, rfl⟩
  | P :: st, e, acc => by
    obtain ⟨h1, h2⟩ := collect_eq st (P.iof e) (P.e[P.idx e]!.w.reverseAux acc)
    refine ⟨h1, ?_⟩
    simp only [collect, cnt, flat]
    rw [h2, List.reverseAux_eq, List.reverse_append, List.reverse_reverse, List.append_assoc]

/-! ## The way back -/

/-- Run until the head is in A on the blank cell left of everything, then a 0 and a 1. -/
def back : Nat → FCfg St → Option (List Bool)
  | 0, _ => none
  | f + 1, c =>
    match c with
    | ⟨[], false :: false :: true :: v, .A⟩ => some (true :: v)
    | c => match fstep c with
      | none => none
      | some c' => back f c'

/-- The cut: `0 0 v`, state A on the first 0, blank tape on the left. -/
def cut (v : List Bool) : Config := ⟨blank, app (false :: false :: v) blank, .A⟩

theorem back_sound : ∀ (f : Nat) (c : FCfg St) (v : List Bool), back f c = some v →
    ∃ n, steps n c.toCfg = some (cut v)
  | 0, _, _, h => by simp [back] at h
  | f + 1, c, v, h => by
    unfold back at h
    split at h
    · cases h; exact ⟨0, rfl⟩
    · split at h
      · cases h
      · rename_i c' e
        obtain ⟨n, hn⟩ := back_sound f c' v h
        refine ⟨n + 1, ?_⟩
        rw [← hn]
        exact steps_succ_of_step trans n (by rw [FCfg.step_eq, show TM.fstep trans c = some c' from e]; rfl)

/-! ## The whole round -/

/-- The runs of a word of cells, and the last run by itself (only a proposal). -/
def runsOf : List Bool → Nat → Array Nat → Array Nat
  | [], r, acc => acc.push r
  | true :: l, r, acc => runsOf l (r + 1) acc
  | false :: l, r, acc => runsOf l 0 (acc.push r)

/-- Does the list start with this run and its 0? What is behind it. -/
def eat : Nat → List Bool → Option (List Bool)
  | 0, false :: l => some l
  | r + 1, true :: l => eat r l
  | _, _ => none
def eats : List Nat → List Bool → Option (List Bool)
  | [], l => some l
  | r :: rs, l => match eat r l with
    | none => none
    | some l' => eats rs l'

theorem eat_eq : ∀ (r : Nat) (l l' : List Bool), eat r l = some l' → l = cellsOf r ++ l'
  | 0, false :: l, l', h => by simp [eat] at h; simp [cellsOf, h]
  | r + 1, true :: l, l', h => by simp only [eat] at h; simp [cellsOf, ← eat_eq r l l' h]
  | 0, [], _, h => by simp [eat] at h
  | 0, true :: _, _, h => by simp [eat] at h
  | _ + 1, [], _, h => by simp [eat] at h
  | _ + 1, false :: _, _, h => by simp [eat] at h
theorem eats_eq : ∀ (rs : List Nat) (l l' : List Bool), eats rs l = some l' → l = wordCells rs l'
  | [], l, l', h => by simp [eats] at h; simp [wordCells, h]
  | r :: rs, l, l', h => by
    simp only [eats] at h
    split at h
    · cases h
    · rename_i l₁ e
      rw [eat_eq r l l₁ e, eats_eq rs l₁ l' h]; rfl

/-- From the cut `0 0 v` to the next cut: its word and how often the left end sent the head on. -/
def epoch (F f B : Nat) (M : Memo F f) (v : List Bool) : Option (Memo F f × List Bool × Nat) :=
  let rs := (runsOf v 0 #[]).pop.toList
  match eats rs v with
  | none => none
  | some t =>
    match pass F f rs M allB [] with
    | none => none
    | some (M', S, st) =>
      match topRun S F f t 0 0 with
      | none => none
      | some (t', e) =>
        let (acc, m) := collect st e []
        match digC (m + 1) with
        | none => none
        | some d =>
          match acc.reverseAux (true :: false :: dbl d) with
          | [] => none
          | a :: l => match back B ⟨l, a :: t', .A⟩ with
            | none => none
            | some v' => some (M', v', m)

/-- **One round.**  The machine goes from the cut `0 0 v` to the cut `0 0 v'`, in at least `m` steps. -/
theorem epoch_sound {F f B : Nat} {M M' : Memo F f} {v v' : List Bool} {m : Nat}
    (h : epoch F f B M v = some (M', v', m)) : ∃ n, m ≤ n ∧ steps n (cut v) = some (cut v') := by
  simp only [epoch] at h
  split at h
  · cases h
  rename_i t ht
  split at h
  · cases h
  rename_i M₁ S st hp
  split at h
  · cases h
  rename_i t' e htop
  split at h
  · cases h
  rename_i d hd
  split at h
  · cases h
  rename_i a l hl
  split at h
  · cases h
  rename_i v₁ hb
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl, rfl⟩ := h
  have hv := eats_eq _ _ _ ht
  have h0 : Before (cut v) [] allB (app (wordCells (runsOf v 0 #[]).pop.toList t) blank) := by
    refine ⟨8, Nat.zero_le _, ?_⟩
    rw [← hv, allB_at]; rfl
  obtain ⟨hst, hbef⟩ := pass_sound F f (cut v) t _ M allB [] M₁ S st hp .nil h0
  obtain ⟨n, hn, hs⟩ := topRun_sound (stack_send hst) F (cut v) f t 0 t' e htop hbef
  obtain ⟨hc1, hc2⟩ := collect_eq st e []
  have hdig := digC_sound hd
  rw [hc1] at hdig
  rw [hdig, List.reverse_nil, List.nil_append] at hc2
  have hf : flat st e = a :: l := by rw [← hc2, ← hl, List.reverseAux_eq]; rfl
  obtain ⟨n₂, hn₂⟩ := back_sound B _ _ hb
  refine ⟨n + n₂, by rw [hc1]; omega, steps_seq trans hs ?_⟩
  rw [hf]; exact hn₂

/-- `K` rounds: the word after them and how often the left end sent the head on in the last. -/
def rounds (F f B : Nat) : Nat → Memo F f → List Bool → Nat → Option (List Bool × Nat)
  | 0, _, v, m => some (v, m)
  | K + 1, M, v, _ =>
    match epoch F f B M v with
    | none => none
    | some (M', v', m') => rounds F f B K M' v' m'

theorem rounds_sound {F f B : Nat} {c₀ : Config} : ∀ (K : Nat) (M : Memo F f) (v : List Bool) (m : Nat) (v' : List Bool)
    (m' : Nat), rounds F f B K M v m = some (v', m') → (∃ n, m ≤ n ∧ steps n c₀ = some (cut v)) →
    ∃ n, m' ≤ n ∧ steps n c₀ = some (cut v')
  | 0, _, _, _, _, _, h, h0 => by simp only [rounds, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact h0
  | K + 1, M, v, m, v', m', h, ⟨n, _, hn⟩ => by
    simp only [rounds] at h
    split at h
    · cases h
    · rename_i M₁ v₁ m₁ e
      obtain ⟨n₁, h1, h2⟩ := epoch_sound e
      exact rounds_sound K M₁ v₁ m₁ v' m' h ⟨n + n₁, by omega, steps_seq trans hn h2⟩

/-- The first cut with the word `1 3 6`. -/
def v₁ : List Bool := [true, false, true, true, true, false, true, true, true, true, true, true]

end H148028
