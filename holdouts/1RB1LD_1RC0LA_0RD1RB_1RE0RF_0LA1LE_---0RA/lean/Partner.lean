import CalmPair

/-!
# The faster engine for table W

Table W (the table of `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF`) runs in step with table H up to one of the events
of `StepPairs.lean`, and the engine for the stopped table (`CalmMachine.lean`) follows the run of table H to that event.
There table W goes on alone, but not for long: at event 2 it stands in C on `1^(u+3) 0`, walks over these ones, and
is then in F on a 0 with `0 0` to the left.  That is again a near-equal position, of a *new* tape for table H.  So the
engine writes this tape (`hop`) and goes on.  A run of `run` therefore follows table W for as long as one likes; after
the first event the tape of table H is only a way to write down the tape of table W.

`long_of_far`: a node of such a run with a 1 far to the left stands for a long run of table W.
-/

set_option autoImplicit false

namespace Partner

open TM StepPairs CalmPair
open Calm.Fast (Node)

/-! ## The engine -/

/-- At event 2: table W walks over the ones, and the tape for table H is written anew. -/
def hop (n : Node) : Option Node :=
  match n.q, Calm.Fast.stripN [false, false, false] n.X, Calm.Fast.onesI n.R with
  | .A', some x, (u + 1, r) => match Calm.Fast.strip1 false r with
    | some r' => some { n with X := Calm.push (.bits (List.replicate (u + 3) false)) x,
                               R := Calm.push (.bits [true, false]) r', q := .F }
    | none => none
  | _, _, _ => none

def step (n : Node) : Option Node :=
  match Calm.Fast.step n with
  | some m => some m
  | none => hop (Calm.Fast.fix n)

/-- `k` rules, steps or events. -/
def run : Nat → Node → Option Node
  | 0, n => some n
  | k + 1, n => match step n with
    | none => none
    | some m => run k m

/-! ## Back from the place where the stopped table halts to the event -/

/-- A state that does not come after a 0 read by C. -/
def Fresh (q : Calm.St) : Prop := q ≠ .D' ∧ q ≠ .F' ∧ q ≠ .A'

theorem back {c c' : Cfg Calm.St} (h : TM.step Calm.trans c = some c') :
    (c'.st = .A' → c.st = .F' ∧ c.r 0 = true ∧ c'.l = cons false c.l ∧ c'.r = tail c.r) ∧
    (c'.st = .F' → c.st = .D' ∧ c.r 0 = true ∧ c'.l = cons false c.l ∧ c'.r = tail c.r) ∧
    (c'.st = .D' → c.st = .C ∧ c.r 0 = false ∧ c'.l = cons false c.l ∧ c'.r = tail c.r) := by
  obtain ⟨l, r, q⟩ := c
  cases h0 : r 0 <;> cases q <;> simp [TM.step, Calm.trans, h0] at h <;> subst h <;> simp [h0]

theorem last_step {M : Nat} {d x : Cfg Calm.St} (h : steps Calm.trans (M + 1) d = some x) :
    ∃ y, steps Calm.trans M d = some y ∧ TM.step Calm.trans y = some x := by
  obtain ⟨y, hy⟩ := steps_le Calm.trans h
  refine ⟨y, hy, ?_⟩
  rw [Sync.steps_add, hy] at h
  cases hs : TM.step Calm.trans y with
  | none => simp [steps, hs] at h
  | some z => simpa [steps, hs] using h

theorem to_event {M : Nat} {d x : Cfg Calm.St} (hd : Fresh d.st) (h : steps Calm.trans M d = some x)
    (hx : x.st = .A') : ∃ M' e, steps Calm.trans M' d = some e ∧ steps Calm.trans 3 e = some x ∧ e.st = .C ∧
      e.r 0 = false ∧ x.l = cons false (cons false (cons false e.l)) ∧ tail e.r = cons true (cons true x.r) := by
  obtain ⟨h1, h2, h3⟩ := hd
  cases M with
  | zero => cases h; exact absurd hx h3
  | succ M =>
    obtain ⟨y, hy, sy⟩ := last_step h
    obtain ⟨y1, y2, y3, y4⟩ := (back sy).1 hx
    cases M with
    | zero => cases hy; exact absurd y1 h2
    | succ M =>
      obtain ⟨z, hz, sz⟩ := last_step hy
      obtain ⟨z1, z2, z3, z4⟩ := (back sz).2.1 y1
      cases M with
      | zero => cases hz; exact absurd z1 h1
      | succ M =>
        obtain ⟨e, he, se⟩ := last_step hz
        obtain ⟨e1, e2, e3, e4⟩ := (back se).2.2 z1
        refine ⟨M, e, he, ?_, e1, e2, ?_, ?_⟩
        · rw [steps_succ_of_step _ _ se, steps_succ_of_step _ _ sz, steps_succ_of_step _ _ sy]; rfl
        · rw [y3, z3, e3]
        · rw [← e4, y4]
          have g1 := cons_head_tail z.r
          have g2 := cons_head_tail y.r
          rw [z2, ← z4] at g1; rw [y2] at g2
          rw [← g1, ← g2, tail_cons]

/-! ## Along the near-equal positions -/

/-- What the stopped table's tape is for table H. -/
abbrev rc (d : Cfg Calm.St) : Cfg H164391.St := renameCfg plain d

theorem plain_C {q : Calm.St} (h : plain q = .C) : q = .C := by cases q <;> cases h <;> rfl

/-- At an event the stopped table halts within four steps. -/
theorem event_short {x : Option (Cfg H164391.St)} {y z : Cfg Calm.St} (h : Event x (some (rc y)))
    (hz : steps Calm.trans 4 y = some z) : False := by
  obtain ⟨E, hE, L, R, -, h2⟩ := h
  have h3 := Option.some.inj h2
  have hC : y.st = .C := by
    apply plain_C
    show (rc y).st = _
    rw [h3]
    simp only [events, List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl <;> rfl
  have hr : y.r = (Sync.emb E.h L R).r := by rw [← h3]; rfl
  have h0 : y.r 0 = false := by
    rw [hr]
    simp only [events, List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl <;> rfl
  have hw := calm_window hz hC h0
  rw [hr] at hw
  simp only [events, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl <;> simp [Sync.emb, app, cons] at hw

/-- Go along the near-equal positions as far as the run of the stopped table allows. -/
theorem walk (M : Nat) : ∀ {c0 : Cfg H164391.St} {d0 x : Cfg Calm.St}, Rel c0 (rc d0) →
    steps Calm.trans M d0 = some x → ∃ T c y k, steps transW T c0 = some c ∧ Rel c (rc y) ∧
      steps Calm.trans k y = some x ∧
      (k = 0 ∨ (∃ m, k < m ∧ m ≤ 4 ∧ Quiet m (rc y)) ∨ (k ≤ 3 ∧ Event (some c) (some (rc y)))) := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro c0 d0 x hR hx
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · exact ⟨0, c0, d0, M, rfl, hR, hx, Or.inl h0⟩
    · rcases rel_next hR with ⟨n, m, c', d', _, hm, _, h1, h2, h3, h4, h5⟩ | he
      · by_cases hmM : m ≤ M
        · obtain ⟨k, rfl⟩ : ∃ k, M = m + k := ⟨M - m, by omega⟩
          obtain ⟨y, hy⟩ := steps_le Calm.trans hx
          have hyd : rc y = d' := by
            have := steps_plain m hy
            rw [h2] at this
            exact (Option.some.inj this).symm
          rw [Sync.steps_add, hy] at hx
          rw [← hyd] at h3
          obtain ⟨T, c, y', k', g1, g2⟩ := ih k (by omega) h3 hx
          exact ⟨n + T, c, y', k', steps_seq transW h1 g1, g2⟩
        · exact ⟨0, c0, d0, M, rfl, hR, hx, Or.inr (Or.inl ⟨m, by omega, h4, h5⟩)⟩
      · by_cases hM : M ≤ 3
        · exact ⟨0, c0, d0, M, rfl, hR, hx, Or.inr (Or.inr ⟨hM, he⟩)⟩
        · obtain ⟨k, rfl⟩ : ∃ k, M = 4 + k := ⟨M - 4, by omega⟩
          obtain ⟨z, hz⟩ := steps_le Calm.trans hx
          exact (event_short he hz).elim

/-- Table W is at a near-equal position when C reads the 0 of an event. -/
theorem hits {M : Nat} {c0 : Cfg H164391.St} {d0 e z : Cfg Calm.St} (hR : Rel c0 (rc d0))
    (he : steps Calm.trans M d0 = some e) (hC : e.st = .C) (h0 : e.r 0 = false) (hz : steps Calm.trans 3 e = some z) :
    ∃ T c, steps transW T c0 = some c ∧ Rel c (rc e) := by
  obtain ⟨T, c, y, k, h1, h2, h3, h4⟩ := walk M hR he
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; cases h3; exact ⟨T, c, h1, h2⟩
  · rcases h4 with h4 | ⟨m, h4, _, h5⟩ | ⟨_, h5⟩
    · omega
    · have := h5 k _ hk h4 (steps_plain k h3) (by show plain e.st = _; rw [hC]; rfl)
      rw [show (rc e).r 0 = e.r 0 from rfl, h0] at this
      cases this
    · have h6 := steps_seq Calm.trans h3 hz
      rw [show k + 3 = 4 + (k - 1) by omega] at h6
      obtain ⟨w, hw⟩ := steps_le Calm.trans h6
      exact (event_short h5 hw).elim

/-- At a near-equal position where C of table H reads a 0, table W has the same tape without that 0. -/
theorem rel_C {c d : Cfg H164391.St} (h : Rel c d) (hC : d.st = .C) (h0 : d.r 0 = false) :
    c = ⟨d.l, tail d.r, .C⟩ := by
  obtain ⟨P, hP, L, R, rfl, rfl⟩ := h
  simp only [positions, List.mem_cons, List.not_mem_nil, or_false] at hP
  repeat' rcases hP with hP | hP
  all_goals first
    | rfl
    | (simp [Sync.emb] at hC; done)
    | (simp [Sync.emb, app, cons] at h0; done)

/-! ## Table W past an event -/

theorem zeros_cons (u : Nat) (L : Tape) :
    app (List.replicate u false) (cons false L) = cons false (app (List.replicate u false) L) := by
  induction u with
  | zero => rfl
  | succ u ih => show cons false _ = cons false _; rw [ih]; rfl

theorem F_ones (u : Nat) : ∀ L R : Tape,
    steps transW u ⟨L, rep u [true] R, .F⟩ = some ⟨app (List.replicate u false) L, R, .F⟩ := by
  induction u with
  | zero => intro L R; rfl
  | succ u ih =>
    intro L R
    have h : TM.step transW ⟨L, rep (u + 1) [true] R, .F⟩ = some ⟨cons false L, rep u [true] R, .F⟩ := rfl
    rw [steps_succ_of_step _ _ h, ih, zeros_cons]; rfl

theorem C_ones (u : Nat) (L R : Tape) :
    steps transW (u + 1) ⟨L, rep (u + 1) [true] R, .C⟩ = some ⟨app (List.replicate (u + 1) false) L, R, .F⟩ := by
  have h : TM.step transW ⟨L, rep (u + 1) [true] R, .C⟩ = some ⟨cons false L, rep u [true] R, .F⟩ := rfl
  rw [steps_succ_of_step _ _ h, F_ones, zeros_cons]; rfl

theorem rel_F (L R : Tape) : Rel ⟨cons false (cons false L), cons false R, .F⟩
    ⟨cons false (cons false L), cons true (cons false R), .F⟩ := by
  rw [← cons_head_tail R]
  cases R 0
  · exact ⟨_, List.mem_of_getElem? (show positions[41]? = some _ from rfl), L, tail R, rfl, rfl⟩
  · exact ⟨_, List.mem_of_getElem? (show positions[42]? = some _ from rfl), L, tail R, rfl, rfl⟩

/-! ## The run follows table W -/

/-- Table W, started in `p`, has come to a near-equal position from which the stopped table leads to the node `n`. -/
def Follows (p : H164391.St) (n : Node) : Prop := ∃ T c d M, steps transW T (blankCfg p) = some c ∧
  Rel c (rc d) ∧ Fresh d.st ∧ steps Calm.trans M d = some n.cfg

theorem hop_follows {p : H164391.St} {n m : Node} (hn : Follows p n) (h : hop n = some m) : Follows p m := by
  obtain ⟨T, c, d, M, h1, h2, h3, h4⟩ := hn
  unfold hop at h
  split at h
  · next x u r hq hX hR =>
    split at h
    · next r' hr =>
      cases h
      obtain ⟨M', e, g1, g2, g3, g4, g5, g6⟩ := to_event h3 h4 hq
      obtain ⟨T', c', k1, k2⟩ := hits h2 g1 g3 g4 g2
      have k3 := rel_C k2 (by show plain e.st = _; rw [g3]; rfl) g4
      have hl : e.l = Calm.den x n.tl := by
        have : n.cfg.l = cons false (cons false (cons false (Calm.den x n.tl))) :=
          Calm.Fast.stripN_spec hX n.tl
        rw [this] at g5
        exact (congrArg (fun t => tail (tail (tail t))) g5).symm
      have hr2 : tail e.r = rep (u + 3) [true] (cons false (Calm.den r' blank)) := by
        have : n.cfg.r = rep (u + 1) [true] (cons false (Calm.den r' blank)) := by
          show Calm.den n.R blank = _
          rw [Calm.Fast.onesI_spec n.R, hR, Calm.Fast.strip1_spec hr]
        rw [g6, this]; rfl
      have k4 : c' = ⟨Calm.den x n.tl, rep (u + 3) [true] (cons false (Calm.den r' blank)), .C⟩ := by
        rw [k3, ← hl, ← hr2]; rfl
      rw [k4] at k1
      have k5 := steps_seq transW h1 (steps_seq transW k1 (C_ones (u + 2) _ _))
      refine ⟨_, _, ⟨app (List.replicate (u + 3) false) (Calm.den x n.tl), cons true (cons false (Calm.den r' blank)), .F⟩,
        0, k5, rel_F (app (List.replicate (u + 1) false) (Calm.den x n.tl)) (Calm.den r' blank), ?_, ?_⟩
      · exact ⟨by simp, by simp, by simp⟩
      · simp only [steps_zero, Node.cfg, Calm.den_push, Calm.den, app_cons, app_nil]; rfl
    · cases h
  · cases h

theorem step_follows {p : H164391.St} {n m : Node} (hn : Follows p n) (h : step n = some m) : Follows p m := by
  unfold step at h
  split at h
  · next m' hm =>
    cases h
    obtain ⟨T, c, d, M, h1, h2, h3, h4⟩ := hn
    obtain ⟨t, ht⟩ := Calm.Fast.step_sound hm
    exact ⟨T, c, d, M + t, h1, h2, h3, steps_seq _ h4 ht⟩
  · refine hop_follows ?_ h
    obtain ⟨T, c, d, M, h1, h2, h3, h4⟩ := hn
    exact ⟨T, c, d, M, h1, h2, h3, by rw [Calm.Fast.fix_cfg]; exact h4⟩

/-- **Every node of a run of the engine belongs to the run of table W.** -/
theorem run_follows {p : H164391.St} : ∀ (k : Nat) {n m : Node}, Follows p n → run k n = some m → Follows p m
  | 0, n, m, hn, h => by cases h; exact hn
  | k + 1, n, m, hn, h => by
    unfold run at h
    split at h
    · cases h
    · next n' e => exact run_follows k (step_follows hn e) h

/-! ## How far -/

theorem step_far {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) {c c' : Cfg Q} (h : TM.step δ c = some c') {i : Nat}
    (hi : 1 ≤ i) (h1 : c'.l i = true) : ∃ j, i ≤ j + 1 ∧ c.l j = true := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  unfold TM.step at h
  split at h
  · cases h
  · cases h; exact ⟨i, by omega, h1⟩
  · cases h; exact ⟨i + 2, by omega, h1⟩

theorem steps_far {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) : ∀ (k : Nat) {c c' : Cfg Q},
    steps δ k c = some c' → ∀ {i : Nat}, k ≤ i → c'.l i = true → ∃ j, i ≤ j + k ∧ c.l j = true
  | 0, c, c', h, i, _, h1 => by cases h; exact ⟨i, by omega, h1⟩
  | k + 1, c, c', h, i, hi, h1 => by
    cases hs : TM.step δ c with
    | none => simp [steps, hs] at h
    | some d =>
      rw [steps_succ_of_step _ _ hs] at h
      obtain ⟨j, hj, h2⟩ := steps_far δ k h (by omega) h1
      obtain ⟨j', hj', h3⟩ := step_far δ hs (by omega) h2
      exact ⟨j', by omega, h3⟩

theorem rel_far {c d : Cfg H164391.St} (h : Rel c d) {i : Nat} (hi : 3 ≤ i) (h1 : d.l i = true) :
    ∃ j, i ≤ j + 1 ∧ c.l j = true := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
  obtain ⟨P, hP, L, R, rfl, rfl⟩ := h
  simp only [positions, List.mem_cons, List.not_mem_nil, or_false] at hP
  repeat' rcases hP with hP | hP
  all_goals first
    | exact ⟨i + 3, by omega, h1⟩
    | exact ⟨i + 2, by omega, h1⟩

/-- The test that is evaluated: `k` rules from the node `s` reach a node with a 1 at least `N + 8` cells to the left. -/
def far (k N : Nat) (s : Node) : Bool :=
  match run k s with
  | none => false
  | some n => decide (Calm.Far.deep n.K ≠ 0 ∧ N + 8 ≤ Calm.Far.sizeX n.X + Calm.Far.sizeA n.A + Calm.Far.deep n.K)

theorem long_of_far {p : H164391.St} {s : Node} (hs : Follows p s) {k N : Nat} (h : far k N s = true) :
    ∃ c, steps transW N (blankCfg p) = some c := by
  unfold far at h
  split at h
  · cases h
  · next n e =>
    obtain ⟨h0, hN⟩ := of_decide_eq_true h
    obtain ⟨T, c, d, M, h1, h2, _, h4⟩ := run_follows k hs e
    have h5 := (Calm.Far.deep_spec n.K).resolve_left h0
    have h6 : n.cfg.l (Calm.Far.sizeX n.X + (Calm.Far.sizeA n.A + (Calm.Far.deep n.K - 1))) = true := by
      show Calm.den n.X n.tl _ = true
      rw [Calm.Far.den_sizeX]
      show Calm.Fast.fen n.A _ _ = true
      rw [Calm.Far.fen_sizeA, h5]
    obtain ⟨T', c', y, k', g1, g2, g3, g4⟩ := walk M h2 h4
    have hk : k' ≤ 3 := by rcases g4 with g | ⟨m, g, g', _⟩ | ⟨g, _⟩ <;> omega
    obtain ⟨j, hj, h7⟩ := steps_far _ k' g3 (by omega) h6
    obtain ⟨j', hj', h8⟩ := rel_far g2 (i := j) (by omega) h7
    have h9 := steps_seq transW h1 g1
    have := Calm.Far.lt_of_one transW h9 h8
    rw [show T + T' = N + (T + T' - N) by omega] at h9
    exact steps_le transW h9

/-! ## The three starts -/

/-- Drop the last zeros. -/
def trim : List Bool → List Bool
  | [] => []
  | b :: w => if b = false ∧ trim w = [] then [] else b :: trim w

theorem app_trim (w : List Bool) : app (trim w) blank = app w blank := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    unfold trim
    split
    · next h => rw [app_cons, ← ih, h.1, h.2]; exact cons_false_blank.symm
    · rw [app_cons, app_cons, ih]

/-- The node for a window of the tape of the stopped table. -/
def nodeOf (w : Sync.Win Calm.St) : Node := ⟨Calm.push (.bits (trim w.l)) [], [], [], Calm.push (.bits (trim w.r)) [], w.st⟩

theorem follows_start {p : H164391.St} {q : Calm.St} {n m a b : Nat} {s : Node}
    (h : Start p (plain q) n m) (hs : (match Sync.wrun Calm.trans m ⟨List.replicate a false, List.replicate b false, q⟩ with
      | .ok w => decide (nodeOf w = s ∧ w.st ≠ .D' ∧ w.st ≠ .F' ∧ w.st ≠ .A') | _ => false) = true) : Follows p s := by
  split at hs
  case h_2 => cases hs
  next w hw =>
  obtain ⟨rfl, hf⟩ := of_decide_eq_true hs
  obtain ⟨c, d, h1, h2, h3⟩ := h
  have h4 := Sync.wrun_ok Calm.trans m hw blank blank
  rw [show Sync.emb ⟨List.replicate a false, List.replicate b false, q⟩ blank blank = blankCfg q by
    simp [Sync.emb, app_blank, blankCfg]] at h4
  have h5 : steps transH m (blankCfg (plain q)) = some (rc (Sync.emb w blank blank)) := steps_plain m h4
  rw [h2] at h5
  cases h5
  refine ⟨n, c, _, 0, h1, h3, hf, ?_⟩
  simp only [steps_zero, Node.cfg, nodeOf, Node.tl, Calm.den_push, Calm.den, Calm.Fast.fen, app_trim]; rfl

/-- The start of the first machine of pair I. -/
def startI : Node := nodeOf ⟨[], [true, false, true, true, false, true], .A⟩
/-- The start of the first machine of pair J. -/
def startJ : Node := nodeOf ⟨[], [false, false, true, true, false, true, true], .A⟩
/-- The start of the first machine of pair K. -/
def startK : Node := nodeOf ⟨[false, true, true], [true, false, true, true], .F⟩

theorem followsI : Follows .A startI :=
  follows_start (q := .A) (a := 12) (b := 13) PairI.start (by decide)
theorem followsJ : Follows .B startJ :=
  follows_start (q := .B) (a := 12) (b := 13) PairJ.start (by decide)
theorem followsK : Follows .C startK :=
  follows_start (q := .D) (a := 13) (b := 12) PairK.start (by decide)

end Partner

#print axioms Partner.long_of_far
