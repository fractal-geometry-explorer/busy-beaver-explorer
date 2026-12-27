import Program17826

/-! # Rounds that skip the lane

Machine: 1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF.  A *lane* is a stretch made of `L` and `I L`.  The defect always crosses it, and
the round only moves its digits one word on (`Lane.lean`).  So a round need not read the lane: it is enough to know how many
visits come out of it, and that number has a short form, `2 ^ A - C`, where only `A` changes, by one, from round to round.

* `St`: the tape as `L^m`, a lane `u`, and the rest `r` in blocks, with the numbers `A` and `C` of the lane.
* `step`: a round, which runs `Program17826.run` on `r` alone.  Before it the lane gives words back to `r` if `r` starts with `O`;
  after it the lane takes the lane words at the start of `r`.
* `step_sound`: it is a round.  `far`: many rounds.
-/

namespace P17826

open Z36869 (T enc)
open P36869 (B dig digs fl flat back pop pop_some)

/-- A piece of a lane: `k` doublers, or `I L`. -/
inductive E | L (k : Nat) | IL

/-- `L^m` and the lane `u` (last piece first). -/
def pre (m : Nat) : List E → List T
  | [] => List.replicate m .L
  | .L k :: u => pre m u ++ List.replicate k .L
  | .IL :: u => pre m u ++ [.I, .L]

/-- What a round makes of them. -/
def hat (m : Nat) : List E → List T
  | [] => List.replicate m .L
  | .L k :: u => hat m u ++ List.replicate k .L
  | .IL :: u => hat m u ++ [.L, .I]

/-- The number of visits behind them, if one comes in front. -/
def num (m : Nat) : List E → Nat
  | [] => 2 ^ m
  | .L k :: u => num m u * 2 ^ k
  | .IL :: u => num m u - 2

/-- `num m u = 2 ^ (m + ex u) - co u`. -/
def ex : List E → Nat
  | [] => 0
  | .L k :: u => ex u + k
  | .IL :: u => ex u

def co : List E → Nat
  | [] => 0
  | .L k :: u => co u <<< k
  | .IL :: u => co u + 2

theorem num_eq (m) : ∀ u, num m u = 2 ^ (m + ex u) - co u
  | [] => by simp [num, ex, co]
  | .L k :: u => by
    rw [num, ex, co, num_eq m u, Nat.shiftLeft_eq, Nat.sub_mul, ← Nat.pow_add, Nat.add_assoc]
  | .IL :: u => by rw [num, ex, co, num_eq m u]; omega

theorem hat_L (m) : ∀ u, hat m u ++ [T.L] = pre (m + 1) u
  | [] => by simp [hat, pre, List.replicate_succ']
  | .L k :: u => by
    rw [hat, pre, ← hat_L m u, List.append_assoc, List.append_assoc]
    congr 1; rw [← List.replicate_succ', List.replicate_succ]; rfl
  | .IL :: u => by rw [hat, pre, ← hat_L m u]; simp

theorem Vs.xIL {n c r q} (h : Vs n c (.x :: r) q) :
    ∃ d, c ≤ d ∧ Vs (n + 2) d (.x :: .I :: .L :: r) (.L :: .I :: q) := by
  have h1 : Vs ((2 * n + 1) / 2) c (.x :: r) q := by rwa [show (2 * n + 1) / 2 = n by omega]
  obtain ⟨d, l, g⟩ := Vs.d h1
  rw [show (2 * n + 1) % 2 = 1 by omega] at g
  have g2 : Vs (2 * n + 1 + 1) (1 + d) (.x :: .O :: r) (.I :: q) := .succ (.xO r) g
  obtain ⟨a, d1, d2, h1, g1, e⟩ := Vs.inv (Vs.succ (.oL r) g2)
  exact ⟨d1 + d2, by omega, .succ (.xI h1) (Vs.L (n + 1) g1)⟩

theorem cross (m) : ∀ u {c r q}, 1 ≤ num m u → Vs (num m u) c (.x :: r) q →
    ∃ d, c ≤ d ∧ Vs 1 d (.x :: (pre m u ++ r)) (hat m u ++ q)
  | [], c, r, q, _, h => ⟨c, Nat.le_refl _, Vs.xLk m (Nat.le_refl _) (by rwa [Nat.one_mul])⟩
  | .L k :: u, c, r, q, hn, h => by
    have hp : 1 ≤ num m u := by
      rcases Nat.eq_zero_or_pos (num m u) with e | e
      · rw [num, e] at hn; omega
      · exact e
    obtain ⟨d, l, g⟩ := cross m u hp (Vs.xLk k hp h)
    exact ⟨d, l, by rw [pre, hat, List.append_assoc, List.append_assoc]; exact g⟩
  | .IL :: u, c, r, q, hn, h => by
    rw [num] at hn h
    obtain ⟨d, l, g⟩ := Vs.xIL h
    rw [show num m u - 2 + 2 = num m u by omega] at g
    obtain ⟨d', l', g⟩ := cross m u (by omega) g
    exact ⟨d', by omega, by rw [pre, hat, List.append_assoc, List.append_assoc]; exact g⟩

/-- A tape `L^m u r`, with the numbers `A` and `C` of the lane `u`. -/
structure St where
  m : Nat
  u : List E
  A : Nat
  C : Nat
  r : List B

def St.tape (s : St) : List T := pre s.m s.u ++ flat s.r

def St.Ok (s : St) : Prop := s.A = s.m + ex s.u ∧ s.C = co s.u

/-- The lane gives words back until `r` starts with `L` or `I`. -/
def give (m : Nat) : List E → Nat → Nat → List B → St
  | [], A, C, r => ⟨m, [], A, C, r⟩
  | .L k :: u, A, C, r => match pop r with
    | some (.L, _) | some (.I, _) => ⟨m, .L k :: u, A, C, r⟩
    | _ => give m u (A - k) (C >>> k) (.L k :: r)
  | .IL :: u, A, C, r => match pop r with
    | some (.L, _) | some (.I, _) => ⟨m, .IL :: u, A, C, r⟩
    | _ => give m u A (C - 2) (.D 1 1 :: .L 1 :: r)

theorem give_ok (m) : ∀ u {A C r}, A = m + ex u → C = co u →
    (give m u A C r).Ok ∧ (give m u A C r).tape = pre m u ++ flat r ∧ (give m u A C r).m = m
  | [], _, _, _, h1, h2 => ⟨⟨h1, h2⟩, rfl, rfl⟩
  | .L k :: u, A, C, r, h1, h2 => by
    unfold give
    split
    · exact ⟨⟨h1, h2⟩, rfl, rfl⟩
    · exact ⟨⟨h1, h2⟩, rfl, rfl⟩
    · obtain ⟨a, b, c⟩ := give_ok m u (A := A - k) (C := C >>> k) (r := .L k :: r) (by rw [ex] at h1; omega)
        (by rw [h2, co, Nat.shiftLeft_shiftRight])
      exact ⟨a, by rw [b, pre, List.append_assoc]; rfl, c⟩
  | .IL :: u, A, C, r, h1, h2 => by
    unfold give
    split
    · exact ⟨⟨h1, h2⟩, rfl, rfl⟩
    · exact ⟨⟨h1, h2⟩, rfl, rfl⟩
    · obtain ⟨a, b, c⟩ := give_ok m u (A := A) (C := C - 2) (r := .D 1 1 :: .L 1 :: r) h1 (by rw [h2, co]; omega)
      exact ⟨a, by rw [b, pre, List.append_assoc]; rfl, c⟩

/-- The lane takes the lane words at the start of `r`. -/
def take : Nat → St → St
  | 0, s => s
  | f + 1, s => match s.r with
    | .L k :: r => take f ⟨s.m, .L k :: s.u, s.A + k, s.C <<< k, r⟩
    | r => match pop r with
      | some (.I, r) => match pop r with
        | some (.L, r) => take f ⟨s.m, .IL :: s.u, s.A, s.C + 2, r⟩
        | _ => s
      | _ => s

theorem take_ok : ∀ f {s : St}, s.Ok → (take f s).Ok ∧ (take f s).tape = s.tape
  | 0, _, h => ⟨h, rfl⟩
  | f + 1, s, ⟨h1, h2⟩ => by
    unfold take
    split
    · rename_i k r e
      obtain ⟨a, b⟩ := take_ok f (s := ⟨s.m, .L k :: s.u, s.A + k, s.C <<< k, r⟩) ⟨by simp only [ex]; omega, by simp only [co, h2]⟩
      exact ⟨a, by rw [b]; simp only [St.tape, pre, e, List.append_assoc]; rfl⟩
    · split
      · rename_i p
        split
        · rename_i r p'
          obtain ⟨a, b⟩ := take_ok f (s := ⟨s.m, .IL :: s.u, s.A, s.C + 2, r⟩) ⟨h1, by simp only [co, h2]⟩
          exact ⟨a, by rw [b]; simp only [St.tape, pre, pop_some p, pop_some p', List.append_assoc]; rfl⟩
        · exact ⟨⟨h1, h2⟩, rfl⟩
      · exact ⟨⟨h1, h2⟩, rfl⟩

/-- One round, with the largest number of visits seen. -/
def step (f : Nat) (s : St) : Option (St × Nat) :=
  let s := give s.m s.u s.A s.C s.r
  let n := 1 <<< s.A - s.C
  if n = 0 then none else match run f [] 0 .x n s.r with
    | none => none
    | some (r, c) => match pop r with
      | some (.L, r) => some (take f ⟨s.m + 1, s.u, s.A + 1, s.C, r⟩, c)
      | _ => none

theorem enc_app {a b : List T} (h : enc a = enc b) : ∀ s : List T, enc (s ++ a) = enc (s ++ b)
  | [] => h
  | _ :: s => enc_cell _ (enc_app h s)

theorem step_sound {f s s' c} (h : step f s = some (s', c)) (ho : s.Ok) :
    s'.Ok ∧ ∃ d a, c ≤ d ∧ TVc d (.x :: s.tape) a ∧ enc a = enc s'.tape := by
  obtain ⟨m, u, A, C, r⟩ := s
  unfold step at h
  obtain ⟨go, gt, gm⟩ := give_ok m u (r := r) ho.1 ho.2
  simp only at h
  rw [show (St.tape ⟨m, u, A, C, r⟩) = pre m u ++ flat r from rfl, ← gt]
  revert h go
  generalize give m u A C r = g
  intro go h
  split at h
  · cases h
  · rename_i hn
    split at h
    · cases h
    · rename_i r1 c1 e
      split at h
      · rename_i r2 p
        cases h
        obtain ⟨y, d, e1, v, l⟩ := run_sound f e
        obtain rfl : flat r1 = y := by simpa [back, flat] using e1
        have en : 1 <<< g.A - g.C = num g.m g.u := by rw [num_eq, go.1, go.2, Nat.one_shiftLeft]
        rw [en] at v hn
        obtain ⟨d', l', v⟩ := cross g.m g.u (by omega) v
        obtain ⟨a, d1, d2, h1, g1, rfl⟩ := Vs.inv v
        obtain ⟨to, tt⟩ := take_ok f (s := ⟨g.m + 1, g.u, g.A + 1, g.C, r2⟩) ⟨by simp only; rw [go.1]; omega, go.2⟩
        refine ⟨to, ?_⟩
        cases g1 with | zero he =>
        refine ⟨d1, a, by omega, h1, ?_⟩
        rw [he, tt, pop_some p]
        show enc _ = enc (pre (g.m + 1) g.u ++ flat r2)
        rw [← hat_L, List.append_assoc]; rfl
      · cases h

/-- `k` rounds; `t` is the sum of the bounds. -/
def loop (f : Nat) : Nat → St → Nat → Option (St × Nat)
  | 0, s, t => some (s, t)
  | k + 1, s, t => match step f s with
    | none => none
    | some (r, c) => loop f k r (t + c)

/-- `k` rounds from `x w` take at least `N` steps. -/
def far (f k N : Nat) (w : List B) : Bool := match loop f k ⟨0, [], 0, 0, w⟩ 0 with
  | none => false | some (_, t) => Nat.ble N t

/-- As `far_sound`, for rounds that skip the lane. -/
theorem far_sound {At : Nat → List T → Prop}
    (H : ∀ {n w a b c}, At n w → TVc c (.x :: w) a → enc a = enc b → ∃ m, n + c ≤ m ∧ At m b)
    {f k N n : Nat} {w : List B} (h0 : At n (flat w)) (h : far f k N w = true) : ∃ m r, N ≤ m ∧ At m r := by
  have go : ∀ k {s t n r t'}, s.Ok → At n s.tape → loop f k s t = some (r, t') → ∃ m, n + t' ≤ m + t ∧ At m r.tape := by
    intro k
    induction k with
    | zero => intro s t n r t' _ h0 h; cases h; exact ⟨n, Nat.le_refl _, h0⟩
    | succ k ih =>
      intro s t n r t' ho h0 h
      unfold loop at h
      split at h
      · cases h
      · rename_i a c e
        obtain ⟨ho, d, a, l, g, he⟩ := step_sound e ho
        obtain ⟨m, l', h1⟩ := H h0 g he
        obtain ⟨m', l2, h2⟩ := ih ho h1 h
        exact ⟨m', by omega, h2⟩
  unfold far at h
  split at h
  · cases h
  · rename_i r t e
    obtain ⟨m, l, h1⟩ := go k (s := ⟨0, [], 0, 0, w⟩) ⟨rfl, rfl⟩ h0 e
    exact ⟨m, _, by have := Nat.le_of_ble_eq_true h; omega, h1⟩

end P17826
