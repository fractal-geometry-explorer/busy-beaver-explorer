import FarD
import VanishData

/-!
# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---: a used-up gate between two long ones vanishes

Three gates stand one behind the other: A with `n` words, one with a single word, B with `m` words.  The marker comes to A.
If `n` and A's flag together are odd, the middle gate gives off its last word, and four or eight visits later A and B are
one gate (`vanish_sound`), whose marker stands or waits behind it as after any crossing.  `vanish` says how long this gate
is and what the part behind B gets.  (If they are even, the middle gate stays; see `py/short_gate.py`.)

The visits are walks of `Walk.lean`, checked for all lengths at once.
-/

namespace H104920.Vanish

open TM
open TM.RT (LF ev SSide sden same same_ok)

theorem sweeps_ok : ∀ s ∈ sweeps, s.ok trans = true := by decide +kernel
theorem pieces_ok : ∀ p ∈ pieces, p.ok sweeps = true := by decide +kernel
theorem loops_ok : ∀ l ∈ loops, l.piece.ok sweeps = true := by decide +kernel
theorem entries_ok : ∀ e ∈ entries, e.ok sweeps = true := by decide +kernel
theorem exits_ok : ∀ e ∈ exits, e.ok sweeps = true := by decide +kernel
theorem stills_ok : ∀ e ∈ stills, e.still sweeps = true := by decide +kernel

/-! ## Walks between tapes written in a readable way -/

/-- Runs that start with a word 0010, as gates do. -/
def words (n : LF) (cells : List Bool) : SSide := [(w, [1]), (w, n), (cells, [1])]

/-- Is the walk good, and does it lead from `S` to `D`? -/
def Walk.joins (W : Walk) (S D : SSide) : Bool :=
  W.ok entries exits pieces loops &&
  match entries[W.i]?, exits[W.j]? with
  | some e, some o => same false 100000 [] (put W.Xs e.src) [] S && same false 100000 [false] (put W.Ys o.dst) [] D
  | _, _ => false

theorem Walk.joins_vis {W : Walk} {S D : SSide} (h : Walk.joins W S D = true) (x : List Nat) {U U' : Tape} {m : Nat} (hU : ZZ U)
    (hr : Run (groupOps x W.gs) U U' m) (h1 : ZZ (sden x U S)) (h2 : ZZ (sden x U' D)) : Vis m (sden x U S) (sden x U' D) := by
  simp only [Walk.joins, Bool.and_eq_true] at h
  obtain ⟨h, h'⟩ := h
  split at h'
  · next e o hi hj =>
    simp only [Bool.and_eq_true] at h'
    have e1 := same_ok x (Z := U) (cl := false) (fun h => by cases h) _ _ _ _ _ h'.1
    have e2 := same_ok x (Z := U') (cl := false) (fun h => by cases h) _ _ _ _ _ h'.2
    rw [app_nil, app_nil, sden_put] at e1
    rw [app_nil, sden_put] at e2
    have s1 : W.src entries x U = sden x U S := by unfold Walk.src; rw [hi]; exact e1
    have s2 : W.dst exits x U' = sden x U' D := by unfold Walk.dst; rw [hj]; exact e2
    have := Walk.vis sweeps_ok entries_ok exits_ok pieces_ok loops_ok h x hU hr (s1 ▸ h1) (s2 ▸ h2)
    rwa [s1, s2] at this
  · cases h'

/-- A visit that does not reach the rest, between readable tapes. -/
def quiet (i : Nat) (a b : List Bool) : Bool :=
  match stills[i]? with
  | some e => same false 100000 [] (put [[0, 1]] e.src) [] ([(w, [1]), (w, [1, 1]), (a, [1])]) &&
      same false 100000 [false] (put [[0, 1]] e.dst) [] ([(w, [1]), (w, [1, 1]), (b, [1])])
  | none => false

theorem quiet_vis {i : Nat} {a b : List Bool} (h : quiet i a b = true) {N : Nat} (hN : 2 ≤ N) {U : Tape} (hU : ZZ U) :
    Vis 0 (rep N w (app a U)) (rep N w (app b U)) := by
  obtain ⟨c, rfl⟩ : ∃ c, N = 1 + (1 + c) := ⟨N - 2, by omega⟩
  unfold quiet at h
  split at h
  · next e hi =>
    simp only [Bool.and_eq_true] at h
    have e1 := same_ok [c] (Z := U) (cl := false) (fun h => by cases h) _ _ _ _ _ h.1
    have e2 := same_ok [c] (Z := U) (cl := false) (fun h => by cases h) _ _ _ _ _ h.2
    rw [app_nil, app_nil, sden_put] at e1
    rw [app_nil, sden_put] at e2
    have r : ∀ z : List Bool, sden [c] U [(w, [1]), (w, [1, 1]), (z, [1])] = rep (1 + (1 + c)) w (app z U) := by
      intro z
      rw [rep_add]
      simp
    have k := Exit.vis sweeps_ok (stills_ok e (List.mem_of_getElem? hi)) (List.map (ev [c]) [[0, 1]]) hU
    change app [false] _ = _ at e2
    rw [r] at e1 e2
    rw [e1] at k
    change _ → ZZ (app [false] _) → Vis 0 _ (app [false] _) at k
    rw [e2, rep_add 1 (1 + c), rep_add 1 (1 + c)] at k
    rw [rep_add 1 (1 + c) w (app a U)]
    have z : ∀ z : List Bool, ZZ (rep 1 w (rep (1 + c) w (app z U))) := fun z => ⟨_, rfl⟩
    rw [rep_add 1 (1 + c) w (app b U)]
    exact k (z a) (z b)
  · cases h

theorem sden_words (x : List Nat) (n : LF) (cells : List Bool) (U : Tape) :
    sden x U (words n cells) = rep (1 + ev x n) w (app cells U) := by
  rw [rep_add]; simp [words]

/-! ## The marker over A -/

/-- What stands between A and the rest when the short gate is used up: without the marker, or with it. -/
def gone : Bool → List Bool
  | false => [false, false, false, false, false, false, true, false]
  | true => [false, false, false, false, true, false, true, false]

/-- For `n % 4`, A's flag and the short gate's flag: the walk, the visits to the rest less `n / 4 - 2`, and `gone`. -/
def crossOf : Nat → Bool → Bool → Option (Walk × Nat × Bool)
  | 0, true, false => some (cross010, 2, false)
  | 0, true, true => some (cross011, 2, true)
  | 1, false, false => some (cross100, 3, true)
  | 1, false, true => some (cross101, 2, false)
  | 2, true, false => some (cross210, 3, true)
  | 2, true, true => some (cross211, 2, false)
  | 3, false, false => some (cross300, 3, false)
  | 3, false, true => some (cross301, 3, true)
  | _, _, _ => none

def crossS (r : Nat) (f g : Bool) : SSide :=
  [([false, false, true, false, true, false], [1]), (w, [1]), (w, [7 + r, 4]),
    ([false, f, false, true, false, false, g, false, true, false], [1])]

def crossOk (r : Nat) (f g : Bool) : Bool :=
  match crossOf r f g with
  | some (W, k, c) => Walk.joins W (crossS r f g) (words [9 + r, 4] (gone c)) && W.gs == [(0, [k, 1, 0])]
  | none => (r + f.toNat) % 2 == 0

theorem crossOf_ok : ∀ r < 4, ∀ f g, crossOk r f g = true := by
  decide +kernel

theorem cross_vis {n k : Nat} {f g c : Bool} {W : Walk} (hn : 8 ≤ n) (h : crossOf (n % 4) f g = some (W, k, c)) {U U' : Tape}
    {m : Nat} (hU : ZZ U) (hr : Viss (n / 4 - 2 + k) U U' m) :
    Vis m (Joint.mark.put (gT n f .none (gT 1 g .none (app w U)))) (rep (n + 2) w (app (gone c) U')) := by
  have h1 := crossOf_ok (n % 4) (Nat.mod_lt _ (by omega)) f g
  simp only [crossOk, h, Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨h1, hg⟩ := h1
  have e : n = 1 + (4 * (n / 4 - 2) + 7 + n % 4) := by omega
  generalize n % 4 = r at *
  generalize n / 4 - 2 = q at *
  subst e
  have hr' : Run (groupOps [q] W.gs) U U' m := by
    rw [hg]
    refine ⟨U', m, 0, ⟨U, U', 0, m, hU, ⟨rfl, rfl⟩, ?_, rfl, by omega⟩, ⟨rfl, rfl⟩, rfl⟩
    rwa [show ev [q] [k, 1, 0] = q + k by simp; omega]
  have hv := Walk.joins_vis h1 [q] hU hr' ⟨_, rfl⟩ ⟨_, rfl⟩
  rw [sden_words] at hv
  have e1 : sden [q] U (crossS r f g) =
      Joint.mark.put (gT (1 + (4 * q + 7 + r)) f .none (gT 1 g .none (app w U))) := by
    rw [gT, rep_add, show 4 * q + 7 + r = 7 + r + q * 4 by omega]
    simp [crossS, Nat.mul_comm q 4]
    rfl
  rw [e1, show 1 + ev [q] [9 + r, 4] = 1 + (4 * q + 7 + r) + 2 by simp; omega] at hv
  exact hv

/-! ## The visit that joins A and B -/

/-- The cells left of B, less B's first cell. -/
def seam : Joint → List Bool
  | .none => [true]
  | _ => [false, false, true]

/-- The part behind B, when its first word is lent. -/
def lent : Joint → Tape → Tape
  | .mark, U => U
  | _, U => app w U

/-- For what stands behind B, B's flag and `m % 2`: the walk, the words won less one, and if the frontier waits behind the
new gate. -/
def joinOf : Joint → Bool → Nat → Option (Walk × Nat × Bool)
  | .none, false, 0 => some (joinA00, 2, true)
  | .none, false, 1 => some (joinA01, 0, false)
  | .none, true, 0 => some (joinA10, 1, true)
  | .none, true, 1 => some (joinA11, 1, false)
  | .mark, true, 0 => some (joinM0, 1, false)
  | .mark, true, 1 => some (joinM1, 2, true)
  | .wait0, false, 0 => some (joinW0, 2, true)
  | .wait0, false, 1 => some (joinW1, 1, false)
  | _, _, _ => none

/-- The cells behind B's words, up to the rest. -/
def behind (j : Joint) (b : Bool) : List Bool :=
  [false, b] ++ match j with
    | .none => [false, true, false]
    | .mark => [false, true, false, true, false]
    | _ => [false, false, false, true, false]

def joinS (j : Joint) (b : Bool) (e : Nat) : SSide :=
  [(w, [1]), (w, [0, 1]), (seam j ++ [false, true, false], [1]), (w, [7 + e, 0, 2]), (behind j b, [1])]

/-- The joint behind the new gate; its flag is 1 if this is the marker. -/
def after (c : Bool) : Joint := if c then .wait0 else .mark

def afterCells : Bool → List Bool
  | true => [false, false, false]
  | false => [false, true, false, true, false, true, false]

def joinOk (j : Joint) (b : Bool) (e : Nat) : Bool :=
  match joinOf j b e with
  | some (W, k, c) => Walk.joins W (joinS j b e) (words [7 + e + k, 1, 2] (afterCells c))
  | none => true

theorem joinOf_ok : ∀ j ∈ [Joint.none, .mark, .wait0, .wait1, .wait2], ∀ b, ∀ e < 2, joinOk j b e = true := by
  decide +kernel

theorem join_vis {N m k : Nat} {b c : Bool} {j : Joint} {W : Walk} (hN : 1 ≤ N) (hm : 8 ≤ m)
    (h : joinOf j b (m % 2) = some (W, k, c)) {U U' : Tape} {M : Nat} (hU : ZZ U) (hU' : ZZ U')
    (hr : Run (groupOps [N - 1, m / 2 - 4] W.gs) U U' M) :
    Vis M (rep N w (app (seam j) (tail (gT m b j (lent j U))))) (gT (N + m - 1 + k) (!c) (after c) U') := by
  have h1 := joinOf_ok j (by cases j <;> simp) b (m % 2) (Nat.mod_lt _ (by omega))
  simp only [joinOk, h] at h1
  have h2 : m % 2 < 2 := Nat.mod_lt _ (by omega)
  have e : m = 1 + (7 + m % 2 + (m / 2 - 4) * 2) := by omega
  generalize m % 2 = r at *
  generalize m / 2 - 4 = d at *
  subst e
  obtain ⟨n, rfl⟩ : ∃ n, N = 1 + n := ⟨N - 1, by omega⟩
  rw [show 1 + n - 1 = n by omega] at hr
  have hv := Walk.joins_vis h1 [n, d] hU hr ⟨_, rfl⟩ ⟨_, rfl⟩
  rw [sden_words] at hv
  have e1 : sden [n, d] U (joinS j b r) =
      rep (1 + n) w (app (seam j) (tail (gT (1 + (7 + r + d * 2)) b j (lent j U)))) := by
    rw [gT, rep_add 1 n, rep_add 1 (7 + r + d * 2)]
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    all_goals cases j <;> cases b <;> first | cases h; done | (simp [joinS, seam, behind, lent, Nat.mul_comm d 2]; rfl)
  have e2 : ∀ q, rep q w (app (afterCells c) U') = gT q (!c) (after c) U' := by
    intro q
    obtain ⟨X, rfl⟩ := hU'
    cases c <;> rfl
  rw [e1, e2, show 1 + ev [n, d] [7 + r + k, 1, 2] = 1 + n + (1 + (7 + r + d * 2)) - 1 + k by simp; omega] at hv
  exact hv

/-! ## The visits between, and all together -/

theorem last_ok : Walk.joins empty5 (words [0, 1] [false, false, true, true, true, true, true, false]) (words [1, 1] [true, false, true, false]) ∧
    empty5.gs = [(0, [1])] ∧
    Walk.joins wait1 (words [0, 1] [false, false, true, true, true, false, true, false]) (words [0, 1] [false, false, true, false, true, false]) ∧
    wait1.gs = [(0, []), (1, [])] := by
  decide +kernel

theorem quiets_ok : quiet 0 (gone false) [false, false, true, true, false, false, true, false] ∧
    quiet 1 [false, false, true, true, false, false, true, false] [false, false, false, true, true, false, true, false] ∧
    quiet 2 [false, false, false, true, true, false, true, false] [false, true, false, false, true, true, true, false] ∧
    quiet 3 [false, true, false, false, true, true, true, false] [false, false, false, false, true, true, true, false] ∧
    quiet 4 [false, false, false, false, true, true, true, false] [false, false, true, true, true, true, true, false] ∧
    quiet 5 (gone true) [false, false, true, true, true, false, true, false] := by
  decide +kernel

/-- What the gate B gets, less its first word, after `t` visits: one more visit, or the marker, after which its next word is
lent. -/
def toB (t : Nat) : Bool → List Op
  | false => [.block 0 0 (t + 1) 0]
  | true => [.block 0 0 t 0, .block 0 0 0 0, .mark, .block 0 1 0 0]

/-- The visits between the first and the last. -/
theorem middle_vis {N t : Nat} (hN : 2 ≤ N) {U Z U' : Tape} {m₁ m₂ : Nat} (hU : ZZ U) : ∀ {c : Bool},
    Viss t U Z m₁ → (match c with | false => Vis m₂ Z U' | true => Run (groupOps [N - 1] wait1.gs) Z U' m₂) →
    Viss (cond c 2 6) (rep N w (app (gone c) Z)) (rep (cond c N (N + 1)) w (app (seam (cond c .wait0 .none)) (tail (app w U')))) m₂
  | false, h, h' => by
    obtain ⟨q0, q1, q2, q3, q4, _⟩ := quiets_ok
    have hZ := h.zz hU
    obtain ⟨n, rfl⟩ : ∃ n, N = 1 + n := ⟨N - 1, by omega⟩
    have hv := Walk.joins_vis last_ok.1 [n] hZ (U' := U') (m := m₂)
      (by rw [last_ok.2.1]; exact ⟨U', m₂, 0, ⟨Z, U', 0, m₂, hZ, ⟨rfl, rfl⟩, Viss.one h', rfl, by omega⟩, ⟨rfl, rfl⟩, rfl⟩)
      ⟨_, rfl⟩ ⟨_, rfl⟩
    rw [sden_words, sden_words, show 1 + ev [n] [1, 1] = 1 + n + 1 by simp; omega, show ev [n] [0, 1] = n by simp] at hv
    have := (Viss.one (quiet_vis q0 hN hZ)).append ((Viss.one (quiet_vis q1 hN hZ)).append ((Viss.one (quiet_vis q2 hN hZ)).append
      ((Viss.one (quiet_vis q3 hN hZ)).append ((Viss.one (quiet_vis q4 hN hZ)).append (Viss.one hv)))))
    simpa [seam] using this
  | true, h, h' => by
    have hZ := h.zz hU
    obtain ⟨n, rfl⟩ : ∃ n, N = 1 + n := ⟨N - 1, by omega⟩
    have hv := Walk.joins_vis last_ok.2.2.1 [n] hZ (by simpa using h') ⟨_, rfl⟩ ⟨_, rfl⟩
    rw [sden_words, sden_words, show ev [n] [0, 1] = n by simp] at hv
    simpa [seam] using (Viss.one (quiet_vis quiets_ok.2.2.2.2.2 hN hZ)).append (Viss.one hv)

/-- The marker comes to a gate of `n` words with the flag `f`, behind which stand a gate of one word with the flag `g` and one
of `m` words with the flag `b`.  If the short gate vanishes: the visits until then, the long gate that is left, and the
operations for the part behind. -/
def vanish (n : Nat) (f g : Bool) (m : Nat) (b : Bool) : Option (Nat × GState × List Op) :=
  match crossOf (n % 4) f g with
  | none => none
  | some (_, k, c) =>
    match gateRunS (toB (n / 4 - 2 + k) c) ⟨m - 1, b, .none⟩ [] with
    | none => none
    | some (s, acc) =>
      if 8 ≤ n ∧ 2 ≤ m ∧ 7 ≤ s.n ∧ seam s.j = seam (cond c .wait0 .none) then
        let N := cond c (n + 2) (n + 3)
        match joinOf s.j s.f ((s.n + 1) % 2) with
        | none => none
        | some (W, k', c') =>
          some (cond c 4 8, ⟨N + (s.n + 1) - 1 + k', !c', after c'⟩, acc.reverse ++ ((if s.j = .mark then [] else [.block 0 1 0 0]) ++
            groupOps [N - 1, (s.n + 1) / 2 - 4] W.gs))
      else none

theorem vanish_sound {n m T : Nat} {f g b : Bool} {s : GState} {os : List Op} (h : vanish n f g m b = some (T, s, os))
    {Y Y' : Tape} {M : Nat} (hY : ZZ Y) (hr : Run os Y Y' M) :
    Viss T (Joint.mark.put (gT n f .none (gT 1 g .none (gT m b .none Y)))) (s.tape Y') M := by
  unfold vanish at h
  split at h
  · cases h
  next W₁ k c hc =>
  split at h
  · cases h
  next s₁ acc hs =>
  split at h
  case isFalse => cases h
  next hn =>
  obtain ⟨hn, hm, h7, hseam⟩ := hn
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  dsimp only at h
  split at h
  · cases h
  next W k' c' hj =>
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  -- the part behind B
  obtain ⟨Y₁, M₁, _, r1, r2, rfl⟩ := run_split _ _ hr
  obtain ⟨U, M₂, M₃, r5, r3, rfl⟩ := run_split _ _ r2
  have hY1 := r1.zz hY
  have hU := r5.zz hY1
  have e1 : Y₁ = lent s₁.j U ∧ M₂ = 0 := by
    split at r5
    · next e => rw [e]; exact ⟨r5.1.symm, r5.2⟩
    · next e =>
      obtain ⟨Z, Z', _, _, _, ⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := r5.one
      have : lent s₁.j U = app w U := by cases hq : s₁.j <;> first | rfl | exact absurd hq e
      rw [this, h5, h3, h6, h2, h4]
      exact ⟨h1.symm, rfl⟩
  obtain ⟨rfl, rfl⟩ := e1
  -- B
  obtain ⟨Y₀, p₁, p₂, ⟨rfl, rfl⟩, r4, rfl⟩ := gateRunS_sound _ hs hY (run_of_reverse _ r1)
  have hB : ZZ (gT m b .none Y₀) := gT_zz (by omega) _ _ _
  rw [show m + 1 - 1 = m by omega] at r4
  obtain ⟨V, a₁, a₂, v1, v2, rfl⟩ : ∃ V a₁ a₂, Viss (n / 4 - 2 + k) (gT m b .none Y₀) V a₁ ∧
      (match c with
        | false => Vis a₂ V (s₁.tape (lent s₁.j U))
        | true => Run (groupOps [n + 2 - 1] wait1.gs) V (s₁.tape (lent s₁.j U)) a₂) ∧ p₂ = a₁ + a₂ := by
    cases c with
    | false =>
      obtain ⟨V, a₁, a₂, v1, ⟨_, _, _, v2, ⟨rfl, rfl⟩, rfl⟩, e⟩ := (run_visits r4).split
      exact ⟨V, a₁, _, v1, v2, e⟩
    | true =>
      obtain ⟨V, a₁, a₂, v1, v2, e⟩ := run_split [_] _ r4
      exact ⟨V, a₁, a₂, run_visits v1, by rw [last_ok.2.2.2]; exact v2, e⟩
  have h1 := Viss.one (cross_vis (f := f) (g := g) hn hc hB v1)
  have h2 := middle_vis (N := n + 2) (by omega) hB v1 v2
  have h3 := Viss.one (join_vis (N := cond c (n + 2) (n + 3)) (by cases c <;> simp) (by omega) hj hU (r3.zz hU) r3)
  rw [hseam] at h3
  have := h1.append (h2.append h3)
  cases c <;> (simp [Nat.add_assoc] at this ⊢; exact this)

end H104920.Vanish
