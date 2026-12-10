import ExitMap
import TM.Hybrid

/-!
# 1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD: a halts-iff with no hypothesis

`halts_iff_blank` (`ExitMap.lean`) assumes that the orbit of the extended map `step2` never meets a start of the
region beyond its table (Z_k with k ≥ exitK and n < 12k + 12).  Excluding that is as hard as the halting question:
a halt also needs k to catch up with n at a Z-event.  This file drops the assumption with the hybrid run of
`TM/Hybrid.lean`:

* at an E-event the hybrid run applies `step2`;
* where `step2` is `stuck` it runs the machine one step at a time on the configuration written out as two lists,
  and after each step it reads the configuration back as an E-event `Ev n T` (tail 1, X_k, Y_k or Z_k) if it is
  one, which puts it back on `step2`.

Results:
* `halts_iff_hybrid`: **the machine halts from blank tape iff the hybrid run from `Ev 0 .one` reaches `halt`**, with
  no hypothesis (it uses the exit table, so its axioms include the `native_decide` of `exitTab_ok`);
* `hrun_of_orbit2`, `hrun_of_orbit2_halt`: while the orbit of `step2` is not stuck, the hybrid run is that orbit
  (so the first 10^5 passes are those of `Orbit.lean`);
* `halts_iff_hybrid_kernel`: the same with the table left out (its region cases go to the fallback too), so that
  nothing in the proof is compiled: axioms propext, Classical.choice, Quot.sound only;
* `reenter_Z20`: the first stuck case the README names, Z_17 at n = 7 going to Z_20 at n = 8, is followed by the
  hybrid run back to a mapped E-event (kernel evaluation).
-/

namespace H70770

open TM

theorem app_repL (n : Nat) (w v : List Bool) (R : Tape) : app (repL n w ++ v) R = rep n w (app v R) := by
  rw [app_append, ← rep_eq_app]

/-- The cells of a tail. -/
def tailBits : Tail → List Bool
  | .one => [true]
  | .X k => [false, false, false] ++ (repL k [true, false] ++ [true])
  | .Y k => [true, true] ++ (repL k [false, true] ++ [])
  | .Z k => [false, false, false] ++ (repL k [true, false] ++ [false, false, false, true])

theorem tailBits_tape (T : Tail) : app (tailBits T) blank = tl T := by
  cases T with
  | one => rfl
  | X k => show app ([false, false, false] ++ _) blank = _; rw [Hybrid.app_append, app_repL]; rfl
  | Y k => show app ([true, true] ++ _) blank = _; rw [Hybrid.app_append, app_repL]; rfl
  | Z k => show app ([false, false, false] ++ _) blank = _; rw [Hybrid.app_append, app_repL]; rfl

/-- The E-event written out. -/
def toF (x : Tail × Nat) : FCfg St := ⟨[], repL 6 [false] ++ (repL x.2 [true, false] ++ tailBits x.1), .E⟩

theorem toF_cfg (x : Tail × Nat) : (toF x).toCfg = Ev x.2 x.1 := by
  show (⟨app [] blank, app (repL 6 [false] ++ (repL x.2 [true, false] ++ tailBits x.1)) blank, .E⟩ : Config) =
    ⟨blank, rep 6 [false] (rep x.2 [true, false] (tl x.1)), .E⟩
  rw [app_repL, app_repL, tailBits_tape]; rfl

/-- Leading copies of a two-cell word. -/
def pairs (a b : Bool) : List Bool → Nat × List Bool
  | x :: y :: r => if x = a ∧ y = b then let p := pairs a b r; (p.1 + 1, p.2) else (0, x :: y :: r)
  | r => (0, r)

/-- Read an E-event off a written-out configuration (checked afterwards by `Hybrid.verified`). -/
def decode (c : FCfg St) : Option (Tail × Nat) :=
  if c.st ≠ .E then none else
  let r := (Hybrid.trim c.r).drop 6
  let (n, t) := pairs true false r
  match t with
  | [true] => some (.one, n)
  | true :: true :: u => some (.Y (pairs false true u).1, n)
  | false :: false :: false :: u =>
    let (k, v) := pairs true false u
    if v = [true] then some (.X k, n) else some (.Z k, n)
  | _ => none

/-- `step2` as a partial map on E-events. -/
def F2 (x : Tail × Nat) : Hybrid.Res (Tail × Nat) :=
  match step2 x.1 x.2 with
  | .ev T n => .next (T, n)
  | .halt => .halt
  | .stuck => .stuck

/-- The model: `step2`, with the E-events written out and read back. -/
def model : Hybrid.Model St (Tail × Nat) where
  cfg x := Ev x.2 x.1
  F := F2
  toF := toF
  parse := Hybrid.verified toF decode

theorem F2_next {T T' : Tail} {n n' : Nat} (h : F2 (T, n) = .next (T', n')) : step2 T n = .ev T' n' := by
  unfold F2 at h
  revert h
  cases step2 T n with
  | ev T₁ n₁ => intro h; cases h; rfl
  | halt => intro h; cases h
  | stuck => intro h; cases h

theorem F2_halt {T : Tail} {n : Nat} (h : F2 (T, n) = .halt) : step2 T n = .halt := by
  unfold F2 at h
  revert h
  cases step2 T n with
  | ev T₁ n₁ => intro h; cases h
  | halt => intro _; rfl
  | stuck => intro h; cases h

theorem model_next (x x' : Tail × Nat) (h : model.F x = .next x') :
    ∃ t, 0 < t ∧ TM.steps trans t (model.cfg x) = some (model.cfg x') := by
  obtain ⟨T, n⟩ := x
  obtain ⟨T', n'⟩ := x'
  obtain ⟨m, hm, hs⟩ := step2_at (F2_next h)
  exact ⟨m, by omega, hs⟩

theorem model_halt (x : Tail × Nat) (h : model.F x = .halt) : Halts trans (model.cfg x) := by
  obtain ⟨T, n⟩ := x
  exact step2_halt (F2_halt h)

theorem model_parse (c : FCfg St) (x : Tail × Nat) (h : model.parse c = some x) : model.cfg x = c.toCfg := by
  have h' : Hybrid.verified toF decode c = some x := h
  have hc : ∀ y : Tail × Nat, (toF y).toCfg = Ev y.2 y.1 := toF_cfg
  have := Hybrid.verified_sound hc h'
  exact this

theorem model_sound : model.Sound trans := ⟨model_next, model_halt, toF_cfg, model_parse⟩

/-- The hybrid run from an E-event. -/
abbrev hrun (k : Nat) (T : Tail) (n : Nat) := Hybrid.hrun trans model k (.node (T, n))

theorem halts_iff_Ev (T : Tail) (n : Nat) : Halts trans (Ev n T) ↔ ∃ k, hrun k T n = .halt :=
  Hybrid.halts_iff model_sound (.node (T, n))

theorem halts_blank_iff_Ev : HaltsFromBlank ↔ Halts trans (Ev 0 .one) := by
  constructor
  · rintro ⟨N, d, h1, h2⟩
    by_cases hN : 18 ≤ N
    · obtain ⟨b, rfl⟩ : ∃ b, N = 18 + b := ⟨N - 18, by omega⟩
      refine ⟨b, d, ?_, h2⟩
      rw [← steps_split init_E b]
      exact h1
    · exfalso
      obtain ⟨b, hb⟩ : ∃ b, 18 = N + (b + 1) := ⟨17 - N, by omega⟩
      have := steps_halt trans h1 h2 b
      rw [← hb] at this
      have e := init_E
      unfold steps at e
      rw [this] at e
      cases e
  · intro hh
    exact halts_back init_E hh

/-- **The machine halts from blank tape iff the hybrid run from the first E-event reaches `halt`.** No hypothesis. -/
theorem halts_iff_hybrid : HaltsFromBlank ↔ ∃ k, hrun k .one 0 = .halt := by
  rw [halts_blank_iff_Ev]; exact halts_iff_Ev .one 0

/-! ## The same with no table: kernel only

`step1` is `step2` without the exit table (so the region with k < exitK also goes to the fallback).  Its hybrid run
gives a halts-iff whose proof uses no `native_decide` at all (`halts_iff_hybrid_kernel`). -/

def step1 (T : Tail) (n : Nat) : Res :=
  match next T n with
  | some (T', n', _) => .ev T' n'
  | none =>
    match T with
    | .Z k =>
      if n = 2 then .ev (.Z (k + 1)) 2
      else if k % 2 = 1 ∧ n = 12 * k + 9 then .halt
      else if k = 0 ∧ 24 ≤ n then
        (if n % 2 = 0 then .ev .one (3 * ((n - 24) / 2) + 39) else .ev (.X 0) (3 * ((n - 25) / 2) + 38))
      else .stuck
    | _ => .stuck

theorem step1_at {T : Tail} {n : Nat} {T' : Tail} {n' : Nat} (h : step1 T n = .ev T' n') :
    ∃ m, 1 ≤ m ∧ steps m (Ev n T) = some (Ev n' T') := by
  unfold step1 at h
  cases e : next T n with
  | some p =>
    obtain ⟨T₁, n₁, s⟩ := p
    rw [e] at h
    simp only [Res.ev.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨s, next_pos T n _ _ s e, next_sound T n _ _ s e⟩
  | none =>
    rw [e] at h
    simp only at h
    obtain ⟨k, rfl, _⟩ := next_none e
    simp only at h
    split at h
    · rename_i h2
      simp only [Res.ev.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst h2
      exact ⟨102, by omega, zw_zs2 k⟩
    split at h
    · cases h
    split at h
    · rename_i _ _ hz
      obtain ⟨rfl, hn⟩ := hz
      split at h
      · simp only [Res.ev.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 24 := ⟨(n - 24) / 2, by omega⟩
        have := zw_zz0 m
        refine ⟨_, ?_, by rw [show (2 * m + 24 - 24) / 2 = m by omega]; exact this⟩
        omega
      · simp only [Res.ev.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 25 := ⟨(n - 25) / 2, by omega⟩
        have := zw_zz1 m
        refine ⟨_, ?_, by rw [show (2 * m + 25 - 25) / 2 = m by omega]; exact this⟩
        omega
    · cases h

theorem step1_halt {T : Tail} {n : Nat} (h : step1 T n = .halt) : Halts trans (Ev n T) := by
  unfold step1 at h
  cases e : next T n with
  | some p => rw [e] at h; cases h
  | none =>
    rw [e] at h
    obtain ⟨k, rfl, _⟩ := next_none e
    simp only at h
    split at h
    · cases h
    split at h
    · rename_i hh; exact zregion_halt k n hh.1 hh.2
    split at h
    · split at h <;> cases h
    · cases h

def F1 (x : Tail × Nat) : Hybrid.Res (Tail × Nat) :=
  match step1 x.1 x.2 with
  | .ev T n => .next (T, n)
  | .halt => .halt
  | .stuck => .stuck

def modelK : Hybrid.Model St (Tail × Nat) where
  cfg x := Ev x.2 x.1
  F := F1
  toF := toF
  parse := Hybrid.verified toF decode

theorem modelK_sound : modelK.Sound trans := by
  refine ⟨fun x x' h => ?_, fun x h => ?_, toF_cfg, fun c x h => model_parse c x h⟩
  · obtain ⟨T, n⟩ := x
    obtain ⟨T', n'⟩ := x'
    have h1 : step1 T n = .ev T' n' := by
      have h' : F1 (T, n) = .next (T', n') := h
      unfold F1 at h'; revert h'
      cases step1 T n with
      | ev T₁ n₁ => intro h'; cases h'; rfl
      | halt => intro h'; cases h'
      | stuck => intro h'; cases h'
    obtain ⟨m, hm, hs⟩ := step1_at h1
    exact ⟨m, by omega, hs⟩
  · obtain ⟨T, n⟩ := x
    have h1 : step1 T n = .halt := by
      have h' : F1 (T, n) = .halt := h
      unfold F1 at h'; revert h'
      cases step1 T n with
      | ev T₁ n₁ => intro h'; cases h'
      | halt => intro _; rfl
      | stuck => intro h'; cases h'
    exact step1_halt h1

/-- **Kernel only: the machine halts from blank tape iff the table-free hybrid run reaches `halt`.** -/
theorem halts_iff_hybrid_kernel :
    HaltsFromBlank ↔ ∃ k, Hybrid.hrun trans modelK k (.node (.one, 0)) = .halt := by
  rw [halts_blank_iff_Ev]; exact Hybrid.halts_iff modelK_sound (.node (.one, 0))

theorem orbit_eq : ∀ k T n, Hybrid.orbit model k (T, n) =
    match orbit2 k T n with
    | .ev T' n' => .next (T', n')
    | .halt => .halt
    | .stuck => .stuck
  | 0, T, n => rfl
  | k + 1, T, n => by
    rw [Hybrid.orbit]
    have hF : model.F (T, n) = F2 (T, n) := rfl
    rw [hF]
    have e2 : orbit2 (k + 1) T n = (match step2 T n with | .ev T' n' => orbit2 k T' n' | r => r) := rfl
    rw [e2]
    unfold F2
    cases step2 T n with
    | ev T' n' => exact orbit_eq k T' n'
    | halt => rfl
    | stuck => rfl

/-- While the orbit of `step2` is not stuck, the hybrid run is that orbit. -/
theorem hrun_of_orbit2 {k : Nat} {T T' : Tail} {n n' : Nat} (h : orbit2 k T n = .ev T' n') :
    hrun k T n = .next (.node (T', n')) :=
  Hybrid.hrun_orbit k _ _ (by rw [orbit_eq, h])

theorem hrun_of_orbit2_halt {k : Nat} {T : Tail} {n : Nat} (h : orbit2 k T n = .halt) : hrun k T n = .halt :=
  Hybrid.hrun_orbit_halt k _ (by rw [orbit_eq, h])

/-- Is the hybrid state an E-event where `step2` is defined? -/
def HSmapped : Hybrid.HS St (Tail × Nat) → Bool
  | .node (T, n) => match step2 T n with | .stuck => false | _ => true
  | .raw _ => false

/-- Some hybrid state within `fuel` moves of `s` is an E-event where `step2` is defined. -/
def reenters : Nat → Hybrid.HS St (Tail × Nat) → Bool
  | 0, s => HSmapped s
  | f + 1, s => HSmapped s ||
    (match Hybrid.hstep trans model s with
     | .next s' => reenters f s'
     | .halt => false)

/-- Z_20 at n = 8 is beyond the table (`step2` is stuck there); after 8,510 machine steps the hybrid run reads the
E-event Z_16 at n = 17, where `step2` is defined again (kernel evaluation). -/
theorem reenter_Z20 : step2 (.Z 20) 8 = .stuck ∧ reenters 8510 (.raw (toF (.Z 20, 8))) = true := by
  decide +kernel

end H70770
