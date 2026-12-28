import Round

/-!
# 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE: the round program on whole groups of calls

`Round.lean` proves the laws of calls on letters, and a round program that sends each call through the word by itself.
Here the calls that reach a letter go through it together (`ev`), and a row of binary digits is one number: `k` plain
calls on it are one addition.  So a round costs about as many moves as there are letters that are not digits.

The letters at the left end stop changing (README, "100,000 rounds").  `Front pre cur` says that a round that starts
with `pre` at the left end leaves `pre` as it is and makes the calls `cur` on the rest, for every rest.  `freeze` moves
letters into `pre`, and the program keeps `cur` only, not `pre`.

Steps are counted from below: a round takes at least as many steps as there are calls in `cur`
(`no_halt_of_farRounds`).  Kernel only.
-/

namespace H147183

open TM

/-! ## Words with rows of digits -/

/-- The letters `1110` and `01110`, a row of `d` binary digits (lowest first) with the value `N`, or other cells. -/
inductive Pc where
  | D
  | o
  | num (d N : Nat)
  | cells (l : List Bool)
  deriving DecidableEq

abbrev PWord := List Pc

/-- The cells of a row of `d` digits. -/
def digs : Nat → Nat → List Bool
  | 0, _ => []
  | d + 1, N => dig (N % 2) ++ digs d (N / 2)

def Pc.bits : Pc → List Bool
  | .D => LD
  | .o => Lo
  | .num d N => digs d N
  | .cells l => l

/-- The cells of a word. -/
def bits : PWord → List Bool
  | [] => []
  | p :: w => p.bits ++ bits w

theorem bits_append : ∀ a b : PWord, bits (a ++ b) = bits a ++ bits b
  | [], _ => rfl
  | p :: a, b => by simp [bits, bits_append a b]

theorem digs_add : ∀ (d e N M : Nat), N < 2 ^ d → digs (d + e) (N + M * 2 ^ d) = digs d N ++ digs e M
  | 0, e, N, M, h => by
    have : N = 0 := by simpa using h
    simp [digs, this]
  | d + 1, e, N, M, h => by
    rw [show d + 1 + e = d + e + 1 by omega, digs, digs, List.append_assoc, ← digs_add d e (N / 2) M (by omega)]
    have h1 : N + M * 2 ^ (d + 1) = N + 2 * (M * 2 ^ d) := by rw [Nat.pow_succ]; ac_rfl
    rw [h1, show (N + 2 * (M * 2 ^ d)) % 2 = N % 2 by omega,
      show (N + 2 * (M * 2 ^ d)) / 2 = N / 2 + M * 2 ^ d by omega]

/-- A row of digits in front of a word. -/
def numCons (d N : Nat) : PWord → PWord
  | .num e M :: w => if N < 2 ^ d then .num (d + e) (N + M * 2 ^ d) :: w else .num d N :: .num e M :: w
  | w => .num d N :: w

theorem bits_numCons (d N : Nat) (w : PWord) : bits (numCons d N w) = digs d N ++ bits w := by
  unfold numCons
  split
  · split
    · next h => simp [bits, Pc.bits, digs_add _ _ _ _ h]
    · rfl
  · rfl

/-- Pieces of cells in front of a word. -/
def pack : Word → PWord → PWord
  | [], w => w
  | t :: ts, w =>
    if t = LD then .D :: pack ts w
    else if t = Lo then .o :: pack ts w
    else if t = L0 then numCons 1 0 (pack ts w)
    else if t = L1 then numCons 1 1 (pack ts w)
    else .cells t :: pack ts w

theorem bits_pack : ∀ (ts : Word) (w : PWord), bits (pack ts w) = ts.flatten ++ bits w
  | [], _ => rfl
  | t :: ts, w => by
    rw [pack]
    split
    · next h => subst h; simp [bits, Pc.bits, bits_pack ts w]
    · split
      · next h => subst h; simp [bits, Pc.bits, bits_pack ts w]
      · split
        · next h => subst h; simp [bits_numCons, bits_pack ts w, digs, dig]
        · split
          · next h => subst h; simp [bits_numCons, bits_pack ts w, digs, dig]
          · simp [bits, Pc.bits, bits_pack ts w]

/-- The first `i` pieces, digits one by one, and what follows them. -/
def window : Nat → PWord → Word × PWord
  | 0, w => ([], w)
  | _ + 1, [] => ([], [])
  | i + 1, .D :: w => let r := window i w; (LD :: r.1, r.2)
  | i + 1, .o :: w => let r := window i w; (Lo :: r.1, r.2)
  | i + 1, .num 0 _ :: w => window i w
  | i + 1, .num (d + 1) N :: w => let r := window i (.num d (N / 2) :: w); (dig (N % 2) :: r.1, r.2)
  | i + 1, .cells l :: w => let r := window i w; (l :: r.1, r.2)

theorem bits_window : ∀ (i : Nat) (w : PWord), (window i w).1.flatten ++ bits (window i w).2 = bits w
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | i + 1, .D :: w => by simp [window, bits, Pc.bits, bits_window i w]
  | i + 1, .o :: w => by simp [window, bits, Pc.bits, bits_window i w]
  | i + 1, .num 0 _ :: w => by simp [window, bits, Pc.bits, digs, bits_window i w]
  | i + 1, .num (d + 1) N :: w => by
    simp only [window, List.flatten_cons, List.append_assoc, bits_window i (.num d (N / 2) :: w)]
    simp [bits, Pc.bits, digs]
  | i + 1, .cells l :: w => by simp [window, bits, Pc.bits, bits_window i w]

/-! ## Groups of calls -/

/-- `k` port calls on a letter `1110` or `01110`, then the calls `r`: each port call makes the calls `os`. -/
def ports (os : Runs) : Nat → Runs → Runs
  | 0, r => r
  | k + 1, r => os ++ ports os k r

/-- The calls that go on when the calls `rs` meet a letter `1110`. -/
def overD : Runs → Runs
  | [] => []
  | (.V, k) :: rs => (.V, 2 * k) :: overD rs
  | (.P, k) :: rs => ports [(.V, 1), (.P, 1), (.V, 1)] k (overD rs)

/-- The same for a letter `01110`. -/
def overo : Runs → Runs
  | [] => []
  | (.V, k) :: rs => (.V, k) :: overo rs
  | (.P, k) :: rs => ports [(.P, 1), (.V, 1)] k (overo rs)

/-- The calls `rs` take `T` to `T'` in at least `m` steps. -/
def Goes (rs : Runs) (T T' : Tape) (m : Nat) : Prop := ∃ n, m ≤ n ∧ Calls (expand rs) T T' n

theorem call_port_D {T T₁ T₂ T₃ : Tape} {n₁ n₂ n₃ : Nat} (h₁ : Call .V T T₁ n₁) (h₂ : Call .P T₁ T₂ n₂)
    (h₃ : Call .V T₂ T₃ n₃) : Call .P (app LD T) (app LD T₃) (40 + (n₁ + (n₂ + n₃))) := by
  intro L
  have := crun_sound 1000 false false ⟨[], p110 ++ LD, .A⟩ LD [.V, .P, .V] 40 (by decide) T (by simp) T₃ _
    ⟨T₁, n₁, _, h₁, ⟨T₂, n₂, _, h₂, calls_one h₃, rfl⟩, rfl⟩ L
  simpa [over, Fin', p110, app_app] using this

theorem call_port_o {T T₁ T₂ : Tape} {n₁ n₂ : Nat} (h₁ : Call .P T T₁ n₁) (h₂ : Call .V T₁ T₂ n₂) :
    Call .P (app Lo T) (app Lo T₂) (23 + (n₁ + n₂)) := by
  intro L
  have := crun_sound 1000 false false ⟨[], p110 ++ Lo, .A⟩ Lo [.P, .V] 23 (by decide) T (by simp) T₂ _
    ⟨T₁, n₁, _, h₁, calls_one h₂, rfl⟩ L
  simpa [over, Fin', p110, app_app] using this

theorem goes_overD : ∀ (rs : Runs) {T T' : Tape} {m : Nat}, Goes (overD rs) T T' m → Goes rs (app LD T) (app LD T') m
  | [], _, _, _, h => by obtain ⟨n, hn, h1, h2⟩ := h; subst h1; exact ⟨n, hn, rfl, h2⟩
  | (.V, k) :: rs, T, T', m, ⟨n, hn, h⟩ => by
    obtain ⟨T₁, n₁, n₂, h₁, h₂, rfl⟩ := calls_split _ _ h
    obtain ⟨n', hn', h'⟩ := goes_overD rs ⟨n₂, Nat.le_refl _, h₂⟩
    exact ⟨_, by omega, calls_append _ _ (calls_D k h₁) h'⟩
  | (.P, k) :: rs, T, T', m, h => by
    simp only [overD] at h
    induction k generalizing T m with
    | zero => simpa [Goes, expand] using goes_overD rs h
    | succ k ih =>
      obtain ⟨n, hn, h⟩ := h
      obtain ⟨T₁, n₁, _, h₁, ⟨T₂, n₂, _, h₂, ⟨T₃, n₃, n₄, h₃, h₄, rfl⟩, rfl⟩, rfl⟩ := h
      obtain ⟨n', hn', h'⟩ := ih (h := ⟨n₄, Nat.le_refl _, h₄⟩)
      exact ⟨_, by omega, app LD T₃, _, n', call_port_D h₁ h₂ h₃, h', rfl⟩

theorem goes_overo : ∀ (rs : Runs) {T T' : Tape} {m : Nat}, Goes (overo rs) T T' m → Goes rs (app Lo T) (app Lo T') m
  | [], _, _, _, h => by obtain ⟨n, hn, h1, h2⟩ := h; subst h1; exact ⟨n, hn, rfl, h2⟩
  | (.V, k) :: rs, T, T', m, ⟨n, hn, h⟩ => by
    obtain ⟨T₁, n₁, n₂, h₁, h₂, rfl⟩ := calls_split _ _ h
    obtain ⟨n', hn', h'⟩ := goes_overo rs ⟨n₂, Nat.le_refl _, h₂⟩
    exact ⟨_, by omega, calls_append _ _ (calls_o k h₁) h'⟩
  | (.P, k) :: rs, T, T', m, h => by
    simp only [overo] at h
    induction k generalizing T m with
    | zero => simpa [Goes, expand] using goes_overo rs h
    | succ k ih =>
      obtain ⟨n, hn, h⟩ := h
      obtain ⟨T₁, n₁, _, h₁, ⟨T₂, n₂, n₄, h₂, h₄, rfl⟩, rfl⟩ := h
      obtain ⟨n', hn', h'⟩ := ih (h := ⟨n₄, Nat.le_refl _, h₄⟩)
      exact ⟨_, by omega, app Lo T₂, _, n', call_port_o h₁ h₂, h', rfl⟩

/-- `k` plain calls on a row of digits add `k` to it, and the carries go on. -/
theorem goes_num : ∀ (d N k : Nat) {T T' : Tape} {m : Nat}, N < 2 ^ d → Goes [(.V, (N + k) / 2 ^ d)] T T' m →
    Goes [(.V, k)] (app (digs d N) T) (app (digs d ((N + k) % 2 ^ d)) T') m
  | 0, N, k, T, T', m, hN, h => by
    have : N = 0 := by simpa using hN
    subst this
    simpa [digs] using h
  | d + 1, N, k, T, T', m, hN, h => by
    have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have e : N / 2 + (N % 2 + k) / 2 = (N + k) / 2 := by omega
    have h' : Goes [(.V, (N / 2 + (N % 2 + k) / 2) / 2 ^ d)] T T' m := by
      rw [e, Nat.div_div_eq_div_mul, ← hp]; exact h
    obtain ⟨n, hn, hc⟩ := goes_num d (N / 2) ((N % 2 + k) / 2) (by omega) h'
    simp only [expand, List.append_nil] at hc
    have := calls_dig k (N % 2) (by omega) hc
    refine ⟨8 * ((N % 2 + k) / 2) + 3 * (k - (N % 2 + k) / 2) + n, by omega, ?_⟩
    simp only [expand, List.append_nil, digs, ← app_app]
    rw [show (N + k) % 2 ^ (d + 1) % 2 = (N % 2 + k) % 2 by rw [hp, Nat.mod_mul_right_mod]; omega,
      show (N + k) % 2 ^ (d + 1) / 2 = (N / 2 + (N % 2 + k) / 2) % 2 ^ d by rw [hp, Nat.mod_mul_right_div_self, e]]
    exact this

theorem goes_congr {a b : Runs} (e : expand a = expand b) {T T' : Tape} {m : Nat} (h : Goes a T T' m) :
    Goes b T T' m := by
  unfold Goes at *; rwa [← e]

theorem goes_append {a b : Runs} {T T₁ T₂ : Tape} {m₁ m₂ : Nat} (h₁ : Goes a T T₁ m₁) (h₂ : Goes b T₁ T₂ m₂) :
    Goes (a ++ b) T T₂ (m₁ + m₂) := by
  obtain ⟨n₁, l₁, c₁⟩ := h₁
  obtain ⟨n₂, l₂, c₂⟩ := h₂
  exact ⟨n₁ + n₂, by omega, by rw [expand_append]; exact calls_append _ _ c₁ c₂⟩

theorem goes_split {a b : Runs} {T T₂ : Tape} {m : Nat} (h : Goes (a ++ b) T T₂ m) :
    ∃ T₁ m₁ m₂, Goes a T T₁ m₁ ∧ Goes b T₁ T₂ m₂ ∧ m ≤ m₁ + m₂ := by
  obtain ⟨n, l, c⟩ := h
  rw [expand_append] at c
  obtain ⟨T₁, n₁, n₂, c₁, c₂, rfl⟩ := calls_split _ _ c
  exact ⟨T₁, n₁, n₂, ⟨_, Nat.le_refl _, c₁⟩, ⟨_, Nat.le_refl _, c₂⟩, l⟩

theorem goes_mono {rs : Runs} {T T' : Tape} {m m' : Nat} (h : Goes rs T T' m) (l : m' ≤ m) : Goes rs T T' m' :=
  let ⟨n, hn, c⟩ := h
  ⟨n, Nat.le_trans l hn, c⟩

/-! ## The evaluator -/

/-- The calls `rs` on the word `w`: the new word and the calls that go on beyond it.  If `closed`, the tape beyond
`w` is blank and nothing may go on; otherwise it is not read. -/
def ev (closed : Bool) : Nat → Runs → PWord → Option (PWord × Runs)
  | 0, _, _ => none
  | _ + 1, [], w => some (w, [])
  | f + 1, (_, 0) :: rs, w => ev closed f rs w
  | _ + 1, r :: rs, [] => if closed then none else some ([], r :: rs)
  | f + 1, r :: rs, .D :: w => (ev closed f (norm (overD (r :: rs))) w).map fun x => (.D :: x.1, x.2)
  | f + 1, r :: rs, .o :: w => (ev closed f (norm (overo (r :: rs))) w).map fun x => (.o :: x.1, x.2)
  | f + 1, (op, k + 1) :: rs, p :: w =>
    match numRow closed op p w with
    | some (d, N) =>
      let s := N + (k + 1)
      let c := s >>> d
      if c = 0 then ev closed f rs (numCons d s w) else
        match ev closed f [(.V, c)] w with
        | none => none
        | some (w₁, p₁) => (ev closed f rs (numCons d (s % 2 ^ d) w₁)).map fun x => (x.1, p₁ ++ x.2)
    | none =>
      let u := window 6 (p :: w)
      match law (closed && u.2.isEmpty) op u.1 with
      | none => none
      | some (pre, os, _, n) =>
        match ev closed f (norm (os.map fun x => (x, 1))) (pack (u.1.drop n) u.2) with
        | none => none
        | some (w₁, p₁) => (ev closed f ((op, k) :: rs) (pack pre w₁)).map fun x => (x.1, p₁ ++ x.2)
where
  /-- The row of digits that plain calls can be added to at once. -/
  numRow (closed : Bool) (op : Op) (p : Pc) (w : PWord) : Option (Nat × Nat) :=
    match op, p with
    | .V, .num d N => if N >>> d = 0 ∧ (closed = false ∨ w ≠ []) then some (d, N) else none
    | _, _ => none

/-- What `ev` proves. -/
def ESpec (closed : Bool) (rs : Runs) (w w' : PWord) (ps : Runs) : Prop :=
  (closed = true → expand ps = []) ∧ ∀ R : Tape, (closed = true → R = blank) → ∀ (R' : Tape) (m : Nat),
    Goes ps R R' m → Goes rs (app (bits w) R) (app (bits w') R') m

theorem espec_seq {closed : Bool} {a b : Runs} {w w₁ w₂ : PWord} {p₁ p₂ : Runs}
    (h₁ : ESpec closed a w w₁ p₁) (h₂ : ESpec closed b w₁ w₂ p₂) : ESpec closed (a ++ b) w w₂ (p₁ ++ p₂) := by
  refine ⟨fun hc => by rw [expand_append, h₁.1 hc, h₂.1 hc]; rfl, fun R hR R' m h => ?_⟩
  obtain ⟨R₁, m₁, m₂, g₁, g₂, l⟩ := goes_split h
  have hR₁ : closed = true → R₁ = blank := fun hc => by
    obtain ⟨n, _, c⟩ := g₁
    rw [h₁.1 hc] at c
    rw [c.1, hR hc]
  exact goes_mono (goes_append (h₁.2 R hR R₁ m₁ g₁) (h₂.2 R₁ hR₁ R' m₂ g₂)) l

theorem espec_congr {closed : Bool} {a b : Runs} {w w' : PWord} {ps : Runs} (e : expand a = expand b)
    (h : ESpec closed a w w' ps) : ESpec closed b w w' ps :=
  ⟨h.1, fun R hR R' m g => goes_congr e (h.2 R hR R' m g)⟩

theorem numRow_eq {closed : Bool} {op : Op} {p : Pc} {w : PWord} {d N : Nat}
    (h : ev.numRow closed op p w = some (d, N)) : op = .V ∧ p = .num d N ∧ N < 2 ^ d := by
  unfold ev.numRow at h
  split at h
  · split at h
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, rfl, ?_⟩
      rw [Nat.shiftRight_eq_div_pow] at hc
      exact (Nat.div_eq_zero_iff.mp hc.1).resolve_left (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
    · cases h
  · cases h

theorem ev_sound (closed : Bool) : ∀ (f : Nat) (rs : Runs) (w w' : PWord) (ps : Runs),
    ev closed f rs w = some (w', ps) → ESpec closed rs w w' ps
  | 0, _, _, _, _, h => by simp [ev] at h
  | f + 1, [], w, w', ps, h => by
    simp only [ev, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun _ => rfl, fun R _ R' m h => ?_⟩
    obtain ⟨n, hn, h1, h2⟩ := h
    subst h1
    exact ⟨n, hn, rfl, h2⟩
  | f + 1, (op, 0) :: rs, w, w', ps, h => by
    simp only [ev] at h
    exact espec_congr (by simp [expand]) (ev_sound closed f rs w w' ps h)
  | f + 1, (op, k + 1) :: rs, [], w', ps, h => by
    simp only [ev] at h
    split at h
    · cases h
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun e => absurd e hc, fun R _ R' m g => g⟩
  | f + 1, (op, k + 1) :: rs, .D :: w, w', ps, h => by
    simp only [ev, Option.map_eq_some_iff] at h
    obtain ⟨⟨w₁, p⟩, h, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have s := ev_sound closed f _ _ _ _ h
    refine ⟨s.1, fun R hR R' m g => ?_⟩
    simp only [bits, Pc.bits, ← app_app]
    exact goes_overD _ (goes_congr (expand_norm _) (s.2 R hR R' m g))
  | f + 1, (op, k + 1) :: rs, .o :: w, w', ps, h => by
    simp only [ev, Option.map_eq_some_iff] at h
    obtain ⟨⟨w₁, p⟩, h, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have s := ev_sound closed f _ _ _ _ h
    refine ⟨s.1, fun R hR R' m g => ?_⟩
    simp only [bits, Pc.bits, ← app_app]
    exact goes_overo _ (goes_congr (expand_norm _) (s.2 R hR R' m g))
  | f + 1, (op, k + 1) :: rs, .num d N :: w, w', ps, h =>
    step f (ev_sound closed f) op k rs _ w w' ps (by simpa only [ev] using h)
  | f + 1, (op, k + 1) :: rs, .cells l :: w, w', ps, h =>
    step f (ev_sound closed f) op k rs _ w w' ps (by simpa only [ev] using h)
where
  step (f : Nat) (ih : ∀ (rs : Runs) (w w' : PWord) (ps : Runs), ev closed f rs w = some (w', ps) →
      ESpec closed rs w w' ps) (op : Op) (k : Nat) (rs : Runs) (p : Pc) (w w' : PWord) (ps : Runs)
      (h : (match ev.numRow closed op p w with
        | some (d, N) =>
          let s := N + (k + 1)
          let c := s >>> d
          if c = 0 then ev closed f rs (numCons d s w) else
            match ev closed f [(.V, c)] w with
            | none => none
            | some (w₁, p₁) => (ev closed f rs (numCons d (s % 2 ^ d) w₁)).map fun x => (x.1, p₁ ++ x.2)
        | none =>
          let u := window 6 (p :: w)
          match law (closed && u.2.isEmpty) op u.1 with
          | none => none
          | some (pre, os, _, n) =>
            match ev closed f (norm (os.map fun x => (x, 1))) (pack (u.1.drop n) u.2) with
            | none => none
            | some (w₁, p₁) => (ev closed f ((op, k) :: rs) (pack pre w₁)).map fun x => (x.1, p₁ ++ x.2)) =
        some (w', ps)) : ESpec closed ((op, k + 1) :: rs) (p :: w) w' ps := by
    split at h
    · next d N hr =>
      obtain ⟨rfl, rfl, hN⟩ := numRow_eq hr
      simp only [Nat.shiftRight_eq_div_pow] at h
      -- `k + 1` calls on the row
      have add : ∀ {w₁ : PWord} {p₁ : Runs}, ESpec closed [(.V, (N + (k + 1)) / 2 ^ d)] w w₁ p₁ →
          ESpec closed [(.V, k + 1)] (.num d N :: w) (numCons d ((N + (k + 1)) % 2 ^ d) w₁) p₁ := fun s =>
        ⟨s.1, fun R hR R' m g => by
          rw [bits_numCons]
          simp only [bits, Pc.bits, ← app_app]
          exact goes_num d N (k + 1) hN (s.2 R hR R' m g)⟩
      split at h
      · next hc =>
        have hlt := (Nat.div_eq_zero_iff.mp hc).resolve_left (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
        have s := @add w [] (by
          rw [hc]
          refine ⟨fun _ => rfl, fun R _ R' m g => ?_⟩
          obtain ⟨n, hn, h1, h2⟩ := g
          subst h1
          exact ⟨n, hn, rfl, h2⟩)
        rw [Nat.mod_eq_of_lt hlt] at s
        exact espec_seq (a := [(.V, k + 1)]) s (ih _ _ _ _ h)
      · split at h
        · cases h
        · next w₁ p₁ h₁ =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨w₂, p₂⟩, h₂, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact espec_seq (a := [(.V, k + 1)]) (add (ih _ _ _ _ h₁)) (ih _ _ _ _ h₂)
    · dsimp only at h
      have hb := bits_window 6 (p :: w)
      generalize window 6 (p :: w) = u at h hb
      split at h
      · cases h
      · next pre os k₁ n hl =>
        split at h
        · cases h
        · next w₁ p₁ h₁ =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨w₂, p₂⟩, h₂, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have s₁ := ih _ _ _ _ h₁
          have s : ESpec closed [(op, 1)] (p :: w) (pack pre w₁) p₁ := by
            refine ⟨s₁.1, fun R hR R' m g => ?_⟩
            obtain ⟨n₁, hn₁, c⟩ := s₁.2 R hR R' m g
            rw [expand_norm, expand_ones, bits_pack, ← app_app] at c
            have := law_sound hl (R := app (bits u.2) R) (fun e => by
              simp only [Bool.and_eq_true, List.isEmpty_iff] at e
              rw [e.2, hR e.1]; rfl) c
            refine ⟨k₁ + n₁, by omega, ?_⟩
            rw [← hb, bits_pack, ← app_app, ← app_app]
            exact calls_one this
          exact espec_congr (by simp [expand, List.replicate_succ]) (espec_seq s (ih _ _ _ _ h₂))

/-! ## Rounds -/

/-- The number of calls. -/
def calls : Runs → Nat
  | [] => 0
  | (_, k) :: rs => k + calls rs

theorem call_pos {op : Op} {T T' : Tape} {n : Nat} (h : Call op T T' n) : 1 ≤ n := by
  rcases n with _ | n
  · cases op <;> · have := h blank; simp [steps, TM.steps] at this
  · omega

theorem calls_le : ∀ (os : List Op) {T T' : Tape} {n : Nat}, Calls os T T' n → os.length ≤ n
  | [], _, _, _, _ => Nat.zero_le _
  | _ :: os, _, _, _, ⟨_, n₁, n₂, h₁, h₂, hn⟩ => by
    have := call_pos h₁
    have := calls_le os h₂
    simp only [List.length_cons]; omega

theorem length_expand : ∀ rs : Runs, (expand rs).length = calls rs
  | [] => rfl
  | (_, k) :: rs => by simp [expand, calls, length_expand rs]

/-- The configuration at the start of a round, on the tape `T`. -/
def K (T : Tape) : Config := ⟨blank, cons false T, .C⟩

/-- A round that starts with the cells `pre` leaves them as they are and makes the calls `cur` on the rest. -/
def Front (pre : List Bool) (cur : Runs) : Prop :=
  ∀ (T T' : Tape) (m : Nat), Goes cur T T' m → ∃ n, m ≤ n ∧ steps n (K (app pre T)) = some (K (app pre T'))

theorem front_start : Front LD [(.P, 1)] := by
  intro T T' m ⟨n, hn, h⟩
  have := crun_sound winFuel true false ⟨[false, false, false], false :: LD, .C⟩ (false :: LD) [.P] 8 (by decide) T
    (by simp) T' n (by simpa [expand] using h) blank
  refine ⟨8 + n, by omega, ?_⟩
  simpa [over, Fin', K, app_cons, app_nil, cons_false_blank] using this

/-- Freeze a stretch of letters that the calls `cur` leave as it is. -/
theorem front_freeze {pre : List Bool} {cur out : Runs} {w : PWord} {f : Nat} (h : Front pre cur)
    (he : ev false f cur w = some (w, out)) : Front (pre ++ bits w) (norm out) := by
  intro T T' m g
  have := (ev_sound false f cur w w out he).2 T (by simp) T' m (goes_congr (expand_norm _) g)
  simpa [app_app] using h _ _ _ this

/-- Fuel for `ev`. -/
def evF : Nat := 100000000

/-- Freeze as many of the first `m` pieces as the test allows. -/
def freezeN : Nat → Nat → Runs → PWord → Runs × PWord
  | 0, _, cur, z => (cur, z)
  | f + 1, m, cur, z =>
    if m ≤ 20 then (cur, z) else
    match ev false evF cur (z.take m) with
    | some (s, out) => if s = z.take m then (norm out, z.drop m) else freezeN f (m * 7 / 8) cur z
    | none => freezeN f (m * 7 / 8) cur z

theorem freezeN_sound : ∀ (f m : Nat) {pre : List Bool} {cur : Runs} {z : PWord}, Front pre cur →
    ∃ pre', Front pre' (freezeN f m cur z).1 ∧ pre' ++ bits (freezeN f m cur z).2 = pre ++ bits z
  | 0, _, pre, _, _, h => ⟨pre, h, rfl⟩
  | f + 1, m, pre, cur, z, h => by
    unfold freezeN
    split
    · exact ⟨pre, h, rfl⟩
    · split
      · next s out he =>
        split
        · next hs =>
          subst hs
          refine ⟨_, front_freeze h he, ?_⟩
          rw [List.append_assoc, ← bits_append, List.take_append_drop]
        · exact freezeN_sound f _ h
      · exact freezeN_sound f _ h

/-- `r` rounds; the last number is a lower bound for the steps. -/
def farRounds : Nat → Nat → Runs → PWord → Nat → Option (Runs × PWord × Nat)
  | 0, _, cur, z, a => some (cur, z, a)
  | r + 1, i, cur, z, a =>
    match ev true evF cur z with
    | some (z', _) =>
      let y := if (i + 1) % 100 = 0 then freezeN 64 ((z'.length - 2) * 9 / 10) cur z' else (cur, z')
      farRounds r (i + 1) y.1 y.2 (a + calls cur)
    | none => none

/-- The machine is at the start of a round on the word `z`, after at least `a` steps. -/
def At (cur : Runs) (z : PWord) (a : Nat) : Prop :=
  ∃ pre, Front pre cur ∧ ∃ t, a ≤ t ∧ steps t init = some (K (app (pre ++ bits z) blank))

theorem round_at {cur : Runs} {z z' : PWord} {ps : Runs} {a f : Nat} (h : At cur z a)
    (he : ev true f cur z = some (z', ps)) : At cur z' (a + calls cur) := by
  obtain ⟨pre, hf, t, ht, hs⟩ := h
  have s := ev_sound true f cur z z' ps he
  obtain ⟨n, _, c⟩ := s.2 blank (fun _ => rfl) blank 0 ⟨0, Nat.le_refl _, by rw [s.1 rfl]; exact ⟨rfl, rfl⟩⟩
  have hl := calls_le _ c
  rw [length_expand] at hl
  obtain ⟨n', hn', hr⟩ := hf _ _ n ⟨n, Nat.le_refl _, c⟩
  refine ⟨pre, hf, t + n', by omega, ?_⟩
  rw [← app_app] at hs ⊢
  exact steps_seq trans hs hr

theorem farRounds_at : ∀ (r i : Nat) {cur cur' : Runs} {z z' : PWord} {a a' : Nat}, At cur z a →
    farRounds r i cur z a = some (cur', z', a') → At cur' z' a'
  | 0, _, _, _, _, _, _, _, h, he => by
    simp only [farRounds, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact h
  | r + 1, i, cur, _, z, _, a, _, h, he => by
    simp only [farRounds] at he
    split at he
    · next z₁ _ h₁ =>
      refine farRounds_at r (i + 1) ?_ he
      have h' := round_at h h₁
      split
      · obtain ⟨pre, hf, t, ht, hs⟩ := h'
        obtain ⟨pre', hf', hb⟩ := freezeN_sound 64 ((z₁.length - 2) * 9 / 10) (z := z₁) hf
        exact ⟨pre', hf', t, ht, by rw [hb]; exact hs⟩
      · exact h'
    · cases he

/-- The word at the first round, without the doubler at its left end. -/
def z0 : PWord := pack [LD, L0, [false, true]] []

theorem start_at : At [(.P, 1)] z0 0 := by
  refine ⟨LD, front_start, 54, by omega, ?_⟩
  rw [start, z0, bits_pack]
  simp [Kc, K, w0, tape, bits]

/-- `r` rounds that make at least `N` calls: no halt in the first `N` steps. -/
theorem no_halt_of_farRounds {r N : Nat} (h : (farRounds r 0 [(.P, 1)] z0 0).any (fun x => decide (N ≤ x.2.2)) = true) :
    ∃ c, steps N init = some c := by
  cases he : farRounds r 0 [(.P, 1)] z0 0 with
  | none => simp [he] at h
  | some x =>
    simp only [he, Option.any_some, decide_eq_true_eq] at h
    obtain ⟨_, _, t, ht, hs⟩ := farRounds_at r 0 start_at he
    obtain ⟨d, rfl⟩ := Nat.le.dest (Nat.le_trans h ht)
    exact steps_le trans hs

end H147183
