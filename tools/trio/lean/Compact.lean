import Wipe

/-!
# The layered map on numbers

`runL` (`Layers.lean`) keeps every digit and every visit. Here a block of `m` digits is its value `v`, or `hole p w`: `p` digits
0, a half-cleared digit, and the value `w` above it (a look can leave at most one such digit, and only at the lowest place that is
not 0). Visits come in runs, `c n`, `e n`, and `a` for a lost top digit. A whole wipe is one step (`wp`, with the glider's
walk through a long block in one go), so a width costs a few hundred steps however long the blocks are. `3^m` is only ever computed
for `m ≤ 4096`; for longer blocks a number is compared with `2^4096` instead (`dm`).

`feed_ok`: whatever `feed` computes is a run of the machine.
-/

set_option exponentiation.threshold 5000

namespace Trio

open TM

inductive It where
  | c (n : Nat) | e (n : Nat) | a
  deriving DecidableEq, Repr

def It.ex : It → List St
  | .c n => rp n .C
  | .e n => rp n .E
  | .a => [.A]

def exs : List It → List St
  | [] => []
  | i :: l => i.ex ++ exs l

inductive BS where
  | val (v : Nat) | hole (p w : Nat)
  deriving DecidableEq, Repr

def bt (m : Nat) : BS → Tape → Tape
  | .val v, X => zblk m v X
  | .hole p w, X => zblk p 0 (app hw (zblk (m - p - 1) w X))

/-- `g n`; the match makes the kernel compute `n` once instead of carrying the expression along. -/
def force {α : Type} (n : Nat) (g : Nat → α) : α := match n with
  | 0 => g 0
  | k + 1 => g (k + 1)

theorem force_eq {α : Type} (n : Nat) (g : Nat → α) : force n g = g n := by cases n <;> rfl

/-- `r / 3^m` and `r % 3^m`. -/
def dm (m r : Nat) : Option (Nat × Nat) :=
  bif Nat.ble m 4096 then some (r / 3 ^ m, r % 3 ^ m) else bif Nat.ble (r + 1) (2 ^ 4096) then some (0, r) else none

theorem dm_ok {m r q s : Nat} (h : dm m r = some (q, s)) : r / 3 ^ m = q ∧ r % 3 ^ m = s := by
  simp only [dm, Bool.cond_eq_ite, Nat.ble_eq] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h
  · rename_i hm
    split at h
    · rename_i hl
      have h1 : r < 3 ^ m := Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hl)
        (Nat.le_trans (Nat.pow_le_pow_left (by decide) 4096) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨by rw [Nat.div_eq_of_lt h1, h.1], by rw [Nat.mod_eq_of_lt h1, h.2]⟩
    · simp at h

/-- `v < 3^m`, checked. -/
def fits (m v : Nat) : Bool := match dm m v with | some (0, _) => true | _ => false

theorem fits_ok {m v : Nat} (h : fits m v = true) : v < 3 ^ m := by
  unfold fits at h
  split at h
  · rename_i hd
    exact (Nat.div_eq_zero_iff_lt (pow3_pos m)).mp (dm_ok hd).1
  · simp at h

/-- The whole wipe: looks used, visits in `E` that leave the block. -/
def wp : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | f + 1, m, v =>
    bif Nat.beq v 0 then some (0, 0)
    else bif Nat.beq v 5 && Nat.ble 2 m then some (m, 5)
    else bif Nat.beq m 0 then none
    else force (m - 1) fun m' => force (v / 3) fun r =>
      bif Nat.beq (v % 3) 0 then wp f m' r
      else bif Nat.beq (v % 3) 1 then (wp f m' r).map fun p => (p.1 + 2, p.2)
      else bif fits m' r then
        (dm m' (r + 4)).bind fun d => force d.2 fun r' => (wp f m' r').map fun p => (p.1 + 1, d.1 + p.2)
      else none

theorem wp_ok (f : Nat) : ∀ {m v c e : Nat}, wp f m v = some (c, e) → Wipes m v c e := by
  induction f with
  | zero => intro m v c e h; simp [wp] at h
  | succ f ih =>
    intro m v c e h
    unfold wp at h
    simp only [force_eq, Bool.cond_eq_ite, Nat.beq_eq, Nat.ble_eq, Bool.and_eq_true] at h
    split at h
    · rename_i hv; subst hv
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact wipes_zero m
    split at h
    · rename_i hv
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, hm⟩ := hv
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
      exact wipes_glider n
    split at h
    · simp at h
    rename_i hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h
    split at h
    · rename_i h3; exact wipes_0 h3 rfl (ih h)
    split at h
    · rename_i h3
      cases hw : wp f n (v / 3) with
      | none => simp [hw] at h
      | some p =>
        simp only [hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact wipes_1 h3 rfl (ih hw)
    split at h
    · rename_i h0 h1 hf
      cases hd : dm n (v / 3 + 4) with
      | none => simp [hd] at h
      | some d =>
        cases hw : wp f n d.2 with
        | none => simp [hd, hw] at h
        | some p =>
          simp only [hd, hw, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have := dm_ok (q := d.1) (s := d.2) hd
          exact wipes_2 (by omega) rfl (fits_ok hf) this.1 this.2 (ih hw)
    · simp at h

def sh : BS → BS
  | .val v => .val (3 * v)
  | .hole p w => .hole (p + 1) w

theorem bt_sh (m : Nat) (s : BS) (X : Tape) : bt (m + 1) (sh s) X = app (zd 0) (bt m s X) := by
  cases s with
  | val v => exact zblk_succ m _ 0 v (by omega) (by omega) X
  | hole p w =>
    show zblk (p + 1) 0 (app hw (zblk (m + 1 - (p + 1) - 1) w X)) = _
    rw [Nat.add_sub_add_right]; rfl

/-- One look on a block that shows `v`. -/
def lk : Nat → Nat → Nat → Option (BS × List It)
  | 0, _, _ => none
  | f + 1, m, v =>
    if v = 0 then some (.val 0, [.c 1])
    else if m = 0 then none
    else if v % 3 = 0 then (lk f (m - 1) (v / 3)).map fun p => (sh p.1, p.2)
    else if v % 3 = 1 then some (.hole 0 (v / 3), [])
    else if fits (m - 1) (v / 3) then (dm (m - 1) (v / 3 + 4)).map fun d => (.val (3 * d.2), [.e d.1])
    else none

theorem zt_rp {n : Nat} {s : St} (hs : s = .C ∨ s = .E) {X Y : Tape} (h : ZT (rp n s) X Y) : ZAns (rp n s) X Y :=
  zt_zans h (fun t ht => by rw [List.eq_of_mem_replicate ht]; exact hs)

theorem lk_ok (f : Nat) : ∀ {m v : Nat} {s : BS} {o : List It} {X Y : Tape}, lk f m v = some (s, o) →
    ZT (exs o) X Y → ∃ j, AnsB .C (zblk m v X) (bt m s Y) j := by
  induction f with
  | zero => intro m v s o X Y h; simp [lk] at h
  | succ f ih =>
    intro m v s o X Y h hz
    unfold lk at h
    split at h
    · rename_i hv; subst hv
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨_, j, h1, h2⟩ := zt_cons (l := []) (.inl rfl) hz
      cases zt_nil h2
      exact zpass m h1
    split at h
    · simp at h
    rename_i hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h
    split at h
    · rename_i h3
      cases hw : lk f n (v / 3) with
      | none => simp [hw] at h
      | some p =>
        simp only [hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨j, hj⟩ := ih (s := p.1) (o := p.2) hw hz
        rw [zblk_succ n v 0 _ h3 rfl, bt_sh]
        exact ⟨_, z_look hj⟩
    split at h
    · rename_i h3
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases zt_nil hz
      rw [zblk_succ n v 1 _ h3 rfl]
      exact ⟨_, look_one⟩
    split at h
    · rename_i h0 h1 hf
      cases hd : dm n (v / 3 + 4) with
      | none => simp [hd] at h
      | some d =>
        simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hq := dm_ok (q := d.1) (s := d.2) hd
        have hz' : ZAns (rp d.1 .E) X Y := zt_rp (.inr rfl) (by simpa [exs, It.ex] using hz)
        have h4 := zcount_all n 4 (v / 3) (fits_ok hf) (by rw [hq.1]; exact hz')
        rw [hq.2] at h4
        obtain ⟨_, _, a1, h4⟩ := zans_cons h4
        obtain ⟨_, _, a2, h4⟩ := zans_cons h4
        obtain ⟨_, _, a3, h4⟩ := zans_cons h4
        obtain ⟨_, _, a4, h4⟩ := zans_cons h4
        cases zans_nil h4
        rw [zblk_succ n v 2 _ (by omega) rfl]
        show ∃ j, AnsB .C _ (zblk (n + 1) (3 * d.2) Y) j
        rw [zblk_succ n _ 0 d.2 (by omega) (by omega)]
        exact ⟨_, look_two a1 a2 a3 a4⟩
    · simp at h

theorem zblk_shift (p r w : Nat) (X : Tape) : zblk p 0 (zblk r w X) = zblk (p + r) (3 ^ p * w) X := by
  induction p with
  | zero => simp [zblk]
  | succ p ih =>
    have := pow3_succ p
    rw [Nat.succ_add, zblk_succ (p + r) _ 0 (3 ^ p * w) (by rw [this, Nat.mul_assoc]; omega)
      (by rw [this, Nat.mul_assoc]; omega), ← ih]
    rfl

/-- `n` looks on a block. -/
def lks : Nat → Nat → Nat → BS → Option (List It × BS)
  | 0, _, _, _ => none
  | f + 1, n, m, s =>
    if n = 0 then some ([], s) else
    match s with
    | .hole p w => if p < m ∧ p ≤ 4096 then lks f (n - 1) m (.val (3 ^ (p + 1) * w)) else none
    | .val v =>
      match wp 1000 m v with
      | none => none
      | some (c, e) =>
        if c ≤ n then some ([.e e, .c (n - c)], .val 0)
        else (lk 1000 m v).bind fun p => (lks f (n - 1) m p.1).map fun q => (p.2 ++ q.1, q.2)

theorem exs_append (a b : List It) : exs (a ++ b) = exs a ++ exs b := by
  induction a with
  | nil => rfl
  | cons i a ih => simp [exs, ih, List.append_assoc]

theorem lks_ok (f : Nat) : ∀ {n m : Nat} {s s' : BS} {o : List It} {X Y : Tape}, lks f n m s = some (o, s') →
    ZT (exs o) X Y → ZAns (rp n .C) (bt m s X) (bt m s' Y) := by
  induction f with
  | zero => intro n m s s' o X Y h; simp [lks] at h
  | succ f ih =>
    intro n m s s' o X Y h hz
    unfold lks at h
    split at h
    · rename_i hn; subst hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases zt_nil hz
      exact .nil _
    rename_i hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h
    split at h
    · rename_i p w
      split at h
      · rename_i hp
        have h1 := ih h hz
        have e : bt m (.val (3 ^ (p + 1) * w)) X = zblk p 0 (app (zd 0) (zblk (m - p - 1) w X)) := by
          show zblk m _ X = _
          have h2 := zblk_shift (p + 1) (m - p - 1) w X
          rw [(by omega : p + 1 + (m - p - 1) = m)] at h2
          rw [← h2, ← zblk_zero_snoc]
        rw [e] at h1
        obtain ⟨j, hj⟩ := zpass p (look_hole (X0 := zblk (m - p - 1) w X))
        exact .cons hj h1
      · simp at h
    · rename_i v
      split at h
      · simp at h
      rename_i c e hw
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hz' : ZAns (rp e .E ++ rp (n + 1 - c) .C) X Y := by
          have e1 : exs [.e e, .c (n + 1 - c)] = rp e .E ++ rp (n + 1 - c) .C := by simp [exs, It.ex]
          rw [e1] at hz
          refine zt_zans hz (fun t ht => ?_)
          rcases List.mem_append.mp ht with h | h
          · exact .inr (List.eq_of_mem_replicate h)
          · exact .inl (List.eq_of_mem_replicate h)
        exact wipes_run (wp_ok _ hw) hc hz'
      · cases hl : lk 1000 m v with
        | none => simp [hl] at h
        | some p =>
          cases hq : lks f n m p.1 with
          | none => simp [hl, hq] at h
          | some q =>
            simp only [hl, hq, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rw [exs_append] at hz
            obtain ⟨Z, h1, h2⟩ := zt_append _ hz
            obtain ⟨j, hj⟩ := lk_ok _ (s := p.1) (o := p.2) hl h1
            exact .cons hj (ih (o := q.1) (s' := q.2) hq h2)

/-- `n` visits in `E` on a block: a half-cleared top digit is lost (`a`). -/
def es (n m : Nat) : BS → Option (List It × Nat × BS)
  | .val v => if fits m v then (dm m (v + n)).map fun d => ([.e d.1], m, .val d.2) else none
  | .hole p w =>
    if n = 0 then some ([], m, .hole p w)
    else if p + 1 = m ∧ p ≤ 4096 ∧ 3 ^ p ≤ n then (dm p (n - 3 ^ p)).map fun d => ([.a, .e d.1], p, .val d.2)
    else none

theorem es_ok {n m m' : Nat} {s s' : BS} {o : List It} {X Y : Tape} (h : es n m s = some (o, m', s'))
    (hz : ZT (exs o) X Y) : ZAns (rp n .E) (bt m s X) (bt m' s' Y) := by
  cases s with
  | val v =>
    unfold es at h
    simp only at h
    split at h
    · rename_i hf
      cases hd : dm m (v + n) with
      | none => simp [hd] at h
      | some d =>
        simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hq := dm_ok (q := d.1) (s := d.2) hd
        have h1 := zcount_all m n v (fits_ok hf) (X := X) (Y := Y)
          (by rw [hq.1]; exact zt_rp (.inr rfl) (by simpa [exs, It.ex] using hz))
        rw [hq.2] at h1; exact h1
    · simp at h
  | hole p w =>
    unfold es at h
    simp only at h
    split at h
    · rename_i hn; subst hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      cases zt_nil hz; exact .nil _
    split at h
    · rename_i hp
      obtain ⟨rfl, _, hle⟩ := hp
      cases hd : dm p (n - 3 ^ p) with
      | none => simp [hd] at h
      | some d =>
        simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hq := dm_ok (q := d.1) (s := d.2) hd
        have hz' : ZT (rp d.1 .E) (app w6 X) Y := by
          have e1 : exs [.a, .e d.1] = .A :: rp d.1 .E := by simp [exs, It.ex]
          rw [e1] at hz
          cases hz with
          | cons hs _ _ => rcases hs with h | h <;> cases h
          | shift h => exact h
        have h2 := zcount_all p (n - 3 ^ p) 0 (pow3_pos p) (X := app w6 X) (Y := Y)
          (by rw [Nat.zero_add, hq.1]; exact zt_rp (.inr rfl) hz')
        rw [Nat.zero_add, hq.2] at h2
        have h1 := zcount_all p (3 ^ p) 0 (pow3_pos p) (X := app hw X) (Y := app w6 X)
          (by rw [Nat.zero_add, Nat.div_self (pow3_pos p)]; exact .cons (hole_E X) (.nil _))
        rw [Nat.zero_add, Nat.mod_self] at h1
        have e2 : rp n .E = rp (3 ^ p) .E ++ rp (n - 3 ^ p) .E := by rw [← rp_add, Nat.add_sub_cancel' hle]
        have e3 : bt (p + 1) (.hole p w) X = zblk p 0 (app hw X) := by
          show zblk p 0 (app hw (zblk (p + 1 - p - 1) w X)) = _
          rw [(by omega : p + 1 - p - 1 = 0)]; rfl
        rw [e2, e3]
        exact zans_concat h1 h2
    · simp at h

/-! ## The word `011` and runs -/

theorem dbl_append (a b : List St) : dbl (a ++ b) = dbl a ++ dbl b := by
  induction a with
  | nil => rfl
  | cons s a ih => cases s <;> simp [dbl, ih]

theorem dbl_E (n : Nat) : dbl (rp n .E) = rp n .C := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rp, List.replicate_succ, dbl]; exact congrArg _ ih

theorem dbl_C (n : Nat) : dbl (rp n .C) = rp (2 * n) .E := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [(by omega : 2 * (n + 1) = 2 * n + 1 + 1)]
    simp only [rp, List.replicate_succ, dbl]; exact congrArg (fun l => St.E :: St.E :: l) ih

theorem CE_rp {n : Nat} {s : St} (hs : s = .C ∨ s = .E) : CE (rp n s) :=
  fun t ht => by rw [List.eq_of_mem_replicate ht]; exact hs

theorem CE_append {a b : List St} (ha : CE a) (hb : CE b) : CE (a ++ b) := fun t ht => by
  rcases List.mem_append.mp ht with h | h
  · exact ha t h
  · exact hb t h

/-- A run after `k` words `011`. -/
def thr : Nat → It → It
  | 0, i => i
  | k + 1, .c n => thr k (.e (2 * n))
  | k + 1, .e n => thr k (.c n)
  | _ + 1, .a => .a

theorem thr_ok (k : Nat) : ∀ {i : It}, i ≠ .a → dbls k i.ex = (thr k i).ex ∧ thr k i ≠ .a := by
  induction k with
  | zero => intro i h; exact ⟨rfl, h⟩
  | succ k ih =>
    intro i h
    cases i with
    | c n => have := ih (i := .e (2 * n)) (by simp); simp only [dbls, It.ex, dbl_C, thr]; exact this
    | e n => have := ih (i := .c n) (by simp); simp only [dbls, It.ex, dbl_E, thr]; exact this
    | a => exact absurd rfl h

/-! ## Layers -/

abbrev Lay := List (Nat × Nat × BS)

def ltc : Lay → Tape
  | [] => blank
  | (k, m, s) :: r => us k (bt m s (ltc r))

/-- Digits 0 behind a block belong to it. -/
def att (k m : Nat) (s : BS) (r : Lay) : Lay :=
  match s, r with
  | .val v, (0, n, .val 0) :: r' => if fits m v then (k, m + n, .val v) :: r' else (k, m, s) :: r
  | _, _ => (k, m, s) :: r

theorem att_ok (k m : Nat) (s : BS) (r : Lay) : ltc (att k m s r) = us k (bt m s (ltc r)) := by
  unfold att
  split
  · split
    · rename_i hf
      show us k (zblk _ _ _) = us k (zblk _ _ (us 0 (zblk _ 0 _)))
      rw [zblk_ext _ _ _ _ (fits_ok hf)]; rfl
    · rfl
  · rfl

def bop (i : It) (m : Nat) (s : BS) : Option (List It × Nat × BS) :=
  match i with
  | .c n => (lks 40 n m s).map fun p => (p.1, m, p.2)
  | .e n => es n m s
  | .a => none

theorem bop_ok {i : It} {m m' : Nat} {s s' : BS} {o : List It} {X Y : Tape} (h : bop i m s = some (o, m', s'))
    (hz : ZT (exs o) X Y) : ZAns i.ex (bt m s X) (bt m' s' Y) := by
  cases i with
  | c n =>
    cases hl : lks 40 n m s with
    | none => simp [bop, hl] at h
    | some p =>
      simp only [bop, hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact lks_ok _ (o := p.1) (s' := p.2) hl hz
  | e n => exact es_ok h hz
  | a => simp [bop] at h

def feed : Nat → List It → Lay → Option Lay
  | 0, _, _ => none
  | _ + 1, [], L => some L
  | f + 1, .c n :: l, [] => if n = 0 then feed f l [] else feed f l [(0, n, .val 0)]
  | f + 1, .e n :: l, [] => if n = 0 then feed f l [] else feed f (.e (n - 1) :: l) [(1, 0, .val 0)]
  | _ + 1, .a :: _, [] => none
  | f + 1, i :: l, (k, m, s) :: r =>
    if i = .a then (if k = 1 then feed f l ((1, m + 1, sh s) :: r) else none)
    else (bop (thr k i) m s).bind fun p => (feed f p.1 r).bind fun r' => feed f l (att k p.2.1 p.2.2 r')

theorem feed_cons (f : Nat) (i : It) (l : List It) (k m : Nat) (s : BS) (r : Lay) :
    feed (f + 1) (i :: l) ((k, m, s) :: r) =
      if i = .a then (if k = 1 then feed f l ((1, m + 1, sh s) :: r) else none)
      else (bop (thr k i) m s).bind fun p => (feed f p.1 r).bind fun r' => feed f l (att k p.2.1 p.2.2 r') := by
  cases i <;> rfl

theorem growN (m n : Nat) : ZAns (rp n .C) (zblk m 0 blank) (zblk (m + n) 0 blank) := by
  induction n generalizing m with
  | zero => exact .nil _
  | succ n ih =>
    obtain ⟨j, hj⟩ := grow m
    have := ih (m + 1)
    rw [(by omega : m + 1 + n = m + (n + 1))] at this
    exact .cons hj this

theorem zans_zt : ∀ {l : List St} {X Y : Tape}, ZAns l X Y → CE l → ZT l X Y
  | _, _, _, .nil _, _ => .nil _
  | _, _, _, .cons h1 h2, hl =>
    .cons (hl _ List.mem_cons_self) h1 (zans_zt h2 (fun t ht => hl t (List.mem_cons_of_mem _ ht)))

theorem zt_concat {l1 l2 : List St} {X Y W : Tape} (h1 : ZT l1 X Y) (h2 : ZT l2 Y W) : ZT (l1 ++ l2) X W := by
  induction h1 with
  | nil => exact h2
  | cons hs h _ ih => exact .cons hs h (ih h2)
  | shift _ ih => exact .shift (ih h2)

theorem CE_ex {i : It} (h : i ≠ .a) : CE i.ex := by
  cases i with
  | c n => exact CE_rp (.inl rfl)
  | e n => exact CE_rp (.inr rfl)
  | a => exact absurd rfl h

/-- **The layered map on numbers is the machine.** -/
theorem feed_ok (f : Nat) : ∀ {l : List It} {L L' : Lay}, feed f l L = some L' → ZT (exs l) (ltc L) (ltc L') := by
  induction f with
  | zero => intro l L L' h; simp [feed] at h
  | succ f ih =>
    intro l L L' h
    match l, L, h with
    | [], L, h =>
      simp only [feed, Option.some.injEq] at h
      subst h; exact .nil _
    | .c n :: l, [], h =>
      simp only [feed] at h
      split at h
      · rename_i hn; subst hn; exact ih (l := l) h
      · have h1 := growN 0 n
        rw [Nat.zero_add] at h1
        exact zt_concat (zans_zt h1 (CE_rp (.inl rfl))) (ih h)
    | .e n :: l, [], h =>
      simp only [feed] at h
      split at h
      · rename_i hn; subst hn; exact ih (l := l) h
      · rename_i hn
        obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        exact .cons (.inr rfl) e_blank (ih h)
    | .a :: l, [], h => simp [feed] at h
    | i :: l, (k, m, s) :: r, h =>
      rw [feed_cons] at h
      split at h
      · rename_i hi; subst hi
        split at h
        · rename_i hk; subst hk
          have h1 := ih h
          refine .shift ?_
          show ZT (exs l) (app U (app (zd 0) (bt m s (ltc r)))) (ltc L')
          rw [← bt_sh]; exact h1
        · simp at h
      · rename_i hi
        cases hb : bop (thr k i) m s with
        | none => simp [hb] at h
        | some p =>
          cases hr : feed f p.1 r with
          | none => simp [hb, hr] at h
          | some r' =>
            simp only [hb, hr, Option.bind_some] at h
            have ht := thr_ok k hi
            have h1 := bop_ok (o := p.1) (m' := p.2.1) (s' := p.2.2) hb (ih hr)
            rw [← ht.1] at h1
            have h2 := us_word k i.ex (CE_ex hi) h1
            rw [← att_ok k p.2.1 p.2.2 r'] at h2
            exact zt_concat (zans_zt h2 (CE_ex hi)) (ih h)

theorem feed_zans {f : Nat} {l : List It} {L L' : Lay} (h : feed f l L = some L') (hl : CE (exs l)) :
    ZAns (exs l) (ltc L) (ltc L') := zt_zans (feed_ok f h) hl

/-- The map over `n` widths from width `k`. -/
def runC (sch : Nat → List It) : Nat → Nat → Lay → Option Lay
  | 0, _, L => some L
  | n + 1, k, L => (feed 400 (sch k) L).bind (runC sch n (k + 1))

def sch1 (k : Nat) : List It := [.e (2 ^ k), .c (3 * 2 ^ k)]

def sch3 (k : Nat) : List It :=
  [.e (W3 (vst (2 ^ k))).length, .c (2 * 2 ^ k / 27 - f3 (vst (2 ^ k)) + (W (2 * 2 ^ k % 27)).length), .e (bE (2 ^ k) / 81)]

theorem CE_exs {l : List It} (h : ∀ i ∈ l, i ≠ .a) : CE (exs l) := by
  induction l with
  | nil => intro t ht; cases ht
  | cons i l ih =>
    exact CE_append (CE_ex (h i List.mem_cons_self)) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem sch1_ex (k : Nat) : exs (sch1 k) = sched1 (2 ^ k) := by simp [sch1, exs, It.ex, sched1]

theorem sch3_ex (k : Nat) : exs (sch3 k) = sched3 (2 ^ k) := by
  have h : W3 (vst (2 ^ k)) = rp (W3 (vst (2 ^ k))).length .E :=
    List.eq_replicate_of_mem (W3_E _ (Nat.mod_lt _ (by decide)))
  simp only [sch3, exs, It.ex, sched3, List.append_nil, ← List.append_assoc]
  rw [← h]

end Trio
