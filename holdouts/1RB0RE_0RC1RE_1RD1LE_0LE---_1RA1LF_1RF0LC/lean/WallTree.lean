import Total

/-!
# The walls in a tree: most visits are never looked at

`far_ok` of `Count.lean` takes all visits between two events at once, but goes over every wall each time.  Here the walls are the
leaves of a balanced tree.  Each node keeps the carries that its walls have not done yet, the number of carries that they can
take, and their value as binary digits.  So all visits up to the next event are one addition at the root.  An event stands behind
a front part `P` of walls `0` with a gap; the return over `P` is one ordinary carry for all of `P` but its last wall (`ret_E`,
`ret_F`).  An event costs about as many operations as the tree is deep, not as many as there are walls.

`tree_ok` : a run of this program is a run of the machine.  `lfar B k s` runs until `B` steps are counted.
-/

namespace H18046

open TM

/-- The carries out of the walls `ws` when `m` come in. -/
def carry : Nat → Ws → Nat
  | m, [] => m
  | m, (s, _) :: ws => carry ((dig s + m) / 2) ws

/-- Walls in a tree.  In `node p l n v A B` the walls of `A` and then `B` have `p` carries not yet done and can take `l`;
`n` is their number and `v` their value as binary digits, both without the `p` carries. -/
inductive Tr where
  | nil
  | leaf (s : Bool) (g : Nat)
  | node (p l n v : Nat) (A B : Tr)
  deriving Inhabited

namespace Tr

/-- The walls that a tree stands for. -/
def den : Tr → Ws
  | nil => []
  | leaf s g => [(s, g)]
  | node p _ _ _ A B => bk p (den A ++ den B)

def sz : Tr → Nat
  | nil => 0
  | leaf _ _ => 1
  | node _ _ n _ _ _ => n

def vl : Tr → Nat
  | nil => 0
  | leaf s _ => dig s
  | node p _ n v _ _ => (v + p) % 2 ^ n

/-- The carries that the walls can take. -/
def cap : Tr → Nat
  | nil => 0
  | leaf s g => own s g
  | node p l _ _ _ _ => l - p

/-- The carries that come out when `m` go in. -/
@[inline] def out (m : Nat) (T : Tr) : Nat := (T.vl + m) >>> T.sz

/-- `m` carries more. -/
def add (m : Nat) : Tr → Tr
  | nil => nil
  | leaf s g => if m = 0 then leaf s g else leaf ((dig s + m) % 2 == 0) (g - (m + 1 - dig s) / 2)
  | node p l n v A B => node (p + m) l n v A B

def mk (A B : Tr) : Tr :=
  node 0 (min A.cap (((B.cap + 1) <<< A.sz) - 1 - A.vl)) (A.sz + B.sz) (A.vl + B.vl <<< A.sz) A B

/-- `mk`, turned once if the right side is too big. -/
def mkR (A B : Tr) : Tr :=
  match B with
  | node p _ _ _ B1 B2 => if 3 * A.sz + 1 < B.sz then
      let C := B1.add p; mk (mk A C) (B2.add (B1.out p)) else mk A B
  | _ => mk A B

def mkL (A B : Tr) : Tr :=
  match A with
  | node p _ _ _ A1 A2 => if 3 * B.sz + 1 < A.sz then
      let C := A1.add p; mk C (mk (A2.add (A1.out p)) B) else mk A B
  | _ => mk A B

def join : Nat → Tr → Tr → Tr
  | _, nil, B => B
  | _, A, nil => A
  | 0, A, B => mk A B
  | f + 1, A, B =>
    match A, B with
    | node p _ n _ A1 A2, B => if 3 * B.sz < n then mkR (A1.add p) (join f (A2.add (A1.out p)) B) else
        match B with
        | node q _ n' _ B1 B2 => if 3 * n < n' then mkL (join f A (B1.add q)) (B2.add (B1.out q)) else mk A B
        | _ => mk A B
    | _, node q _ n' _ B1 B2 => if 3 < n' then mkL (join f A (B1.add q)) (B2.add (B1.out q)) else mk A B
    | _, _ => mk A B

@[inline] def cat (A B : Tr) : Tr := join 200 A B
@[inline] def cons (s : Bool) (g : Nat) (A : Tr) : Tr := cat (leaf s g) A

/-- One carry goes through all these walls: they are walls `0` with a gap. -/
@[inline] def pass (T : Tr) : Bool := 1 ≤ T.cap && T.out 1 == 1

/-- The longest front part through which a carry goes, and the rest. -/
def cut : Nat → Tr → Tr × Tr
  | 0, T => (nil, T)
  | f + 1, T => if T.pass then (T, nil) else
    match T with
    | node p _ _ _ A B =>
      let A' := A.add p
      let B' := B.add (A.out p)
      if A'.pass then let x := cut f B'; (cat A' x.1, x.2) else let x := cut f A'; (x.1, cat x.2 B')
    | T => (nil, T)

def first : Nat → Tr → Option ((Bool × Nat) × Tr)
  | _, nil => none
  | _, leaf s g => some ((s, g), nil)
  | 0, _ => none
  | f + 1, node p _ _ _ A B => match first f (A.add p) with
    | some (x, A') => some (x, cat A' (B.add (A.out p)))
    | none => none

def last : Nat → Tr → Option (Tr × (Bool × Nat))
  | _, nil => none
  | _, leaf s g => some (nil, (s, g))
  | 0, _ => none
  | f + 1, node p _ _ _ A B => match last f (B.add (A.out p)) with
    | some (B', x) => some (cat (A.add p) B', x)
    | none => none

end Tr

open Tr

/-- One carry into walls that let it through. -/
@[inline] def Tr.thru (P : Tr) : Option Tr := match P with
  | nil => some nil
  | P => if 1 ≤ P.cap then some (P.add 1) else none

/-- The return over the walls `P`, all `0` with a gap. -/
def back : Nat → Tr → Md × Nat × Tr → Option (Md × Nat × Tr)
  | 0, _, _ => none
  | _ + 1, nil, x => some x
  | f + 1, P, (md, d, W) => match last 200 P with
    | none => none
    | some (P', (_, g)) => match md with
      | .E => P'.thru.map fun Q => (.E, 1, cat Q (cons true (g - 1 + d) W))
      | .F => P'.thru.map fun Q => (.F, 0, cat Q (cons true (g + d) W))
      | .C => if g = 1 then back f P' (.C, 0, cons true (d + 1) W)
        else P'.thru.map fun Q => (.F, 0, cat Q (cons true (g - 1) (cons true 2 (cons false d W))))

/-- `sweep` on a tree; `none` also if the machine halts. -/
def sweepT : Nat → Tr → Option (Md × Nat × Tr)
  | 0, _ => none
  | f + 1, T =>
    let (P, Q) := cut 200 T
    let r : Option (Md × Nat × Tr) := match first 200 Q with
      | none => if Q.sz = 0 then some (.F, 0, leaf true 1) else none
      | some ((true, c), r) => some (.E, 1, cons false (c - 1) r)
      | some ((false, _ + 1), _) => none
      | some ((false, 0), r) => match first 200 r with
        | none => if r.sz = 0 then some (.F, 0, leaf true 1) else none
        | some ((true, c), r) => some (.E, c + 1, r)
        | some ((false, b + 1), r) => (sweepT f r).map fun x => match x with
          | (.E, d, w) => (.C, b + d, w)
          | (.F, d, w) => (.E, b + 2 + d, w)
          | (.C, d, w) => (.E, b + 1, cons true 2 (cons false d w))
        | some ((false, 0), r) => match first 200 r with
          | none => if r.sz = 0 then some (.F, 0, leaf true 1) else none
          | some ((true, c), r) => some (.C, 0, cons false (c - 1) r)
          | some ((false, _ + 1), _) => none
          | some ((false, 0), r) => match first 200 r with
            | none => if r.sz = 0 then some (.F, 0, leaf true 1) else none
            | some ((true, _), _) => none
            | some ((false, g), r) => some (.F, 0, cons true 1 (cons false g r))
    r.bind (back 100000 P)

def homeT (a : Nat) : Md × Nat × Tr → Nat × Tr
  | (.E, d, w) => (a + 1 + d, w)
  | (.F, d, w) => (0, cons false (a + 1 + d) w)
  | (.C, d, w) => (0, cons false a (cons true 2 (cons false d w)))

/-- The first gap, the walls, and a number of steps that the run took at least. -/
structure Lz where
  a : Nat
  T : Tr
  t : Nat

/-- All visits that only count, or one other visit. -/
def lstep (s : Lz) : Option Lz :=
  let m := min s.T.cap (2 ^ s.T.sz - 1 - s.T.vl)
  if m = 0 then (sweepT 1000 s.T).map fun r => let h := homeT s.a r; ⟨h.1, h.2, s.t⟩
  else some ⟨s.a + 2 * m, s.T.add m, s.t + 6 * (m * (s.a + (m - 1)))⟩

/-! ## Carries on words -/

/-- The gaps are long enough for `m` carries. -/
def Ok : Nat → Ws → Prop
  | _, [] => True
  | m, (s, g) :: ws => (m = 0 ∨ (m + 1 - dig s) / 2 + (1 - (dig s + m) % 2) ≤ g) ∧ Ok ((dig s + m) / 2) ws

/-- The walls as binary digits. -/
def val : Ws → Nat
  | [] => 0
  | (s, _) :: ws => dig s + 2 * val ws

theorem dig_le (s : Bool) : dig s ≤ 1 := by cases s <;> simp [dig]

theorem dig_mod (v : Nat) : dig (v % 2 == 0) = v % 2 := by
  rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h, dig]

theorem val_lt : ∀ ws : Ws, val ws < 2 ^ ws.length
  | [] => by simp [val]
  | (s, g) :: ws => by
    have := val_lt ws; have := dig_le s
    simp only [val, List.length_cons, Nat.pow_succ]; omega

theorem carry_eq : ∀ (ws : Ws) (m : Nat), carry m ws = (val ws + m) / 2 ^ ws.length
  | [], m => by simp [carry, val]
  | (s, g) :: ws, m => by
    rw [carry, carry_eq ws, val, List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2, ← Nat.div_div_eq_div_mul]
    congr 1; omega

theorem len_bk : ∀ (ws : Ws) (m : Nat), (bk m ws).length = ws.length
  | [], _ => rfl
  | (s, g) :: ws, m => by simp [bk_cons, len_bk ws]

theorem val_bk : ∀ (ws : Ws) (m : Nat), val (bk m ws) = (val ws + m) % 2 ^ ws.length
  | [], m => by simp [val, bk, Nat.mod_one]
  | (s, g) :: ws, m => by
    rw [bk_cons, val, val_bk ws, dig_mod, val, List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mod_mul]
    have e : (dig s + 2 * val ws + m) / 2 = val ws + (dig s + m) / 2 := by omega
    rw [e]; omega

theorem val_app : ∀ a b : Ws, val (a ++ b) = val a + val b * 2 ^ a.length
  | [], b => by simp [val]
  | (s, g) :: a, b => by
    simp only [List.cons_append, val, val_app a b, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm _ 2, Nat.mul_left_comm]

theorem ok_zero : ∀ ws : Ws, Ok 0 ws
  | [] => trivial
  | (s, g) :: ws => ⟨.inl rfl, by rw [show (dig s + 0) / 2 = 0 by have := dig_le s; omega]; exact ok_zero ws⟩

theorem ok_mono : ∀ (ws : Ws) {m k : Nat}, Ok m ws → k ≤ m → Ok k ws
  | [], _, _, _, _ => trivial
  | (s, g) :: ws, m, k, h, hk => by
    have := dig_le s
    exact ⟨by have := h.1; omega, ok_mono ws h.2 (by omega)⟩

theorem ok_app : ∀ (a b : Ws) (m : Nat), Ok m (a ++ b) ↔ Ok m a ∧ Ok (carry m a) b
  | [], b, m => by simp [Ok, carry]
  | (s, g) :: a, b, m => by simp only [List.cons_append, Ok, carry, ok_app a b, and_assoc]

theorem bk_app : ∀ (a b : Ws) (m : Nat), bk m (a ++ b) = bk m a ++ bk (carry m a) b
  | [], b, m => by simp [bk, carry]
  | (s, g) :: a, b, m => by simp only [List.cons_append, bk_cons, carry, bk_app a b]

/-- Carries can be done in two parts. -/
theorem bk_add : ∀ (ws : Ws) (a b : Nat), Ok (a + b) ws → bk (a + b) ws = bk a (bk b ws) ∧ Ok a (bk b ws)
  | [], _, _, _ => ⟨rfl, trivial⟩
  | (s, g) :: ws, a, b, h => by
    have hs := dig_le s
    obtain ⟨h1, h2⟩ := h
    have e : (dig s + (a + b)) / 2 = ((dig s + b) % 2 + a) / 2 + (dig s + b) / 2 := by omega
    rw [e] at h2
    obtain ⟨i1, i2⟩ := bk_add ws _ _ h2
    simp only [bk_cons, Ok, dig_mod, e, i1]
    refine ⟨?_, by omega, i2⟩
    rw [show ((dig s + b) % 2 + a) % 2 = (dig s + (a + b)) % 2 by omega,
      show g - (a + b + 1 - dig s) / 2 = g - (b + 1 - dig s) / 2 - (a + 1 - (dig s + b) % 2) / 2 by omega]

theorem good_bk : ∀ (ws : Ws) (m : Nat), Good ws → Ok m ws → Good (bk m ws)
  | [], _, _, _ => good_nil
  | (s, g) :: ws, m, hg, h => by
    have hg := good_cons.1 hg
    rw [bk_cons]
    refine good_cons.2 ⟨fun e => ?_, good_bk ws _ hg.2 h.2⟩
    have e := eq_of_beq e
    rcases h.1 with rfl | h1
    · have := hg.1 (by cases s <;> simp [dig] at e ⊢); have := dig_le s; omega
    · omega

theorem bok_of_ok : ∀ (ws : Ws) (m : Nat), Ok m ws → carry m ws = 0 → bok m ws = true
  | [], m, _, h => by simp [carry] at h; simp [bok, h]
  | (s, g) :: ws, m, h, hc => by
    simp only [bok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨h.1, bok_of_ok ws _ h.2 hc⟩

/-- Walls `0` with a gap. -/
def AllF (ws : Ws) : Prop := ∀ x ∈ ws, x.1 = false ∧ 1 ≤ x.2

theorem allF_nil : AllF [] := by intro x h; cases h

theorem allF_app {a b : Ws} : AllF (a ++ b) ↔ AllF a ∧ AllF b := by
  simp only [AllF, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩, fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem carry_zero : ∀ ws : Ws, carry 0 ws = 0
  | [] => rfl
  | (s, g) :: ws => by rw [carry, show (dig s + 0) / 2 = 0 by have := dig_le s; omega]; exact carry_zero ws

theorem allF_of_pass : ∀ ws : Ws, Ok 1 ws → carry 1 ws = 1 → AllF ws
  | [], _, _ => allF_nil
  | (true, g) :: ws, _, h => by simp [carry, dig, carry_zero] at h
  | (false, g) :: ws, h, hc => by
    have h1 := h.1
    simp only [dig] at h1
    exact (allF_app (a := [(false, g)])).2 ⟨by intro x hx; cases List.mem_singleton.1 hx; exact ⟨rfl, by simp at h1; omega⟩,
      allF_of_pass ws h.2 hc⟩

/-! ## The trees -/

namespace Tr

def Inv : Tr → Prop
  | nil => True
  | leaf _ _ => True
  | node p l n v A B => Inv A ∧ Inv B ∧ p ≤ l ∧ n = A.sz + B.sz ∧ v = A.vl + B.vl * 2 ^ A.sz ∧ l ≤ A.cap ∧ A.out l ≤ B.cap

theorem facts : ∀ T : Tr, T.Inv → T.sz = T.den.length ∧ T.vl = val T.den ∧ Ok T.cap T.den
  | nil, _ => ⟨rfl, rfl, trivial⟩
  | leaf s g, _ => by
    refine ⟨rfl, by simp [vl, den, val], ?_, trivial⟩
    cases s <;> simp only [cap, own, dig, ite_true, Bool.false_eq_true, ite_false] <;> omega
  | node p l n v A B, h => by
    obtain ⟨hA, hB, hp, hn, hv, hl, ho⟩ := h
    obtain ⟨a1, a2, a3⟩ := facts A hA
    obtain ⟨b1, b2, b3⟩ := facts B hB
    have hn' : n = (den A ++ den B).length := by rw [hn, a1, b1, List.length_append]
    have hok : Ok l (den A ++ den B) := by
      refine (ok_app _ _ _).2 ⟨ok_mono _ a3 hl, ok_mono _ b3 ?_⟩
      rw [carry_eq, ← a1, ← a2, ← Nat.shiftRight_eq_div_pow]; exact ho
    refine ⟨by rw [den, len_bk, sz, hn'], ?_, ?_⟩
    · rw [den, val_bk, val_app, ← hn', vl, hv, a2, b2, a1]
    · have := bk_add (den A ++ den B) (l - p) p (by rw [Nat.sub_add_cancel hp]; exact hok)
      exact this.2

theorem ok_node {p l n v : Nat} {A B : Tr} (h : (node p l n v A B).Inv) : Ok l (den A ++ den B) := by
  obtain ⟨hA, hB, hp, hn, hv, hl, ho⟩ := h
  obtain ⟨a1, a2, a3⟩ := facts A hA
  refine (ok_app _ _ _).2 ⟨ok_mono _ a3 hl, ok_mono _ (facts B hB).2.2 ?_⟩
  rw [carry_eq, ← a1, ← a2, ← Nat.shiftRight_eq_div_pow]; exact ho

theorem out_eq {T : Tr} (h : T.Inv) (m : Nat) : T.out m = carry m T.den := by
  obtain ⟨a1, a2, _⟩ := facts T h
  rw [carry_eq, ← a1, ← a2, ← Nat.shiftRight_eq_div_pow]; rfl

/-- The tree stands for the walls `ws`. -/
def Is (T : Tr) (ws : Ws) : Prop := T.Inv ∧ T.den = ws

theorem is_nil : Is nil [] := ⟨trivial, rfl⟩
theorem is_leaf (s : Bool) (g : Nat) : Is (leaf s g) [(s, g)] := ⟨trivial, rfl⟩

theorem is_add {T : Tr} {ws : Ws} (h : Is T ws) {m : Nat} (hm : m ≤ T.cap) : Is (T.add m) (bk m ws) := by
  obtain ⟨h, rfl⟩ := h
  cases T with
  | nil => exact is_nil
  | leaf s g =>
    rw [den, bk_cons]
    simp only [add]
    split
    · rename_i h0; subst h0
      refine ⟨trivial, ?_⟩
      cases s <;> simp [den, dig, bk]
    · exact ⟨trivial, rfl⟩
  | node p l n v A B =>
    have hok := ok_node h
    obtain ⟨hA, hB, hp, r⟩ := h
    simp only [cap] at hm
    refine ⟨⟨hA, hB, by omega, r⟩, ?_⟩
    rw [den, ← (bk_add _ m p (ok_mono _ hok (by omega))).1, Nat.add_comm m p]; rfl

/-- The two sides of a node after its carries. -/
theorem is_open {p l n v : Nat} {A B : Tr} {ws : Ws} (h : Is (node p l n v A B) ws) :
    ∃ a b, ws = a ++ b ∧ Is (A.add p) a ∧ Is (B.add (A.out p)) b := by
  obtain ⟨⟨hA, hB, hp, hn, hv, hl, ho⟩, rfl⟩ := h
  refine ⟨_, _, ?_, is_add ⟨hA, rfl⟩ (by omega), is_add ⟨hB, rfl⟩ (Nat.le_trans ?_ ho)⟩
  · rw [out_eq hA, ← bk_app]; rfl
  · simp only [out, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right (by omega)

theorem is_mk {A B : Tr} {a b : Ws} (hA : Is A a) (hB : Is B b) : Is (mk A B) (a ++ b) := by
  obtain ⟨hA, rfl⟩ := hA; obtain ⟨hB, rfl⟩ := hB
  have hl : A.vl < 2 ^ A.sz := by obtain ⟨a1, a2, _⟩ := facts A hA; rw [a1, a2]; exact val_lt _
  refine ⟨⟨hA, hB, Nat.zero_le _, rfl, by rw [Nat.shiftLeft_eq], Nat.min_le_left _ _, ?_⟩, by rw [mk, den, bk_zero]⟩
  simp only [out, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h1 : (B.cap + 1) * 2 ^ A.sz = B.cap * 2 ^ A.sz + 2 ^ A.sz := Nat.succ_mul _ _
  exact Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm (2 ^ A.sz), Nat.succ_eq_add_one, h1]; omega))

theorem is_mkR {A B : Tr} {a b : Ws} (hA : Is A a) (hB : Is B b) : Is (mkR A B) (a ++ b) := by
  unfold mkR
  split
  · split
    · obtain ⟨x, y, rfl, hx, hy⟩ := is_open hB
      rw [← List.append_assoc]; exact is_mk (is_mk hA hx) hy
    · exact is_mk hA hB
  · exact is_mk hA hB

theorem is_mkL {A B : Tr} {a b : Ws} (hA : Is A a) (hB : Is B b) : Is (mkL A B) (a ++ b) := by
  unfold mkL
  split
  · split
    · obtain ⟨x, y, rfl, hx, hy⟩ := is_open hA
      rw [List.append_assoc]; exact is_mk hx (is_mk hy hB)
    · exact is_mk hA hB
  · exact is_mk hA hB

theorem is_join : ∀ (f : Nat) {A B : Tr} {a b : Ws}, Is A a → Is B b → Is (join f A B) (a ++ b) := by
  intro f
  induction f with
  | zero =>
    intro A B a b hA hB
    unfold join
    split
    · rw [← hA.2]; exact hB
    · rw [← hB.2, den, List.append_nil]; exact hA
    · exact is_mk hA hB
    · contradiction
  | succ f ih =>
    intro A B a b hA hB
    unfold join
    split
    · rw [← hA.2]; exact hB
    · rw [← hB.2, den, List.append_nil]; exact hA
    · contradiction
    · rename_i h _ _; obtain rfl := Nat.succ.inj h
      split
      · split
        · obtain ⟨x, y, rfl, hx, hy⟩ := is_open hA
          rw [List.append_assoc]; exact is_mkR hx (ih hy hB)
        · split
          · split
            · obtain ⟨x, y, rfl, hx, hy⟩ := is_open hB
              rw [← List.append_assoc]; exact is_mkL (ih hA hx) hy
            · exact is_mk hA hB
          · exact is_mk hA hB
      · split
        · obtain ⟨x, y, rfl, hx, hy⟩ := is_open hB
          rw [← List.append_assoc]; exact is_mkL (ih hA hx) hy
        · exact is_mk hA hB
      · exact is_mk hA hB

theorem is_cat {A B : Tr} {a b : Ws} (hA : Is A a) (hB : Is B b) : Is (cat A B) (a ++ b) := is_join _ hA hB

theorem is_cons {A : Tr} {a : Ws} (s : Bool) (g : Nat) (hA : Is A a) : Is (cons s g A) ((s, g) :: a) := is_cat (is_leaf s g) hA

theorem allF_of {T : Tr} {ws : Ws} (h : Is T ws) (hp : T.pass = true) : AllF ws := by
  obtain ⟨h, rfl⟩ := h
  simp only [pass, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  exact allF_of_pass _ (ok_mono _ (facts T h).2.2 hp.1) (by rw [← out_eq h]; exact hp.2)

theorem is_cut : ∀ (f : Nat) {T : Tr} {ws : Ws}, Is T ws → ∃ a b, ws = a ++ b ∧ Is (cut f T).1 a ∧ Is (cut f T).2 b ∧ AllF a := by
  intro f
  induction f with
  | zero => intro T ws h; exact ⟨[], ws, rfl, is_nil, h, allF_nil⟩
  | succ f ih =>
    intro T ws h
    unfold cut
    split
    · rename_i hp; exact ⟨ws, [], by simp, h, is_nil, allF_of h hp⟩
    · split
      · obtain ⟨x, y, rfl, hx, hy⟩ := is_open h
        dsimp only
        split
        · rename_i hp
          obtain ⟨c, d, rfl, h1, h2, h3⟩ := ih hy
          exact ⟨x ++ c, d, by simp, is_cat hx h1, h2, allF_app.2 ⟨allF_of hx hp, h3⟩⟩
        · obtain ⟨c, d, rfl, h1, h2, h3⟩ := ih hx
          exact ⟨c, d ++ y, by simp, h1, is_cat h2 hy, h3⟩
      · exact ⟨[], ws, rfl, is_nil, h, allF_nil⟩

theorem is_first : ∀ (f : Nat) {T T' : Tr} {ws : Ws} {x : Bool × Nat}, Is T ws → first f T = some (x, T') →
    ∃ r, ws = x :: r ∧ Is T' r := by
  intro f
  induction f with
  | zero =>
    intro T T' ws x h e
    cases T <;> simp [first] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨[], h.2.symm, is_nil⟩
  | succ f ih =>
    intro T T' ws x h e
    cases T with
    | nil => simp [first] at e
    | leaf s g => simp [first] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨[], h.2.symm, is_nil⟩
    | node p l n v A B =>
      obtain ⟨a, b, rfl, hx, hy⟩ := is_open h
      simp only [first] at e
      split at e
      · rename_i e'
        cases e
        obtain ⟨r, rfl, hr⟩ := ih hx e'
        exact ⟨r ++ b, rfl, is_cat hr hy⟩
      · cases e

theorem is_last : ∀ (f : Nat) {T T' : Tr} {ws : Ws} {x : Bool × Nat}, Is T ws → last f T = some (T', x) →
    ∃ r, ws = r ++ [x] ∧ Is T' r := by
  intro f
  induction f with
  | zero =>
    intro T T' ws x h e
    cases T <;> simp [last] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨[], h.2.symm, is_nil⟩
  | succ f ih =>
    intro T T' ws x h e
    cases T with
    | nil => simp [last] at e
    | leaf s g => simp [last] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨[], h.2.symm, is_nil⟩
    | node p l n v A B =>
      obtain ⟨a, b, rfl, hx, hy⟩ := is_open h
      simp only [last] at e
      split at e
      · rename_i e'
        cases e
        obtain ⟨r, rfl, hr⟩ := ih hy e'
        exact ⟨a ++ r, by simp, is_cat hx hr⟩
      · cases e

theorem is_empty {T : Tr} {ws : Ws} (h : Is T ws) (h0 : T.sz = 0) : ws = [] := by
  obtain ⟨h, rfl⟩ := h
  exact List.eq_nil_of_length_eq_zero (by rw [← (facts T h).1, h0])

end Tr

/-! ## The visit -/

/-- The return over walls. -/
def ret (P : Ws) (x : Md × Nat × Ws) : Md × Nat × Ws := P.foldr (fun w x => over1 (w.2 - 1) x) x

theorem sweep_ret : ∀ (P r : Ws), AllF P → sweep (P ++ r) = (sweep r).map (ret P)
  | [], r, _ => by cases h : sweep r <;> simp [ret, h]
  | (s, g) :: P, r, h => by
    obtain ⟨h1, h2⟩ := (allF_app (a := [(s, g)])).1 h
    obtain ⟨rfl, hg⟩ := h1 (s, g) (by simp)
    obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by simp at hg; omega⟩
    rw [List.cons_append, sweep, sweep_ret P r h2, Option.map_map]
    rfl

theorem ret_E : ∀ (P w : Ws), AllF P → ret P (.E, 1, w) = (.E, 1, bk 1 P ++ w)
  | [], _, _ => rfl
  | (s, g) :: P, w, h => by
    obtain ⟨h1, h2⟩ := (allF_app (a := [(s, g)])).1 h
    obtain ⟨rfl, hg⟩ := h1 (s, g) (by simp)
    have := ret_E P w h2
    simp only [ret, List.foldr_cons] at this ⊢
    rw [this, bk_cons]
    simp only [over1, dig]
    simp at hg ⊢; omega

theorem ret_F : ∀ (P w : Ws), AllF P → ret P (.F, 0, w) = (.F, 0, bk 1 P ++ w)
  | [], _, _ => rfl
  | (s, g) :: P, w, h => by
    obtain ⟨h1, h2⟩ := (allF_app (a := [(s, g)])).1 h
    obtain ⟨rfl, hg⟩ := h1 (s, g) (by simp)
    have := ret_F P w h2
    simp only [ret, List.foldr_cons] at this ⊢
    rw [this, bk_cons]
    simp only [over1, dig]
    simp at hg ⊢; omega

/-- The answer of `sweepT` stands for an answer of `sweep`. -/
def IsR (x : Md × Nat × Tr) (y : Md × Nat × Ws) : Prop := x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.Is y.2.2

theorem is_thru {P Q : Tr} {p : Ws} (h : P.Is p) (e : P.thru = some Q) : Q.Is (bk 1 p) := by
  unfold Tr.thru at e
  split at e
  · cases e; rw [← h.2]; exact Tr.is_nil
  · split at e
    · cases e; exact Tr.is_add h (by assumption)
    · cases e

theorem is_back : ∀ (f : Nat) {P : Tr} {p : Ws} {x y : Md × Nat × Tr} {x' : Md × Nat × Ws}, P.Is p → AllF p → IsR x x' →
    back f P x = some y → IsR y (ret p x') := by
  intro f
  induction f with
  | zero => intro P p x y x' _ _ _ e; simp [back] at e
  | succ f ih =>
    intro P p x y x' hP hp hx e
    obtain ⟨md, d, W⟩ := x
    obtain ⟨_, _, w⟩ := x'
    obtain ⟨rfl, rfl, hw⟩ := hx
    simp only at hw
    unfold back at e
    split at e
    · contradiction
    · cases e; rw [← hP.2]; exact ⟨rfl, rfl, hw⟩
    · rename_i h1 _ h2; obtain rfl := Nat.succ.inj h1; cases h2
      split at e
      · cases e
      · rename_i P' s g el
        obtain ⟨r, rfl, hr⟩ := Tr.is_last _ hP el
        obtain ⟨hr', hg⟩ := allF_app.1 hp
        have hg := (hg (s, g) (by simp)).2
        simp only at hg
        have er : ∀ z, ret (r ++ [(s, g)]) z = ret r (over1 (g - 1) z) := fun z => by simp [ret]
        rw [er]
        split at e
        · simp only [Option.map_eq_some_iff] at e
          obtain ⟨Q, hQ, rfl⟩ := e
          rw [over1, ret_E _ _ hr']
          exact ⟨rfl, rfl, Tr.is_cat (is_thru hr hQ) (Tr.is_cons _ _ hw)⟩
        · simp only [Option.map_eq_some_iff] at e
          obtain ⟨Q, hQ, rfl⟩ := e
          rw [over1, ret_F _ _ hr', show g - 1 + 1 + d = g + d by omega]
          exact ⟨rfl, rfl, Tr.is_cat (is_thru hr hQ) (Tr.is_cons _ _ hw)⟩
        · split at e
          · rename_i g1
            rw [over1, ite_eq_left (by omega)]
            exact ih hr hr' ⟨rfl, rfl, Tr.is_cons _ _ hw⟩ e
          · simp only [Option.map_eq_some_iff] at e
            obtain ⟨Q, hQ, rfl⟩ := e
            rw [over1, ite_eq_right (by omega), ret_F _ _ hr']
            exact ⟨rfl, rfl, Tr.is_cat (is_thru hr hQ) (Tr.is_cons _ _ (Tr.is_cons _ _ (Tr.is_cons _ _ hw)))⟩

theorem is_sweep : ∀ (f : Nat) {T : Tr} {ws : Ws} {x : Md × Nat × Tr}, T.Is ws → sweepT f T = some x →
    ∃ y, sweep ws = some y ∧ IsR x y := by
  intro f
  induction f with
  | zero => intro T ws x _ e; simp [sweepT] at e
  | succ f ih =>
    intro T ws x h e
    obtain ⟨p, q, rfl, hP, hQ, hp⟩ := Tr.is_cut 200 h
    unfold sweepT at e
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨z, hz, e⟩ := e
    suffices hs : ∃ y, sweep q = some y ∧ IsR z y by
      obtain ⟨y, h1, h2⟩ := hs
      exact ⟨_, by rw [sweep_ret _ _ hp, h1]; rfl, is_back _ hP hp h2 e⟩
    have one : IsR (.F, 0, Tr.leaf true 1) (.F, 0, [(true, 1)]) := ⟨rfl, rfl, Tr.is_leaf _ _⟩
    clear e h hP hp
    split at hz
    · split at hz
      · rename_i h0; cases hz; rw [Tr.is_empty hQ h0]; exact ⟨_, rfl, one⟩
      · cases hz
    · rename_i e1; obtain ⟨r, rfl, hr⟩ := Tr.is_first _ hQ e1
      cases hz; exact ⟨_, rfl, rfl, rfl, Tr.is_cons _ _ hr⟩
    · cases hz
    · rename_i e1; obtain ⟨r, rfl, hr⟩ := Tr.is_first _ hQ e1
      split at hz
      · split at hz
        · rename_i h0; cases hz; rw [Tr.is_empty hr h0]; exact ⟨_, rfl, one⟩
        · cases hz
      · rename_i e2; obtain ⟨r2, rfl, hr2⟩ := Tr.is_first _ hr e2
        cases hz; exact ⟨_, rfl, rfl, rfl, hr2⟩
      · rename_i e2; obtain ⟨r2, rfl, hr2⟩ := Tr.is_first _ hr e2
        simp only [Option.map_eq_some_iff] at hz
        obtain ⟨x2, hx, rfl⟩ := hz
        obtain ⟨⟨md, d, w⟩, h1, h2⟩ := ih hr2 hx
        obtain ⟨md', d', W⟩ := x2
        obtain ⟨rfl, rfl, hw⟩ := h2
        refine ⟨_, by rw [sweep, h1]; rfl, ?_⟩
        cases md' with
        | E => exact ⟨rfl, rfl, hw⟩
        | F => exact ⟨rfl, rfl, hw⟩
        | C => exact ⟨rfl, rfl, Tr.is_cons _ _ (Tr.is_cons _ _ hw)⟩
      · rename_i e2; obtain ⟨r2, rfl, hr2⟩ := Tr.is_first _ hr e2
        split at hz
        · split at hz
          · rename_i h0; cases hz; rw [Tr.is_empty hr2 h0]; exact ⟨_, rfl, one⟩
          · cases hz
        · rename_i e3; obtain ⟨r3, rfl, hr3⟩ := Tr.is_first _ hr2 e3
          cases hz; exact ⟨_, rfl, rfl, rfl, Tr.is_cons _ _ hr3⟩
        · cases hz
        · rename_i e3; obtain ⟨r3, rfl, hr3⟩ := Tr.is_first _ hr2 e3
          split at hz
          · split at hz
            · rename_i h0; cases hz; rw [Tr.is_empty hr3 h0]; exact ⟨_, rfl, one⟩
            · cases hz
          · cases hz
          · rename_i e4; obtain ⟨r4, rfl, hr4⟩ := Tr.is_first _ hr3 e4
            cases hz; exact ⟨_, rfl, rfl, rfl, Tr.is_cons _ _ (Tr.is_cons _ _ hr4)⟩

/-- `home` without the cut at the end of the tape. -/
def homeL (a : Nat) : Md × Nat × Ws → Nat × Ws
  | (.E, d, w) => (a + 1 + d, w)
  | (.F, d, w) => (0, (false, a + 1 + d) :: w)
  | (.C, d, w) => (0, (false, a) :: (true, 2) :: (false, d) :: w)

theorem visit_ok {a : Nat} {ws : Ws} {y : Md × Nat × Ws} (hg : Good ws) (h : sweep ws = some y) :
    Good (homeL a y).2 ∧ Rw 0 a ws (homeL a y).1 (homeL a y).2 := by
  have hd := sweep_does ws hg
  rw [h] at hd
  have hl := vstep_lands (a, ws) _ ⟨hg, rfl⟩
  rw [vstep, h] at hl
  obtain ⟨c, ⟨n, hn⟩, _, rfl⟩ := hl
  obtain ⟨md, d, w⟩ := y
  refine ⟨?_, n + 1, Nat.zero_le _, ?_⟩
  · cases md with
    | E => exact hd.2.2
    | F => exact good_cons.2 ⟨by simp, hd.2⟩
    | C => exact good_cons.2 ⟨by simp, good_cons.2 ⟨by simp, good_cons.2 ⟨by simp, hd.2⟩⟩⟩
  · cases md <;> simpa only [home, homeL, visitR, trimF_eq, encW_trimW] using hn

/-! ## The run -/

def Fits (s : Lz) : Prop := s.T.Inv ∧ Good s.T.den

theorem lstep_ok {s s' : Lz} (hs : Fits s) (h : lstep s = some s') :
    Fits s' ∧ ∃ u, s'.t = s.t + u ∧ Rw u s.a s.T.den s'.a s'.T.den := by
  obtain ⟨hi, hg⟩ := hs
  unfold lstep at h
  dsimp only at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨md, d, W⟩, hx, rfl⟩ := h
    obtain ⟨⟨_, _, w⟩, h1, rfl, rfl, hw⟩ := is_sweep _ ⟨hi, rfl⟩ hx
    obtain ⟨g1, g2⟩ := visit_ok (a := s.a) hg h1
    have key : (homeT s.a (md, d, W)).1 = (homeL s.a (md, d, w)).1 ∧ (homeT s.a (md, d, W)).2.Is (homeL s.a (md, d, w)).2 := by
      cases md with
      | E => exact ⟨rfl, hw⟩
      | F => exact ⟨rfl, Tr.is_cons _ _ hw⟩
      | C => exact ⟨rfl, Tr.is_cons _ _ (Tr.is_cons _ _ (Tr.is_cons _ _ hw))⟩
    obtain ⟨k1, k2, k3⟩ := key
    refine ⟨⟨k2, by rw [k3]; exact g1⟩, 0, rfl, ?_⟩
    simp only [k1, k3]; exact g2
  · cases h
    obtain ⟨a1, a2, a3⟩ := Tr.facts _ hi
    have hl := val_lt s.T.den
    rw [← a1, ← a2] at hl
    have hm := Nat.min_le_left s.T.cap (2 ^ s.T.sz - 1 - s.T.vl)
    have hr := Nat.min_le_right s.T.cap (2 ^ s.T.sz - 1 - s.T.vl)
    generalize min s.T.cap (2 ^ s.T.sz - 1 - s.T.vl) = m at hm hr ⊢
    obtain ⟨b1, b2⟩ := Tr.is_add ⟨hi, rfl⟩ hm
    have hok := ok_mono _ a3 hm
    refine ⟨⟨b1, by rw [b2]; exact good_bk _ _ hg hok⟩, _, rfl, ?_⟩
    simp only [b2]
    exact bk_ok _ _ _ (bok_of_ok _ _ hok (by rw [carry_eq, ← a1, ← a2]; exact Nat.div_eq_of_lt (by omega)))

/-- Whether the run takes at least `B` steps, with at most `k` moves. -/
def lfar (B : Nat) : Nat → Lz → Bool
  | 0, _ => false
  | k + 1, s => if B ≤ s.t then true else match lstep s with
    | none => false
    | some s' => lfar B k s'

theorem lfar_ok (B : Nat) : ∀ (k : Nat) (s : Lz), Fits s → lfar B k s = true →
    ∃ u a ws, B ≤ s.t + u ∧ Rw u s.a s.T.den a ws := by
  intro k
  induction k with
  | zero => intro s _ h; cases h
  | succ k ih =>
    intro s hs h
    unfold lfar at h
    split at h
    · exact ⟨0, _, _, by omega, 0, Nat.le_refl _, rfl⟩
    · split at h
      · cases h
      · rename_i s' e
        obtain ⟨h1, u, h2, h3⟩ := lstep_ok hs e
        obtain ⟨v, a, ws, h4, h5⟩ := ih s' h1 h
        exact ⟨u + v, a, ws, by omega, h3.trans h5⟩

def ofWs : Ws → Tr
  | [] => .nil
  | (s, g) :: ws => Tr.cons s g (ofWs ws)

theorem is_ofWs : ∀ ws : Ws, (ofWs ws).Is ws
  | [] => Tr.is_nil
  | (_, _) :: ws => Tr.is_cons _ _ (is_ofWs ws)

/-- **Bounded run**: if the run from the word `w` of a visit that is reached takes at least `B` steps, the machine does not halt in
its first `B` steps from that start. -/
theorem tree_ok {k B n : Nat} {q : St} {w : Nat × Ws} (hg : Good w.2)
    (hr : TM.steps trans n (blankCfg q) = some ⟨blank, visitR w.1 w.2, .F⟩) (h : lfar B k ⟨w.1, ofWs w.2, 0⟩ = true) :
    ∀ t, t ≤ B → ∃ c, TM.steps trans t (blankCfg q) = some c := by
  obtain ⟨i1, i2⟩ := is_ofWs w.2
  obtain ⟨u, a, ws, h1, m, h2, h3⟩ := lfar_ok B k _ ⟨i1, by rw [i2]; exact hg⟩ h
  simp only [i2] at h1 h3
  exact TM.PowSieve.runs_to fun _ => ⟨_, _, by omega, steps_seq trans hr h3⟩

theorem no_halt_tree : ∀ t, t ≤ 10 ^ 30 → ∃ c, TM.steps trans t (blankCfg .A) = some c :=
  tree_ok (k := 3000) (by simp [Good, w0]) reach_w0 (by decide +kernel)

end H18046

#print axioms H18046.no_halt_tree
