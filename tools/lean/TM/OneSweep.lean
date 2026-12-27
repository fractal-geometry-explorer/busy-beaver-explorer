import TM.Insert
import TM.Untouched

/-!
# What a machine can do before it is back at the left end

`TM.Untouched` follows the run from blank tape.  This file follows a run from *any* tape on the right, blank on the
left, until the machine is *back at the left end*: in a given state, on a given symbol (a 1 unless the certificate says 0),
with only never visited blank cells to its left.  Cells carry a mark that says whether the head has been there (`Cell`): a word of cells is a number in base 4,
nearest cell in the lowest digit, digits 0, 1 = visited, 2, 3 = never visited, holding 0 or 1.

`back_first`: if a finite certificate passes the checks and the first cells on the right are of the allowed kinds, a run
that halts first comes back to the left end.  `last_visit`: a run that halts has a last visit of the left end.
-/

namespace OneSweep

open TM
open TM.Untouched (Tree)

/-- (never visited, content). -/
abbrev Cell := Bool × Bool
abbrev CTape := Nat → Cell

def num : Cell → Nat
  | (u, b) => 2 * u.toNat + b.toNat

theorem num_lt (a : Cell) : num a < 4 := by rcases a with ⟨_ | _, _ | _⟩ <;> decide
theorem num_two {a : Cell} (h : num a = 2) : a = (true, false) := by
  rcases a with ⟨_ | _, _ | _⟩ <;> first | rfl | cases h

def ccons (a : Cell) (s : CTape) : CTape
  | 0 => a
  | n + 1 => s n

def cdrop (i : Nat) (s : CTape) : CTape := fun j => s (j + i)

/-- The first `n` cells as a number. -/
def word : Nat → CTape → Nat
  | 0, _ => 0
  | n + 1, s => num (s 0) + 4 * word n (cdrop 1 s)

theorem cdrop_cdrop (i j : Nat) (s : CTape) : cdrop i (cdrop j s) = cdrop (i + j) s := by
  funext k; simp [cdrop, Nat.add_assoc]

theorem word_lt (n : Nat) (s : CTape) : word n s < 4 ^ n := by
  induction n generalizing s with
  | zero => simp [word]
  | succ n ih =>
    have := ih (cdrop 1 s); have := num_lt (s 0)
    simp only [word, Nat.pow_succ]; omega

theorem word_snoc (n : Nat) (s : CTape) : word (n + 1) s = word n s + num (s n) * 4 ^ n := by
  induction n generalizing s with
  | zero => simp [word]
  | succ n ih =>
    have e := ih (cdrop 1 s)
    have e' : word (n + 2) s = num (s 0) + 4 * word (n + 1) (cdrop 1 s) := rfl
    rw [e', e]
    have : (cdrop 1 s) n = s (n + 1) := rfl
    rw [this, word, Nat.pow_succ, Nat.mul_add, ← Nat.add_assoc]
    congr 1
    rw [← Nat.mul_assoc, Nat.mul_comm 4 (num _), Nat.mul_assoc, Nat.mul_comm 4 (4 ^ n)]

theorem word_mod (n : Nat) (s : CTape) : word (n + 1) s % 4 ^ n = word n s := by
  rw [word_snoc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (word_lt n s)]

theorem word_div (n : Nat) (s : CTape) : word (n + 1) s / 4 ^ n = num (s n) := by
  rw [word_snoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (word_lt n s), Nat.zero_add]

theorem word_push (n : Nat) (a : Cell) (s : CTape) : word n (ccons a s) = (num a + 4 * word n s) % 4 ^ n := by
  rw [← word_mod n (ccons a s)]; rfl

theorem word_head (n : Nat) (s : CTape) : word (n + 1) s % 4 = num (s 0) := by
  have := num_lt (s 0); simp only [word]; omega

theorem word_next (n : Nat) (s : CTape) :
    word (n + 1) (cdrop 1 s) = word (n + 1) s / 4 + num (s (n + 1)) * 4 ^ n := by
  have e : word (n + 1) s / 4 = word n (cdrop 1 s) := by
    have := num_lt (s 0); simp only [word]; omega
  rw [e, word_snoc]; rfl

/-! ## The marked run -/

structure CCfg (Q : Type) where
  l : CTape
  r : CTape
  st : Q

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

def cstep (c : CCfg Q) : Option (CCfg Q) :=
  match δ c.st (c.r 0).2 with
  | none => none
  | some (w, .R, s) => some ⟨ccons (false, w) c.l, cdrop 1 c.r, s⟩
  | some (w, .L, s) => some ⟨cdrop 1 c.l, ccons (c.l 0) (ccons (false, w) (cdrop 1 c.r)), s⟩

def forget (c : CCfg Q) : Cfg Q := ⟨fun n => (c.l n).2, fun n => (c.r n).2, c.st⟩

theorem forget_step (c : CCfg Q) : step δ (forget c) = (cstep δ c).map forget := by
  obtain ⟨l, r, q⟩ := c
  simp only [step, cstep, forget]
  rcases δ q (r 0).2 with _ | ⟨w, d, s⟩
  · rfl
  · cases d
    · simp only [Option.map, forget, Option.some.injEq, Cfg.mk.injEq, and_true]
      refine ⟨rfl, ?_⟩
      funext n; rcases n with _ | _ | n <;> rfl
    · simp only [Option.map, forget, Option.some.injEq, Cfg.mk.injEq, and_true]
      refine ⟨?_, rfl⟩
      funext n; rcases n with _ | n <;> rfl

/-! ## Never visited cells -/

/-- The first `n` cells of a tape. -/
def bits : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, s => s 0 :: bits n fun j => s (j + 1)

/-- Never visited cells as a word. -/
def fresh : List Bool → Nat
  | [] => 0
  | b :: l => (2 + b.toNat) + 4 * fresh l

/-- `w` occurs in the list. -/
def has (w : List Bool) : List Bool → Bool
  | [] => w.isEmpty
  | b :: l => w.isPrefixOf (b :: l) || has w l

/-- All words of `n` cells. -/
def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).flatMap fun l => [false :: l, true :: l]

theorem bits_mem (n : Nat) (s : Nat → Bool) : bits n s ∈ allBits n := by
  induction n generalizing s with
  | zero => simp [bits, allBits]
  | succ n ih =>
    refine List.mem_flatMap.mpr ⟨_, ih fun j => s (j + 1), ?_⟩
    cases h : s 0 <;> simp [bits, h]

theorem word_fresh (n : Nat) (s : Nat → Bool) : word n (fun j => (true, s j)) = fresh (bits n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have e : cdrop 1 (fun j => (true, s j)) = fun j => (true, s (j + 1)) := rfl
    simp only [word, bits, fresh, e, ih]; simp [num]

/-! ## Certificates -/

/-- Words of `a + 1` cells on the left and `b + 1` on the right.  `gl`, `gr`: words that may occur farther out, split as
(all but the last cell, last cell); `conf q h`: pairs (right word, left word) next to the head. -/
structure Cert (Q : Type) where
  a : Nat
  b : Nat
  gl : Tree
  gr : Tree
  conf : Q → Bool → Tree
  /-- The symbol under the head at the left end. -/
  hd : Bool := true

namespace Cert

variable (C : Cert Q)

def inl (g : Nat) : Bool := C.gl.mem (g % 4 ^ C.a) (g / 4 ^ C.a)
def inr (g : Nat) : Bool := C.gr.mem (g % 4 ^ C.b) (g / 4 ^ C.b)

/-- `m` never visited blank cells. -/
def blanks (m : Nat) : Nat := word m fun _ => (true, false)

/-- A step from here leads to a listed situation. -/
def good (q : Q) (h : Bool) (l r : Nat) : Bool :=
  match δ q h with
  | none => false
  | some (w, .R, p) => C.inl l && [0, 1, 2, 3].all fun y =>
      let g := r / 4 + y * 4 ^ C.b
      !C.inr g || (C.conf p (r % 4 % 2 == 1)).mem g ((w.toNat + 4 * l) % 4 ^ (C.a + 1))
  | some (w, .L, p) => C.inr r && [0, 1, 2, 3].all fun y =>
      let g := l / 4 + y * 4 ^ C.a
      !C.inl g || (C.conf p (l % 4 % 2 == 1)).mem ((w.toNat + 4 * r) % 4 ^ (C.b + 1)) g

variable [DecidableEq Q] (q₀ : Q)

/-- The situation is the left end: state `q₀` on the symbol `hd`, blank cells on the left. -/
def left (q : Q) (h : Bool) (l : Nat) : Bool := decide (q = q₀) && h == C.hd && l == blanks (C.a + 1)

def check (q : Q) : Bool := [false, true].all fun h => (C.conf q h).all fun r l => C.left q₀ q h l || C.good δ q h l r

/-- Beyond `a` never visited blank cells on the left comes another one. -/
def tails : Bool := C.gl.all fun g y => !(g == blanks C.a) || y == 2

/-- The certificate covers a start in state `q` on a cell `h`, blank on the left, when the next `b + 1` cells on the right
are of the kind `p` and all later stretches of `b + 1` cells of the kind `f`. -/
def start (q : Q) (h : Bool) (p f : List Bool → Bool) : Bool :=
  C.tails && C.inl (blanks (C.a + 1)) && (allBits (C.b + 1)).all fun w =>
    (!f w || C.inr (fresh w)) && (!p w || C.good δ q h (blanks (C.a + 1)) (fresh w))

structure Inv (c : CCfg Q) : Prop where
  near : (C.conf c.st (c.r 0).2).mem (word (C.b + 1) (cdrop 1 c.r)) (word (C.a + 1) c.l) = true
  fl : ∀ i, C.inl (word (C.a + 1) (cdrop (i + 1) c.l)) = true
  fr : ∀ i, C.inr (word (C.b + 1) (cdrop (i + 2) c.r)) = true

variable {δ C q₀}

theorem all4 {f : Nat → Bool} (h : [0, 1, 2, 3].all f = true) {a : Nat} (ha : a < 4) : f a = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  match a, ha with
  | 0, _ => exact h.1
  | 1, _ => exact h.2.1
  | 2, _ => exact h.2.2.1
  | 3, _ => exact h.2.2.2

theorem num_bit (a : Cell) : (num a % 2 == 1) = a.2 := by rcases a with ⟨_ | _, _ | _⟩ <;> rfl

omit [DecidableEq Q] in
theorem inv_step {c d : CCfg Q}
    (g : C.good δ c.st (c.r 0).2 (word (C.a + 1) c.l) (word (C.b + 1) (cdrop 1 c.r)) = true)
    (fl : ∀ i, C.inl (word (C.a + 1) (cdrop (i + 1) c.l)) = true)
    (fr : ∀ i, C.inr (word (C.b + 1) (cdrop (i + 2) c.r)) = true) (hs : cstep δ c = some d) : C.Inv d := by
  unfold good at g
  unfold cstep at hs
  rcases ht : δ c.st (c.r 0).2 with _ | ⟨w, dir, s⟩
  · rw [ht] at hs; cases hs
  · rw [ht] at hs g
    have ew : num (false, w) = w.toNat := by simp [num]
    cases dir
    · simp only [Option.some.injEq] at hs
      subst hs
      simp only [Bool.and_eq_true] at g
      have m := all4 g.2 (num_lt (c.l (C.a + 1)))
      simp only [← word_next, word_head, num_bit] at m
      rw [fl 0, ← ew, ← word_push] at m
      have m : (C.conf s (c.l 0).2).mem (word (C.b + 1) (ccons (false, w) (cdrop 1 c.r)))
          (word (C.a + 1) (cdrop 1 c.l)) = true := by simpa using m
      refine ⟨m, fun i => ?_, fun i => ?_⟩
      · have := fl (i + 1); rwa [← cdrop_cdrop] at this
      · rcases i with _ | i
        · exact g.1
        · exact fr i
    · simp only [Option.some.injEq] at hs
      subst hs
      simp only [Bool.and_eq_true] at g
      have m := all4 g.2 (num_lt (cdrop 1 c.r (C.b + 1)))
      simp only [← word_next, word_head, num_bit] at m
      have hr : C.inr (word (C.b + 1) (cdrop 1 (cdrop 1 c.r))) = true := fr 0
      rw [hr, ← ew, ← word_push] at m
      refine ⟨by simpa using m, fun i => ?_, fun i => ?_⟩
      · rcases i with _ | i
        · exact g.1
        · exact fl i
      · have := fr (i + 1); rwa [← cdrop_cdrop] at this

theorem word_blanks {m : Nat} {s : CTape} (h : word m s = blanks m) : ∀ i, i < m → s i = (true, false) := by
  induction m generalizing s with
  | zero => intro i hi; omega
  | succ m ih =>
    have a := num_lt (s 0)
    have e : num (s 0) + 4 * word m (cdrop 1 s) = 2 + 4 * blanks m := h
    intro i hi
    rcases i with _ | i
    · exact num_two (by omega)
    · exact ih (s := cdrop 1 s) (by omega) i (by omega)

theorem blanks_word {m : Nat} {s : CTape} (h : ∀ i, i < m → s i = (true, false)) : word m s = blanks m := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    show num (s 0) + 4 * word m (cdrop 1 s) = 2 + 4 * blanks m
    rw [h 0 (by omega), ih (s := cdrop 1 s) fun i hi => h (i + 1) (by omega)]; rfl

omit [DecidableEq Q] in
theorem side_blank (ht : C.tails = true) {s : CTape} (h0 : word (C.a + 1) s = blanks (C.a + 1))
    (h : ∀ i, C.inl (word (C.a + 1) (cdrop (i + 1) s)) = true) : ∀ i, s i = (true, false) := by
  have near := word_blanks h0
  have key : ∀ i, ∀ j, j < i + C.a + 1 → s j = (true, false) := by
    intro i
    induction i with
    | zero => intro j hj; exact near j (by omega)
    | succ i ih =>
      intro j hj
      by_cases hj' : j < i + C.a + 1
      · exact ih j hj'
      · have hj : j = C.a + (i + 1) := by omega
        subst hj
        have g := Tree.all_mem ht (h i)
        rw [word_mod, word_div, blanks_word (s := cdrop (i + 1) s) fun k hk => ih _ (by omega)] at g
        exact num_two (a := cdrop (i + 1) s C.a) (by simpa using g)
  intro i
  exact key i i (by omega)

end Cert

/-- At the left end: state `q₀` on the symbol `h`, blank tape on the left. -/
def AtEnd (q₀ : Q) (h : Bool) (c : Cfg Q) : Prop := c.st = q₀ ∧ c.r 0 = h ∧ ∀ i, c.l i = false

/-- The same on a 1. -/
abbrev AtLeft (q₀ : Q) (c : Cfg Q) : Prop := AtEnd q₀ true c

variable [DecidableEq Q] {δ} {C : Cert Q} {q₀ : Q}

theorem inv_run (hc : ∀ q, C.check δ q₀ q = true) (ht : C.tails = true) {n : Nat} :
    ∀ {c : CCfg Q} {d : Cfg Q}, C.Inv c → steps δ n (forget c) = some d → step δ d = none →
    ∃ m e, m ≤ n ∧ steps δ m (forget c) = some e ∧ AtEnd q₀ C.hd e := by
  induction n with
  | zero =>
    intro c d h hs hh
    cases hs
    have k := Tree.all_mem (List.all_eq_true.mp (hc c.st) (c.r 0).2 (by cases (c.r 0).2 <;> simp)) h.near
    rcases Bool.or_eq_true _ _ |>.mp k with k | k
    · simp only [Cert.left, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at k
      exact ⟨0, _, Nat.le_refl _, rfl, k.1.1, k.1.2, fun i => by
        simp [forget, Cert.side_blank ht k.2 h.fl i]⟩
    · have hd : δ c.st (c.r 0).2 = none := by
        simp only [step, forget] at hh
        rcases hd : δ c.st (c.r 0).2 with _ | ⟨w, dir, s⟩
        · rfl
        · rw [hd] at hh; cases dir <;> cases hh
      simp [Cert.good, hd] at k
  | succ n ih =>
    intro c d h hs hh
    have k := Tree.all_mem (List.all_eq_true.mp (hc c.st) (c.r 0).2 (by cases (c.r 0).2 <;> simp)) h.near
    rcases Bool.or_eq_true _ _ |>.mp k with k | k
    · simp only [Cert.left, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at k
      exact ⟨0, _, Nat.zero_le _, rfl, k.1.1, k.1.2, fun i => by
        simp [forget, Cert.side_blank ht k.2 h.fl i]⟩
    · have e := forget_step δ c
      cases hm : cstep δ c with
      | none => rw [hm] at e; have e : step δ (forget c) = none := e; simp [steps, e] at hs
      | some c' =>
        rw [hm] at e
        rw [steps_succ_of_step δ n e] at hs
        obtain ⟨m, x, h1, h2, h3⟩ := ih (Cert.inv_step k h.fl h.fr hm) hs hh
        exact ⟨m + 1, x, by omega, by rw [steps_succ_of_step δ m e]; exact h2, h3⟩

omit [DecidableEq Q] in
theorem steps_after (k : Nat) {c x : Cfg Q} (m : Nat) (h : steps δ k c = some x) : steps δ (k + m) c = steps δ m x := by
  induction k generalizing c with
  | zero => cases h; rw [Nat.zero_add]
  | succ k ih =>
    cases e : step δ c with
    | none => simp [steps, e] at h
    | some y =>
      rw [steps_succ_of_step δ k e] at h
      rw [Nat.add_right_comm, steps_succ_of_step δ _ e]
      exact ih h

/-- **One sweep.**  State `q₁`, blank on the left, the cells on the right of the kinds the certificate starts from: a run
that halts first comes back to the left end. -/
theorem back_first {q₁ : Q} (hc : ∀ q, C.check δ q₀ q = true) {p f : List Bool → Bool} {c d : Cfg Q} {n : Nat}
    (h0 : C.start δ q₁ (c.r 0) p f = true) (hq : c.st = q₁) (hl : ∀ i, c.l i = false)
    (hp : p (bits (C.b + 1) fun j => c.r (j + 1)) = true) (hf : ∀ i, f (bits (C.b + 1) fun j => c.r (j + (i + 2))) = true)
    (hs : steps δ n c = some d) (hh : step δ d = none) :
    ∃ m e, 0 < m ∧ m ≤ n ∧ steps δ m c = some e ∧ AtEnd q₀ C.hd e := by
  let c' : CCfg Q := ⟨fun _ => (true, false), fun i => (true, c.r i), c.st⟩
  have ec : forget c' = c := by
    obtain ⟨l, r, q⟩ := c
    simp only [forget, c', Cfg.mk.injEq, and_true]
    exact funext fun i => (hl i).symm
  simp only [Cert.start, Bool.and_eq_true, List.all_eq_true] at h0
  obtain ⟨⟨ht, hbl⟩, hw⟩ := h0
  have ew : ∀ i, word (C.b + 1) (cdrop i c'.r) = fresh (bits (C.b + 1) fun j => c.r (j + i)) := fun i => word_fresh _ _
  have hfr : ∀ i, C.inr (word (C.b + 1) (cdrop (i + 2) c'.r)) = true := fun i => by
    have := (hw _ (bits_mem (C.b + 1) fun j => c.r (j + (i + 2)))).1
    rw [hf i] at this; rw [ew]; simpa using this
  have hg : C.good δ c'.st (c'.r 0).2 (word (C.a + 1) c'.l) (word (C.b + 1) (cdrop 1 c'.r)) = true := by
    have eq : c'.st = q₁ := hq
    have := (hw _ (bits_mem (C.b + 1) fun j => c.r (j + 1))).2
    rw [hp] at this; rw [eq, ew]
    show C.good δ q₁ (c.r 0) (Cert.blanks (C.a + 1)) _ = true
    simpa using this
  have e := forget_step δ c'
  rw [ec] at e
  cases hm : cstep δ c' with
  | none =>
    exfalso
    unfold cstep at hm
    unfold Cert.good at hg
    rcases hd : δ c'.st (c'.r 0).2 with _ | ⟨w, dir, s⟩
    · rw [hd] at hg; cases hg
    · rw [hd] at hm; cases dir <;> cases hm
  | some x =>
    rw [hm] at e
    have e : step δ c = some (forget x) := e
    rcases n with _ | n
    · cases hs; rw [e] at hh; cases hh
    · rw [steps_succ_of_step δ n e] at hs
      obtain ⟨m, y, h1, h2, h3⟩ := inv_run hc ht (Cert.inv_step hg (fun _ => hbl) hfr hm) hs hh
      exact ⟨m + 1, y, by omega, by omega, by rw [steps_succ_of_step δ m e]; exact h2, h3⟩

omit [DecidableEq Q] in
/-- A run from the left end that halts after `n` steps has a last visit of the left end. -/
theorem last_visit {h : Bool} {n : Nat} : ∀ {c d : Cfg Q}, AtEnd q₀ h c → steps δ n c = some d → step δ d = none →
    ∃ m e, m ≤ n ∧ steps δ m c = some e ∧ AtEnd q₀ h e ∧ steps δ (n - m) e = some d ∧
      ∀ k x, 0 < k → k ≤ n - m → steps δ k e = some x → ¬ AtEnd q₀ h x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c d hq hs hh
    by_cases hb : ∃ k x, 0 < k ∧ k ≤ n ∧ steps δ k c = some x ∧ AtEnd q₀ h x
    · obtain ⟨k, x, k0, kn, hx, hx'⟩ := hb
      have hs' : steps δ (n - k) x = some d := by
        rw [← steps_after k _ hx, show k + (n - k) = n by omega, hs]
      obtain ⟨m, e, hm, he, ha, hd, hn⟩ := ih (n - k) (by omega) hx' hs' hh
      exact ⟨k + m, e, by omega, steps_seq δ hx he, ha, by rw [← Nat.sub_sub]; exact hd,
        fun j y j0 hj => hn j y j0 (by omega)⟩
    · exact ⟨0, c, Nat.zero_le _, rfl, hq, hs, fun k x k0 kn hx ha => hb ⟨k, x, k0, by omega, hx, ha⟩⟩

/-- A run and its mirror image. -/
theorem steps_mirror {δ' : Q → Bool → Option (Bool × Dir × Q)}
    (hδ : ∀ q b, δ' q b = (δ q b).map (fun t => (t.1, t.2.1.flip, t.2.2))) (n : Nat) (c : Cfg Q) :
    steps δ' n (mirrorCfg id c) = (steps δ n c).map (mirrorCfg id) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [steps, step_mirrorCfg δ δ' id hδ c]
    cases step δ c with
    | none => rfl
    | some c' => exact ih c'

end OneSweep
