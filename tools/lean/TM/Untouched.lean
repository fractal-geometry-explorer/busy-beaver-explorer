import TM.Basic

/-!
# Machines that can only halt on untouched tape

The run from blank tape is followed on *marked* tape: a cell is `some b` or `none`, and `none` means that the head has
never been there (it reads as 0; every step writes `some _`).  `halt_from_blank` says: if a finite certificate passes
`Cert.check` for every state and the machine halts, then at the halt the head stands on a cell it has never visited, and
all cells beyond it on one side have never been visited either.

The certificate is a closed set of an n-gram closure with three cell values.  A word of `n` cells is a number in base 4,
nearest cell in the lowest digit, with digits 0, 1 and 2 = never visited.  The certificate lists

* for each state and head cell, the pairs (left word, right word) of the `n` nearest cells on both sides, and
* the words of `n` consecutive cells that may occur farther out, on the left and on the right.

`tools/haltside/lean_cert.py` writes certificates.
-/

namespace TM.Untouched

open TM

abbrev MTape := Nat → Option Bool

/-- A configuration on marked tape; as in `Cfg`, the head is on `r 0`. -/
structure MCfg (Q : Type) where
  l : MTape
  r : MTape
  st : Q

def mcons (a : Option Bool) (s : MTape) : MTape
  | 0 => a
  | n + 1 => s n

/-- Drop the first `i` cells. -/
def mdrop (i : Nat) (s : MTape) : MTape := fun j => s (j + i)

/-- What the machine reads in a cell. -/
def rd (a : Option Bool) : Bool := a.getD false

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

def mstep (c : MCfg Q) : Option (MCfg Q) :=
  match δ c.st (rd (c.r 0)) with
  | none => none
  | some (w, .R, s) => some ⟨mcons (some w) c.l, mdrop 1 c.r, s⟩
  | some (w, .L, s) => some ⟨mdrop 1 c.l, mcons (c.l 0) (mcons (some w) (mdrop 1 c.r)), s⟩

def msteps : Nat → MCfg Q → Option (MCfg Q)
  | 0, c => some c
  | n + 1, c => (mstep δ c).bind (msteps n)

/-- Blank tape, nothing visited. -/
def minit (q : Q) : MCfg Q := ⟨fun _ => none, fun _ => none, q⟩

/-- Forget the marks. -/
def forget (c : MCfg Q) : Cfg Q := ⟨fun n => rd (c.l n), fun n => rd (c.r n), c.st⟩

theorem forget_step (c : MCfg Q) : step δ (forget c) = (mstep δ c).map forget := by
  obtain ⟨l, r, q⟩ := c
  simp only [step, mstep, forget]
  rcases δ q (rd (r 0)) with _ | ⟨w, d, s⟩
  · rfl
  · cases d
    · simp only [Option.map, forget, Option.some.injEq, Cfg.mk.injEq, and_true]
      refine ⟨rfl, ?_⟩
      funext n; rcases n with _ | _ | n <;> rfl
    · simp only [Option.map, forget, Option.some.injEq, Cfg.mk.injEq, and_true]
      refine ⟨?_, rfl⟩
      funext n; rcases n with _ | n <;> rfl

theorem forget_steps (n : Nat) (c : MCfg Q) : steps δ n (forget c) = (msteps δ n c).map forget := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have h := forget_step δ c
    cases hm : mstep δ c with
    | none =>
      rw [hm] at h
      have h : step δ (forget c) = none := h
      simp [steps, msteps, hm, h]
    | some d =>
      rw [hm] at h
      rw [steps_succ_of_step δ n h]
      simpa [msteps, hm] using ih d

/-! ## Words as numbers -/

def num : Option Bool → Nat
  | some false => 0
  | some true => 1
  | none => 2

/-- The first `n` cells, nearest in the lowest base-4 digit. -/
def word : Nat → MTape → Nat
  | 0, _ => 0
  | n + 1, s => num (s 0) + 4 * word n (mdrop 1 s)

theorem num_lt (a : Option Bool) : num a < 3 := by rcases a with _ | _ | _ <;> decide

theorem num_eq_two {a : Option Bool} (h : num a = 2) : a = none := by
  rcases a with _ | _ | _
  · rfl
  · cases h
  · cases h

theorem mdrop_mdrop (i j : Nat) (s : MTape) : mdrop i (mdrop j s) = mdrop (i + j) s := by
  funext k; simp [mdrop, Nat.add_assoc]

theorem word_lt (n : Nat) (s : MTape) : word n s < 4 ^ n := by
  induction n generalizing s with
  | zero => simp [word]
  | succ n ih =>
    have := ih (mdrop 1 s); have := num_lt (s 0)
    simp only [word, Nat.pow_succ]; omega

/-- A word is its first `n` cells and the last one. -/
theorem word_snoc (n : Nat) (s : MTape) : word (n + 1) s = word n s + num (s n) * 4 ^ n := by
  induction n generalizing s with
  | zero => simp [word]
  | succ n ih =>
    have e := ih (mdrop 1 s)
    have e' : word (n + 2) s = num (s 0) + 4 * word (n + 1) (mdrop 1 s) := rfl
    rw [e', e]
    have : (mdrop 1 s) n = s (n + 1) := rfl
    rw [this, word, Nat.pow_succ, Nat.mul_add, ← Nat.add_assoc]
    congr 1
    rw [← Nat.mul_assoc, Nat.mul_comm 4 (num _), Nat.mul_assoc, Nat.mul_comm 4 (4 ^ n)]

theorem word_mod (n : Nat) (s : MTape) : word (n + 1) s % 4 ^ n = word n s := by
  rw [word_snoc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (word_lt n s)]

theorem word_div (n : Nat) (s : MTape) : word (n + 1) s / 4 ^ n = num (s n) := by
  rw [word_snoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (word_lt n s), Nat.zero_add]

/-- Pushing a cell in front of a word. -/
theorem word_push (n : Nat) (a : Option Bool) (s : MTape) :
    word n (mcons a s) = (num a + 4 * word n s) % 4 ^ n := by
  rw [← word_mod n (mcons a s)]; rfl

theorem word_head (n : Nat) (s : MTape) : word (n + 1) s % 4 = num (s 0) := by
  have := num_lt (s 0); simp only [word]; omega

theorem word_next (n : Nat) (s : MTape) :
    word (n + 1) (mdrop 1 s) = word (n + 1) s / 4 + num (s (n + 1)) * 4 ^ n := by
  have e : word (n + 1) s / 4 = word n (mdrop 1 s) := by
    have := num_lt (s 0); simp only [word]; omega
  rw [e, word_snoc]; rfl

/-! ## Certificates -/

/-- A search tree: keys with a list of numbers each. -/
inductive Tree where
  | e
  | n (a : Tree) (k : Nat) (v : List Nat) (b : Tree)

namespace Tree

def all (p : Nat → Nat → Bool) : Tree → Bool
  | e => true
  | n a k v b => a.all p && v.all (p k) && b.all p

def mem (x y : Nat) : Tree → Bool
  | e => false
  | n a k v b => if x < k then a.mem x y else if k < x then b.mem x y else v.contains y

theorem all_mem {p : Nat → Nat → Bool} {t : Tree} (h : t.all p = true) {x y : Nat} (hm : t.mem x y = true) :
    p x y = true := by
  induction t with
  | e => cases hm
  | n a k v b iha ihb =>
    simp only [all, Bool.and_eq_true] at h
    simp only [mem] at hm
    split at hm
    · exact iha h.1.1 hm
    · split at hm
      · exact ihb h.2 hm
      · have e : x = k := by omega
        subst e
        exact List.all_eq_true.mp h.1.2 y (by simpa using hm)

end Tree

/-- A certificate for words of `m + 1` cells.  `grams true` lists the words that may occur farther out on the right,
`grams false` on the left, split as (first `m` cells, last cell); `conf q h` lists the pairs (left word, right word) seen in
state `q` with the cell `h` under the head; `side d` says whether a halt with untouched tape on that side is allowed. -/
structure Cert (Q : Type) where
  m : Nat
  side : Bool → Bool
  grams : Bool → Tree
  conf : Q → Nat → Tree

namespace Cert

variable (C : Cert Q)

def gram (d : Bool) (g : Nat) : Bool := (C.grams d).mem (g % 4 ^ C.m) (g / 4 ^ C.m)

/-- The word of `m` untouched cells. -/
def none (m : Nat) : Nat := word m fun _ => .none

/-- One situation is fine: a halt is on untouched tape, a step leads only to listed situations. -/
def good (q : Q) (h l r : Nat) : Bool :=
  match δ q (h == 1) with
  | .none => h == 2 && ((C.side true && r == none (C.m + 1)) || (C.side false && l == none (C.m + 1)))
  | some (w, .R, p) => C.gram false l && [0, 1, 2].all fun y =>
      let g := r / 4 + y * 4 ^ C.m
      !C.gram true g || (C.conf p (r % 4)).mem ((num (some w) + 4 * l) % 4 ^ (C.m + 1)) g
  | some (w, .L, p) => C.gram true r && [0, 1, 2].all fun y =>
      let g := l / 4 + y * 4 ^ C.m
      !C.gram false g || (C.conf p (l % 4)).mem g ((num (some w) + 4 * r) % 4 ^ (C.m + 1))

/-- Beyond `m` untouched cells comes an untouched cell. -/
def tails (d : Bool) : Bool := (C.grams d).all fun g y => !(g == none C.m) || y == 2

def check (q : Q) : Bool := [0, 1, 2].all fun h => (C.conf q h).all (C.good δ q h)

def start (q : Q) : Bool :=
  C.tails true && C.tails false && C.gram true (none (C.m + 1)) && C.gram false (none (C.m + 1)) &&
    (C.conf q 2).mem (none (C.m + 1)) (none (C.m + 1))

structure Inv (c : MCfg Q) : Prop where
  near : (C.conf c.st (num (c.r 0))).mem (word (C.m + 1) c.l) (word (C.m + 1) (mdrop 1 c.r)) = true
  left : ∀ i, C.gram false (word (C.m + 1) (mdrop (i + 1) c.l)) = true
  right : ∀ i, C.gram true (word (C.m + 1) (mdrop (i + 2) c.r)) = true

theorem all3 {f : Nat → Bool} (h : [0, 1, 2].all f = true) {a : Nat} (ha : a < 3) : f a = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  match a, ha with
  | 0, _ => exact h.1
  | 1, _ => exact h.2.1
  | 2, _ => exact h.2.2

variable {δ C}

theorem num_beq (a : Option Bool) : (num a == 1) = rd a := by rcases a with _ | _ | _ <;> rfl

theorem inv_good (hc : ∀ q, C.check δ q = true) {c : MCfg Q} (h : C.Inv c) :
    C.good δ c.st (num (c.r 0)) (word (C.m + 1) c.l) (word (C.m + 1) (mdrop 1 c.r)) = true :=
  Tree.all_mem (all3 (hc c.st) (num_lt (c.r 0))) h.near

theorem inv_step (hc : ∀ q, C.check δ q = true) {c d : MCfg Q} (h : C.Inv c) (hs : mstep δ c = some d) : C.Inv d := by
  have g := inv_good hc h
  unfold good at g
  rw [num_beq] at g
  unfold mstep at hs
  rcases ht : δ c.st (rd (c.r 0)) with _ | ⟨w, dir, s⟩
  · rw [ht] at hs; cases hs
  · rw [ht] at hs g
    cases dir
    · simp only [Option.some.injEq] at hs
      subst hs
      simp only [Bool.and_eq_true] at g
      have m := all3 g.2 (num_lt (c.l (C.m + 1)))
      simp only [← word_next, word_head] at m
      have hl : C.gram false (word (C.m + 1) (mdrop 1 c.l)) = true := h.left 0
      rw [hl, ← word_push] at m
      have m : (C.conf s (num (c.l 0))).mem (word (C.m + 1) (mdrop 1 c.l))
          (word (C.m + 1) (mcons (some w) (mdrop 1 c.r))) = true := by simpa using m
      refine ⟨m, fun i => ?_, fun i => ?_⟩
      · have := h.left (i + 1); rwa [← mdrop_mdrop] at this
      · rcases i with _ | i
        · exact g.1
        · exact h.right i
    · simp only [Option.some.injEq] at hs
      subst hs
      simp only [Bool.and_eq_true] at g
      have m := all3 g.2 (num_lt (mdrop 1 c.r (C.m + 1)))
      simp only [← word_next, word_head] at m
      have hr : C.gram true (word (C.m + 1) (mdrop 1 (mdrop 1 c.r))) = true := h.right 0
      rw [hr, ← word_push] at m
      refine ⟨by simpa using m, fun i => ?_, fun i => ?_⟩
      · rcases i with _ | i
        · exact g.1
        · exact h.left i
      · have := h.right (i + 1); rwa [← mdrop_mdrop] at this

theorem inv_init {q : Q} (h : C.start q = true) : C.Inv (minit q) := by
  simp only [start, Bool.and_eq_true] at h
  exact ⟨h.2, fun _ => h.1.2, fun _ => h.1.1.2⟩

theorem inv_run (hc : ∀ q, C.check δ q = true) {n : Nat} {c d : MCfg Q} (h : C.Inv c) (hs : msteps δ n c = some d) :
    C.Inv d := by
  induction n generalizing c with
  | zero => cases hs; exact h
  | succ n ih =>
    cases hm : mstep δ c with
    | none => simp [msteps, hm] at hs
    | some e => exact ih (inv_step hc h hm) (by simpa [msteps, hm] using hs)

theorem word_none {m : Nat} {s : MTape} (h : word m s = none m) : ∀ i, i < m → s i = .none := by
  induction m generalizing s with
  | zero => intro i hi; omega
  | succ m ih =>
    have a := num_lt (s 0)
    have e : num (s 0) + 4 * word m (mdrop 1 s) = 2 + 4 * none m := h
    intro i hi
    rcases i with _ | i
    · exact num_eq_two (by omega)
    · exact ih (s := mdrop 1 s) (by omega) i (by omega)

theorem none_word {m : Nat} {s : MTape} (h : ∀ i, i < m → s i = .none) : word m s = none m := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    show num (s 0) + 4 * word m (mdrop 1 s) = 2 + 4 * none m
    rw [h 0 (by omega), ih (s := mdrop 1 s) fun i hi => h (i + 1) (by omega)]; rfl

/-- If the nearest word is untouched, the whole side is. -/
theorem side_none {d : Bool} (ht : C.tails d = true) {s : MTape} (h0 : word (C.m + 1) s = none (C.m + 1))
    (h : ∀ i, C.gram d (word (C.m + 1) (mdrop (i + 1) s)) = true) : ∀ i, s i = .none := by
  have near := word_none h0
  have key : ∀ i, ∀ j, j < i + C.m + 1 → s j = .none := by
    intro i
    induction i with
    | zero => intro j hj; exact near j (by omega)
    | succ i ih =>
      intro j hj
      by_cases hj' : j < i + C.m + 1
      · exact ih j hj'
      · have hj : j = C.m + (i + 1) := by omega
        subst hj
        have g := Tree.all_mem ht (h i)
        rw [word_mod, word_div, none_word (s := mdrop (i + 1) s) fun k hk => ih _ (by omega)] at g
        exact num_eq_two (a := mdrop (i + 1) s C.m) (by simpa using g)
  intro i
  exact key i i (by omega)

/-- Where the marked run can halt. -/
def AtUntouched (C : Cert Q) (d : MCfg Q) : Prop :=
  d.r 0 = .none ∧ ((C.side true = true ∧ ∀ i, d.r i = .none) ∨ (C.side false = true ∧ ∀ i, d.l i = .none))

theorem halt_marked (hc : ∀ q, C.check δ q = true) {q : Q} (h0 : C.start q = true) {n : Nat} {d : MCfg Q}
    (hs : msteps δ n (minit q) = some d) (hh : mstep δ d = .none) : C.AtUntouched d := by
  have h := inv_run hc (inv_init h0) hs
  have g := inv_good hc h
  simp only [start, Bool.and_eq_true] at h0
  unfold good at g
  rw [num_beq] at g
  have ht : δ d.st (rd (d.r 0)) = .none := by
    unfold mstep at hh
    rcases ht : δ d.st (rd (d.r 0)) with _ | ⟨w, dir, s⟩
    · rfl
    · rw [ht] at hh; cases dir <;> cases hh
  rw [ht] at g
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at g
  have hd := num_eq_two g.1
  refine ⟨hd, g.2.imp (fun ⟨a, b⟩ => ⟨a, fun i => ?_⟩) (fun ⟨a, b⟩ => ⟨a, side_none h0.1.1.1.2 b h.left⟩)⟩
  rcases i with _ | i
  · exact hd
  · exact side_none (s := mdrop 1 d.r) h0.1.1.1.1 b (fun i => by rw [mdrop_mdrop]; exact h.right i) i

/-- If the run from blank tape halts in `c` after `n` steps, the marked run reaches the same configuration, and there the
head cell and everything beyond it on an allowed side have never been visited. -/
theorem halt_from_blank (hc : ∀ q, C.check δ q = true) {q : Q} (h0 : C.start q = true) {n : Nat} {c : Cfg Q}
    (hs : steps δ n (blankCfg q) = some c) (hh : step δ c = .none) :
    ∃ d, msteps δ n (minit q) = some d ∧ forget d = c ∧ C.AtUntouched d := by
  have e := forget_steps δ n (minit q)
  have hi : forget (minit q) = blankCfg q := rfl
  rw [hi, hs] at e
  cases hm : msteps δ n (minit q) with
  | none => rw [hm] at e; cases e
  | some d =>
    rw [hm] at e
    have e : c = forget d := by simpa using e
    subst e
    refine ⟨d, rfl, rfl, halt_marked hc h0 hm ?_⟩
    have := forget_step δ d
    rw [hh] at this
    cases hd : mstep δ d with
    | none => rfl
    | some x => rw [hd] at this; cases this

end Cert

end TM.Untouched
