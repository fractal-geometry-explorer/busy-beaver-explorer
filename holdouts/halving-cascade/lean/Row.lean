import FarEnd
import Std.Data.HashMap

/-!
# A row of walls, many sweeps at once

Far from the ends the tape is long stretches of ground with small groups of walls between them.  A group sees from its left only
letters and hands letters on to its right, so it is a small automaton: what it does with up to eight letters is worked out once
(`few`) and remembered with its proof (`Mem`).  `run` lets a whole row answer a word of letters, one group after the other; if the ground
beside a group gets too short for that, the word is halved, and at a single letter the group is joined with its right neighbour.
The left end of the tape writes the letters (`Src`).  `play` counts the steps, `play_ok` says that the machine makes them.

Unproved choices (how to look for repeated words, where to cut) are checked when they are used.
-/

namespace Walls

open TM

variable {Q : Type} [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q)) (b a f : Q)

/-! ## What a group does with a few letters -/

def lead : List Bool → Nat × List Bool
  | false :: true :: false :: true :: r => let p := lead r; (p.1 + 1, p.2)
  | r => (0, r)

def leadR : List Bool → Nat × List Bool
  | true :: false :: true :: false :: r => let p := leadR r; (p.1 + 1, p.2)
  | r => (0, r)

/-- Takes the ground at both ends of a word away. -/
def strip (W : List Bool) : Nat × List Bool × Nat :=
  let p := lead W; let q := leadR p.2.reverse; (p.1, q.2.reverse, q.1)

/-- The ground that is set at each side of a group for the letters `c`, in fours of cells. -/
def pad (c : Nat) : Nat := if c < 4 then 2 else if c < 32 then 3 else 4

variable {δ b a f}

set_option linter.unusedSectionVars false

/-- With the ground `pad c` at both sides the group `w` answers the letters `c`, becomes `w'` with the ground `p` and `q` at its sides, and
hands on the letters `o`. -/
def Acts (δ : Q → Bool → Option (Bool × Dir × Q)) (b a f : Q) (w : List Bool) (c : Nat) (w' : List Bool) (p q o : Nat) : Prop :=
  0 < o ∧ ∀ {U U' : Tape} {k : Nat}, Seq δ b a f (dec o) U U' k →
    Seq δ b a f (dec c) (rep (pad c) G (app w (rep (pad c) G U))) (rep p G (app w' (rep q G U'))) k

variable (δ b a f) in
structure Few (w : List Bool) (c : Nat) where
  w' : List Bool
  p : Nat
  q : Nat
  o : Nat
  ok : Acts δ b a f w c w' p q o

/-- Works that out. -/
def few (w : List Bool) (c : Nat) (S : Book δ) : Book δ × Option (Few δ b a f w c) :=
  match h : mids b a f (dec c) (putCells false 1000 (gs (pad c) ++ (w ++ gs (pad c))) []) [] S with
  | (S, none) => (S, none)
  | (S, some (W, ys)) =>
    let s := strip (flat W)
    if hc : flat W = gs s.1 ++ (s.2.1 ++ gs s.2.2) ∧ 0 < enc ys.reverse then
      (S, some ⟨s.2.1, s.1, s.2.2, enc ys.reverse, hc.2, by
        intro U U' k hU
        obtain ⟨zs, h₁, h₂⟩ := mids_ok _ _ _ _ h
        rw [dec_enc] at hU
        have e : zs = ys.reverse := by rw [h₁]; simp
        subst e
        have := h₂ hU
        rw [putCells_ok, ← flat_ok W, hc.1] at this
        simpa [on, app_append, app_gs] using this⟩)
    else (S, none)

/-- With any more ground at the two sides, and its share of the steps. -/
theorem few_wide {s : Q} (H : OnGround δ b a f s) {w w' : List Bool} {c p q o : Nat} (h : Acts δ b a f w c w' p q o)
    {l r : Nat} (hl : pad c ≤ l) (hr : pad c ≤ r) {U U' : Tape} {k : Nat} (hU : Seq δ b a f (dec o) U U' k) :
    Seq δ b a f (dec c) (rep l G (app w (rep r G U))) (rep (l - pad c + p) G (app w' (rep (r - pad c + q) G U')))
      (k + 8 * (o.log2 * (r - pad c) + c.log2 * (l - pad c))) := by
  have h₁ := seq_ground H (l - pad c) (h.2 (seq_ground H (r - pad c) hU))
  rw [← rep_add, ← rep_add, ← rep_add, ← rep_add] at h₁
  rw [show l - pad c + pad c = l by omega, show pad c + (r - pad c) = r by omega, show q + (r - pad c) = r - pad c + q by omega,
    dec_length, dec_length] at h₁
  refine h₁.of_eq _ _ _ _ ?_
  rw [Nat.mul_add, Nat.mul_left_comm _ 8, Nat.mul_left_comm _ 8]; omega

/-! ## The memory -/

structure Ent where
  nx : Nat
  p : Nat
  q : Nat
  o : Nat

variable (δ b a f)

/-- The groups met so far, by number, and what they do with a word of at most eight letters: place `512 i + c`.  `book` is for the far end (`FarEnd.lean`),
`heat` counts how often a group met letters that were not written down. -/
structure Mem where
  names : Array (List Bool)
  ids : Std.HashMap (List Bool) Nat
  tbl : Array (Option Ent)
  book : Book δ
  heat : Array Nat
  ok : ∀ i c e, c < 512 → tbl[512 * i + c]? = some (some e) →
    ∃ w w', names[i]? = some w ∧ names[e.nx]? = some w' ∧ Acts δ b a f w c w' e.p e.q e.o

def Mem.new (B : Book δ) : Mem δ b a f := ⟨#[], {}, Array.emptyWithCapacity 16000000, B, #[], by intro i c e _ h; simp at h⟩

instance : Inhabited (Mem δ b a f) := ⟨Mem.new δ b a f (Book.new (fun _ => 0) 0)⟩

variable {δ b a f}

/-- `N` knows all the groups of `M` by the same numbers. -/
def Ext (M N : Mem δ b a f) : Prop := ∀ (i : Nat) (w : List Bool), M.names[i]? = some w → N.names[i]? = some w

theorem Ext.refl (M : Mem δ b a f) : Ext M M := fun _ _ h => h
theorem Ext.trans {M N K : Mem δ b a f} (h : Ext M N) (h' : Ext N K) : Ext M K := fun i w e => h' i w (h i w e)

theorem push_get {α : Type} {A : Array α} {i : Nat} {w x : α} (h : A[i]? = some w) : (A.push x)[i]? = some w := by
  have hi : i < A.size := by
    rcases Nat.lt_or_ge i A.size with h' | h'
    · exact h'
    · rw [Array.getElem?_eq_none h'] at h; cases h
  rw [Array.getElem?_push, ite_eq_right (by omega)]; exact h

def Mem.setBook (M : Mem δ b a f) (S : Book δ) : Mem δ b a f := { M with book := S }

def Mem.add (M : Mem δ b a f) (w : List Bool) : Mem δ b a f :=
  ⟨M.names.push w, M.ids.insert w M.names.size, M.tbl ++ Array.replicate 512 none, M.book, M.heat.push 0, by
    intro i c e hc h
    rw [Array.getElem?_append] at h
    split at h
    · obtain ⟨w₁, w₂, h₁, h₂, h₃⟩ := M.ok i c e hc h
      exact ⟨w₁, w₂, push_get h₁, push_get h₂, h₃⟩
    · rw [Array.getElem?_replicate] at h
      split at h <;> cases h⟩

/-- The number of a group. -/
def Mem.num (M : Mem δ b a f) (w : List Bool) : Nat × Mem δ b a f :=
  match M.ids[w]? with
  | some i => if M.names[i]? = some w then (i, M) else (M.names.size, M.add w)
  | none => (M.names.size, M.add w)

theorem Mem.num_ok (M : Mem δ b a f) (w : List Bool) : Ext M (M.num w).2 ∧ (M.num w).2.names[(M.num w).1]? = some w := by
  have key : Ext M (M.add w) ∧ (M.add w).names[M.names.size]? = some w :=
    ⟨fun i x h => push_get h, by simp [Mem.add]⟩
  unfold Mem.num
  split
  · split
    · next h => exact ⟨Ext.refl M, h⟩
    · exact key
  · exact key

/-- Writes an entry down. -/
def Mem.set (M : Mem δ b a f) (i c : Nat) (e : Ent) (hc : c < 512)
    (h : ∃ w w', M.names[i]? = some w ∧ M.names[e.nx]? = some w' ∧ Acts δ b a f w c w' e.p e.q e.o) : Mem δ b a f :=
  ⟨M.names, M.ids, M.tbl.setIfInBounds (512 * i + c) (some e), M.book, M.heat, by
    intro i' c' e' hc' h'
    rw [Array.getElem?_setIfInBounds] at h'
    split at h'
    · next he =>
      split at h'
      · have h1 : i = i' := by omega
        have h2 : c = c' := by omega
        subst h1; subst h2
        cases h'
        exact h
      · cases h'
    · exact M.ok i' c' e' hc' h'⟩

/-- Looks up what group `i` does with the letters `c`; works it out if it is not known. -/
def Mem.look (M : Mem δ b a f) (i c : Nat) : Mem δ b a f × Option Ent :=
  if hc : c < 512 then
    match M.tbl[512 * i + c]? with
    | some (some e) => (M, some e)
    | _ =>
      match h₁ : M.names[i]? with
      | none => (M, none)
      | some w =>
        let S := M.book
        let M' := M.setBook ⟨S.ix, #[], {}, {}⟩
        match few (b := b) (a := a) (f := f) w c S with
        | (S, none) => (M'.setBook S, none)
        | (S, some x) =>
          let N := M'.setBook S
          let r := N.num x.w'
          let e : Ent := ⟨r.1, x.p, x.q, x.o⟩
          (r.2.set i c e hc ⟨w, x.w', (N.num_ok x.w').1 i w h₁, (N.num_ok x.w').2, x.ok⟩, some e)
  else (M, none)

theorem Mem.look_ok (M : Mem δ b a f) (i c : Nat) : Ext M (M.look i c).1 ∧ ∀ e, (M.look i c).2 = some e →
    ∀ w, M.names[i]? = some w → ∃ w', (M.look i c).1.names[e.nx]? = some w' ∧ Acts δ b a f w c w' e.p e.q e.o := by
  unfold Mem.look
  split
  · next hc =>
    split
    · next e he =>
      refine ⟨Ext.refl M, ?_⟩
      intro e' h' w hw
      cases h'
      obtain ⟨w₁, w₂, h₁, h₂, h₃⟩ := M.ok i c e hc he
      rw [hw] at h₁; cases h₁
      exact ⟨w₂, h₂, h₃⟩
    · split
      · exact ⟨Ext.refl M, fun e h => by cases h⟩
      · next w h₁ =>
        simp only
        split
        · exact ⟨fun _ _ h => h, fun e h => by cases h⟩
        · next S x _ =>
          have num := ((M.setBook ⟨M.book.ix, #[], {}, {}⟩).setBook S).num_ok x.w'
          refine ⟨num.1, ?_⟩
          intro e h' w₀ hw
          cases h'
          rw [hw] at h₁; cases h₁
          exact ⟨x.w', num.2, x.ok⟩
  · exact ⟨Ext.refl M, fun e h => by cases h⟩

/-! ## Collecting letters, eight at a time -/

def p2 (k : Nat) : Nat := 2 ^ k

/-- The powers below 2^62, which are not big numbers in compiled code. -/
def pows : Array Nat := Array.ofFn (n := 62) fun i => 2 ^ i.val

def p2Fast (k : Nat) : Nat := if h : k < pows.size then pows[k] else 2 ^ k

/-- Compiled code looks them up. -/
@[csimp] theorem p2_fast : @p2 = @p2Fast := by
  funext k
  unfold p2Fast p2
  split
  · simp [pows]
  · rfl

structure Buf where
  acc : Nat
  out : List Nat
  pos : 0 < acc

def Buf.empty : Buf := ⟨1, [], by decide⟩

def sem (cs : List Nat) : List Bool := cs.flatMap dec

def Buf.codes (B : Buf) : List Nat := (B.acc :: B.out).reverse

def Buf.emit : Nat → Buf → Buf
  | 0, B => B
  | n + 1, B =>
    if h : 256 ≤ B.acc then
      let k := p2 (B.acc.log2 - 8)
      Buf.emit n ⟨k + B.acc % k, B.acc / k :: B.out, by have := Nat.two_pow_pos (B.acc.log2 - 8); simp only [k, p2]; omega⟩
    else B

def Buf.push (B : Buf) (o : Nat) : Buf :=
  let k := p2 o.log2
  Buf.emit o.log2 ⟨B.acc * k + (o - k), B.out, by
    have := Nat.mul_pos B.pos (Nat.two_pow_pos o.log2); simp only [k, p2]; omega⟩

theorem emit_ok : ∀ (n : Nat) (B : Buf), sem (B.emit n).codes = sem B.codes := by
  intro n
  induction n with
  | zero => intro B; rfl
  | succ n ih =>
    intro B
    unfold Buf.emit
    split
    · next h =>
      simp only [p2]
      rw [ih]
      have hk : 2 ^ (B.acc.log2 - 8) ≤ B.acc :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) (Nat.log2_self_le (by omega))
      have hp := Nat.two_pow_pos (B.acc.log2 - 8)
      have e := dec_split (B.acc / 2 ^ (B.acc.log2 - 8)) (Nat.div_pos hk hp) (B.acc.log2 - 8) (B.acc % 2 ^ (B.acc.log2 - 8)) (Nat.mod_lt _ hp)
      rw [Nat.div_add_mod'] at e
      simp [sem, Buf.codes, e]
    · rfl

theorem push_ok (B : Buf) {o : Nat} (ho : 0 < o) : sem (B.push o).codes = sem B.codes ++ dec o := by
  unfold Buf.push
  simp only [p2]
  rw [emit_ok]
  have h₁ : 2 ^ o.log2 ≤ o := Nat.log2_self_le (by omega)
  have h₂ : o < 2 ^ (o.log2 + 1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at h₂
  have e := dec_split B.acc B.pos o.log2 (o - 2 ^ o.log2) (by omega)
  rw [show 2 ^ o.log2 + (o - 2 ^ o.log2) = o by omega] at e
  simp [sem, Buf.codes, e]

/-! ## One group and a word of letters -/

inductive Res (α : Type) where
  | left        -- too little ground on the left
  | right       -- too little ground on the right, or no answer
  | ok (x : α)

/-- Group `i` with `l` and `r` fours of ground at its sides answers the letters. -/
def clu : Mem δ b a f → List Nat → Nat → Nat → Nat → Buf → Nat → Mem δ b a f × Res (Nat × Nat × Nat × Buf × Nat)
  | M, [], i, l, r, B, k => (M, .ok (i, l, r, B, k))
  | M, c :: cs, i, l, r, B, k =>
    let p := pad c
    if l < p then (M, .left)
    else if r < p then (M, .right)
    else match M.look i c with
      | (M, none) => (M, .right)
      | (M, some e) =>
        if e.o = 0 then (M, .right) else
        clu M cs e.nx (l - p + e.p) (r - p + e.q) (B.push e.o) (k + 8 * (e.o.log2 * (r - p) + c.log2 * (l - p)))

theorem clu_ok {s : Q} (H : OnGround δ b a f s) : ∀ (cs : List Nat) (M : Mem δ b a f) (i l r : Nat) (B : Buf) (k : Nat),
    Ext M (clu M cs i l r B k).1 ∧ ∀ i' l' r' B' k', (clu M cs i l r B k).2 = .ok (i', l', r', B', k') →
      ∀ w, M.names[i]? = some w → ∃ w' ys j, (clu M cs i l r B k).1.names[i']? = some w' ∧ sem B'.codes = sem B.codes ++ ys ∧
        k' = k + j ∧ ∀ {U U' : Tape} {n : Nat}, Seq δ b a f ys U U' n →
          Seq δ b a f (sem cs) (rep l G (app w (rep r G U))) (rep l' G (app w' (rep r' G U'))) (n + j) := by
  intro cs
  induction cs with
  | nil =>
    intro M i l r B k
    refine ⟨Ext.refl M, ?_⟩
    intro i' l' r' B' k' h w hw
    cases h
    refine ⟨w, [], 0, hw, by simp, rfl, ?_⟩
    intro U U' n hU
    cases hU
    exact .nil _
  | cons c cs ih =>
    intro M i l r B k
    simp only [clu]
    split
    · exact ⟨Ext.refl M, fun _ _ _ _ _ h => by cases h⟩
    · next hl =>
      split
      · exact ⟨Ext.refl M, fun _ _ _ _ _ h => by cases h⟩
      · next hr =>
        have L := M.look_ok i c
        split
        · next N hN => rw [hN] at L; exact ⟨L.1, fun _ _ _ _ _ h => by cases h⟩
        · next N e hN =>
          rw [hN] at L
          obtain ⟨L₁, L₂⟩ := L
          split
          · exact ⟨L₁, fun _ _ _ _ _ h => by cases h⟩
          · next ho =>
            have I := ih N e.nx (l - pad c + e.p) (r - pad c + e.q) (B.push e.o) (k + 8 * (e.o.log2 * (r - pad c) + c.log2 * (l - pad c)))
            refine ⟨L₁.trans I.1, ?_⟩
            intro i' l' r' B' k' h w hw
            obtain ⟨w₁, hw₁, hc⟩ := L₂ e rfl w hw
            obtain ⟨w', ys, j, h₁, h₂, h₃, h₄⟩ := I.2 i' l' r' B' k' h w₁ hw₁
            refine ⟨w', dec e.o ++ ys, 8 * (e.o.log2 * (r - pad c) + c.log2 * (l - pad c)) + j, h₁, ?_, by omega, ?_⟩
            · rw [h₂, push_ok B (by omega), List.append_assoc]
            · intro U U' n hU
              obtain ⟨U₁, n₁, n₂, en, hU₁, hU₂⟩ := hU.split
              have s₁ := few_wide H hc (Nat.le_of_not_lt hl) (Nat.le_of_not_lt hr) hU₁
              exact (s₁.append _ _ _ _ (h₄ hU₂)).of_eq _ _ _ _ (by omega)

/-- The letters of a number one by one, as numbers. -/
def single (c : Nat) : List Nat := (dec c).map fun x => if x then 3 else 2

theorem sem_single (c : Nat) : sem (single c) = dec c := by
  have : ∀ u : List Bool, (u.map fun x => if x then 3 else 2).flatMap dec = u := by
    intro u
    induction u with
    | nil => rfl
    | cons x u ih => rw [List.map_cons, List.flatMap_cons, ih]; cases x <;> simp [dec]
  exact this (dec c)

/-- Is this entry still missing, for a group that is seldom met? -/
def Mem.cold (M : Mem δ b a f) (i c : Nat) : Bool :=
  if c < 4 then false else
  match M.tbl[512 * i + c]? with
  | some (some _) => false
  | _ => M.heat.getD i 0 < 60

def Mem.warm (M : Mem δ b a f) (i : Nat) : Mem δ b a f := { M with heat := M.heat.modify i (· + 1) }

/-- As `clu`, but letter by letter where eight letters at once are not worth working out. -/
def group : Mem δ b a f → List Nat → Nat → Nat → Nat → Buf → Nat → Mem δ b a f × Res (Nat × Nat × Nat × Buf × Nat)
  | M, [], i, l, r, B, k => (M, .ok (i, l, r, B, k))
  | M, c :: cs, i, l, r, B, k =>
    match (if M.cold i c then clu (M.warm i) (single c) i l r B k else clu M [c] i l r B k) with
    | (M, .ok (i, l, r, B, k)) => group M cs i l r B k
    | (M, .left) => (M, .left)
    | (M, .right) => (M, .right)

/-- What `clu` and `group` promise. -/
def Does (M : Mem δ b a f) (cs : List Nat) (i l r : Nat) (B : Buf) (k : Nat) (x : Mem δ b a f × Res (Nat × Nat × Nat × Buf × Nat)) : Prop :=
  Ext M x.1 ∧ ∀ i' l' r' B' k', x.2 = .ok (i', l', r', B', k') →
    ∀ w, M.names[i]? = some w → ∃ w' ys j, x.1.names[i']? = some w' ∧ sem B'.codes = sem B.codes ++ ys ∧
      k' = k + j ∧ ∀ {U U' : Tape} {n : Nat}, Seq δ b a f ys U U' n →
        Seq δ b a f (sem cs) (rep l G (app w (rep r G U))) (rep l' G (app w' (rep r' G U'))) (n + j)

theorem group_ok {s : Q} (H : OnGround δ b a f s) : ∀ (cs : List Nat) (M : Mem δ b a f) (i l r : Nat) (B : Buf) (k : Nat),
    Does M cs i l r B k (group M cs i l r B k) := by
  intro cs
  induction cs with
  | nil => intro M i l r B k; exact clu_ok H [] M i l r B k
  | cons c cs ih =>
    intro M i l r B k
    have one : Does M [c] i l r B k (if M.cold i c then clu (M.warm i) (single c) i l r B k else clu M [c] i l r B k) := by
      split
      · have h := clu_ok H (single c) (M.warm i) i l r B k
        rw [sem_single] at h
        rw [Does, show sem [c] = dec c by simp [sem]]
        exact h
      · exact clu_ok H [c] M i l r B k
    simp only [group]
    split
    · next N i₁ l₁ r₁ B₁ k₁ e =>
      rw [e] at one
      have I := ih N i₁ l₁ r₁ B₁ k₁
      refine ⟨one.1.trans I.1, ?_⟩
      intro i' l' r' B' k' h w hw
      obtain ⟨w₁, ys, j, h₁, h₂, h₃, h₄⟩ := one.2 _ _ _ _ _ rfl w hw
      obtain ⟨w₂, zs, j', h₅, h₆, h₇, h₈⟩ := I.2 _ _ _ _ _ h w₁ h₁
      refine ⟨w₂, ys ++ zs, j + j', h₅, by rw [h₆, h₂, List.append_assoc], by omega, ?_⟩
      intro U U' n hU
      obtain ⟨U₁, n₁, n₂, en, hU₁, hU₂⟩ := hU.split
      have := (h₄ hU₁).append _ _ _ _ (h₈ hU₂)
      rw [show sem (c :: cs) = sem [c] ++ sem cs by simp [sem]]
      exact this.of_eq _ _ _ _ (by omega)
    · next N e => rw [e] at one; exact ⟨one.1, fun _ _ _ _ _ h => by cases h⟩
    · next N e => rw [e] at one; exact ⟨one.1, fun _ _ _ _ _ h => by cases h⟩

end Walls
