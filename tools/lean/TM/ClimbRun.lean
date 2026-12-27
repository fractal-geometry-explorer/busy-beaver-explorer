import TM.SameTable
import TM.Fin

/-!
# A fast checked run for "a word next to a run of ones that counts"

For tables with two states `a`, `c` such that `a` climbs a run of ones to its end, adds a one there, and `c` walks back
down (`Climb`): the tape is a finite word next to a run of `N` ones, and `N` can be kept as a number.  The word is kept as
lists of blocks of `k` cells, each block a number below `2^k` (its leftmost cell is the lowest bit).  How the head
crosses or leaves a block is looked up in a table computed once (`table`), so one move of the loop stands for many steps.

`go` is the loop; `runs_of_run`: if it returns `true` for a target, the machine makes at least that many steps from
blank tape without halting; the first steps, while `N` is small, are run cell by cell (`startOk`).  `runs_mirror` carries such a bound to the mirrored table.
-/

namespace TM.ClimbRun

open TM

/-- What happens to a block the head has entered: `bad` (a halt inside, or no exit in the fuel), or after `n` steps the
head leaves (to the right if `right`) in the state coded `q`, the block then being `w`. -/
inductive Ent where
  | bad
  | out (n : Nat) (right : Bool) (w : Nat) (q : Nat)
  deriving Inhabited

/-- The `k` lowest bits. -/
def dec : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => (n % 2 == 1) :: dec k (n / 2)

def enc : List Bool → Nat
  | [] => 0
  | b :: w => b.toNat + 2 * enc w

theorem dec_enc (w : List Bool) : dec w.length (enc w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have h1 : (b.toNat + 2 * enc w) / 2 = enc w := by cases b <;> simp <;> omega
    have h2 : ((b.toNat + 2 * enc w) % 2 == 1) = b := by cases b <;> simp <;> omega
    simp only [List.length_cons, enc, dec, h1, h2, ih]

theorem length_dec (k n : Nat) : (dec k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [dec, ih]

section
variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

/-- The machine inside a block: `l` the cells left of the head (nearest first), `r` from the head on. -/
def loc : Nat → Nat → List Bool → List Bool → Q → Option (Nat × Bool × List Bool × Q)
  | 0, _, _, _, _ => none
  | f + 1, n, l, r, q =>
    match r with
    | [] => some (n, true, l, q)
    | a :: r =>
      match δ q a with
      | none => none
      | some (w, .R, s) => loc f (n + 1) (w :: l) r s
      | some (w, .L, s) =>
        match l with
        | [] => some (n + 1, false, w :: r, s)
        | b :: l => loc f (n + 1) l (b :: w :: r) s

/-- The head on the first cell to the left of the cut between `L` and `R`. -/
def onLeft (L R : Tape) (q : Q) : Cfg Q := ⟨tail L, cons (L 0) R, q⟩

theorem cons_tail (L : Tape) : cons (L 0) (tail L) = L := by
  funext n; cases n <;> rfl

theorem loc_spec (L R : Tape) (f n : Nat) (l r : List Bool) (q : Q) {n' : Nat} {b : Bool} {w : List Bool} {q' : Q}
    (h : loc δ f n l r q = some (n', b, w, q')) :
    w.length = l.length + r.length ∧ ∃ m, n' = n + m ∧ steps δ m ⟨app l L, app r R, q⟩ =
      some (if b then ⟨app w L, R, q'⟩ else onLeft L (app w R) q') := by
  induction f generalizing n l r q with
  | zero => simp [loc] at h
  | succ f ih =>
    cases r with
    | nil =>
      simp only [loc, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨rfl, 0, rfl, rfl⟩
    | cons a r =>
      simp only [loc] at h
      split at h
      · cases h
      · rename_i w1 s hd
        obtain ⟨e, m, hm, hs⟩ := ih _ _ _ _ h
        refine ⟨by simp only [List.length_cons] at e ⊢; omega, m + 1, by omega, ?_⟩
        have : step δ ⟨app l L, app (a :: r) R, q⟩ = some ⟨app (w1 :: l) L, app r R, s⟩ := by
          simp [step, hd]
        rw [steps_succ_of_step δ _ this, hs]
      · rename_i w1 s hd
        cases l with
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          refine ⟨by simp, 1, rfl, ?_⟩
          simp [steps, step, hd, onLeft]
        | cons b1 l =>
          obtain ⟨e, m, hm, hs⟩ := ih _ _ _ _ h
          refine ⟨by simp only [List.length_cons] at e ⊢; omega, m + 1, by omega, ?_⟩
          have : step δ ⟨app (b1 :: l) L, app (a :: r) R, q⟩ = some ⟨app l L, app (b1 :: w1 :: r) R, s⟩ := by
            simp [step, hd]
          rw [steps_succ_of_step δ _ this, hs]

variable (st : Nat → Q) (code : Q → Nat)

/-- The table entry for block `u` entered in state `q`, from the left end if `d`, else from the right end. -/
def entry (k fuel : Nat) (d : Bool) (q u : Nat) : Ent :=
  let r := if d then loc δ fuel 0 [] (dec k u) (st q)
    else match (dec k u).reverse with
      | [] => none
      | b :: l => loc δ fuel 0 l [b] (st q)
  match r with
  | none => .bad
  | some (n, b, w, q') => if n = 0 then .bad else .out n b (enc (if b then w.reverse else w)) (code q')

def idx (S : Nat) (d : Bool) (q u : Nat) : Nat := u * S + (2 * q + d.toNat)

/-- All entries, for `k`-cell blocks and state codes below `s`. -/
def table (k fuel s : Nat) : Array Ent :=
  Array.ofFn (n := 2 ^ k * (2 * s)) fun i =>
    entry δ st code k fuel (i.val % (2 * s) % 2 == 1) (i.val % (2 * s) / 2) (i.val / (2 * s))

/-- The word on one side as a list of blocks: left side, right side. -/
def lt (k : Nat) : List Nat → Tape
  | [] => blank
  | u :: L => app (dec k u).reverse (lt k L)

def rt (k : Nat) (T : Tape) : List Nat → Tape
  | [] => T
  | u :: R => app (dec k u) (rt k T R)

def ones (n : Nat) : Tape := rep n [true] blank
end

/-- The loop.  `T` the table, `S` twice the number of states, `full = 2^k - 1`; `L`, `R` the blocks left and right of
the cut the head is at, `N` the ones beyond `R`, `n` the steps so far, `d` whether the head moves right, `q` its state. -/
def go (T : Array Ent) (S k full ca cc target : Nat) :
    Nat → List Nat → List Nat → Nat → Nat → Bool → Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | f + 1, L, R, N, n, true, q =>
    match R with
    | u :: R =>
      if q < S / 2 then
        match T.getD (idx S true q u) .bad with
        | .bad => false
        | .out m true w q => go T S k full ca cc target f (w :: L) R N (n + m) true q
        | .out m false w q => go T S k full ca cc target f L (w :: R) N (n + m) false q
      else false
    | [] =>
      if q = ca then
        if target ≤ n then true else
        match L with
        | [] => go T S k full ca cc target f [] [] (N + 1) (n + (2 * N + 3)) false cc
        | u :: L =>
          if u = full then go T S k full ca cc target f L [] (N + 1 + k) (n + (2 * N + 3) + k) false cc
          else go T S k full ca cc target f (u :: L) [] (N + 1) (n + (2 * N + 3)) false cc
      else if k ≤ N then go T S k full ca cc target f L [full] (N - k) n true q
      else false
  | f + 1, L, R, N, n, false, q =>
    if q < S / 2 then
      match L with
      | [] =>
        match T.getD (idx S false q 0) .bad with
        | .bad => false
        | .out m true w q => go T S k full ca cc target f [w] R N (n + m) true q
        | .out m false w q => go T S k full ca cc target f [] (w :: R) N (n + m) false q
      | u :: L =>
        match T.getD (idx S false q u) .bad with
        | .bad => false
        | .out m true w q => go T S k full ca cc target f (w :: L) R N (n + m) true q
        | .out m false w q => go T S k full ca cc target f L (w :: R) N (n + m) false q
    else false

section
variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) (st : Nat → Q) (code : Q → Nat)

/-- `a` climbs ones and adds one at the end (through `b`), `c` comes back down. -/
structure Climb (a b c : Q) : Prop where
  a1 : δ a true = some (true, .R, a)
  a0 : δ a false = some (true, .R, b)
  b0 : δ b false = some (false, .L, c)
  c1 : δ c true = some (true, .L, c)

theorem rep_rev (n : Nat) (L : Tape) : rep n [true] (cons true L) = cons true (rep n [true] L) :=
  rep_app_comm n [true] L

theorem up {a b c : Q} (h : Climb δ a b c) (n : Nat) (L R : Tape) :
    steps δ n ⟨L, rep n [true] R, a⟩ = some ⟨rep n [true] L, R, a⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have : step δ ⟨L, rep (n + 1) [true] R, a⟩ = some ⟨cons true L, rep n [true] R, a⟩ := by
      simp [step, h.a1]
    rw [steps_succ_of_step δ _ this, ih, rep_rev]; rfl

/-- `c` walks left over `n` ones. -/
theorem down {a b c : Q} (h : Climb δ a b c) (n : Nat) (L R : Tape) :
    steps δ n (onLeft (rep n [true] L) R c) = some (onLeft L (rep n [true] R) c) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have : step δ (onLeft (rep (n + 1) [true] L) R c) = some (onLeft (rep n [true] L) (cons true R) c) := by
      simp [step, onLeft, h.c1]
    rw [steps_succ_of_step δ _ this, ih, rep_rev]; rfl

theorem climb {a b c : Q} (h : Climb δ a b c) (N : Nat) (L : Tape) :
    steps δ (2 * N + 3) ⟨L, ones N, a⟩ = some (onLeft L (ones (N + 1)) c) := by
  have h2 : steps δ 2 ⟨rep N [true] L, blank, a⟩ = some (onLeft (rep (N + 1) [true] L) blank c) := by
    have e1 : step δ ⟨rep N [true] L, blank, a⟩ = some ⟨cons true (rep N [true] L), blank, b⟩ := by
      simp [step, show blank 0 = false from rfl, h.a0, tail_blank]
    have e2 : step δ ⟨cons true (rep N [true] L), blank, b⟩ = some (onLeft (rep (N + 1) [true] L) blank c) := by
      simp [step, show blank 0 = false from rfl, h.b0, tail_blank, cons_false_blank, onLeft]
    simp [steps, e1, e2]
  have := steps_seq δ (steps_seq δ (up δ h N L blank) h2) (down δ h (N + 1) L blank)
  exact steps_congr δ (by omega) this

variable {δ st code}

/-- The table says what the machine does. -/
theorem entry_spec {k fuel : Nat} (hc : ∀ q, st (code q) = q) {d : Bool} {q u m : Nat} {b : Bool} {w q' : Nat}
    (h : entry δ st code k fuel d q u = .out m b w q') (L R : Tape) :
    steps δ m (if d then ⟨L, app (dec k u) R, st q⟩ else onLeft (app (dec k u).reverse L) R (st q)) =
      some (if b then ⟨app (dec k w).reverse L, R, st q'⟩ else onLeft L (app (dec k w) R) (st q')) := by
  simp only [entry] at h
  split at h
  · cases h
  · rename_i n b1 w1 q1 hr
    split at h
    · cases h
    · injection h with h1 h2 h3 h4
      subst h1 h2 h3 h4
      have key : w1.length = k ∧ steps δ n
          (if d then ⟨L, app (dec k u) R, st q⟩ else onLeft (app (dec k u).reverse L) R (st q)) =
          some (if b1 then ⟨app w1 L, R, q1⟩ else onLeft L (app w1 R) q1) := by
        cases d with
        | true =>
          simp only [ite_true] at hr ⊢
          obtain ⟨e, m, hm, hs⟩ := loc_spec δ L R _ _ _ _ _ hr
          have : m = n := by omega
          subst this
          exact ⟨by simpa [length_dec] using e, hs⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hr ⊢
          have hl : (dec k u).reverse.length = k := by simp [length_dec]
          generalize (dec k u).reverse = v at hr hl ⊢
          cases v with
          | nil => cases hr
          | cons b2 l =>
            obtain ⟨e, m, hm, hs⟩ := loc_spec δ L R _ _ _ _ _ hr
            have : m = n := by omega
            subst this
            exact ⟨by simp only [List.length_cons, List.length_nil] at e hl; omega, hs⟩
      obtain ⟨e, hs⟩ := key
      rw [hs, hc]
      cases b1 with
      | true =>
        have := dec_enc w1.reverse
        rw [List.length_reverse, e] at this
        simp [this]
      | false =>
        have := dec_enc w1
        rw [e] at this
        simp [this]

theorem table_spec {k fuel s : Nat} {d : Bool} {q u : Nat} {e : Ent} (hq : q < 2 * s / 2)
    (h : (table δ st code k fuel s).getD (idx (2 * s) d q u) .bad = e) (he : e ≠ .bad) :
    entry δ st code k fuel d q u = e := by
  have hd : d.toNat < 2 := by cases d <;> decide
  have h1 : idx (2 * s) d q u % (2 * s) = 2 * q + d.toNat := by
    rw [idx, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have h2 : idx (2 * s) d q u / (2 * s) = u := by
    rw [idx, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
  have h3 : (2 * q + d.toNat) / 2 = q := by omega
  have h4 : ((2 * q + d.toNat) % 2 == 1) = d := by cases d <;> simp <;> omega
  generalize idx (2 * s) d q u = i at h h1 h2
  rw [Array.getD_eq_getD_getElem?] at h
  by_cases hi : i < 2 ^ k * (2 * s)
  · rw [table, Array.getElem?_ofFn] at h
    simp only [hi, dite_true, Option.getD_some, h1, h2, h3, h4] at h
    exact h
  · rw [Array.getElem?_eq_none (by simp [table]; omega)] at h
    exact absurd h.symm he

/-- The configuration the loop's arguments stand for. -/
def conf (st : Nat → Q) (k : Nat) (L R : List Nat) (N : Nat) (d : Bool) (q : Nat) : Cfg Q :=
  if d then ⟨lt k L, rt k (ones N) R, st q⟩ else onLeft (lt k L) (rt k (ones N) R) (st q)

theorem dec_zero (k : Nat) : dec k 0 = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [dec, ih, List.replicate_succ]

theorem app_zeros (k : Nat) : app (List.replicate k false) blank = blank := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, app_cons, ih, cons_false_blank]

theorem app_trues (k : Nat) (T : Tape) : app (List.replicate k true) T = rep k [true] T := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, app_cons, ih]; rfl

theorem runs_of_go_aux {k fuel s full ca cc target : Nat} {b : Q} (hc : ∀ q, st (code q) = q)
    (hcl : Climb δ (st ca) b (st cc)) (hf : dec k full = List.replicate k true) (f : Nat) :
    ∀ (L R : List Nat) (N n : Nat) (d : Bool) (q : Nat) (c0 : Cfg Q),
      steps δ n c0 = some (conf st k L R N d q) →
      go (table δ st code k fuel s) (2 * s) k full ca cc target f L R N n d q = true →
      ∃ m c, target ≤ m ∧ steps δ m c0 = some c := by
  induction f with
  | zero => intro L R N n d q c0 _ h; cases d <;> simp [go] at h
  | succ f ih =>
    intro L R N n d q c0 h0 h
    cases d with
    | true =>
      cases R with
      | cons u R =>
        simp only [go] at h
        split at h
        · rename_i hq
          split at h
          · cases h
          · rename_i m w q' hT
            have hs := entry_spec hc (table_spec hq hT (by simp)) (lt k L) (rt k (ones N) R)
            exact ih _ _ _ _ _ _ c0 (steps_seq δ h0 hs) h
          · rename_i m w q' hT
            have hs := entry_spec hc (table_spec hq hT (by simp)) (lt k L) (rt k (ones N) R)
            exact ih _ _ _ _ _ _ c0 (steps_seq δ h0 hs) h
        · cases h
      | nil =>
        simp only [go] at h
        split at h
        · rename_i hq
          subst hq
          split at h
          · exact ⟨n, _, by assumption, h0⟩
          · have hs := steps_seq δ h0 (climb δ hcl N (lt k L))
            split at h
            · exact ih _ _ _ _ _ _ c0 hs h
            · rename_i u L'
              split at h
              · rename_i hu
                subst hu
                have e : lt k (u :: L') = rep k [true] (lt k L') := by
                  rw [lt, hf, List.reverse_replicate, app_trues]
                rw [e] at hs
                have e2 : rep k [true] (ones (N + 1)) = ones (N + 1 + k) := by
                  rw [ones, ones, ← rep_add]; congr 1; omega
                have hs2 := steps_seq δ hs (down δ hcl k (lt k L') (ones (N + 1)))
                rw [e2] at hs2
                exact ih _ _ _ _ _ _ c0 hs2 h
              · exact ih _ _ _ _ _ _ c0 hs h
        · split at h
          · rename_i hN
            refine ih L [full] (N - k) n true q c0 ?_ h
            rw [h0]
            have : rt k (ones (N - k)) [full] = ones N := by
              show app (dec k full) (ones (N - k)) = _
              rw [hf, app_trues, ones, ones, ← rep_add]
              congr 1; omega
            simp only [conf, ite_true, this]; rfl
          · cases h
    | false =>
      simp only [go] at h
      split at h
      · rename_i hq
        cases L with
        | nil =>
          have e : lt k [] = app (dec k 0).reverse (lt k []) := by
            show blank = _
            rw [dec_zero, List.reverse_replicate]; exact (app_zeros k).symm
          have h0' : steps δ n c0 = some (onLeft (app (dec k 0).reverse (lt k [])) (rt k (ones N) R) (st q)) := by
            rw [← e]; exact h0
          dsimp only at h
          split at h
          · cases h
          · rename_i m w q' hT
            have hs := entry_spec hc (table_spec hq hT (by simp)) (lt k []) (rt k (ones N) R)
            exact ih _ _ _ _ _ _ c0 (steps_seq δ h0' hs) h
          · rename_i m w q' hT
            have hs := entry_spec hc (table_spec hq hT (by simp)) (lt k []) (rt k (ones N) R)
            exact ih _ _ _ _ _ _ c0 (steps_seq δ h0' hs) h
        | cons u L =>
          dsimp only at h
          split at h
          · cases h
          · rename_i m w q' hT
            have hs := entry_spec hc (table_spec hq hT (by simp)) (lt k L) (rt k (ones N) R)
            exact ih _ _ _ _ _ _ c0 (steps_seq δ h0 hs) h
          · rename_i m w q' hT
            have hs := entry_spec hc (table_spec hq hT (by simp)) (lt k L) (rt k (ones N) R)
            exact ih _ _ _ _ _ _ c0 (steps_seq δ h0 hs) h
      · cases h

/-- The cells of the blocks on the left, nearest first. -/
def cells (k : Nat) : List Nat → List Bool
  | [] => []
  | u :: L => (dec k u).reverse ++ cells k L

/-- Drop the zeros at the far end. -/
def strip (w : List Bool) : List Bool := (w.reverse.dropWhile (· == false)).reverse

theorem app_strip (w : List Bool) : app (strip w) blank = app w blank := by
  have h : ∀ v : List Bool, app (v.dropWhile (· == false)).reverse blank = app v.reverse blank := by
    intro v
    induction v with
    | nil => rfl
    | cons a v ih =>
      cases a with
      | true => rfl
      | false =>
        rw [List.reverse_cons, ← app_app, app_cons, app_nil, cons_false_blank]
        exact ih
  have := h w.reverse
  rwa [List.reverse_reverse] at this

theorem app_cells (k : Nat) (L : List Nat) : app (cells k L) blank = lt k L := by
  induction L with
  | nil => rfl
  | cons u L ih => rw [cells, ← app_app, ih, lt]

/-- `n` steps from blank tape in state `q0` lead to state `q1` at the foot of `N` ones, with the blocks `L` on its left. -/
def startOk [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q)) (k : Nat) (q0 q1 : Q) (n N : Nat)
    (L : List Nat) : Bool :=
  match fsteps δ n (FCfg.blank q0) with
  | none => false
  | some c => c.st = q1 && strip c.l == strip (cells k L) && strip c.r == strip (List.replicate N true)

/-- The run from the foot of `N` ones, `n` steps after the start. -/
def run (δ : Q → Bool → Option (Bool × Dir × Q)) (st : Nat → Q) (code : Q → Nat)
    (k s ca cc n N : Nat) (L : List Nat) (target rounds : Nat) : Bool :=
  go (table δ st code k (4 ^ k) s) (2 * s) k (2 ^ k - 1) ca cc target rounds L [] N n true ca

/-- If the start is right and the loop reaches the target, the machine makes that many steps from blank tape. -/
theorem runs_of_run [DecidableEq Q] {k s ca cc n N target rounds : Nat} {L : List Nat} {q0 b : Q}
    (hc : ∀ q, st (code q) = q) (hcl : Climb δ (st ca) b (st cc)) (hf : dec k (2 ^ k - 1) = List.replicate k true)
    (h0 : startOk δ k q0 (st ca) n N L = true) (h : run δ st code k s ca cc n N L target rounds = true) :
    ∃ c, steps δ target (blankCfg q0) = some c := by
  have hs : steps δ n (blankCfg q0) = some (conf st k L [] N true ca) := by
    unfold startOk at h0
    split at h0
    · cases h0
    · rename_i c hc0
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h0
      obtain ⟨⟨h1, h2⟩, h3⟩ := h0
      rw [blank_reaches δ hc0]
      show some (⟨app c.l blank, app c.r blank, c.st⟩ : Cfg Q) = some ⟨lt k L, ones N, st ca⟩
      rw [← app_strip c.l, h2, app_strip, app_cells, ← app_strip c.r, h3, app_strip, app_trues, h1]; rfl
  obtain ⟨m, c, hm, hs⟩ := runs_of_go_aux hc hcl hf rounds L [] N n true ca (blankCfg q0) hs h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact steps_le δ hs
end

/-- A bound for one table is a bound for its mirror image with the states renamed. -/
theorem runs_mirror {Q Q' : Type} [DecidableEq Q] {δ : Q → Bool → Option (Bool × Dir × Q)} {δ' : Q' → Bool → Option (Bool × Dir × Q')}
    (f : Q → Q') (hδ : ∀ q b, δ' (f q) b = (δ q b).map (fun t => (t.1, t.2.1.flip, f t.2.2))) {q : Q} {n : Nat}
    (h : ∃ c, steps δ n (blankCfg q) = some c) : ∃ c, steps δ' n (blankCfg (f q)) = some c := by
  have hs : ∀ (n : Nat) (c : Cfg Q), steps δ' n (mirrorCfg f c) = (steps δ n c).map (mirrorCfg f) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih =>
      intro c
      simp only [steps, step_mirrorCfg δ δ' f hδ c]
      cases step δ c with
      | none => rfl
      | some c' => exact ih c'
  have e : mirrorCfg f (blankCfg q) = blankCfg (f q) := by
    show (⟨tail blank, cons false blank, f q⟩ : Cfg Q') = ⟨blank, blank, f q⟩
    rw [cons_false_blank]; rfl
  obtain ⟨c, hc⟩ := h
  exact ⟨mirrorCfg f c, by rw [← e, hs, hc]; rfl⟩

end TM.ClimbRun
