import MapG

/-!
# Local runs leave the window only in state C (9 December 2026)

`localEnd` (`MapG.lean`) runs the tail region with the window simulator `MR.lrun` and returns `fail` when the run
does not end within `FUEL` steps, leaves the window on the right, or leaves it on the left in a state other than C.
This file removes the third cause for every tail: `lrun` started as in `localEnd` never returns `exL` in a state
other than C (`WallCert.lean`, `lrun_exL_C`).

The proof is a regular invariant found by exact pushdown reachability (post*, `scratch/eng3/ctl/pdsL.py` in the
project notes).  A window configuration is the list `l` of cells between the wall and the head (nearest first), the
list `r` from the head cell to the right, and the state.  The invariant keeps

* the stack `head :: l` exactly, as a word accepted by a finite automaton `A` (`SL A p`): `A.adj` lists for each
  state its edges `(x, p')`, read from the head toward the wall, and the states in `A.bot` accept the empty rest
  (the wall is next);
* of the right side only `nearC r`, the 8 cells after the head as a number (nearest cell = bit 0);
* a list `ctl` of triples `(p, q, d)`: state `q` with `nearC r = d` may have its stack accepted from `p`.

`check` is a computation over the edges: every machine step from an accepted configuration gives an accepted one
(a right move reads the next cell from `nearC r` and may see either value at the far end; a left move pushes the
written cell onto `nearC r`; a left move from an empty `l` is an exit, allowed only into C).  It is written to be
cheap for the kernel: adjacency lists and numbers instead of edge lists and lists of cells.
-/

namespace H103424

open TM

namespace WallExit

/-- A finite automaton on stacks, read from the head toward the wall: the edges of state `p` are `adj.getD p []`. -/
structure SA where
  adj : List (List (Bool × Nat))
  bot : List Nat

/-- The edges of a state. -/
def SA.out (A : SA) (p : Nat) : List (Bool × Nat) := A.adj.getD p []

/-- The stacks accepted from a state. -/
inductive SL (A : SA) : Nat → List Bool → Prop
  | nil {p : Nat} : p ∈ A.bot → SL A p []
  | cons {p p' : Nat} {x : Bool} {l : List Bool} : (x, p') ∈ A.out p → SL A p' l → SL A p (x :: l)

/-- The 8 cells after the head, as a number (the nearest cell is bit 0). -/
def nearC (r : List Bool) : Nat :=
  (r.getD 1 false).toNat + 2 * (r.getD 2 false).toNat + 4 * (r.getD 3 false).toNat +
    8 * (r.getD 4 false).toNat + 16 * (r.getD 5 false).toNat + 32 * (r.getD 6 false).toNat +
    64 * (r.getD 7 false).toNat + 128 * (r.getD 8 false).toNat

/-- The invariant on window configurations. -/
def Inv (A : SA) (ctl : List (Nat × St × Nat)) (l r : List Bool) (q : St) : Prop :=
  ∃ p, (p, q, nearC r) ∈ ctl ∧ SL A p (r.headD false :: l)

/-- Every stack accepted from `x` is accepted from `y`: the edges of `x` are edges of `y`, and `bot` carries over. -/
def sub (A : SA) (x y : Nat) : Bool :=
  (A.out x).all (fun e => (A.out y).contains e) && (!(A.bot.contains x) || A.bot.contains y)

theorem SL.of_sub {A : SA} {x y : Nat} {l : List Bool} (h : sub A x y = true) (hx : SL A x l) : SL A y l := by
  unfold sub at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨he, hb⟩ := h
  cases hx with
  | nil hp =>
    apply SL.nil
    have hx : A.bot.contains x = true := by simpa using hp
    rw [hx] at hb
    simpa using hb
  | cons hpe hl => exact SL.cons (by simpa using he _ hpe) hl

/-- A left move writing `w` into state `s`, from an edge to `x`: an exit (only if `x` accepts the empty stack) must
be into C, and otherwise the new stack is accepted from a state with `w` pushed onto the 8 cells. -/
def okL (A : SA) (ctl : List (Nat × St × Nat)) (x : Nat) (w : Bool) (s : St) (d : Nat) : Bool :=
  (!(A.bot.contains x) || s == .C) &&
    ctl.any (fun c => c.2.1 == s && c.2.2 == (2 * d + w.toNat) % 256 && sub A x c.1)

/-- A right move writing `w` into state `s`: for either value of the cell coming into view, a state reads the new
head cell (bit 0 of `d`) then `w` into `x`. -/
def okR (A : SA) (ctl : List (Nat × St × Nat)) (x : Nat) (w : Bool) (s : St) (d : Nat) : Bool :=
  [false, true].all (fun b => ctl.any (fun c => c.2.1 == s && c.2.2 == d / 2 + 128 * b.toNat &&
    (A.out c.1).any (fun e => e.1.toNat == d % 2 && (A.out e.2).contains (w, x))))

/-- The step from state `q` reading `a`, with the 8 cells `d` and the rest of the stack accepted from `x`. -/
def okEdge (A : SA) (ctl : List (Nat × St × Nat)) (q : St) (d : Nat) (a : Bool) (x : Nat) : Bool :=
  match trans q a with
  | none => true
  | some (w, .L, s) => okL A ctl x w s d
  | some (w, .R, s) => okR A ctl x w s d

/-- The invariant is closed under steps. -/
def check (A : SA) (ctl : List (Nat × St × Nat)) : Bool :=
  ctl.all (fun c => (A.out c.1).all (fun e => okEdge A ctl c.2.1 c.2.2 e.1 e.2))

/-- Acceptance of a concrete stack, by evaluation. -/
def accepts (A : SA) (p : Nat) : List Bool → Bool
  | [] => A.bot.contains p
  | x :: l => (A.out p).any (fun e => e.1 == x && accepts A e.2 l)

theorem SL.of_accepts {A : SA} : ∀ {p : Nat} {l : List Bool}, accepts A p l = true → SL A p l
  | p, [], h => SL.nil (by simpa [accepts] using h)
  | p, x :: l, h => by
    simp only [accepts, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨e1, e2⟩, he, rfl, ha⟩ := h
    exact SL.cons he (SL.of_accepts ha)

theorem toNat_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem nearC_R (a : Bool) (r : List Bool) : nearC r = nearC (a :: r) / 2 + 128 * (r.getD 8 false).toNat := by
  cases r with
  | nil => simp [nearC]
  | cons b r =>
    simp only [nearC, List.getD_cons_succ, List.getD_cons_zero]
    have := toNat_le b
    omega

theorem nearC_L (a b w : Bool) (r : List Bool) : nearC (b :: w :: r) = (2 * nearC (a :: r) + w.toNat) % 256 := by
  simp only [nearC, List.getD_cons_succ, List.getD_cons_zero]
  have := toNat_le w
  have := toNat_le (r.getD 0 false); have := toNat_le (r.getD 1 false); have := toNat_le (r.getD 2 false)
  have := toNat_le (r.getD 3 false); have := toNat_le (r.getD 4 false); have := toNat_le (r.getD 5 false)
  have := toNat_le (r.getD 6 false); have := toNat_le (r.getD 7 false)
  omega

theorem nearC_head (a : Bool) (r : List Bool) : nearC (a :: r) % 2 = (r.headD false).toNat := by
  cases r with
  | nil => rfl
  | cons b r =>
    simp only [nearC, List.getD_cons_succ, List.getD_cons_zero, List.headD_cons]
    have := toNat_le b
    omega

theorem toNat_inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

section
variable {A : SA} {ctl : List (Nat × St × Nat)} (hc : check A ctl = true)
include hc

theorem okEdge_of {p : Nat} {q : St} {d : Nat} {a : Bool} {x : Nat} (hp : (p, q, d) ∈ ctl)
    (he : (a, x) ∈ A.out p) : okEdge A ctl q d a x = true := by
  simp only [check, List.all_eq_true] at hc
  exact hc _ hp _ he

/-- **No exit except into C**: from a configuration in the invariant, `lrun` never returns `exL` in a state other
than C. -/
theorem exL_C : ∀ (fuel acc : Nat) (l r : List Bool) (q : St), Inv A ctl l r q →
    ∀ (n : Nat) (r' : List Bool) (q' : St), MR.lrun trans fuel acc l r q = some (.exL n r' q') → q' = .C
  | _, acc, l, [], q, _, n, r', q', h => by simp [MR.lrun] at h
  | 0, acc, l, a :: r, q, _, n, r', q', h => by simp [MR.lrun] at h
  | fuel + 1, acc, l, a :: r, q, ⟨p, hp, hs⟩, n, r', q', h => by
    cases hs with
    | @cons _ x _ _ he hx =>
    have he' : (a, x) ∈ A.out p := he
    have hok := okEdge_of hc hp he'
    simp only [MR.lrun] at h
    unfold okEdge at hok
    cases ht : trans q a with
    | none => rw [ht] at h; simp at h
    | some t =>
      obtain ⟨w, dir, s⟩ := t
      rw [ht] at h hok
      cases dir with
      | R =>
        simp only at h hok
        simp only [okR, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
          List.contains_iff_mem] at hok
        have hb : r.getD 8 false = false ∨ r.getD 8 false = true := by cases r.getD 8 false <;> simp
        have hk : ∃ c ∈ ctl, (c.2.1 = s ∧ c.2.2 = nearC (a :: r) / 2 + 128 * (r.getD 8 false).toNat) ∧
            ∃ e ∈ A.out c.1, e.1.toNat = nearC (a :: r) % 2 ∧ (w, x) ∈ A.out e.2 := by
          rcases hb with hb | hb <;> rw [hb]
          · exact hok.1
          · exact hok.2
        obtain ⟨⟨p2, s2, d2⟩, hc2, ⟨hs2, hd2⟩, ⟨e1, y⟩, hey, he1, hyx⟩ := hk
        simp only at hs2 hd2 he1 hyx hey
        rw [hs2, hd2, ← nearC_R a r] at hc2
        rw [nearC_head a r] at he1
        refine exL_C fuel (acc + 1) (w :: l) r s ⟨p2, hc2, ?_⟩ n r' q' h
        rw [← toNat_inj he1]
        exact SL.cons hey (SL.cons hyx hx)
      | L =>
        simp only at h hok
        simp only [okL, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
          List.any_eq_true] at hok
        obtain ⟨hex, ⟨p2, s2, d2⟩, hc2, hsub⟩ := hok
        obtain ⟨⟨hs2, hd2⟩, hsub⟩ := hsub
        simp only at hs2 hd2
        rw [hs2, hd2] at hc2
        cases l with
        | nil =>
          simp at h
          obtain ⟨-, -, rfl⟩ := h
          cases hx with
          | nil hb =>
            rcases hex with h1 | h1
            · simp at h1; exact absurd hb h1
            · exact h1
        | cons b l' =>
          simp only at h
          refine exL_C fuel (acc + 1) l' (b :: w :: r) s ⟨p2, ?_, SL.of_sub hsub hx⟩ n r' q' h
          rw [nearC_L a b w r]; exact hc2

end

end WallExit

end H103424
