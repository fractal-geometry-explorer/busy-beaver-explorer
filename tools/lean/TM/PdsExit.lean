import TM.MacroRun

/-!
# Exit states of a run against a wall, from a pushdown certificate (`tools/py/pdsexit`)

`TM.MR.lrun δ fuel acc l r q` runs a machine on a window: `l` the cells left of the head (nearest first), `r` the
cells from the head on.  It returns `exL` when the head steps left off `l` (onto the *wall*), `exR` when it runs off
the right end of `r`, `halt`, or `none` when the fuel runs out.  This file proves, from a finite certificate checked
by evaluation, statements of the form

  *for every start in a family, every fuel and whatever lies beyond the K cells after the head, `lrun` exits on the
  left only into the states of `exits`, and halts only if `halt` is allowed.*

The certificate comes from exact pushdown reachability (post*, `tools/py/pdsexit/pds.py`): the stack `head :: l`
is kept exactly, as a word accepted by a finite automaton `A` (`SL A p`: edges read from the head toward the wall,
the states in `A.bot` accept the end of the stack), and of the right side only `near K r`, the `K` cells after the
head as a number (nearest cell = bit 0).  `ctl` lists the triples `(p, q, d)`: in state `q` with `near K r = d`
the stack may be accepted from `p` (`Inv`).

`check` is a computation over the edges: every machine step from an accepted configuration gives an accepted one
(a right move reads the next cell from `d` and may see either value at the far end; a left move pushes the written
cell onto `d`; a left move from an empty `l` is an exit and must go into `exits`; a halting transition needs
`halt = true`).  `lrun_ok` is its soundness.  The data is adjacency lists and numbers so that the kernel can check
it (`decide +kernel`, split into chunks with `all_chunks`).

For a wall on the right, certify the mirrored table (`mirror δ`); relating it to the machine is the caller's job.
-/

namespace TM
namespace PdsExit

/-- The first `k` cells of a list as a number, the first cell as bit 0 (missing cells are 0). -/
def enc : Nat → List Bool → Nat
  | 0, _ => 0
  | k + 1, l => (l.headD false).toNat + 2 * enc k l.tail

/-- The `K` cells after the head (`r` starts with the head cell). -/
def near (K : Nat) (r : List Bool) : Nat := enc K r.tail

theorem toNat_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem toNat_inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

theorem enc_lt : ∀ (k : Nat) (l : List Bool), enc k l < 2 ^ k
  | 0, _ => by simp [enc]
  | k + 1, l => by
    have := enc_lt k l.tail
    have := toNat_le (l.headD false)
    simp only [enc, Nat.pow_succ]
    omega

theorem getD_tail (l : List Bool) (k : Nat) : l.tail.getD k false = l.getD (k + 1) false := by
  cases l <;> simp

theorem enc_succ : ∀ (k : Nat) (l : List Bool), enc (k + 1) l = enc k l + 2 ^ k * (l.getD k false).toNat
  | 0, l => by cases l <;> simp [enc]
  | k + 1, l => by
    have ih := enc_succ k l.tail
    rw [getD_tail] at ih
    simp only [enc] at ih ⊢
    rw [ih, Nat.pow_succ]
    simp only [Nat.mul_add, Nat.add_assoc]
    rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]

theorem near_R {K : Nat} (hK : 0 < K) (a : Bool) (r : List Bool) :
    near K r = near K (a :: r) / 2 + 2 ^ (K - 1) * (r.getD K false).toNat := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  simp only [near, List.tail_cons, Nat.add_sub_cancel]
  rw [enc_succ, getD_tail]
  have h2 : enc (k + 1) r / 2 = enc k r.tail := by
    simp only [enc]
    have := toNat_le (r.headD false)
    omega
  rw [h2]

theorem near_head {K : Nat} (hK : 0 < K) (a : Bool) (r : List Bool) :
    near K (a :: r) % 2 = (r.headD false).toNat := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  simp only [near, List.tail_cons, enc]
  have := toNat_le (r.headD false)
  omega

theorem near_L {K : Nat} (hK : 0 < K) (a b w : Bool) (r : List Bool) :
    near K (b :: w :: r) = (2 * near K (a :: r) + w.toNat) % 2 ^ K := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  simp only [near, List.tail_cons]
  rw [enc_succ k r]
  simp only [enc, List.headD_cons, List.tail_cons]
  have hlt := enc_lt k r
  have hw := toNat_le w
  have e : 2 * (enc k r + 2 ^ k * (r.getD k false).toNat) + w.toNat =
      (w.toNat + 2 * enc k r) + 2 ^ (k + 1) * (r.getD k false).toNat := by
    rw [Nat.pow_succ]; simp only [Nat.mul_add]
    rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]; omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  rw [Nat.pow_succ]; omega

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

section
variable {Q : Type} [DecidableEq Q]

/-- The invariant on window configurations. -/
def Inv (K : Nat) (A : SA) (ctl : List (Nat × Q × Nat)) (l r : List Bool) (q : Q) : Prop :=
  ∃ p, (p, q, near K r) ∈ ctl ∧ SL A p (r.headD false :: l)

/-- A left move writing `w` into state `s`, from an edge to `x`: an exit (only if `x` accepts the empty stack) must
go into `exits`, and otherwise the new stack is accepted from a state with `w` pushed onto the `K` cells. -/
def okL (K : Nat) (A : SA) (ctl : List (Nat × Q × Nat)) (exits : List Q) (x : Nat) (w : Bool) (s : Q) (d : Nat) :
    Bool :=
  (!(A.bot.contains x) || exits.contains s) &&
    ctl.any (fun c => c.2.1 == s && c.2.2 == (2 * d + w.toNat) % 2 ^ K && sub A x c.1)

/-- A right move writing `w` into state `s`: for either value of the cell coming into view, a state reads the new
head cell (bit 0 of `d`) then `w` into `x`. -/
def okR (K : Nat) (A : SA) (ctl : List (Nat × Q × Nat)) (x : Nat) (w : Bool) (s : Q) (d : Nat) : Bool :=
  [false, true].all (fun b => ctl.any (fun c => c.2.1 == s && c.2.2 == d / 2 + 2 ^ (K - 1) * b.toNat &&
    (A.out c.1).any (fun e => e.1.toNat == d % 2 && (A.out e.2).contains (w, x))))

/-- The step from state `q` reading `a`, with the `K` cells `d` and the rest of the stack accepted from `x`. -/
def okEdge (δ : Q → Bool → Option (Bool × Dir × Q)) (K : Nat) (A : SA) (ctl : List (Nat × Q × Nat))
    (exits : List Q) (halt : Bool) (q : Q) (d : Nat) (a : Bool) (x : Nat) : Bool :=
  match δ q a with
  | none => halt
  | some (w, .L, s) => okL K A ctl exits x w s d
  | some (w, .R, s) => okR K A ctl x w s d

/-- The closure check of one control triple. -/
def chk (δ : Q → Bool → Option (Bool × Dir × Q)) (K : Nat) (A : SA) (ctl : List (Nat × Q × Nat))
    (exits : List Q) (halt : Bool) (c : Nat × Q × Nat) : Bool :=
  (A.out c.1).all (fun e => okEdge δ K A ctl exits halt c.2.1 c.2.2 e.1 e.2)

/-- The invariant is closed under steps. -/
def check (δ : Q → Bool → Option (Bool × Dir × Q)) (K : Nat) (A : SA) (ctl : List (Nat × Q × Nat))
    (exits : List Q) (halt : Bool) : Bool :=
  ctl.all (chk δ K A ctl exits halt)

/-- Split a `List.all` check into a prefix and the rest (for chunked `decide +kernel`). -/
theorem all_chunks {α : Type} (p : α → Bool) (n : Nat) (l : List α) (h1 : (l.take n).all p = true)
    (h2 : (l.drop n).all p = true) : l.all p = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]; rfl

/-- What a result of `lrun` may be under the certificate. -/
def Good (exits : List Q) (halt : Bool) : MR.LR Q → Prop
  | .exL _ _ q => exits.contains q = true
  | .halt => halt = true
  | .exR _ _ _ => True

section
variable {δ : Q → Bool → Option (Bool × Dir × Q)} {K : Nat} {A : SA} {ctl : List (Nat × Q × Nat)}
  {exits : List Q} {halt : Bool}

/-- **Soundness**: from a configuration in the invariant, every answer of `lrun` is allowed by the certificate. -/
theorem lrun_ok (hK : 0 < K) (hc : check δ K A ctl exits halt = true) :
    ∀ (fuel acc : Nat) (l r : List Bool) (q : Q), Inv K A ctl l r q →
    ∀ res, MR.lrun δ fuel acc l r q = some res → Good exits halt res
  | _, acc, l, [], q, _, res, h => by simp [MR.lrun] at h; subst h; trivial
  | 0, acc, l, a :: r, q, _, res, h => by simp [MR.lrun] at h
  | fuel + 1, acc, l, a :: r, q, ⟨p, hp, hs⟩, res, h => by
    cases hs with
    | @cons _ x _ _ he hx =>
    have he' : (a, x) ∈ A.out p := he
    have hok : okEdge δ K A ctl exits halt q (near K (a :: r)) a x = true := by
      simp only [check, chk, List.all_eq_true] at hc
      exact hc _ hp _ he'
    simp only [MR.lrun] at h
    unfold okEdge at hok
    cases ht : δ q a with
    | none =>
      rw [ht] at h hok; simp at h; subst h; exact hok
    | some t =>
      obtain ⟨w, dir, s⟩ := t
      rw [ht] at h hok
      cases dir with
      | R =>
        simp only at h hok
        simp only [okR, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
          List.contains_iff_mem] at hok
        have hb : r.getD K false = false ∨ r.getD K false = true := by cases r.getD K false <;> simp
        have hk : ∃ c ∈ ctl, (c.2.1 = s ∧ c.2.2 = near K (a :: r) / 2 + 2 ^ (K - 1) * (r.getD K false).toNat) ∧
            ∃ e ∈ A.out c.1, e.1.toNat = near K (a :: r) % 2 ∧ (w, x) ∈ A.out e.2 := by
          rcases hb with hb | hb <;> rw [hb]
          · exact hok.1
          · exact hok.2
        obtain ⟨⟨p2, s2, d2⟩, hc2, ⟨hs2, hd2⟩, ⟨e1, y⟩, hey, he1, hyx⟩ := hk
        simp only at hs2 hd2 he1 hyx hey
        rw [hs2, hd2, ← near_R hK a r] at hc2
        rw [near_head hK a r] at he1
        refine lrun_ok hK hc fuel (acc + 1) (w :: l) r s ⟨p2, hc2, ?_⟩ res h
        rw [← toNat_inj he1]
        exact SL.cons hey (SL.cons hyx hx)
      | L =>
        simp only at h hok
        simp only [okL, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
          beq_iff_eq] at hok
        obtain ⟨hex, ⟨p2, s2, d2⟩, hc2, hsub⟩ := hok
        obtain ⟨⟨hs2, hd2⟩, hsub⟩ := hsub
        simp only at hs2 hd2
        rw [hs2, hd2] at hc2
        cases l with
        | nil =>
          simp at h
          subst h
          show exits.contains s = true
          cases hx with
          | nil hb =>
            rcases hex with h1 | h1
            · have : A.bot.contains x = true := by simpa using hb
              rw [this] at h1; cases h1
            · exact h1
        | cons b l' =>
          simp only at h
          refine lrun_ok hK hc fuel (acc + 1) l' (b :: w :: r) s ⟨p2, ?_, SL.of_sub hsub hx⟩ res h
          rw [near_L hK a b w r]; exact hc2

/-- The exit states. -/
theorem lrun_exL (hK : 0 < K) (hc : check δ K A ctl exits halt = true) {fuel acc : Nat} {l r : List Bool} {q : Q}
    (hi : Inv K A ctl l r q) {n : Nat} {r' : List Bool} {q' : Q}
    (h : MR.lrun δ fuel acc l r q = some (.exL n r' q')) : q' ∈ exits := by
  have := lrun_ok hK hc fuel acc l r q hi _ h
  simpa [Good] using this

/-- No halt, when the certificate allows none. -/
theorem lrun_not_halt (hK : 0 < K) (hc : check δ K A ctl exits false = true) {fuel acc : Nat} {l r : List Bool}
    {q : Q} (hi : Inv K A ctl l r q) : MR.lrun δ fuel acc l r q ≠ some .halt := by
  intro h
  have := lrun_ok hK hc fuel acc l r q hi _ h
  simp [Good] at this

end

/-! ## Starts -/

/-- Every `d` in `ds` with state `q` has a control triple from which `stack` is accepted. -/
def startsOK (A : SA) (ctl : List (Nat × Q × Nat)) (q : Q) (stack : List Bool) (ds : List Nat) : Bool :=
  ds.all fun d => ctl.any fun c => c.2.1 == q && c.2.2 == d && accepts A c.1 stack

theorem inv_of_starts {K : Nat} {A : SA} {ctl : List (Nat × Q × Nat)} {q : Q} {stack : List Bool} {ds : List Nat}
    (h : startsOK A ctl q stack ds = true) {l r : List Bool} (hd : near K r ∈ ds)
    (hs : r.headD false :: l = stack) : Inv K A ctl l r q := by
  simp only [startsOK, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨p, q', d⟩, hc, ⟨hq, hd'⟩, ha⟩ := h _ hd
  simp only at hq hd' ha
  refine ⟨p, ?_, ?_⟩
  · rw [← hq, ← hd']; exact hc
  · rw [hs]; exact SL.of_accepts ha

/-- A start whose right side may be anything. -/
theorem inv_of_startsAll {K : Nat} {A : SA} {ctl : List (Nat × Q × Nat)} {q : Q} {stack : List Bool}
    (h : startsOK A ctl q stack (List.range (2 ^ K)) = true) {l r : List Bool}
    (hs : r.headD false :: l = stack) : Inv K A ctl l r q :=
  inv_of_starts h (List.mem_range.2 (enc_lt K _)) hs

/-- The machine with left and right exchanged. -/
def mirror (δ : Q → Bool → Option (Bool × Dir × Q)) (q : Q) (a : Bool) : Option (Bool × Dir × Q) :=
  (δ q a).map fun t => (t.1, (match t.2.1 with | .L => .R | .R => .L), t.2.2)

end

end PdsExit
end TM
