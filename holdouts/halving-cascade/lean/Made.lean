import NineChain

/-!
# How the pair `00 1 00` is made

The chain of `Chain.lean` starts with `c> 0 1 0 0 R`: a head in the turning phase at the pair.  Two steps further back:

    before S1 there was   a> 1 0 1 0 0 R     which leaves the pair   0 0 1 0 0 R
    and one step earlier  c> 1 1 0 1 0 0 R

so **a pair is made in one way only: a head turns back at a `11` that stands two cells left of a `00`** (`pair_made`), with the
same tape `R` behind as at the halt (`made`, and `…_made` for each of the nine machines from blank tape).
-/

set_option linter.unusedSimpArgs false

namespace Core

open TM

section
variable {T : Tape → Prop}

/-- The pair, with `T` behind. -/
def P0 (T : Tape → Prop) (r : Tape) : Prop := r 0 = false ∧ r 1 = false ∧ r 2 = true ∧ r 3 = false ∧ r 4 = false ∧ Later T r 5
def S0 (T : Tape → Prop) (x : Cfg Role) : Prop :=
  x.st = .a ∧ x.r 0 = true ∧ x.r 1 = false ∧ x.r 2 = true ∧ x.r 3 = false ∧ x.r 4 = false ∧ Later T x.r 5
/-- `c` comes to `1 1 0 1 0 0 R`. -/
def Drive (T : Tape → Prop) (x : Cfg Role) : Prop :=
  x.st = .c ∧ x.r 0 = true ∧ x.r 1 = true ∧ x.r 2 = false ∧ x.r 3 = true ∧ x.r 4 = false ∧ x.r 5 = false ∧ Later T x.r 6

def I0 (T : Tape → Prop) (x : Cfg Role) : Prop :=
  ¬ Occ (P0 T) (tail x.r) ∧ (x.st = .b → ¬ P0 T x.r) ∧ ¬ S1 T x

theorem step0 {x y : Cfg Role} (h : next x = some y) (i : I0 T x) (n : ¬ S0 T x) : I0 T y := by
  obtain ⟨l, r, s⟩ := x
  obtain ⟨o, ib, ic⟩ := i
  have o' := occ_at o
  have o2 := occ_tail o
  cases h0 : r 0 <;> cases s <;> simp only [next, h0] at h <;> try (cases h1 : r 1 <;> simp only [h1] at h)
  all_goals (try cases h)
  all_goals refine ⟨?_, ?_, ?_⟩
  all_goals simp only [S0, S1, P0] at *
  all_goals first
    | exact o2
    | exact occ_new o (by simp_all [P0, later_tail, later_cons, cons_zero, cons_one, cons_two, cons_three, cons_four, tail_at])
    | simp_all [P0, later_tail, later_cons, cons_zero, cons_one, cons_two, cons_three, cons_four, tail_at]

theorem drive_step {x y : Cfg Role} (h : next x = some y) (n : ¬ Drive T x) : ¬ S0 T y := by
  obtain ⟨l, r, s⟩ := x
  cases h0 : r 0 <;> cases s <;> simp only [next, h0] at h <;> try (cases h1 : r 1 <;> simp only [h1] at h)
  all_goals (try cases h)
  all_goals simp_all [S0, Drive, later_tail, later_cons, cons_zero, cons_one, cons_two, cons_three, cons_four, tail_at]

theorem good_occ {x : Cfg Role} (g : Good x) (hT : ∀ r, T r → One r) : ¬ Occ (fun r => r 0 = false ∧ r 1 = false ∧ Later T r 2) x.r :=
  fun h => g.r (occ_mono (fun r h => .here ⟨h.1, h.2.1, hT _ h.2.2⟩) h)

theorem Good.i0 {x : Cfg Role} (g : Good x) (hT : ∀ r, T r → One r) : I0 T x := by
  have k := good_occ g hT
  have m : ∀ r : Tape, P0 T r → Occ (fun r => r 0 = false ∧ r 1 = false ∧ Later T r 2) r := fun r h =>
    .there (.there (.there (.here ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)))
  refine ⟨fun h => k (.there (occ_flat h)), fun _ h => k (m _ h), fun h => k (.there (.there (.here ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)))⟩
where
  occ_flat {r : Tape} (o : Occ (P0 T) r) : Occ (fun r => r 0 = false ∧ r 1 = false ∧ Later T r 2) r := by
    induction o with
    | here h => exact .there (.there (.there (.here ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)))
    | there _ ih => exact .there ih

theorem Good.s0 {x : Cfg Role} (g : Good x) (hT : ∀ r, T r → One r) : ¬ S0 T x := fun h =>
  good_occ g hT (.there (.there (.there (.here ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩))))
end

variable {E : End} {s : Nat → Cfg Role} {n : Nat}

/-- **A head in the turning phase finds a pair only if one was made before, by a head that turned back at a `11` two cells to
the left of a `00`.** -/
theorem pair_made (hE : GoodEnd E) (h0 : Good (s 0)) (p : Path E s n) {T : Tape → Prop} (hT : ∀ r, T r → One r)
    (h : S1 T (s n)) : ∃ i, i + 1 < n ∧ Drive T (s i) ∧ S0 T (s (i + 1)) := by
  have a : ∃ j, j < n ∧ S0 T (s j) := by
    apply Classical.byContradiction; intro hn
    exact (path_inv hE h0 p (I0 T) (S0 T) (fun x g => g.i0 hT) (fun _ _ => step0) n (Nat.le_refl _)
      (fun j hj hs => hn ⟨j, hj, hs⟩)).2.2 h
  obtain ⟨j, hj, hs⟩ := a
  cases j with
  | zero => exact absurd hs (h0.s0 hT)
  | succ i =>
    refine ⟨i, hj, ?_, hs⟩
    apply Classical.byContradiction; intro hd
    rcases p i (by omega) with h | ⟨h1, _, h3⟩
    · exact drive_step h hd hs
    · rw [h3] at hs
      exact (hE _ (path_left hE h0 p i (by omega) h1)).s0 hT hs

/-- The way to a halt, from the making of the pair on. -/
def Made {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) (e : Role → Q) (f2 : Q) (E : End) (d0 : Cfg Q) (x : Cfg Role) : Prop :=
  ∃ s n R, s 0 = x ∧ Path E s n ∧ (∀ i, i ≤ n → ∃ m d', steps δ m d0 = some d' ∧ Rel e f2 (s i) d') ∧
    One R ∧ Stop (· = R) (s n) ∧
    ∃ g i j k, g + 1 < i ∧ i < j ∧ j < k ∧ k < n ∧ Drive (· = R) (s g) ∧ S0 (· = R) (s (g + 1)) ∧ S1 (· = R) (s i) ∧ S2 (· = R) (s j) ∧ S3 (· = R) (s k)

theorem made {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {e : Role → Q} {f2 : Q} (hE : GoodEnd E) {x : Cfg Role} {d0 : Cfg Q}
    (h0 : Good x) (h : GoesThrough δ e f2 E d0 x) : Made δ e f2 E d0 x := by
  obtain ⟨s, n, R, s0, p, hm, hR, hz, i, j, k, h1, h2, h3, a1, a2, a3⟩ := h
  obtain ⟨g, hg, b1, b2⟩ := pair_made hE (s0 ▸ h0) (fun t ht => p t (by omega)) (T := (· = R)) (fun r hr => by cases hr; exact hR) a1
  exact ⟨s, n, R, s0, p, hm, hR, hz, g, i, j, k, hg, h1, h2, h3, b1, b2, a1, a2, a3⟩

end Core

namespace Nine

open TM Core

theorem H5380_made (h : Halts H5380 (blankCfg St.A)) :
    Made H5380 H5380_e St.D H5380_E (blankCfg St.A) ⟨blank, (cons true (cons true blank)), .a⟩ :=
  made H5380_good (by good) (H5380_chain h)

theorem H144929_made (h : Halts H144929 (blankCfg St.A)) :
    Made (mir H144929) H144929_e St.B H144929_E (blankCfg St.A) ⟨blank, (cons false (cons true blank)), .f⟩ :=
  made H144929_good (by good) (H144929_chain h)

theorem H78071_made (h : Halts H78071 (blankCfg St.A)) :
    Made H78071 H78071_e St.C H78071_E (blankCfg St.A) ⟨(cons true (cons true blank)), blank, .f⟩ :=
  made H78071_good (by good) (H78071_chain h)

theorem H25733_made (h : Halts H25733 (blankCfg St.A)) :
    Made (mir H25733) H25733_e St.A H25733_E (blankCfg St.A) ⟨blank, blank, .f⟩ :=
  made H25733_good (by good) (H25733_chain h)

theorem H173888_made (h : Halts H173888 (blankCfg St.A)) :
    Made H173888 H173888_e St.E H173888_E (blankCfg St.A) ⟨(cons true blank), (cons true (cons true blank)), .a⟩ :=
  made H173888_good (by good) (H173888_chain h)

theorem H129932_made (h : Halts H129932 (blankCfg St.A)) :
    Made H129932 H129932_e St.F H129932_E (blankCfg St.A) ⟨blank, blank, .a⟩ :=
  made H129932_good (by good) (H129932_chain h)

theorem H51276_made (h : Halts H51276 (blankCfg St.A)) :
    Made H51276 H51276_e St.F H51276_E (blankCfg St.A) ⟨blank, blank, .a⟩ :=
  made H51276_good (by good) (H51276_chain h)

theorem H111043_made (h : Halts H111043 (blankCfg St.A)) :
    Made H111043 H111043_e St.E H111043_E (blankCfg St.A) ⟨blank, blank, .b⟩ :=
  made H111043_good (by good) (H111043_chain h)

theorem H28668_made (h : Halts H28668 (blankCfg St.A)) :
    Made H28668 H28668_e St.C H28668_E (blankCfg St.A) ⟨blank, blank, .b⟩ :=
  made H28668_good (by good) (H28668_chain h)

#print axioms H28668_made

end Nine
