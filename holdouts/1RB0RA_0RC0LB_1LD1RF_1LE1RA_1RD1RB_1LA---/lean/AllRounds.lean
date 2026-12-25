import Merge
import Exact
import SameTable

/-!
# All rounds together, and what decides a halt

`HardNext`: the hard rounds of `Hard.lean`.  A round start goes on to the next one (`Round`: ordinary or hard), or its
first block is so large that the machine halts (`Fatal`), or that block has one of three exact sizes that are not covered
(`Exact`).  So a run of rounds to a `Fatal` start proves a halt, for each of the three machines, and a halt needs a
`Fatal` or an `Exact` start.  Two of the exact sizes are covered in part by `Exact.lean`: two more hard rounds and two halts
(`ExactHalt`, `halts_of_rounds'`).
-/

set_option linter.unusedSimpArgs false

namespace H97509
open TM

theorem Good.hardRun {s t : Nums} (g : Good s) (h : HardNext s t) : RP s.cfg t.cfg := by
  obtain ⟨hj, hr, hN, hf⟩ := g
  cases h with
  | low m a r N h => exact hard_low m a r N (fun x hx => hr x (by simp [hx])) hN (hr a (by simp)) h
  | mid m a r N h1 h2 => exact hard_mid m a r N (fun x hx => hr x (by simp [hx])) hN h1 h2
  | top m a r N h => exact hard_b2 m a r N (fun x hx => hr x (by simp [hx])) hN h
  | upper m z r N h => exact hard_upper m z r N (fun x hx => hr x (by simp [hx])) hN h
  | merge m n r r' N h => exact hard_merge m r N (fun x hx => hr x (by simp [hx])) hN n r' h
  | mergeTop m a n r r' N h h' => exact hard_merge_top m a r N (fun x hx => hr x (by simp [hx])) hN h n r' h'
  | wlow m n r N h => exact exact_low m n r N (fun x hx => hr x (by simp [hx])) (hr n (by simp)) hN h
  | wnest m n r N h1 h2 => exact exact_nest m n r N (fun x hx => hr x (by simp [hx])) hN h1 h2

theorem Good.round {s t : Nums} (g : Good s) (h : Round s t) : Good t ∧ RP s.cfg t.cfg :=
  h.elim (fun h => ⟨g.next h, g.run h⟩) (fun h => ⟨g.hardNext h, g.hardRun h⟩)

theorem Good.fatal {s : Nums} (g : Good s) (h : Fatal s) : Halts H97509.trans s.cfg := by
  obtain ⟨m, a, r, N, rfl, h⟩ := h
  obtain ⟨z, rfl⟩ : ∃ z, a = 2 * v (m+4) + z := ⟨a - 2 * v (m+4), by omega⟩
  exact hard_halts m z r N (fun x hx => g.r x (by simp [hx])) g.N

theorem Good.exactHalt {s : Nums} (g : Good s) (h : ExactHalt s) : Halts H97509.trans s.cfg := by
  obtain ⟨m, a, n, r, N, rfl, h | h⟩ := h
  · obtain ⟨rfl, h⟩ := h
    exact exact_b_halts m n r N (fun x hx => g.r x (by simp [hx])) g.N h
  · obtain ⟨rfl, h⟩ := h
    exact exact_halts m n r N (fun x hx => g.r x (by simp [hx])) g.N h

/-- **A run of rounds that comes to a fatal block proves a halt.** -/
theorem halts_of_rounds {s t : Nums} (g : Good s) (h : Rounds s t) (hf : Fatal t) : Halts H97509.trans s.cfg := by
  induction h with
  | refl => exact g.fatal hf
  | step h _ ih => exact (g.round h).2.halts (ih (g.round h).1 hf)

/-- **A run of rounds that comes to a fatal block or to a halting exact size proves a halt.** -/
theorem halts_of_rounds' {s t : Nums} (g : Good s) (h : Rounds s t) (hf : Fatal t ∨ ExactHalt t) :
    Halts H97509.trans s.cfg := by
  induction h with
  | refl => exact hf.elim g.fatal g.exactHalt
  | step h _ ih => exact (g.round h).2.halts (ih (g.round h).1 hf)

/-- **A halting run of rounds comes to a fatal block or to one of the exact sizes.** -/
theorem rounds_of_halts {s : Nums} (g : Good s) (h : Halts H97509.trans s.cfg) :
    ∃ t, Rounds s t ∧ Good t ∧ (Fatal t ∨ Exact t) := by
  obtain ⟨n, c, h1, h2⟩ := h
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    rcases g.cases with ⟨t, ht⟩ | hh
    · obtain ⟨g', k, hk⟩ := g.round ht
      by_cases hn : k + 1 ≤ n
      · obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k+1), by omega⟩
        obtain ⟨u, hu, hu2⟩ := ih d (by omega) g' (steps_split hk h1)
        exact ⟨u, .step ht hu, hu2⟩
      · obtain ⟨d, hd⟩ : ∃ d, k + 1 = n + (d + 1) := ⟨k - n, by omega⟩
        rw [hd, H97509.steps, steps_halt H97509.trans h1 h2 d] at hk
        cases hk
    · exact ⟨s, .refl s, g, hh⟩

/-- **From a good round start, `k` steps of the map to a fatal start prove a halt.** -/
theorem halts_of_iterate {s t : Nums} (k : Nat) (g : Good s) (h : iter k s = some t) (hf : fatal t = true) :
    Halts H97509.trans s.cfg :=
  halts_of_rounds g (iter_rounds k g h).1 (fatal_spec hf)

/-! ## The three machines -/

theorem mir_halts_back {δ : St → Bool → Option (Bool × Dir × St)} {φ : St → St}
    (h : ∀ q b, H97509.trans (φ q) b = (δ q b).map fun x => (x.1, flip x.2.1, φ x.2.2)) (c : Config)
    (hh : Halts H97509.trans (mir φ c)) : Halts δ c := by
  obtain ⟨n, d, h1, h2⟩ := hh
  rw [mir_steps h, Option.map_eq_some_iff] at h1
  obtain ⟨e, he, rfl⟩ := h1
  rw [mir_step h, Option.map_eq_none_iff] at h2
  exact ⟨n, e, he, h2⟩

theorem halts_before {c d : Config} {n : Nat} (h : steps n c = some d) (hh : Halts H97509.trans d) :
    Halts H97509.trans c := by
  obtain ⟨k, e, h1, h2⟩ := hh
  exact ⟨n + k, e, steps_seq H97509.trans h h1, h2⟩

variable {s : Nums} {n : Nat}

/-- a halt from the state `q` of this table, known to reach the round start `s` -/
theorem fatal_halts {q : St} {t : Nums} (g : Good s) (h : steps n (blankCfg q) = some s.cfg) (hr : Rounds s t)
    (hf : Fatal t) : Halts H97509.trans (blankCfg q) := halts_before h (halts_of_rounds g hr hf)

theorem fatal_halts1 {t : Nums} (g : Good s) (h : steps n (blankCfg .C) = some s.cfg) (hr : Rounds s t)
    (hf : Fatal t) : Halts trans1 (blankCfg .A) :=
  mir_halts_back ren1_ok _ (mir_blank ren1 .A ▸ fatal_halts g h hr hf)

theorem fatal_halts2 {t : Nums} (g : Good s) (h : steps n (blankCfg .D) = some s.cfg) (hr : Rounds s t)
    (hf : Fatal t) : Halts trans2 (blankCfg .A) :=
  mir_halts_back ren2_ok _ (mir_blank ren2 .A ▸ fatal_halts g h hr hf)

theorem halts_fatal {q : St} (g : Good s) (h : steps n (blankCfg q) = some s.cfg)
    (hh : Halts H97509.trans (blankCfg q)) : ∃ t, Rounds s t ∧ Good t ∧ (Fatal t ∨ Exact t) :=
  rounds_of_halts g (halts_after h hh)

#print axioms halts_of_rounds'
#print axioms halts_of_iterate
#print axioms fatal_halts
#print axioms fatal_halts1
#print axioms fatal_halts2
#print axioms halts_fatal

end H97509
