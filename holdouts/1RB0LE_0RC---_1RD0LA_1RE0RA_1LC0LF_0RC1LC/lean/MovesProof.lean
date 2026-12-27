import Pass

/-! # The moves of the program and its check are sound (`moves_spec`, `check_spec`) -/

namespace H36703

open TM

/-! ## The moves -/

theorem moves_spec (f n : Nat) {s s' : State} {a a' : Nat} (hs : Good s) (h : moves f n s a = (s', a')) :
    ∃ d, a' = a + d ∧ Good s' ∧ ReachGe trans (conf s) (conf s') d := by
  induction n generalizing s a with
  | zero => unfold moves at h; cases h; exact stay hs _
  | succ n ih =>
    have next : ∀ {s₁ : State} {a₁ d : Nat}, a₁ = a + d → Good s₁ → ReachGe trans (conf s) (conf s₁) d → moves f n s₁ a₁ = (s', a') →
        ∃ d, a' = a + d ∧ Good s' ∧ ReachGe trans (conf s) (conf s') d := by
      intro s₁ a₁ d e g r h
      obtain ⟨d', e', g', r'⟩ := ih g h
      exact ⟨d + d', by omega, g', r.trans trans r'⟩
    have one : moves f n (bounces f 1 s a).1 (bounces f 1 s a).2 = (s', a') →
        ∃ d, a' = a + d ∧ Good s' ∧ ReachGe trans (conf s) (conf s') d := by
      intro h
      obtain ⟨d, e, g, r⟩ := bounces_spec f 1 s a _ _ hs rfl
      exact next e g r h
    unfold moves at h
    split at h
    · rename_i x y r k R p w far
      split at h
      · rename_i hh
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
        obtain ⟨⟨⟨hx, hy⟩, hx'⟩, hy'⟩ := hh
        obtain ⟨i, rfl⟩ : ∃ i, x = 2 * i + 12 := ⟨x / 2 - 6, by omega⟩
        obtain ⟨j, rfl⟩ : ∃ j, y = 2 * j + 6 := ⟨y / 2 - 3, by omega⟩
        obtain ⟨d, e, g, r⟩ := bounces_spec 9 16 _ 0 _ _ hs (group r i j k p w R far)
        rw [Nat.zero_add] at e
        subst e
        rw [show (2 * j + 6) / 2 - 2 = j + 1 by omega, show (2 * i + 12) / 2 - 4 = i + 2 by omega,
          show w + 23 * (2 * i + 12 + (2 * j + 6)) + 218 = w + 46 * i + 46 * j + 632 by omega,
          show 8 * w + 46 * (2 * i + 12) + 720 = 8 * w + 92 * i + 1272 by omega] at h
        exact next rfl g r h
      · exact one h
    · rename_i x q r k R p w
      split at h
      · rename_i hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
        obtain ⟨i, rfl⟩ : ∃ i, x = 2 * i + 10 := ⟨x / 2 - 5, by omega⟩
        have ht := trim_spec f q r
        revert ht h
        generalize trim f q r = qr
        obtain ⟨q', r'⟩ := qr
        intro h ht
        dsimp only at h ht
        split at h
        · rename_i hh
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
          obtain ⟨⟨⟨⟨hq, h5⟩, h1⟩, h2⟩, -⟩ := hh
          have er : den r' = block 1 (block 1 (den (pop (pop r').2).2)) := by
            rw [pop_spec r', pop_spec (pop r').2, h1, h2]
          rw [show (2 * i + 10) / 2 = i + 5 by omega] at h
          unfold pass at h
          dsimp only at h
          split at h
          · rename_i z hz
            split at hz
            · rename_i h3
              cases hz
              rw [Queue.size_runs] at hq
              obtain ⟨n, hn⟩ : ∃ n, q'.runs.length = 2 * n + 1 := ⟨q'.runs.length / 2, by omega⟩
              obtain ⟨t, le, le', rt⟩ := pass_reach (pop (pop r').2).2 n q'.runs hn (Queue.atLeast_runs h5) i k (vals R ++ List.replicate p 0)
              have hN : (q'.runs ++ [i + 5]).length = 2 * n + 2 := by simp [hn]
              simp only [Queue.size_runs, Queue.total_runs, Queue.weighted_runs, Queue.pushR_runs, hN] at h
              have w1 : right ((0, k + 4) :: R) p none = List.replicate (k + 4) 0 ++ (vals R ++ List.replicate p 0) := by
                simp [right, vals, farVals]
              have w2 : right [(0, 2)] (p + 4 * (2 * n + 2) - 1) (some ((q'.pushR (i + 5)).shorten h3, (0, k + 2) :: R)) =
                  List.replicate 2 0 ++ (runVals 0 ((q'.runs ++ [i + 5]).map (· - 3)) ++ (List.replicate (k + 2) 0 ++
                    ((vals R ++ List.replicate p 0) ++ List.replicate (4 * (2 * n + 2) - 1) 0))) := by
                rw [show p + 4 * (2 * n + 2) - 1 = p + (4 * (2 * n + 2) - 1) by omega]
                simp only [right, farVals, vals, Queue.shorten_runs, Queue.pushR_runs, List.append_assoc, List.append_nil]
                rw [← List.replicate_append_replicate (n := p)]
              have hw := hs.2
              dsimp only at hw
              rw [w1] at hw
              rw [← er, ht] at rt
              refine next (d := 4 * (2 * n + 2) * w + 184 * (Queue.wsum (q'.runs ++ [i + 5]) - Queue.sum (q'.runs ++ [i + 5])) - w) rfl ⟨?_, ?_⟩ ?_ h
              · dsimp only; rw [er]; rfl
              · dsimp only
                have l3 := Queue.sum_sub 3 (q'.runs ++ [i + 5]) (by rw [← Queue.pushR_runs]; exact Queue.atLeast_runs h3)
                have wr := wt_runs (n + 1) ((q'.runs ++ [i + 5]).map (· - 3)) (by rw [List.length_map]; omega)
                rw [hN] at l3
                rw [w2]
                simp only [wt_append, wt_zeros] at hw ⊢
                omega
              · have e : den (.alt true (2 * i + 10) :: .clean q :: r) = altT true (2 * i + 10) (flipV (runVals 0 q.runs) (den r)) := rfl
                unfold conf
                dsimp only
                rw [w1, w2, e]
                refine ReachGe.mono trans rt ?_
                generalize wt (List.replicate (k + 4) 0 ++ (vals R ++ List.replicate p 0)) = v at *
                have mul : ∀ x, 4 * (2 * n + 2) * x = (8 * n + 7) * x + x := by
                  intro x; rw [← Nat.succ_mul]; exact congrArg (· * x) (by omega)
                have := Nat.mul_le_mul_left (8 * n + 7) hw
                rw [mul] at le le' ⊢
                omega
            · cases hz
          · cases h; exact stay hs _
        · cases h; exact stay hs _
      · exact one h
    · exact one h

/-! ## The check -/

theorem check_spec {f m N k : Nat} {s : State} {a : Nat} {c₀ : Config} (h : check f m N k s a = true) (hs : Good s)
    (h₀ : ReachGe trans c₀ (conf s) a) : ∃ d, steps N c₀ = some d := by
  induction k generalizing s a with
  | zero => cases h
  | succ k ih =>
    unfold check at h
    dsimp only at h
    obtain ⟨d, e, g, r⟩ := moves_spec f m hs (a := 0) rfl
    rw [Nat.zero_add] at e
    rw [e] at h
    have r := h₀.trans trans r
    split at h
    · rename_i hN; exact ReachGe.runs trans (ReachGe.mono trans r hN)
    · split at h
      · cases h
      · exact ih h g r

end H36703
