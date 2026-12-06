import Drift

/-!
# The passes fit together

What each pass of `Drift.lean` leaves on the tape is what the next pass reads, pair for pair, after a fixed word
`S` at the turning end. `glue_X_Y` is the identity for one pair, `glueL_X_Y` for any list of pairs (the next pass
reads them in the opposite order). Following the parameters of one pair through the eight passes:

    R1 (p, q) -> L1 (p-2, q-1) = R2 -> L2 (p-3, q-2) = R3 -> L3 (p-5, q-3) = R4 -> L4 (p-6, q-4) -> R1 (p-2, q+2)

so over one cycle a pair whose R1 input is `(10)^p 0 (10)^(q+1) 0` comes back as the R1 input with p-2 and q+2
(for p >= 6): the drift rule, -2 and +2 on the two blocks of every pair. The two ends of the tape, where the passes
turn and where the shift words S are absorbed, are not covered here.

Written with the pass table of `py/gen_drift.py`; seven of the eight identities hold by unfolding, the last
(L4 to R1) needs one rotation of a repeat.
-/

namespace H118323
open TM

/-- After pass R1, the pairs read as the input of pass L1 (behind the head), shifted by `0 1`. -/
theorem glue_R1_L1 (P Q : Nat) (t : Tape) :
    out_R1 (P + 2) (Q + 1) (cons true (cons false (t))) = cons true (cons false ((in_L1 P Q t))) := by
  simp only [out_R1, in_L1, rep_succ, app_cons, app_nil]

/-- After pass L1, the pairs read as the input of pass R2 (in front of the head), shifted by `0 0 1 0 1 0`. -/
theorem glue_L1_R2 (P Q : Nat) (t : Tape) :
    out_L1 P Q (cons false (cons false (cons true (cons false (cons true (cons false (t))))))) = cons false (cons false (cons true (cons false (cons true (cons false ((in_R2 P Q t))))))) := by
  simp only [out_L1, in_R2, rep_succ, app_cons, app_nil]

/-- After pass R2, the pairs read as the input of pass L2 (behind the head), shifted by `0 1 0 0 1 0 1`. -/
theorem glue_R2_L2 (P Q : Nat) (t : Tape) :
    out_R2 (P + 1) (Q + 1) (cons true (cons false (cons true (cons false (cons false (cons true (cons false (t)))))))) = cons true (cons false (cons true (cons false (cons false (cons true (cons false ((in_L2 P Q t)))))))) := by
  simp only [out_R2, in_L2, rep_succ, app_cons, app_nil]

/-- After pass L2, the pairs read as the input of pass R3 (in front of the head), shifted by `0 0 1 0 1 0 1`. -/
theorem glue_L2_R3 (P Q : Nat) (t : Tape) :
    out_L2 P Q (cons false (cons false (cons true (cons false (cons true (cons false (cons true (t)))))))) = cons false (cons false (cons true (cons false (cons true (cons false (cons true ((in_R3 P Q t)))))))) := by
  simp only [out_L2, in_R3, rep_succ, app_cons, app_nil]

/-- After pass R3, the pairs read as the input of pass L3 (behind the head), shifted by `0 1 0 0 1 0 1 0`. -/
theorem glue_R3_L3 (P Q : Nat) (t : Tape) :
    out_R3 (P + 2) (Q + 1) (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (t))))))))) = cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false ((in_L3 P Q t))))))))) := by
  simp only [out_R3, in_L3, rep_succ, app_cons, app_nil]

/-- After pass L3, the pairs read as the input of pass R4 (in front of the head), shifted by `0 0 1 0 1 0 1 0`. -/
theorem glue_L3_R4 (P Q : Nat) (t : Tape) :
    out_L3 P Q (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (t))))))))) = cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false ((in_R4 P Q t))))))))) := by
  simp only [out_L3, in_R4, rep_succ, app_cons, app_nil]

/-- After pass R4, the pairs read as the input of pass L4 (behind the head), shifted by `0 1 0 0 1 0 1 0 1`. -/
theorem glue_R4_L4 (P Q : Nat) (t : Tape) :
    out_R4 (P + 1) (Q + 1) (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (t)))))))))) = cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false ((in_L4 P Q t)))))))))) := by
  simp only [out_R4, in_L4, rep_succ, app_cons, app_nil]

/-- After pass L4, the pairs read as the input of pass R1 (in front of the head), shifted by `0 0`. -/
theorem glue_L4_R1 (P Q : Nat) (t : Tape) :
    out_L4 P Q (cons false (cons false (t))) = cons false (cons false ((in_R1 (P + 4) (Q + 6) t))) := by
  have h : ∀ (n : Nat) (s : Tape), cons true (rep n [false, true] s) = rep n [true, false] (cons true s) := by
    intro n s
    have e := rep_rotate n [true] [false, true] [true, false] rfl s
    simpa only [app_cons, app_nil] using e
  have h2 : ∀ (n : Nat) (s : Tape), rep n [true, false] (cons true (cons false s)) = cons true (cons false (rep n [true, false] s)) := by
    intro n s
    have e := rep_app_comm n [true, false] s
    simpa only [app_cons, app_nil, rep_succ] using e
  simp only [out_L4, in_R1, rep_succ, app_cons, app_nil, h, h2]


theorem inL_R1_append : ∀ (l : List (Nat × Nat)) (a : Nat × Nat) (t : Tape),
    inL_R1 (l ++ [a]) t = inL_R1 l (in_R1 a.1 a.2 t)
  | [], (_, _), _ => rfl
  | (p, q) :: l, a, t => by simp only [List.cons_append, inL_R1, inL_R1_append l a t]

theorem inL_L1_append : ∀ (l : List (Nat × Nat)) (a : Nat × Nat) (t : Tape),
    inL_L1 (l ++ [a]) t = inL_L1 l (in_L1 a.1 a.2 t)
  | [], (_, _), _ => rfl
  | (p, q) :: l, a, t => by simp only [List.cons_append, inL_L1, inL_L1_append l a t]

theorem inL_R2_append : ∀ (l : List (Nat × Nat)) (a : Nat × Nat) (t : Tape),
    inL_R2 (l ++ [a]) t = inL_R2 l (in_R2 a.1 a.2 t)
  | [], (_, _), _ => rfl
  | (p, q) :: l, a, t => by simp only [List.cons_append, inL_R2, inL_R2_append l a t]

theorem inL_L2_append : ∀ (l : List (Nat × Nat)) (a : Nat × Nat) (t : Tape),
    inL_L2 (l ++ [a]) t = inL_L2 l (in_L2 a.1 a.2 t)
  | [], (_, _), _ => rfl
  | (p, q) :: l, a, t => by simp only [List.cons_append, inL_L2, inL_L2_append l a t]

theorem inL_R3_append : ∀ (l : List (Nat × Nat)) (a : Nat × Nat) (t : Tape),
    inL_R3 (l ++ [a]) t = inL_R3 l (in_R3 a.1 a.2 t)
  | [], (_, _), _ => rfl
  | (p, q) :: l, a, t => by simp only [List.cons_append, inL_R3, inL_R3_append l a t]

theorem inL_L3_append : ∀ (l : List (Nat × Nat)) (a : Nat × Nat) (t : Tape),
    inL_L3 (l ++ [a]) t = inL_L3 l (in_L3 a.1 a.2 t)
  | [], (_, _), _ => rfl
  | (p, q) :: l, a, t => by simp only [List.cons_append, inL_L3, inL_L3_append l a t]

theorem inL_R4_append : ∀ (l : List (Nat × Nat)) (a : Nat × Nat) (t : Tape),
    inL_R4 (l ++ [a]) t = inL_R4 l (in_R4 a.1 a.2 t)
  | [], (_, _), _ => rfl
  | (p, q) :: l, a, t => by simp only [List.cons_append, inL_R4, inL_R4_append l a t]

theorem inL_L4_append : ∀ (l : List (Nat × Nat)) (a : Nat × Nat) (t : Tape),
    inL_L4 (l ++ [a]) t = inL_L4 l (in_L4 a.1 a.2 t)
  | [], (_, _), _ => rfl
  | (p, q) :: l, a, t => by simp only [List.cons_append, inL_L4, inL_L4_append l a t]

/-- Pass R1 followed by pass L1, on any list of pairs: what R1 leaves is what L1 reads, in the opposite order. -/
theorem glueL_R1_L1 : ∀ (ys : List (Nat × Nat)) (t : Tape),
    outL_R1 (ys.map (fun pq : Nat × Nat => (pq.1 + 2, pq.2 + 1))) (cons true (cons false (t))) = (cons true (cons false (inL_L1 ys.reverse t)))
  | [], _ => rfl
  | (P, Q) :: ys, t => by
    simp only [List.map_cons, List.reverse_cons, outL_R1, inL_L1_append]
    rw [glue_R1_L1 P Q t]
    exact glueL_R1_L1 ys (in_L1 (P) (Q) t)

/-- Pass L1 followed by pass R2, on any list of pairs: what L1 leaves is what R2 reads, in the opposite order. -/
theorem glueL_L1_R2 : ∀ (ys : List (Nat × Nat)) (t : Tape),
    outL_L1 ys (cons false (cons false (cons true (cons false (cons true (cons false (t))))))) = (cons false (cons false (cons true (cons false (cons true (cons false (inL_R2 ys.reverse t)))))))
  | [], _ => rfl
  | (P, Q) :: ys, t => by
    simp only [List.map_cons, List.reverse_cons, outL_L1, inL_R2_append]
    rw [glue_L1_R2 P Q t]
    exact glueL_L1_R2 ys (in_R2 (P) (Q) t)

/-- Pass R2 followed by pass L2, on any list of pairs: what R2 leaves is what L2 reads, in the opposite order. -/
theorem glueL_R2_L2 : ∀ (ys : List (Nat × Nat)) (t : Tape),
    outL_R2 (ys.map (fun pq : Nat × Nat => (pq.1 + 1, pq.2 + 1))) (cons true (cons false (cons true (cons false (cons false (cons true (cons false (t)))))))) = (cons true (cons false (cons true (cons false (cons false (cons true (cons false (inL_L2 ys.reverse t))))))))
  | [], _ => rfl
  | (P, Q) :: ys, t => by
    simp only [List.map_cons, List.reverse_cons, outL_R2, inL_L2_append]
    rw [glue_R2_L2 P Q t]
    exact glueL_R2_L2 ys (in_L2 (P) (Q) t)

/-- Pass L2 followed by pass R3, on any list of pairs: what L2 leaves is what R3 reads, in the opposite order. -/
theorem glueL_L2_R3 : ∀ (ys : List (Nat × Nat)) (t : Tape),
    outL_L2 ys (cons false (cons false (cons true (cons false (cons true (cons false (cons true (t)))))))) = (cons false (cons false (cons true (cons false (cons true (cons false (cons true (inL_R3 ys.reverse t))))))))
  | [], _ => rfl
  | (P, Q) :: ys, t => by
    simp only [List.map_cons, List.reverse_cons, outL_L2, inL_R3_append]
    rw [glue_L2_R3 P Q t]
    exact glueL_L2_R3 ys (in_R3 (P) (Q) t)

/-- Pass R3 followed by pass L3, on any list of pairs: what R3 leaves is what L3 reads, in the opposite order. -/
theorem glueL_R3_L3 : ∀ (ys : List (Nat × Nat)) (t : Tape),
    outL_R3 (ys.map (fun pq : Nat × Nat => (pq.1 + 2, pq.2 + 1))) (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (t))))))))) = (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (inL_L3 ys.reverse t)))))))))
  | [], _ => rfl
  | (P, Q) :: ys, t => by
    simp only [List.map_cons, List.reverse_cons, outL_R3, inL_L3_append]
    rw [glue_R3_L3 P Q t]
    exact glueL_R3_L3 ys (in_L3 (P) (Q) t)

/-- Pass L3 followed by pass R4, on any list of pairs: what L3 leaves is what R4 reads, in the opposite order. -/
theorem glueL_L3_R4 : ∀ (ys : List (Nat × Nat)) (t : Tape),
    outL_L3 ys (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (t))))))))) = (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (inL_R4 ys.reverse t)))))))))
  | [], _ => rfl
  | (P, Q) :: ys, t => by
    simp only [List.map_cons, List.reverse_cons, outL_L3, inL_R4_append]
    rw [glue_L3_R4 P Q t]
    exact glueL_L3_R4 ys (in_R4 (P) (Q) t)

/-- Pass R4 followed by pass L4, on any list of pairs: what R4 leaves is what L4 reads, in the opposite order. -/
theorem glueL_R4_L4 : ∀ (ys : List (Nat × Nat)) (t : Tape),
    outL_R4 (ys.map (fun pq : Nat × Nat => (pq.1 + 1, pq.2 + 1))) (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (t)))))))))) = (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (inL_L4 ys.reverse t))))))))))
  | [], _ => rfl
  | (P, Q) :: ys, t => by
    simp only [List.map_cons, List.reverse_cons, outL_R4, inL_L4_append]
    rw [glue_R4_L4 P Q t]
    exact glueL_R4_L4 ys (in_L4 (P) (Q) t)

/-- Pass L4 followed by pass R1, on any list of pairs: what L4 leaves is what R1 reads, in the opposite order. -/
theorem glueL_L4_R1 : ∀ (ys : List (Nat × Nat)) (t : Tape),
    outL_L4 ys (cons false (cons false (t))) = (cons false (cons false (inL_R1 (ys.map (fun pq : Nat × Nat => (pq.1 + 4, pq.2 + 6))).reverse t)))
  | [], _ => rfl
  | (P, Q) :: ys, t => by
    simp only [List.map_cons, List.reverse_cons, outL_L4, inL_R1_append]
    rw [glue_L4_R1 P Q t]
    exact glueL_L4_R1 ys (in_R1 (P + 4) (Q + 6) t)

end H118323
