import Groups

/-!
# Groups of walls that meet

`py/group_meetings.py` lists the groups of walls that meet in the runs from blank tape.  Here are the commonest of these meetings: the row with the walls behind, the tokens between,
the walls in front and as few of the tokens in front as it takes, then the same row after one visit of the head, and the number of visits that come through to the rest.
They hold for every rest of the tape (`group_meetings`).
-/

namespace H124153

open TM Piece

def meetingTable : List (Row × Row × Nat) := [
  ([U, tok 1, tok 1, G 1, tok 1], [tok 1, tok 2, N 0, tok 0, tok 1, U, tok 0], 0),
  ([U, tok 1, tok 1, H], [tok 1, tok 2, N 0, tok 0], 1),
  ([U, tok 0, tok 0, tok 0, N 0, tok 1, tok 0, tok 1], [tok 0, tok 1, N 0, tok 0, tok 0, tok 1, U, tok 0], 1),
  ([U, tok 0, tok 0, tok 0, N 3, tok 0, tok 0, tok 0, tok 0, tok 0], [tok 0, tok 1, N 0, tok 3, tok 1, G 0], 2),
  ([U, U, tok 0, tok 0, tok 1, tok 0, tok 0, U, U, tok 0, tok 0, tok 2, tok 0, tok 2, tok 0, tok 0, tok 0, tok 1], [tok 0, tok 2, N 1, N 0, tok 2, tok 0, tok 2, tok 0, tok 2, N 0, U, tok 0], 4),
  ([N 0, tok 2, tok 2, N 0], [tok 0, tok 0, U, tok 1, tok 2, N 0], 0),
  ([U, U, tok 0, tok 2, tok 1, H], [tok 0, tok 4, N 1, N 0], 2),
  ([U, U, tok 0, tok 0, tok 1, tok 0, tok 0, U, U, tok 0, tok 0, tok 2, tok 0, tok 2, U, tok 0, tok 1, tok 1, tok 1, tok 1, tok 1, tok 1], [tok 0, tok 2, N 1, N 0, tok 2, tok 0, tok 2, tok 0, tok 2, U, U, tok 0, tok 0, tok 2, tok 0, tok 2, U, tok 0], 3),
  ([U, tok 0, tok 0, tok 0, U, tok 0, tok 1, tok 1, tok 1, tok 1], [tok 0, tok 1, N 0, tok 2, tok 0, tok 2, U, tok 0], 2),
  ([N 0, tok 0, tok 2, tok 2, N 0, N 1, tok 1], [tok 3, G 2, U, tok 1, N 0, tok 0, tok 0], 0),
  ([G 2, tok 0, tok 2, U], [tok 0, tok 0, N 2, tok 0, tok 2, U], 0),
  ([U, tok 0, tok 0, tok 0, N 2, tok 0, tok 2, U, tok 0, tok 1, tok 1, tok 1, tok 1], [tok 0, tok 1, N 0, tok 2, tok 0, tok 2, N 2, tok 0, tok 2, U, tok 0], 2),
  ([U, tok 1, tok 2, N 0, N 0, tok 1], [tok 1, tok 3, U, tok 0, H, tok 0], 0),
  ([U, U, tok 0, tok 1, H, tok 1], [tok 0, tok 3, G 1], 2),
  ([U, tok 2, tok 1, G 0, tok 2], [tok 2, tok 2, N 0, tok 0, tok 0, U, tok 1], 0),
  ([U, U, tok 0, tok 0, tok 1, tok 3, G 0, U, tok 1, tok 0, tok 2], [tok 0, tok 2, N 4, N 0, tok 0, tok 0, tok 0, tok 2, U, U, tok 0], 1),
  ([U, tok 1, tok 3, G 1, U, tok 1], [tok 1, tok 4, N 0, tok 0, tok 1, U, U, tok 0], 0),
  ([N 0, tok 0, tok 4, tok 0, tok 1, U, tok 1, tok 0, tok 0, tok 0, tok 0, tok 0, tok 1], [tok 5, N 0, G 2, U, tok 0, tok 1, G 1], 3),
  ([G 0, tok 2, tok 3, G 0, U], [tok 0, tok 0, N 0, tok 2, tok 3, G 0, U], 0)]

theorem meetings_checked : (meetingTable.all fun e => decide (alone 50 1 (e.1, 0) = some e.2)) = true := by decide +kernel

/-- **Two groups that meet**, for every rest of the tape. -/
theorem group_meetings {Y : Nat → Tape} (hY : ∀ i, Next (Y i) (Y (i + 1))) {R R' : Row} {k : Nat} (h : (R, R', k) ∈ meetingTable) :
    Nexts 1 (R.on (Y 0)) (R'.on (Y k)) :=
  group_alone hY 50 1 (of_decide_eq_true (List.all_eq_true.mp meetings_checked _ h))

#print axioms group_meetings

end H124153
