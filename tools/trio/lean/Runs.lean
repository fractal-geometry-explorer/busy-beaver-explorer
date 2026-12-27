import Compact

/-!
# The finite runs of the three machines, checked by the kernel

`runC` (`Compact.lean`) from the start of each machine to a width where the small counter at the far end has at most three digits:
117, 326 and 75. The run of the second machine is cut into six pieces, so that they can be checked side by side.
-/

set_option exponentiation.threshold 5000

namespace Trio

theorem runC_add (sch : Nat → List It) (a b : Nat) : ∀ (k : Nat) (L : Lay),
    runC sch (a + b) k L = (runC sch a k L).bind (runC sch b (k + a)) := by
  induction a with
  | zero => intro k L; rw [Nat.zero_add]; rfl
  | succ a ih =>
    intro k L
    rw [Nat.succ_add]
    show (feed 400 (sch k) L).bind (runC sch (a + b) (k + 1)) = ((feed 400 (sch k) L).bind (runC sch a (k + 1))).bind _
    cases feed 400 (sch k) L with
    | none => rfl
    | some L' =>
      show runC sch (a + b) (k + 1) L' = (runC sch a (k + 1) L').bind _
      rw [ih, (by omega : k + 1 + a = k + (a + 1))]

theorem runC_join {sch : Nat → List It} {a b n k k' : Nat} {L L' L'' : Lay} (h : runC sch a k L = some L') (hk : k + a = k')
    (hn : a + b = n)     (h' : runC sch b k' L' = some L'') : runC sch n k L = some L'' := by
  subst hk; subst hn; rw [runC_add, h]; exact h'

/-- Machine 1, width 1 to width 117. -/
theorem run1 : runC sch1 116 1 [(2, 5, .val 0)] =
    some [(2, 31, .val 0), (1, 4, .val 23), (1, 1334399889591203, .val 0), (1, 3, .val 15),
      (1, 1215572012606233079469047921367010, .val 0)] := by decide +kernel

/-- Machine 3, width 13 to width 75. -/
theorem run3 : runC sch3 62 13 [(6, 2675, .val 1616)] =
    some [(6, 40722649898, .val 7462505059349562806824), (1, 3, .val 4), (1, 1105556305077763646593, .val 0)] := by
  decide +kernel

/-- Machine 2 at width 81. -/
def m2_1 : Lay :=
  [(0, 2, .val 0), (1, 0, .val 0), (1, 149, .val 0), (1, 2, .val 8), (1, 3223802185637056445205969, .val 0)]

/-- Machine 2 at width 151. -/
def m2_2 : Lay :=
  [(0, 2, .val 0), (1, 0, .val 0), (1, 149, .val 0), (1, 2, .val 1), (1,
    3805993847215893016155429251865318408999979085, .val 0)]

/-- Machine 2 at width 201. -/
def m2_3 : Lay :=
  [(0, 2, .val 0), (1, 0, .val 0), (1, 149, .val 0), (1, 2, .val 2), (1,
    4285168118023974068111898912909766940059207983418826206790344, .val 0)]

/-- Machine 2 at width 246. -/
def m2_4 : Lay :=
  [(0, 2, .val 0), (1, 0, .val 0), (1, 149, .val 0), (1, 2, .val 8), (1,
    150770949527755462791108053396729046683945292533386151093043727222282872685, .val 0)]

/-- Machine 2 at width 286. -/
def m2_5 : Lay :=
  [(0, 2, .val 0), (1, 0, .val 0), (1, 149, .val 0), (1, 2, .val 6), (1,
    150770949527755462791108053396729046683945292533386151093043727222282872687, .val 0), (1, 4, .val 20), (1,
    4093195361367639007133465983866948533489174104336897369709158100962357593031559872726, .val 0)]

/-- Machine 2 at width 326. -/
def m2_6 : Lay :=
  [(0, 2, .val 0), (1, 0, .val 0), (1, 149, .val 0), (1, 2, .val 4), (1,
    150770949527755462791108053396729046683945292533386151093043727222282872687, .val 0), (1, 3, .val 12), (1,
    9001031789230501746388838490150068727690294174979779219906538879266953885303995847842337900177582, .val 0)]

theorem run2_1 : runC sch1 80 1 [(0, 2, .val 0)] = some m2_1 := by decide +kernel
theorem run2_2 : runC sch1 70 81 m2_1 = some m2_2 := by decide +kernel
theorem run2_3 : runC sch1 50 151 m2_2 = some m2_3 := by decide +kernel
theorem run2_4 : runC sch1 45 201 m2_3 = some m2_4 := by decide +kernel
theorem run2_5 : runC sch1 40 246 m2_4 = some m2_5 := by decide +kernel
theorem run2_6 : runC sch1 40 286 m2_5 = some m2_6 := by decide +kernel

/-- Machine 2, width 1 to width 326. -/
theorem run2 : runC sch1 325 1 [(0, 2, .val 0)] = some m2_6 :=
  runC_join (runC_join (runC_join (runC_join (runC_join run2_1 (by decide) (n := 150) (by decide) run2_2) (by decide) (n := 200) (by decide) run2_3) (by decide) (n := 245) (by decide) run2_4) (by decide) (n := 285) (by decide) run2_5) (by decide) (n := 325) (by decide) run2_6

end Trio
