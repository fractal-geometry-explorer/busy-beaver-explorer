import GapStock

/-!
# A gap with any string on its left: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  GapStock.lean has a record for each string left of a gap, but the strings of the real run are all different.  Here the record is computed.

* `planOf n S`: works out from the string S alone at most n carries, and which levels and inert strings they leave.  There are three ends: S has become levels and
  inert strings only (`calm`), or the head reaches the block behind S and starts to convert it (`turn`), or the n carries are over (`more`).
* `planOf_ok`: the plan is right, for every S and n.
* `any_string`: what stands left of the gap after `Plan.packets` packets, in all three cases.
* `any_calm`: in the first case no stock is made, and from then on the block gets one packet of 4^l.
* `any_stock`: in the second case the block becomes a stock with the next carry, whatever its length.
* `any_gap`, `any_gap_counter`, `any_words`: the same in a gap and over a counter, and the number of words of the stock.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! ## A carry that reaches the block -/

/-- The window run of a carry whose last packet comes back to a window without cells, with twelve blank cells right of the head: the place where
the conversion of the block starts.  Returns what stands right of these cells. -/
def runF : List Nat → List Bool → List Bool → St → Option (List Bool)
  | [], l, r, q => if l = [] ∧ q = .D then splitPre Z12 r else none
  | a :: as, l, r, q =>
    match lrun trans 20000 0 (l ++ U a) r q with
    | some (.exL _ r' .E) => (splitPre pk1 r').bind (fun r1 => runF as [] r1 .D)
    | _ => none

theorem runF_sound : ∀ (as : List Nat) (l r : List Bool) (q : St) (F : List Bool), runF as l r q = some F →
    ∀ {Y Y' : Tape}, Resp as 0 Y Y' → ∀ R, ∃ s, steps s ⟨app l Y, app r R, q⟩ = some ⟨Y', app Z12 (app F R), .D⟩
  | [], l, r, q, F, h, Y, Y', hy, R => by
    unfold runF at h
    split at h
    · rename_i c; obtain ⟨rfl, rfl⟩ := c
      have hy : Y = Y' := hy
      subst hy
      rw [splitPre_sound _ _ _ h, ← app_app]; exact ⟨0, rfl⟩
    · cases h
  | a :: as, l, r, q, F, h, Y, Y', ⟨Y1, ⟨Z, hz, hv⟩, hy⟩, R => by
    unfold runF at h
    split at h
    · rename_i n r2 e
      obtain ⟨r1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      have hs := lrun_sound trans 20000 0 _ r q _ e Z R
      rw [← app_app, app_U, ← hz, splitPre_sound _ _ _ h1, ← app_app] at hs
      obtain ⟨s2, h3⟩ := hv.lcfg (app r1 R)
      obtain ⟨s3, h4⟩ := runF_sound as [] r1 .D F h2 hy R
      exact ⟨_, steps_seq trans (steps_seq trans hs h3) h4⟩
    · cases h

/-! ## Plans -/

/-- How a list of carries ends.  `calm`: nothing is left of the string.  `more S'`: the string S' is left.  `turn as s F j C`: the next carry meets the string s, takes the words `as`
and starts to convert the block, F is what stands right of the front, and on its way back the head uses j new words and leaves the string C. -/
inductive Fin where
  | calm
  | more (S' : List Bool)
  | turn (as : List Nat) (s F : List Bool) (j : Nat) (C : List Bool)

structure Plan where
  (prog : List Op) (fin : Fin)

def Plan.ok (P : Plan) (S : List Bool) : Bool := match P.fin with
  | .calm => exec P.prog S == some []
  | .more S' => exec P.prog S == some S'
  | .turn as s F j C => exec P.prog S == some (uL ++ s) && runF as s pk .E == some F && isR (lrun trans 20000 0 (Wn j) F .D) C

/-- The packets up to the end of the plan. -/
def Plan.packets (P : Plan) : Nat := match P.fin with
  | .turn .. => cost P.prog + 4 ^ levs P.prog
  | _ => cost P.prog

/-- What the carries of the plan leave of the string, before the block is converted. -/
def Plan.rest (P : Plan) : List Bool := match P.fin with
  | .calm => []
  | .more S' => S'
  | .turn _ s _ _ _ => uL ++ s

/-- **What becomes of a string.**  Y is the tape behind S.  It answers the packets of the plan. -/
theorem any_string {P : Plan} {S : List Bool} (h : P.ok S = true) {Y Y1 : Tape} (h0 : RespP P.prog Y Y1) :
    ∃ f, Row (levs P.prog) f ∧ Trips (cost P.prog) (app S Y) (f (app P.rest Y1)) := by
  apply exec_cost _ _ _ _ h0
  unfold Plan.ok at h; unfold Plan.rest
  split at h <;> simp only [Bool.and_eq_true, beq_iff_eq] at h
  · exact h
  · exact h
  · exact h.1.1

/-- **No stock.**  If the plan ends calmly, the string has become l levels and inert strings.  From then on one packet of 4^l gets through. -/
theorem any_calm {P : Plan} {S : List Bool} (h : P.ok S = true) (hc : P.fin = .calm) {Y Y1 : Tape} (h0 : RespP P.prog Y Y1) :
    (∃ f, Row (levs P.prog) f ∧ Trips P.packets (app S Y) (f Y1)) ∧
    ∀ {j : Nat} {Y2 : Tape}, Trips j Y1 Y2 → ∃ f, Row (levs P.prog) f ∧ Trips (P.packets + 4 ^ levs P.prog * j) (app S Y) (f Y2) := by
  simp only [Plan.ok, hc, beq_iff_eq] at h
  obtain ⟨f, r, t⟩ := exec_cost _ _ _ h h0
  have e : P.packets = cost P.prog := by simp only [Plan.packets, hc]
  rw [e]
  refine ⟨⟨f, r, t⟩, fun hj => ?_⟩
  obtain ⟨f2, r2, t2⟩ := r.trips hj
  exact ⟨f2, r2, Trips.add t t2⟩

/-- **A block becomes a stock**, for every string S whose plan ends that way.  Y is the tape behind S.  It answers the packets of the plan, and then m + j
steps of the conversion.  Behind the new levels stand the string C, a stock of m words, and what the conversion leaves of the block. -/
theorem any_stock {P : Plan} {S : List Bool} (h : P.ok S = true) {at' : List Nat} {s F C : List Bool} {j : Nat} (hc : P.fin = .turn at' s F j C)
    {m : Nat} {Y Y1 Y2 Y3 Y4 : Tape} {lit e : List Bool} {as : List Nat} {b : Nat}
    (h0 : RespP P.prog Y Y1) (h1 : Resp at' 0 Y1 Y2) (h2 : ConvT (m + j) Y2 (app lit Y3)) (h3 : runS b as lit Z12 .D = some e)
    (h4 : Resp as b Y3 Y4) :
    ∃ f, Row (levs P.prog) f ∧ Trips P.packets (app S Y) (f (app C (rep m wL (app e Y4)))) := by
  simp only [Plan.ok, hc, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨k1, k2⟩, k3⟩ := h
  have v : V (app s Y1) (app C (rep m wL (app e Y4))) := by
    intro R
    obtain ⟨n1, s1⟩ := runF_sound _ _ _ _ _ k2 h1 R
    obtain ⟨n2, s2⟩ := h2.run (app F R)
    obtain ⟨n3, s3⟩ := runS_sound b as lit Z12 .D e h3 h4 (rep (m + j) cw (app F R))
    obtain ⟨n4, s4⟩ := cross_cw (m + j) (app e Y4) (app F R)
    unfold isR at k3; split at k3
    · rename_i n' l' hr
      have hr2 := eq_of_beq k3; subst hr2
      have s5 := lrun_sound trans 20000 0 _ _ _ _ hr (rep m wL (app e Y4)) R
      rw [app_Wn, ← rep_add, Nat.add_comm j m] at s5
      exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s1 s2) s3) s4) s5⟩
    · cases k3
  obtain ⟨f, r, t⟩ := exec_cost _ _ _ k1 h0
  obtain ⟨f2, r2, t2⟩ := r.trips (Trips.one ⟨_, (app_app _ _ _).symm, v⟩)
  refine ⟨f2, r2, ?_⟩
  have e1 : P.packets = cost P.prog + 4 ^ levs P.prog * 1 := by simp only [Plan.packets, hc, Nat.mul_one]
  rw [e1]; exact Trips.add t t2

/-! ## The plan, computed -/

/-- The number of words u at the start, and the rest. -/
def lead : Nat → List Bool → Nat × List Bool
  | 0, s => (0, s)
  | f + 1, s => match splitPre uL s with
    | some r => ((lead f r).1 + 1, (lead f r).2)
    | none => (0, s)

/-- The first n for which t holds, among the places of s where a word u follows, or its end; with the piece before it. -/
def cut {α : Type} (t : List Bool → Option α) : List Bool → List Bool → Option (α × List Bool)
  | acc, [] => (t acc.reverse).map fun x => (x, [])
  | acc, c :: s =>
    match (if (splitPre uL (c :: s)).isSome && decide (acc ≠ []) then t acc.reverse else none) with
    | some x => some (x, c :: s)
    | none => cut t (c :: acc) s

/-- The marker that starts with the string a. -/
def markOf (a : List Bool) : Option Mark :=
  let step (g : Nat) (x : List Bool) := (runS 0 [] x pk .E).bind (splitPre (U g))
  (step 1 a).bind fun b => (step 2 b).bind fun c => (step 1 c).bind fun d => if (⟨a, b, c, d⟩ : Mark).ok then some ⟨a, b, c, d⟩ else none

/-- A level or an inert string at the start of S. -/
def peel (S : List Bool) : Option (Op × List Bool) :=
  match lead S.length S with
  | (0, _) => none
  | (k, r) => match cut markOf [] r with
    | some (M, r') => some (.lev k M, r')
    | none => (cut (fun I => if inkOk I then some I else none) [] r).map fun x => (.ink k x.1, x.2)

/-- The words that the next carry takes from the tape behind S, up to its end (`inl`) or up to the start of a conversion (`inr`). -/
def ask : Nat → List Bool → List Bool → St → Option (List Nat × Option Nat)
  | 0, _, _, _ => none
  | f + 1, S, r, q =>
    if S = [] ∧ q = .D ∧ (splitPre Z12 r).isSome then some ([], none) else
    match seg .D S r q 9 0 with
    | some (k, none) => some ([], some k)
    | some (k, some r1) => (ask f [] r1 .D).map fun p => (k :: p.1, p.2)
    | none => none

/-- The least number of new words that lets the head come back over F. -/
def backOf (F : List Bool) : Nat → Nat → Option (Nat × List Bool)
  | 0, _ => none
  | f + 1, j => match lrun trans 20000 0 (Wn j) F .D with
    | some (.exR _ l .D) => some (j, l)
    | _ => backOf F f (j + 1)

def planA : Nat → List Bool → Plan
  | 0, S => ⟨[], .more S⟩
  | f + 1, S =>
    if S = [] then ⟨[], .calm⟩ else
    match peel S with
    | some (o, S') => let p := planA f S'; ⟨o :: p.prog, p.fin⟩
    | none => ((splitPre uL S).bind fun s => (ask 60 s pk .E).bind fun
      | (as, some b) => (runS b as s pk .E).map fun S' => let p := planA f S'; ⟨.go as b :: p.prog, p.fin⟩
      | (as, none) => (runF as s pk .E).bind fun F => (backOf F 40 0).map fun p => ⟨[], .turn as s F p.1 p.2⟩).getD ⟨[], .more S⟩

/-- **The plan of a string**, for n carries and peeled pieces at most. -/
def planOf (n : Nat) (S : List Bool) : Plan := let P := planA n S; if P.ok S then P else ⟨[], .more S⟩

theorem planOf_ok (n : Nat) (S : List Bool) : (planOf n S).ok S = true := by
  show (if (planA n S).ok S then planA n S else ⟨[], .more S⟩ : Plan).ok S = true
  split
  · assumption
  · exact beq_self_eq_true (some S)

/-! ## In a gap -/

/-- **The rule for a gap.**  The head is at a checkpoint in a gap of z cells and the packets of the plan, with any string S on its left.  After these packets
the block Y behind S is a stock of m words. -/
theorem any_gap {P : Plan} {S : List Bool} (h : P.ok S = true) {at' : List Nat} {s F C : List Bool} {j : Nat} (hc : P.fin = .turn at' s F j C)
    {m : Nat} {Y Y1 Y2 Y3 Y4 : Tape} {lit e : List Bool} {as : List Nat} {b : Nat}
    (h0 : RespP P.prog Y Y1) (h1 : Resp at' 0 Y1 Y2) (h2 : ConvT (m + j) Y2 (app lit Y3)) (h3 : runS b as lit Z12 .D = some e)
    (h4 : Resp as b Y3 Y4) (z : Nat) (R : Tape) :
    ∃ t f, P.packets ≤ t ∧ Row (levs P.prog) f ∧ steps t ⟨app tailD (app S Y), z1 (4 * P.packets + 4 + z) R, .D⟩ =
      some ⟨app tailD (f (app C (rep m wL (app e Y4)))), z1 (4 + z) R, .D⟩ := by
  obtain ⟨f, r, t⟩ := any_stock h hc h0 h1 h2 h3 h4
  obtain ⟨n, l, k⟩ := gap_trips t z R
  exact ⟨n, f, l, r, k⟩

/-- The rule computed over a counter: m words, the string left of the stock and the counter after it. -/
def endP (P : Plan) (m : Nat) (as : List Nat) (b : Nat) (l : List It) : Option (List Bool × List Bool × List It) := match P.fin with
  | .turn at' _ _ j C => (respPN P.prog l).bind fun l1 => (respN at' 0 l1).bind fun l2 => (convN (m + j) l2).bind fun l3 =>
    (runS b as (litOf l3).1 Z12 .D).bind fun e => (respN as b (litOf l3).2).map fun l4 => (C, e, l4)
  | _ => none

theorem endP_trips {P : Plan} {S : List Bool} (h : P.ok S = true) {m : Nat} {as : List Nat} {b : Nat} {l l' : List It} {C e : List Bool}
    (he : endP P m as b l = some (C, e, l')) (L : Tape) :
    ∃ f, Row (levs P.prog) f ∧ Trips P.packets (app S (encN l L)) (f (app C (rep m wL (app e (encN l' L))))) := by
  unfold endP at he
  split at he
  rotate_left
  · cases he
  · rename_i at' s F j C' hc
    obtain ⟨l1, h1, he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨l2, h2, he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨l3, h3, he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨e1, h4, he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨l4, h5, he⟩ := Option.map_eq_some_iff.mp he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have c := convN_sound h3 L
    rw [litOf_sound l3 L] at c
    exact any_stock h hc (respPN_sound P.prog h1 L) (respN_sound h2 L) c h4 (respN_sound h5 L)

/-- **The rule over a counter l**, for every string S. -/
theorem any_gap_counter {P : Plan} {S : List Bool} (h : P.ok S = true) {m : Nat} {as : List Nat} {b : Nat} {l l' : List It} {C e : List Bool}
    (he : endP P m as b l = some (C, e, l')) (L : Tape) (z : Nat) (R : Tape) :
    ∃ t f, P.packets ≤ t ∧ Row (levs P.prog) f ∧ steps t ⟨app tailD (app S (encN l L)), z1 (4 * P.packets + 4 + z) R, .D⟩ =
      some ⟨app tailD (f (app C (rep m wL (app e (encN l' L))))), z1 (4 + z) R, .D⟩ := by
  obtain ⟨f, r, t⟩ := endP_trips h he L
  obtain ⟨n, l, k⟩ := gap_trips t z R
  exact ⟨n, f, l, r, k⟩

/-- 3 sends - 2 takes of a plan, as the two numbers, and the new words used on the way back. -/
def Plan.count (P : Plan) : Nat × Nat × Nat := match P.fin with
  | .turn as _ _ j _ => (sends P.prog + as.length, takes P.prog + as.sum, j)
  | _ => (sends P.prog, takes P.prog, 0)

/-- **The number of words**: with N words and digit d in the block, 3 (m + j) + t = 2 N + d mod 2 + 3 sends - 2 takes, and t < 6 when the conversion stops with
fewer than 3 words left.  So the stock has two thirds as many words as the block, up to a number that depends on S only. -/
theorem any_words {P : Plan} {m : Nat} {as : List Nat} {b d N : Nat} {r l' : List It} {C e : List Bool} (hd : d < 4)
    (h : endP P m as b (It.lev d N :: r) = some (C, e, l')) :
    ∃ t, 3 * (m + P.count.2.2) + t + 2 * P.count.2.1 = 2 * N + d % 2 + 3 * P.count.1 := by
  unfold endP at h
  split at h
  rotate_left
  · cases h
  · rename_i at' s F j C' hc
    obtain ⟨l1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l2, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l3, h3, -⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t1, p1, q1⟩ := two_prog _ h1 (t := 2 * N + d % 2) (by simp [two, hd])
    obtain ⟨t2, p2, q2⟩ := two_resp _ h2 p1
    obtain ⟨t3, p3, q3⟩ := two_conv _ h3 p2
    simp only [Plan.count, hc]
    exact ⟨t3, by omega⟩

end H60438

#print axioms H60438.any_string
#print axioms H60438.any_calm
#print axioms H60438.any_gap
#print axioms H60438.any_gap_counter
#print axioms H60438.any_words
