import Moves

/-! # Rows in which at most two pieces come close never halt

A form is a side for the head, a bit and a list of digits, one for each length between two cuts.  `formOk` runs the head
on a form with 12 free cells on both sides and asks that what it leaves is in the table again.  The table is a search
tree, written by `units/grouplean.py`; it is checked here in parts of 64 forms, which takes about 3 minutes.
`Near.lean` draws the conclusions. -/
set_option maxRecDepth 4000
namespace H138104
open TM

/-! ## Forms, and the table of all forms -/

/-- The digit 12 + r stands for all lengths from there on that are r mod 4; a smaller one is exact. -/
def dg (d : Nat) : Len := (d, Nat.ble 12 d)

def nrm (c : Nat) : Nat := if c < 16 then c else 12 + c % 4

/-- The digits that a length can have. -/
def opts (a : Len) : List Nat := if a.2 then [nrm a.1, nrm (a.1 + 4), nrm (a.1 + 8), nrm (a.1 + 12)] else [nrm a.1]

theorem nrm_rep {m n : Nat} (hm : 1 ≤ m) (h : m = n ∨ (12 ≤ m ∧ 12 ≤ n ∧ m % 4 = n % 4)) : Rep (dg (nrm m)) n := by
  unfold nrm
  split
  · rename_i h16
    refine ⟨hm, (n - m) / 4, ?_, ?_⟩
    · show n = m + 4 * ((n - m) / 4); omega
    · intro g
      have : ¬ 12 ≤ m := by
        intro h; rw [show (dg m).2 = Nat.ble 12 m from rfl, Nat.ble_eq_true_of_le h] at g; cases g
      omega
  · refine ⟨by show 1 ≤ 12 + m % 4; omega, (n - (12 + m % 4)) / 4, ?_, ?_⟩
    · show n = 12 + m % 4 + 4 * ((n - (12 + m % 4)) / 4); omega
    · intro g
      rw [show (dg (12 + m % 4)).2 = Nat.ble 12 (12 + m % 4) from rfl, Nat.ble_eq_true_of_le (by omega)] at g; cases g

theorem opts_rep {a : Len} {n : Nat} (h : Rep a n) : ∃ d ∈ opts a, Rep (dg d) n := by
  obtain ⟨c, g⟩ := a
  obtain ⟨h1, K, e, hK⟩ := h
  simp only at h1 e
  cases g with
  | false =>
    have : K = 0 := hK rfl
    exact ⟨nrm c, by simp [opts], nrm_rep h1 (by omega)⟩
  | true =>
    rcases (show K = 0 ∨ K = 1 ∨ K = 2 ∨ 3 ≤ K by omega) with h | h | h | h
    · exact ⟨nrm c, by simp [opts], nrm_rep h1 (by omega)⟩
    · exact ⟨nrm (c + 4), by simp [opts], nrm_rep (by omega) (by omega)⟩
    · exact ⟨nrm (c + 8), by simp [opts], nrm_rep (by omega) (by omega)⟩
    · exact ⟨nrm (c + 12), by simp [opts], nrm_rep (by omega) (by omega)⟩

/-- Does `f` hold for all digits that the lengths can have? -/
def allB : List Len → (List Nat → Bool) → Bool
  | [], f => f []
  | a :: l, f => (opts a).all fun d => allB l fun ds => f (d :: ds)

theorem allB_sound {l : List Len} {ns : List Nat} (r : Reps l ns) : ∀ {f : List Nat → Bool}, allB l f = true →
    ∃ ds, f ds = true ∧ Reps (ds.map dg) ns := by
  induction r with
  | nil => intro f h; exact ⟨[], h, .nil⟩
  | cons ra _ ih =>
    intro f h
    obtain ⟨d, hd, rd⟩ := opts_rep ra
    obtain ⟨ds, h1, h2⟩ := ih (List.all_eq_true.1 h d hd)
    exact ⟨d :: ds, h1, .cons rd h2⟩

/-- A form as one number: the lengths in base 16, then the side of the head and the bit. -/
def enc (right g : Bool) : List Nat → Nat
  | [] => 1 + g.toNat + 2 * right.toNat
  | d :: ds => d + 16 * enc right g ds

def dec : Nat → Nat → Bool × Bool × List Nat
  | 0, _ => (false, false, [])
  | f + 1, k => if k < 16 then (Nat.ble 3 k, Nat.beq (k % 2) 0, []) else
    match dec f (k / 16) with
    | (r, g, ds) => (r, g, k % 16 :: ds)

def fits (ds : List Nat) : Bool := Nat.ble ds.length 14 && ds.all fun d => Nat.ble 1 d && Nat.blt d 16

theorem enc_pos (r g : Bool) (ds : List Nat) (h : ds.all (fun d => Nat.ble 1 d && Nat.blt d 16) = true) : 1 ≤ enc r g ds := by
  cases ds with
  | nil => simp [enc]; omega
  | cons d ds => simp only [List.all_cons, Bool.and_eq_true, Nat.ble_eq] at h; simp only [enc]; omega

theorem dec_enc (r g : Bool) (ds : List Nat) : ∀ f, ds.length < f →
    ds.all (fun d => Nat.ble 1 d && Nat.blt d 16) = true → dec f (enc r g ds) = (r, g, ds) := by
  induction ds with
  | nil =>
    intro f hf _
    obtain ⟨f, rfl⟩ : ∃ m, f = m + 1 := ⟨f - 1, by simp at hf; omega⟩
    cases r <;> cases g <;> rfl
  | cons d ds ih =>
    intro f hf h
    obtain ⟨f, rfl⟩ : ∃ m, f = m + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have p := enc_pos r g ds h3
    have h2 : d < 16 := by simpa [Nat.blt_eq] using h2
    have h1 : 1 ≤ d := by simpa using h1
    have i := ih f (by simp at hf; omega) h3
    have e : ¬ d + 16 * enc r g ds < 16 := by omega
    simp only [enc, dec, e, ite_false, show (d + 16 * enc r g ds) / 16 = enc r g ds by omega, i,
      show (d + 16 * enc r g ds) % 16 = d by omega]

/-- A search tree with the forms as keys and a rank for each. -/
inductive Tab where
  | nil
  | node (l : Tab) (k r : Nat) (t : Tab)

def Tab.find (k : Nat) : Tab → Nat
  | .nil => 0
  | .node l k' r t => if Nat.beq k k' then r else if Nat.blt k k' then l.find k else t.find k

def Tab.all (p : Nat → Nat → Bool) : Tab → Bool
  | .nil => true
  | .node l k r t => p k r && l.all p && t.all p

theorem Tab.all_find {p : Nat → Nat → Bool} {k : Nat} : ∀ {t : Tab}, t.all p = true → t.find k ≠ 0 → p k (t.find k) = true := by
  intro t
  induction t with
  | nil => intro _ h; exact absurd rfl h
  | node l k' r t ihl iht =>
    intro h hf
    simp only [Tab.all, Bool.and_eq_true] at h
    simp only [Tab.find] at hf ⊢
    split
    · rename_i e; rw [Nat.eq_of_beq_eq_true e]; exact h.1.1
    · rename_i e
      rw [ite_eq_right e] at hf
      split
      · rename_i e2; rw [ite_eq_left e2] at hf; exact ihl h.1.2 hf
      · rename_i e2; rw [ite_eq_right e2] at hf; exact iht h.2 hf

/-! ## The check of one form -/

/-- The cell that goes on alternating behind the last stretch. -/
def cont : Bool → List Nat → Bool
  | b, [] => b
  | b, [n] => b ^^ odd n
  | b, n :: m :: l => cont (beyond b n) (m :: l)

def contL (x : Side) : Bool := cont x.1 (x.2.map Prod.fst)

def cutLast : List Len → Option (List Len × Len)
  | [] => none
  | [a] => some ([], a)
  | a :: b :: l => match cutLast (b :: l) with
    | some (m, z) => some (a :: m, z)
    | none => none

/-- What is left when the head goes out: `x` from the side of the head; `ok` looks a form up. -/
def endOk (ok : Bool → List Nat → Bool) (x : Side) : Bool :=
  match x.2 with
  | [] => false
  | a :: l => Nat.ble 7 a.1 && match cutLast l with
    | none => true
    | some (m, z) => Nat.ble 7 z.1 && allB m fun ds => fits ds && ok (!beyond x.1 a.1) ds

def win : Len := (12, false)

/-- The run from `z` ends well, with a form of the table; a form on the right has rank below `r`. -/
def runOk (t : Tab) (r : Nat) (z : Pos) : Bool :=
  match exec 100 z with
  | none => false
  | some z' =>
    let cl := contL z.L
    let cr := contL z.R
    if z'.right then
      (phase z'.s cr).isSome && z'.L.1 == cr && contL z'.L == cl &&
        endOk (fun g ds => let k := t.find (enc true g ds); Nat.blt 0 k && Nat.blt k r) z'.L
    else
      decide (z'.s = lst cl) && z'.R.1 == cl && contL z'.R == cr &&
        endOk (fun g ds => Nat.blt 0 (t.find (enc false g ds))) z'.R

/-- The head comes from the left in phase `q`. -/
def fromL (q : Nat) (g : Bool) (ds : List Nat) : Pos := ⟨true, st q, (g, [win]), (!g, ds.map dg ++ [win])⟩
/-- The head comes from the right. -/
def fromR (g : Bool) (ds : List Nat) : Pos := ⟨false, lst g, (!g, ds.map dg ++ [win]), (g, [win])⟩

def formOk (t : Tab) (k r : Nat) : Bool :=
  match dec 15 k with
  | (true, g, ds) => Nat.blt r 8 && runOk t r (fromR g ds)
  | (false, true, ds) => runOk t 8 (fromL 0 true ds) && runOk t 8 (fromL 2 true ds)
  | (false, false, ds) => runOk t 8 (fromL 1 false ds) && runOk t 8 (fromL 3 false ds)

theorem all_node {p : Nat → Nat → Bool} {l t : Tab} {k r : Nat} (h1 : l.all p = true) (h2 : t.all p = true)
    (h : p k r = true) : (Tab.node l k r t).all p = true := by simp only [Tab.all, h, h1, h2, Bool.and_true]

-- generated by units/grouplean.py: begin
def forms0 : Tab := .node (.node (.node (.node (.node (.node .nil 1 1 .nil) 2 1 (.node .nil 3 2 .nil)) 4 1 (.node
  (.node .nil 17 1 .nil) 33 1 .nil)) 49 1 (.node (.node (.node .nil 60 2 .nil) 65 2 (.node .nil 67 1 .nil)) 71 1
  (.node (.node .nil 75 1 .nil) 77 1 .nil))) 78 2 (.node (.node (.node (.node .nil 79 1 .nil) 289 1 (.node .nil 321
  1 .nil)) 353 1 (.node (.node .nil 385 1 .nil) 417 1 .nil)) 449 1 (.node (.node (.node .nil 481 1 .nil) 529 1 .nil)
  788 2 (.node (.node .nil 789 2 .nil) 792 5 .nil)))) 793 2 (.node (.node (.node (.node (.node .nil 796 5 .nil) 797
  2 (.node .nil 961 2 .nil)) 1043 1 (.node (.node .nil 1044 1 .nil) 1047 4 .nil)) 1048 1 (.node (.node (.node .nil
  1051 4 .nil) 1052 1 .nil) 1054 2 (.node (.node .nil 1055 4 .nil) 1087 1 .nil))) 1203 1 (.node (.node (.node (.node
  .nil 1233 3 .nil) 1267 1 (.node .nil 4385 1 .nil)) 4417 1 (.node (.node .nil 4449 1 .nil) 4481 1 .nil)) 4513 1
  (.node (.node (.node .nil 4545 1 .nil) 4561 1 .nil) 4577 1 (.node (.node .nil 4593 1 .nil) 4635 1 .nil))))
def forms1 : Tab := .node (.node (.node (.node (.node (.node .nil 4639 1 .nil) 5147 1 (.node .nil 5149 1 .nil)) 5151
  1 (.node (.node .nil 5659 1 .nil) 5661 1 .nil)) 5663 1 (.node (.node (.node .nil 5985 1 .nil) 6017 1 .nil) 6049 1
  (.node (.node .nil 6081 1 .nil) 6113 1 .nil))) 6171 1 (.node (.node (.node (.node .nil 6173 1 .nil) 6175 1 (.node
  .nil 6209 1 .nil)) 6241 1 (.node (.node .nil 6273 1 .nil) 6305 1 .nil)) 6337 1 (.node (.node (.node .nil 6369 1
  .nil) 6465 1 .nil) 6497 1 (.node (.node .nil 6529 1 .nil) 6561 1 .nil)))) 6593 1 (.node (.node (.node (.node
  (.node .nil 6625 1 .nil) 6683 1 (.node .nil 6685 1 .nil)) 6687 1 (.node (.node .nil 7009 1 .nil) 7041 1 .nil))
  7073 1 (.node (.node (.node .nil 7105 1 .nil) 7137 1 .nil) 7195 1 (.node (.node .nil 7197 1 .nil) 7199 1 .nil)))
  7201 1 (.node (.node (.node (.node .nil 7233 1 .nil) 7265 1 (.node .nil 7297 1 .nil)) 7329 1 (.node (.node .nil
  7361 1 .nil) 7393 1 .nil)) 7457 1 (.node (.node (.node .nil 7489 1 .nil) 7521 1 .nil) 7553 1 (.node (.node .nil
  7585 1 .nil) 7617 1 .nil))))
def forms2 : Tab := .node forms0 4637 1 forms1
def forms3 : Tab := .node (.node (.node (.node (.node (.node .nil 7707 1 .nil) 7709 1 (.node .nil 7711 1 .nil)) 7713
  1 (.node (.node .nil 7745 1 .nil) 7777 1 .nil)) 7809 1 (.node (.node (.node .nil 7841 1 .nil) 7873 1 .nil) 7905 1
  (.node (.node .nil 7969 1 .nil) 8001 1 .nil))) 8033 1 (.node (.node (.node (.node .nil 8065 1 .nil) 8097 1 (.node
  .nil 8129 1 .nil)) 8161 1 (.node (.node .nil 8641 1 .nil) 8657 1 .nil)) 8673 1 (.node (.node (.node .nil 8689 1
  .nil) 8732 1 .nil) 8734 1 (.node (.node .nil 9244 1 .nil) 9246 1 .nil)))) 9756 1 (.node (.node (.node (.node
  (.node .nil 9758 1 .nil) 10268 1 (.node .nil 10270 1 .nil)) 10780 1 (.node (.node .nil 10782 1 .nil) 11292 1
  .nil)) 11294 1 (.node (.node (.node .nil 11804 1 .nil) 11806 1 .nil) 12606 2 (.node (.node .nil 12620 2 .nil)
  12623 3 .nil))) 12670 6 (.node (.node (.node (.node .nil 12679 6 .nil) 12680 2 (.node .nil 12683 7 .nil)) 12684 2
  (.node (.node .nil 12687 7 .nil) 12721 2 .nil)) 12734 6 (.node (.node (.node .nil 12737 3 .nil) 12743 6 .nil)
  12744 2 (.node (.node .nil 12747 7 .nil) 12748 2 .nil))))
def forms4 : Tab := .node (.node (.node (.node (.node (.node .nil 12785 2 .nil) 12798 6 (.node .nil 13249 2 .nil))
  13588 2 (.node (.node .nil 14612 2 .nil) 15124 2 .nil)) 15380 3 (.node (.node (.node .nil 15384 5 .nil) 15388 5
  .nil) 15636 2 (.node (.node .nil 15640 5 .nil) 15644 5 .nil))) 15892 2 (.node (.node (.node (.node .nil 16148 2
  .nil) 16152 5 (.node .nil 16156 5 .nil)) 16691 1 (.node (.node .nil 16697 1 .nil) 16699 1 .nil)) 16701 1 (.node
  (.node (.node .nil 16703 1 .nil) 16712 1 .nil) 16714 2 (.node (.node .nil 16715 1 .nil) 16716 1 .nil)))) 16717 1
  (.node (.node (.node (.node (.node .nil 16718 2 .nil) 16719 1 (.node .nil 16728 1 .nil)) 16732 1 (.node (.node
  .nil 16755 1 .nil) 16761 5 .nil)) 16763 1 (.node (.node (.node .nil 16765 5 .nil) 16767 1 .nil) 16771 2 (.node
  (.node .nil 16774 5 .nil) 16775 1 .nil))) 16776 1 (.node (.node (.node (.node .nil 16778 6 .nil) 16779 1 (.node
  .nil 16780 1 .nil)) 16781 1 (.node (.node .nil 16782 6 .nil) 16783 1 .nil)) 16792 1 (.node (.node (.node .nil
  16796 1 .nil) 16819 1 .nil) 16825 5 (.node (.node .nil 16827 1 .nil) 16829 5 .nil))))
def forms5 : Tab := .node forms3 12751 7 forms4
def forms6 : Tab := .node forms2 7649 1 forms5
def forms7 : Tab := .node (.node (.node (.node (.node (.node .nil 16833 3 .nil) 16835 2 (.node .nil 16838 5 .nil))
  16839 1 (.node (.node .nil 16840 1 .nil) 16842 6 .nil)) 16843 1 (.node (.node (.node .nil 16844 1 .nil) 16845 1
  (.node .nil 16846 6 .nil)) 16847 1 (.node (.node .nil 16849 4 .nil) 16856 1 .nil))) 16860 1 (.node (.node (.node
  (.node .nil 16867 1 .nil) 16883 1 (.node .nil 16889 5 .nil)) 16891 1 (.node (.node .nil 16893 5 .nil) 16895 1
  .nil)) 17331 1 (.node (.node (.node .nil 17361 3 .nil) 17395 1 .nil) 17428 1 (.node (.node .nil 17683 1 .nil)
  18452 1 .nil)))) 18707 1 (.node (.node (.node (.node (.node .nil 18964 1 .nil) 19219 1 (.node .nil 19220 3 .nil))
  19224 3 (.node (.node .nil 19228 3 .nil) 19475 2 .nil)) 19476 1 (.node (.node (.node .nil 19479 4 .nil) 19480 1
  .nil) 19483 4 (.node (.node .nil 19484 1 .nil) 19487 4 .nil))) 19731 1 (.node (.node (.node (.node .nil 19735 4
  .nil) 19739 4 (.node .nil 19743 4 .nil)) 19987 1 (.node (.node .nil 19988 1 .nil) 19992 1 .nil)) 19996 1 (.node
  (.node (.node .nil 20243 1 .nil) 20244 3 .nil) 20247 4 (.node (.node .nil 20248 3 .nil) 20251 4 .nil))))
def forms8 : Tab := .node (.node (.node (.node (.node (.node .nil 20255 4 .nil) 69921 1 (.node .nil 69953 1 .nil))
  69985 1 (.node (.node .nil 70017 1 .nil) 70049 1 .nil)) 70081 1 (.node (.node (.node .nil 70113 1 .nil) 70177 1
  .nil) 70209 1 (.node (.node .nil 70241 1 .nil) 70273 1 .nil))) 70305 1 (.node (.node (.node (.node .nil 70337 1
  .nil) 70369 1 (.node .nil 71201 1 .nil)) 71233 1 (.node (.node .nil 71265 1 .nil) 71297 1 .nil)) 71329 1 (.node
  (.node (.node .nil 71361 1 .nil) 71393 1 .nil) 72225 1 (.node (.node .nil 72257 1 .nil) 72289 1 .nil)))) 72321 1
  (.node (.node (.node (.node (.node .nil 72353 1 .nil) 72385 1 (.node .nil 72417 1 .nil)) 72737 1 (.node (.node
  .nil 72769 1 .nil) 72801 1 .nil)) 72833 1 (.node (.node (.node .nil 72865 1 .nil) 72897 1 .nil) 72929 1 (.node
  (.node .nil 72993 1 .nil) 73025 1 .nil))) 73057 1 (.node (.node (.node (.node .nil 73089 1 .nil) 73121 1 (.node
  .nil 73153 1 .nil)) 73185 1 (.node (.node .nil 73249 1 .nil) 73281 1 .nil)) 73313 1 (.node (.node (.node .nil
  73345 1 .nil) 73377 1 .nil) 73409 1 (.node (.node .nil 73441 1 .nil) 73505 1 .nil))))
def forms9 : Tab := .node forms7 20252 3 forms8
def forms10 : Tab := .node (.node (.node (.node (.node (.node .nil 73569 1 .nil) 73601 1 (.node .nil 73633 1 .nil))
  73665 1 (.node (.node .nil 73697 1 .nil) 74193 1 .nil)) 74225 1 (.node (.node (.node .nil 82385 1 .nil) 82417 1
  .nil) 90577 1 (.node (.node .nil 90609 1 .nil) 98769 1 .nil))) 98801 1 (.node (.node (.node (.node .nil 106961 1
  .nil) 106993 1 (.node .nil 115153 1 .nil)) 115185 1 (.node (.node .nil 123345 1 .nil) 123377 1 .nil)) 139713 1
  (.node (.node (.node .nil 139745 1 .nil) 147905 1 .nil) 147937 1 (.node (.node .nil 156097 1 .nil) 156129 1
  .nil)))) 164289 1 (.node (.node (.node (.node (.node .nil 164321 1 .nil) 172481 1 (.node .nil 172513 1 .nil))
  180673 1 (.node (.node .nil 180705 1 .nil) 188865 1 .nil)) 188897 1 (.node (.node (.node .nil 201569 2 .nil)
  201633 2 .nil) 201697 2 (.node (.node .nil 201793 2 .nil) 201841 3 .nil))) 201857 2 (.node (.node (.node (.node
  .nil 201905 3 .nil) 201921 2 (.node .nil 201969 3 .nil)) 202593 5 (.node (.node .nil 202657 5 .nil) 202721 5
  .nil)) 202817 2 (.node (.node (.node .nil 202865 6 .nil) 202881 2 .nil) 202929 6 (.node (.node .nil 202945 2 .nil)
  202993 6 .nil))))
def forms11 : Tab := .node (.node (.node (.node (.node (.node .nil 203681 5 .nil) 203745 5 (.node .nil 203796 3
  .nil)) 203800 5 (.node (.node .nil 203804 5 .nil) 203841 2 .nil)) 203889 6 (.node (.node (.node .nil 203905 2
  .nil) 203953 6 .nil) 203969 2 (.node (.node .nil 204017 6 .nil) 204052 4 .nil))) 204056 5 (.node (.node (.node
  (.node .nil 204060 5 .nil) 204308 2 (.node .nil 204564 2 .nil)) 204641 5 (.node (.node .nil 204705 5 .nil) 204769
  5 .nil)) 212244 2 (.node (.node (.node .nil 212248 5 .nil) 212252 5 .nil) 212756 2 (.node (.node .nil 267028 3
  .nil) 267071 1 .nil)))) 267121 3 (.node (.node (.node (.node (.node .nil 267185 3 .nil) 267219 1 (.node .nil
  267249 3 .nil)) 267281 3 (.node (.node .nil 267345 3 .nil) 267409 3 .nil)) 267443 1 (.node (.node (.node .nil
  267457 4 .nil) 267473 3 .nil) 267491 1 (.node (.node .nil 267507 1 .nil) 268052 3 .nil))) 268095 1 (.node (.node
  (.node (.node .nil 268145 6 .nil) 268209 6 (.node .nil 268243 1 .nil)) 268273 6 (.node (.node .nil 268305 3 .nil)
  268369 3 .nil)) 268433 3 (.node (.node (.node .nil 268467 1 .nil) 268481 7 .nil) 268497 3 (.node (.node .nil
  268515 1 .nil) 268531 1 .nil))))
def forms12 : Tab := .node forms10 203617 5 forms11
def forms13 : Tab := .node forms9 73537 1 forms12
def forms14 : Tab := .node forms6 16831 1 forms13
def forms15 : Tab := .node (.node (.node (.node (.node (.node .nil 269119 1 .nil) 269169 6 (.node .nil 269233 6
  .nil)) 269267 1 (.node (.node .nil 269297 6 .nil) 269329 3 .nil)) 269331 2 (.node (.node (.node .nil 269332 4
  .nil) 269335 4 (.node .nil 269336 4 .nil)) 269339 4 (.node (.node .nil 269340 4 .nil) 269343 4 .nil))) 269393 3
  (.node (.node (.node (.node .nil 269457 3 .nil) 269491 1 (.node .nil 269505 7 .nil)) 269521 3 (.node (.node .nil
  269539 1 .nil) 269555 1 .nil)) 269587 3 (.node (.node (.node .nil 269591 4 .nil) 269595 4 .nil) 269599 4 (.node
  (.node .nil 269843 1 .nil) 270099 1 .nil)))) 270100 3 (.node (.node (.node (.node (.node .nil 270104 3 .nil)
  270108 3 (.node .nil 270143 1 .nil)) 270193 6 (.node (.node .nil 270257 6 .nil) 270291 1 .nil)) 270321 6 (.node
  (.node (.node .nil 277524 1 .nil) 277528 1 .nil) 277532 1 (.node (.node .nil 277779 1 .nil) 277783 4 .nil)))
  277787 4 (.node (.node (.node (.node .nil 277791 4 .nil) 278291 1 (.node .nil 315699 1 .nil)) 315763 1 (.node
  (.node .nil 315827 1 .nil) 315891 1 .nil)) 1118747 1 (.node (.node (.node .nil 1118749 1 .nil) 1118751 1 .nil)
  1119259 1 (.node (.node .nil 1119261 1 .nil) 1119263 1 .nil))))
def forms16 : Tab := .node (.node (.node (.node (.node (.node .nil 1119617 1 .nil) 1119649 1 (.node .nil 1119681 1
  .nil)) 1119713 1 (.node (.node .nil 1119771 1 .nil) 1119773 1 .nil)) 1119775 1 (.node (.node (.node .nil 1120097 1
  .nil) 1120129 1 .nil) 1120161 1 (.node (.node .nil 1120193 1 .nil) 1120225 1 .nil))) 1120283 1 (.node (.node
  (.node (.node .nil 1120285 1 .nil) 1120287 1 (.node .nil 1120609 1 .nil)) 1120641 1 (.node (.node .nil 1120673 1
  .nil) 1120705 1 .nil)) 1120737 1 (.node (.node (.node .nil 1120795 1 .nil) 1120797 1 .nil) 1120799 1 (.node (.node
  .nil 1121121 1 .nil) 1121153 1 .nil)))) 1121185 1 (.node (.node (.node (.node (.node .nil 1121217 1 .nil) 1121249
  1 (.node .nil 1121307 1 .nil)) 1121309 1 (.node (.node .nil 1121311 1 .nil) 1121569 1 .nil)) 1121601 1 (.node
  (.node (.node .nil 1121633 1 .nil) 1121665 1 .nil) 1121697 1 (.node (.node .nil 1121729 1 .nil) 1121761 1 .nil)))
  1121819 1 (.node (.node (.node (.node .nil 1121821 1 .nil) 1121823 1 (.node .nil 1122081 1 .nil)) 1122113 1 (.node
  (.node .nil 1122145 1 .nil) 1122177 1 .nil)) 1122209 1 (.node (.node (.node .nil 1122241 1 .nil) 1122273 1 .nil)
  1122769 1 (.node (.node .nil 1122801 1 .nil) 1130961 1 .nil))))
def forms17 : Tab := .node forms15 1119585 1 forms16
def forms18 : Tab := .node (.node (.node (.node (.node (.node .nil 1139153 1 .nil) 1139185 1 (.node .nil 1147345 1
  .nil)) 1147377 1 (.node (.node .nil 1155361 1 .nil) 1155393 1 .nil)) 1155425 1 (.node (.node (.node .nil 1155457 1
  .nil) 1155489 1 .nil) 1155521 1 (.node (.node .nil 1155537 1 .nil) 1155553 1 .nil))) 1155569 1 (.node (.node
  (.node (.node .nil 1163553 1 .nil) 1163585 1 (.node .nil 1163617 1 .nil)) 1163649 1 (.node (.node .nil 1163681 1
  .nil) 1163713 1 .nil)) 1163729 1 (.node (.node (.node .nil 1163745 1 .nil) 1163761 1 .nil) 1167649 1 (.node (.node
  .nil 1167681 1 .nil) 1167713 1 .nil)))) 1167745 1 (.node (.node (.node (.node (.node .nil 1167777 1 .nil) 1167809
  1 (.node .nil 1167841 1 .nil)) 1171745 1 (.node (.node .nil 1171777 1 .nil) 1171809 1 .nil)) 1171841 1 (.node
  (.node (.node .nil 1171873 1 .nil) 1171905 1 .nil) 1171921 1 (.node (.node .nil 1171937 1 .nil) 1171953 1 .nil)))
  1175841 1 (.node (.node (.node (.node .nil 1175873 1 .nil) 1175905 1 (.node .nil 1175937 1 .nil)) 1175969 1 (.node
  (.node .nil 1176001 1 .nil) 1176033 1 .nil)) 1184801 1 (.node (.node (.node .nil 1184833 1 .nil) 1184865 1 .nil)
  1184897 1 (.node (.node .nil 1184929 1 .nil) 1184961 1 .nil))))
def forms19 : Tab := .node (.node (.node (.node (.node (.node .nil 1185345 1 .nil) 1185377 1 (.node .nil 1185409 1
  .nil)) 1185441 1 (.node (.node .nil 1185473 1 .nil) 1185505 1 .nil)) 1185825 1 (.node (.node (.node .nil 1185857 1
  .nil) 1185889 1 .nil) 1185921 1 (.node (.node .nil 1185953 1 .nil) 1185985 1 .nil))) 1186017 1 (.node (.node
  (.node (.node .nil 1186337 1 .nil) 1186369 1 (.node .nil 1186401 1 .nil)) 1186433 1 (.node (.node .nil 1186465 1
  .nil) 1186497 1 .nil)) 1186529 1 (.node (.node (.node .nil 1186849 1 .nil) 1186881 1 .nil) 1186913 1 (.node (.node
  .nil 1186945 1 .nil) 1186977 1 .nil)))) 1187009 1 (.node (.node (.node (.node (.node .nil 1187041 1 .nil) 1187361
  1 (.node .nil 1187393 1 .nil)) 1187425 1 (.node (.node .nil 1187457 1 .nil) 1187489 1 .nil)) 1187521 1 (.node
  (.node (.node .nil 1187553 1 .nil) 1315393 1 .nil) 1315425 1 (.node (.node .nil 1315457 1 .nil) 1315489 1 .nil)))
  1315521 1 (.node (.node (.node (.node .nil 1315553 1 .nil) 1315873 1 (.node .nil 1315905 1 .nil)) 1315937 1 (.node
  (.node .nil 1315969 1 .nil) 1316001 1 .nil)) 1316033 1 (.node (.node (.node .nil 1316065 1 .nil) 1316385 1 .nil)
  1316417 1 (.node (.node .nil 1316449 1 .nil) 1316481 1 .nil))))
def forms20 : Tab := .node forms18 1184993 1 forms19
def forms21 : Tab := .node forms17 1130993 1 forms20
def forms22 : Tab := .node (.node (.node (.node (.node (.node .nil 1316545 1 .nil) 1316577 1 (.node .nil 1316897 1
  .nil)) 1316929 1 (.node (.node .nil 1316961 1 .nil) 1316993 1 .nil)) 1317025 1 (.node (.node (.node .nil 1317057 1
  .nil) 1317089 1 .nil) 1317409 1 (.node (.node .nil 1317441 1 .nil) 1317473 1 .nil))) 1317505 1 (.node (.node
  (.node (.node .nil 1317537 1 .nil) 1317569 1 (.node .nil 1317601 1 .nil)) 1317921 1 (.node (.node .nil 1317953 1
  .nil) 1317985 1 .nil)) 1318017 1 (.node (.node (.node .nil 1318049 1 .nil) 1318081 1 .nil) 1318113 1 (.node (.node
  .nil 1318433 1 .nil) 1318465 1 .nil)))) 1318497 1 (.node (.node (.node (.node (.node .nil 1318529 1 .nil) 1318561
  1 (.node .nil 1318593 1 .nil)) 1318625 1 (.node (.node .nil 1446433 1 .nil) 1446465 1 .nil)) 1446497 1 (.node
  (.node (.node .nil 1446529 1 .nil) 1446561 1 .nil) 1446593 1 (.node (.node .nil 1446625 1 .nil) 1447457 1 .nil)))
  1447489 1 (.node (.node (.node (.node .nil 1447521 1 .nil) 1447553 1 (.node .nil 1447585 1 .nil)) 1447617 1 (.node
  (.node .nil 1447649 1 .nil) 1448481 1 .nil)) 1448513 1 (.node (.node (.node .nil 1448545 1 .nil) 1448577 1 .nil)
  1448609 1 (.node (.node .nil 1448641 1 .nil) 1448673 1 .nil))))
def forms23 : Tab := .node (.node (.node (.node (.node (.node .nil 1449025 1 .nil) 1449057 1 (.node .nil 1449089 1
  .nil)) 1449121 1 (.node (.node .nil 1449153 1 .nil) 1449185 1 .nil)) 1449505 1 (.node (.node (.node .nil 1449537 1
  .nil) 1449569 1 .nil) 1449601 1 (.node (.node .nil 1449633 1 .nil) 1449665 1 .nil))) 1449697 1 (.node (.node
  (.node (.node .nil 1577505 1 .nil) 1577537 1 (.node .nil 1577569 1 .nil)) 1577601 1 (.node (.node .nil 1577633 1
  .nil) 1577665 1 .nil)) 1577697 1 (.node (.node (.node .nil 1578529 1 .nil) 1578561 1 .nil) 1578593 1 (.node (.node
  .nil 1578625 1 .nil) 1578657 1 .nil)))) 1578689 1 (.node (.node (.node (.node (.node .nil 1578721 1 .nil) 1579553
  1 (.node .nil 1579585 1 .nil)) 1579617 1 (.node (.node .nil 1579649 1 .nil) 1579681 1 .nil)) 1579713 1 (.node
  (.node (.node .nil 1579745 1 .nil) 1580065 1 .nil) 1580097 1 (.node (.node .nil 1580129 1 .nil) 1580161 1 .nil)))
  1580193 1 (.node (.node (.node (.node .nil 1580225 1 .nil) 1580257 1 (.node .nil 1580577 1 .nil)) 1580609 1 (.node
  (.node .nil 1580641 1 .nil) 1580673 1 .nil)) 1580705 1 (.node (.node (.node .nil 1580737 1 .nil) 1580769 1 .nil)
  1708577 1 (.node (.node .nil 1708609 1 .nil) 1708641 1 .nil))))
def forms24 : Tab := .node forms22 1448993 1 forms23
def forms25 : Tab := .node (.node (.node (.node (.node (.node .nil 1708705 1 .nil) 1708737 1 (.node .nil 1708769 1
  .nil)) 1709601 1 (.node (.node .nil 1709633 1 .nil) 1709665 1 .nil)) 1709697 1 (.node (.node (.node .nil 1709729 1
  .nil) 1709761 1 .nil) 1709793 1 (.node (.node .nil 1710625 1 .nil) 1710657 1 .nil))) 1710689 1 (.node (.node
  (.node (.node .nil 1710721 1 .nil) 1710753 1 (.node .nil 1710785 1 .nil)) 1710817 1 (.node (.node .nil 1711137 1
  .nil) 1711169 1 .nil)) 1711201 1 (.node (.node (.node .nil 1711233 1 .nil) 1711265 1 .nil) 1711297 1 (.node (.node
  .nil 1711329 1 .nil) 1711649 1 .nil)))) 1711681 1 (.node (.node (.node (.node (.node .nil 1711713 1 .nil) 1711745
  1 (.node .nil 1711777 1 .nil)) 1711809 1 (.node (.node .nil 1711841 1 .nil) 1839393 1 .nil)) 1839425 1 (.node
  (.node (.node .nil 1839457 1 .nil) 1839489 1 .nil) 1839521 1 (.node (.node .nil 1839553 1 .nil) 1839585 1 .nil)))
  1839649 1 (.node (.node (.node (.node .nil 1839681 1 .nil) 1839713 1 (.node .nil 1839745 1 .nil)) 1839777 1 (.node
  (.node .nil 1839809 1 .nil) 1839841 1 .nil)) 1840673 1 (.node (.node (.node .nil 1840705 1 .nil) 1840737 1 .nil)
  1840769 1 (.node (.node .nil 1840801 1 .nil) 1840833 1 .nil))))
def forms26 : Tab := .node (.node (.node (.node (.node (.node .nil 1841697 1 .nil) 1841729 1 (.node .nil 1841761 1
  .nil)) 1841793 1 (.node (.node .nil 1841825 1 .nil) 1841857 1 .nil)) 1841889 1 (.node (.node (.node .nil 1842209 1
  .nil) 1842241 1 .nil) 1842273 1 (.node (.node .nil 1842305 1 .nil) 1842337 1 .nil))) 1842369 1 (.node (.node
  (.node (.node .nil 1842401 1 .nil) 1842721 1 (.node .nil 1842753 1 .nil)) 1842785 1 (.node (.node .nil 1842817 1
  .nil) 1842849 1 .nil)) 1842881 1 (.node (.node (.node .nil 1842913 1 .nil) 1904929 1 .nil) 1904961 1 (.node (.node
  .nil 1904993 1 .nil) 1905025 1 .nil)))) 1905057 1 (.node (.node (.node (.node (.node .nil 1905089 1 .nil) 1905121
  1 (.node .nil 1970465 1 .nil)) 1970497 1 (.node (.node .nil 1970529 1 .nil) 1970561 1 .nil)) 1970593 1 (.node
  (.node (.node .nil 1970625 1 .nil) 1970657 1 .nil) 1970721 1 (.node (.node .nil 1970753 1 .nil) 1970785 1 .nil)))
  1970817 1 (.node (.node (.node (.node .nil 1970849 1 .nil) 1970881 1 (.node .nil 1970913 1 .nil)) 1971745 1 (.node
  (.node .nil 1971777 1 .nil) 1971809 1 .nil)) 1971841 1 (.node (.node (.node .nil 1971873 1 .nil) 1971905 1 .nil)
  1971937 1 (.node (.node .nil 1972769 1 .nil) 1972801 1 .nil))))
def forms27 : Tab := .node forms25 1840865 1 forms26
def forms28 : Tab := .node forms24 1708673 1 forms27
def forms29 : Tab := .node forms21 1316513 1 forms28
def forms30 : Tab := .node forms14 269076 3 forms29
def forms31 : Tab := .node (.node (.node (.node (.node (.node .nil 1972865 1 .nil) 1972897 1 (.node .nil 1972929 1
  .nil)) 1972961 1 (.node (.node .nil 1973281 1 .nil) 1973313 1 .nil)) 1973345 1 (.node (.node (.node .nil 1973377 1
  .nil) 1973409 1 (.node .nil 1973441 1 .nil)) 1973473 1 (.node (.node .nil 1973793 1 .nil) 1973825 1 .nil)))
  1973857 1 (.node (.node (.node (.node .nil 1973889 1 .nil) 1973921 1 (.node .nil 1973953 1 .nil)) 1973985 1 (.node
  (.node .nil 2036001 1 .nil) 2036033 1 .nil)) 2036065 1 (.node (.node (.node .nil 2036097 1 .nil) 2036129 1 .nil)
  2036161 1 (.node (.node .nil 2036193 1 .nil) 2167324 1 .nil)))) 2167326 1 (.node (.node (.node (.node (.node .nil
  2167836 1 .nil) 2167838 1 (.node .nil 2168348 1 .nil)) 2168350 1 (.node (.node .nil 2168860 1 .nil) 2168862 1
  .nil)) 2169372 1 (.node (.node (.node .nil 2169374 1 .nil) 2169884 1 .nil) 2169886 1 (.node (.node .nil 2170396 1
  .nil) 2170398 1 .nil))) 2171329 1 (.node (.node (.node (.node .nil 2171361 1 .nil) 2179521 1 (.node .nil 2179553 1
  .nil)) 2187713 1 (.node (.node .nil 2187745 1 .nil) 2195905 1 .nil)) 2195937 1 (.node (.node (.node .nil 2204097 1
  .nil) 2204129 1 .nil) 2212289 1 (.node (.node .nil 2212321 1 .nil) 2220481 1 .nil))))
def forms32 : Tab := .node (.node (.node (.node (.node (.node .nil 2235409 1 .nil) 2235921 1 (.node .nil 2366481 1
  .nil)) 2366993 1 (.node (.node .nil 2497553 1 .nil) 2498065 1 .nil)) 2628625 1 (.node (.node (.node .nil 2629137 1
  .nil) 2759697 1 .nil) 2760209 1 (.node (.node .nil 2890769 1 .nil) 2891281 1 .nil))) 3021841 1 (.node (.node
  (.node (.node .nil 3022353 1 .nil) 3224340 2 (.node .nil 3224449 2 .nil)) 3224513 2 (.node (.node .nil 3225364 2
  .nil) 3225368 5 .nil)) 3225372 5 (.node (.node (.node .nil 3225876 2 .nil) 3226388 2 .nil) 3226392 5 (.node (.node
  .nil 3226396 5 .nil) 3226900 2 .nil)))) 3227412 2 (.node (.node (.node (.node (.node .nil 3227416 5 .nil) 3227420
  5 (.node .nil 3227928 5 .nil)) 3227932 5 (.node (.node .nil 3228436 2 .nil) 3228692 3 .nil)) 3228948 2 (.node
  (.node (.node .nil 3228952 5 .nil) 3228956 5 .nil) 3229460 2 (.node (.node .nil 3229716 3 .nil) 3229972 2 .nil)))
  3229976 5 (.node (.node (.node (.node .nil 3229980 5 .nil) 3230484 2 (.node .nil 3230740 3 .nil)) 3230744 5 (.node
  (.node .nil 3230748 5 .nil) 3230996 2 .nil)) 3231000 5 (.node (.node (.node .nil 3231004 5 .nil) 3231252 2 .nil)
  3231508 2 (.node (.node .nil 3240724 6 .nil) 3240833 2 .nil))))
def forms33 : Tab := .node forms31 2220513 1 forms32
def forms34 : Tab := .node (.node (.node (.node (.node (.node .nil 3241748 6 .nil) 3241752 5 (.node .nil 3241756 5
  .nil)) 3242260 2 (.node (.node .nil 3242772 6 .nil) 3242776 5 .nil)) 3242780 5 (.node (.node (.node .nil 3243284 2
  .nil) 3243796 6 .nil) 3243800 5 (.node (.node .nil 3243804 5 .nil) 3244308 2 .nil))) 3244312 5 (.node (.node
  (.node (.node .nil 3244316 5 .nil) 3244820 2 (.node .nil 3245076 7 .nil)) 3245332 2 (.node (.node .nil 3245336 5
  .nil) 3245340 5 .nil)) 3245844 2 (.node (.node (.node .nil 3246100 7 .nil) 3246356 2 .nil) 3246360 5 (.node (.node
  .nil 3246364 5 .nil) 3246868 2 .nil)))) 3247124 7 (.node (.node (.node (.node (.node .nil 3247128 5 .nil) 3247132
  5 (.node .nil 3247380 2 .nil)) 3247384 5 (.node (.node .nil 3247388 5 .nil) 3247636 2 .nil)) 3247892 2 (.node
  (.node (.node .nil 3257108 6 .nil) 3257217 2 .nil) 3257281 2 (.node (.node .nil 3258132 6 .nil) 3258136 5 .nil)))
  3258140 5 (.node (.node (.node (.node .nil 3258644 2 .nil) 3259156 6 (.node .nil 3259160 5 .nil)) 3259164 5 (.node
  (.node .nil 3259668 2 .nil) 3260180 6 .nil)) 3260184 5 (.node (.node (.node .nil 3260188 5 .nil) 3260692 2 .nil)
  3260696 5 (.node (.node .nil 3260700 5 .nil) 3261204 2 .nil))))
def forms35 : Tab := .node (.node (.node (.node (.node (.node .nil 3261716 2 .nil) 3261720 5 (.node .nil 3261724 5
  .nil)) 3262228 2 (.node (.node .nil 3262484 7 .nil) 3262740 2 .nil)) 3262744 5 (.node (.node (.node .nil 3262748 5
  .nil) 3263252 2 .nil) 3263508 7 (.node (.node .nil 3263512 5 .nil) 3263516 5 .nil))) 3263764 2 (.node (.node
  (.node (.node .nil 3263768 5 .nil) 3263772 5 (.node .nil 3264020 2 .nil)) 3264276 2 (.node (.node .nil 3273492 6
  .nil) 3273601 2 .nil)) 3273665 2 (.node (.node (.node .nil 3274516 6 .nil) 3274520 5 .nil) 3274524 5 (.node (.node
  .nil 3275028 2 .nil) 3275540 6 .nil)))) 3275544 5 (.node (.node (.node (.node (.node .nil 3275548 5 .nil) 3276052
  2 (.node .nil 3276564 6 .nil)) 3276568 5 (.node (.node .nil 3276572 5 .nil) 4272455 4 .nil)) 4272457 1 (.node
  (.node (.node .nil 4272459 4 .nil) 4272461 1 .nil) 4272463 4 (.node (.node .nil 4272915 1 .nil) 4273041 3 .nil)))
  4273075 1 (.node (.node (.node (.node .nil 4273105 3 .nil) 4273139 1 (.node .nil 4273684 1 .nil)) 4273688 1 (.node
  (.node .nil 4273692 1 .nil) 4273939 1 .nil)) 4273943 4 (.node (.node (.node .nil 4273947 4 .nil) 4273951 4 .nil)
  4274451 1 (.node (.node .nil 4274708 1 .nil) 4274712 1 .nil))))
def forms36 : Tab := .node forms34 3261460 7 forms35
def forms37 : Tab := .node forms33 3240897 2 forms36
def forms38 : Tab := .node (.node (.node (.node (.node (.node .nil 4274963 1 .nil) 4274967 4 (.node .nil 4274971 4
  .nil)) 4274975 4 (.node (.node .nil 4275475 1 .nil) 4275732 1 .nil)) 4275736 1 (.node (.node (.node .nil 4275740 1
  .nil) 4275987 1 .nil) 4275991 4 (.node (.node .nil 4275995 4 .nil) 4275999 4 .nil))) 4276503 4 (.node (.node
  (.node (.node .nil 4276507 4 .nil) 4276511 4 (.node .nil 4277011 1 .nil)) 4277012 3 (.node (.node .nil 4277267 2
  .nil) 4277272 1 .nil)) 4277276 1 (.node (.node (.node .nil 4277523 1 .nil) 4277527 4 .nil) 4277531 4 (.node (.node
  .nil 4277535 4 .nil) 4278035 1 .nil)))) 4278036 3 (.node (.node (.node (.node (.node .nil 4278291 2 .nil) 4278292
  1 (.node .nil 4278296 1 .nil)) 4278300 1 (.node (.node .nil 4278547 1 .nil) 4278551 4 .nil)) 4278555 4 (.node
  (.node (.node .nil 4278559 4 .nil) 4279059 1 .nil) 4279060 3 (.node (.node .nil 4279064 3 .nil) 4279068 3 .nil)))
  4279315 2 (.node (.node (.node (.node .nil 4279316 1 .nil) 4279319 4 (.node .nil 4279320 1 .nil)) 4279323 4 (.node
  (.node .nil 4279324 1 .nil) 4279327 4 .nil)) 4279571 1 (.node (.node (.node .nil 4279575 4 .nil) 4279579 4 .nil)
  4279583 4 (.node (.node .nil 4279827 1 .nil) 4280083 1 .nil))))
def forms39 : Tab := .node (.node (.node (.node (.node (.node .nil 4280088 3 .nil) 4280092 3 (.node .nil 4281108 3
  .nil)) 4282132 3 (.node (.node .nil 4283156 3 .nil) 4284180 3 .nil)) 4288839 4 (.node (.node (.node .nil 4288841 1
  .nil) 4288843 4 .nil) 4288845 1 (.node (.node .nil 4288847 4 .nil) 4289044 4 .nil))) 4289299 5 (.node (.node
  (.node (.node .nil 4289425 3 .nil) 4289459 1 (.node .nil 4289489 3 .nil)) 4289523 1 (.node (.node .nil 4290068 5
  .nil) 4290072 5 .nil)) 4290076 5 (.node (.node (.node .nil 4290323 5 .nil) 4290327 4 .nil) 4290331 4 (.node (.node
  .nil 4290335 4 .nil) 4290835 1 .nil)))) 4291092 5 (.node (.node (.node (.node (.node .nil 4291096 5 .nil) 4291100
  5 (.node .nil 4291347 5 .nil)) 4291351 4 (.node (.node .nil 4291355 4 .nil) 4291359 4 .nil)) 4291859 1 (.node
  (.node (.node .nil 4292116 5 .nil) 4292120 5 .nil) 4292124 5 (.node (.node .nil 4292371 5 .nil) 4292375 4 .nil)))
  4292379 4 (.node (.node (.node (.node .nil 4292383 4 .nil) 4292883 1 (.node .nil 4292887 4 .nil)) 4292891 4 (.node
  (.node .nil 4292895 4 .nil) 4293395 1 .nil)) 4293396 7 (.node (.node (.node .nil 4293651 6 .nil) 4293652 1 .nil)
  4293656 1 (.node (.node .nil 4293660 1 .nil) 4293907 1 .nil))))
def forms40 : Tab := .node forms38 4280084 3 forms39
def forms41 : Tab := .node (.node (.node (.node (.node (.node .nil 4293915 4 .nil) 4293919 4 (.node .nil 4294419 1
  .nil)) 4294420 7 (.node (.node .nil 4294675 6 .nil) 4294676 1 .nil)) 4294680 1 (.node (.node (.node .nil 4294684 1
  .nil) 4294931 1 .nil) 4294935 4 (.node (.node .nil 4294939 4 .nil) 4294943 4 .nil))) 4295443 1 (.node (.node
  (.node (.node .nil 4295444 7 .nil) 4295448 7 (.node .nil 4295452 7 .nil)) 4295699 6 (.node (.node .nil 4295700 1
  .nil) 4295703 4 .nil)) 4295704 1 (.node (.node (.node .nil 4295707 4 .nil) 4295708 1 .nil) 4295711 4 (.node (.node
  .nil 4295955 1 .nil) 4295959 4 .nil)))) 4295963 4 (.node (.node (.node (.node (.node .nil 4295967 4 .nil) 4296211
  1 (.node .nil 4296467 1 .nil)) 4296468 7 (.node (.node .nil 4296472 7 .nil) 4296476 7 .nil)) 4297492 3 (.node
  (.node (.node .nil 4298516 3 .nil) 4299540 3 .nil) 4300564 3 (.node (.node .nil 4305223 4 .nil) 4305225 1 .nil)))
  4305227 4 (.node (.node (.node (.node .nil 4305229 1 .nil) 4305231 4 (.node .nil 4305428 4 .nil)) 4305683 5 (.node
  (.node .nil 4305809 3 .nil) 4305843 1 .nil)) 4305873 3 (.node (.node (.node .nil 4305907 1 .nil) 4306452 5 .nil)
  4306456 5 (.node (.node .nil 4306460 5 .nil) 4306707 5 .nil))))
def forms42 : Tab := .node (.node (.node (.node (.node (.node .nil 4306715 4 .nil) 4306719 4 (.node .nil 4307219 1
  .nil)) 4307476 5 (.node (.node .nil 4307480 5 .nil) 4307484 5 .nil)) 4307731 5 (.node (.node (.node .nil 4307735 4
  .nil) 4307739 4 .nil) 4307743 4 (.node (.node .nil 4308243 1 .nil) 4308500 5 .nil))) 4308504 5 (.node (.node
  (.node (.node .nil 4308508 5 .nil) 4308755 5 (.node .nil 4308759 4 .nil)) 4308763 4 (.node (.node .nil 4308767 4
  .nil) 4309267 1 .nil)) 4309271 4 (.node (.node (.node .nil 4309275 4 .nil) 4309279 4 .nil) 4309299 2 (.node (.node
  .nil 4309363 2 .nil) 4309427 2 .nil)))) 4309491 2 (.node (.node (.node (.node (.node .nil 4309779 1 .nil) 4309780
  7 (.node .nil 4310035 6 .nil)) 4310036 1 (.node (.node .nil 4310040 1 .nil) 4310044 1 .nil)) 4310291 1 (.node
  (.node (.node .nil 4310295 4 .nil) 4310299 4 .nil) 4310303 4 (.node (.node .nil 4310803 1 .nil) 4310804 7 .nil)))
  4311059 6 (.node (.node (.node (.node .nil 4311060 1 .nil) 4311064 1 (.node .nil 4311068 1 .nil)) 4311315 1 (.node
  (.node .nil 4311319 4 .nil) 4311323 4 .nil)) 4311327 4 (.node (.node (.node .nil 4311827 1 .nil) 4311828 7 .nil)
  4311832 7 (.node (.node .nil 4311836 7 .nil) 4312083 6 .nil))))
def forms43 : Tab := .node forms41 4306711 4 forms42
def forms44 : Tab := .node forms40 4293911 4 forms43
def forms45 : Tab := .node forms37 4274716 1 forms44
def forms46 : Tab := .node (.node (.node (.node (.node (.node .nil 4312087 4 .nil) 4312088 1 (.node .nil 4312091 4
  .nil)) 4312092 1 (.node (.node .nil 4312095 4 .nil) 4312339 1 .nil)) 4312343 4 (.node (.node (.node .nil 4312347 4
  .nil) 4312351 4 (.node .nil 4312595 1 .nil)) 4312851 1 (.node (.node .nil 4312852 7 .nil) 4312856 7 .nil)))
  4312860 7 (.node (.node (.node (.node .nil 4313395 3 .nil) 4313459 3 (.node .nil 4313523 3 .nil)) 4313587 3 (.node
  (.node .nil 4313876 3 .nil) 4314900 3 .nil)) 4315924 3 (.node (.node (.node .nil 4316948 3 .nil) 4321607 4 .nil)
  4321609 1 (.node (.node .nil 4321611 4 .nil) 4321613 1 .nil)))) 4321615 4 (.node (.node (.node (.node (.node .nil
  4321812 4 .nil) 4322067 5 (.node .nil 4322193 3 .nil)) 4322227 1 (.node (.node .nil 4322257 3 .nil) 4322291 1
  .nil)) 4322836 5 (.node (.node (.node .nil 4322840 5 .nil) 4322844 5 .nil) 4323091 5 (.node (.node .nil 4323095 4
  .nil) 4323099 4 .nil))) 4323103 4 (.node (.node (.node (.node .nil 4323603 1 .nil) 4323860 5 (.node .nil 4323864 5
  .nil)) 4323868 5 (.node (.node .nil 4324115 5 .nil) 4324119 4 .nil)) 4324123 4 (.node (.node (.node .nil 4324127 4
  .nil) 4324627 1 .nil) 4324884 5 (.node (.node .nil 4324888 5 .nil) 4324892 5 .nil))))
def forms47 : Tab := .node (.node (.node (.node (.node (.node .nil 4325143 4 .nil) 4325147 4 (.node .nil 4325151 4
  .nil)) 4444467 1 (.node (.node .nil 4444531 1 .nil) 4444595 1 .nil)) 4444659 1 (.node (.node (.node .nil 4920084 3
  .nil) 4921108 3 .nil) 4922132 3 (.node (.node .nil 4923156 3 .nil) 4985620 3 .nil))) 4986644 3 (.node (.node
  (.node (.node .nil 4987668 3 .nil) 4988692 3 (.node .nil 5116692 3 .nil)) 5117716 3 (.node (.node .nil 5118740 3
  .nil) 5119764 3 .nil)) 5182228 3 (.node (.node (.node .nil 5183252 3 .nil) 5184276 3 .nil) 5185300 3 (.node (.node
  .nil 17899985 1 .nil) 17900017 1 .nil)))) 17908177 1 (.node (.node (.node (.node (.node .nil 17908209 1 .nil)
  17916369 1 (.node .nil 17916401 1 .nil)) 17924561 1 (.node (.node .nil 17924593 1 .nil) 17932753 1 .nil)) 17932785
  1 (.node (.node (.node .nil 17940945 1 .nil) 17940977 1 .nil) 17949137 1 (.node (.node .nil 17949169 1 .nil)
  17963553 1 .nil))) 17963585 1 (.node (.node (.node (.node .nil 17963617 1 .nil) 17963649 1 (.node .nil 17963681 1
  .nil)) 17963713 1 (.node (.node .nil 17963745 1 .nil) 17964065 1 .nil)) 17964097 1 (.node (.node (.node .nil
  17964129 1 .nil) 17964161 1 .nil) 17964193 1 (.node (.node .nil 17964225 1 .nil) 17964257 1 .nil))))
def forms48 : Tab := .node forms46 4325139 5 forms47
def forms49 : Tab := .node (.node (.node (.node (.node (.node .nil 17964609 1 .nil) 17964641 1 (.node .nil 17964673
  1 .nil)) 17964705 1 (.node (.node .nil 17964737 1 .nil) 17964769 1 .nil)) 18092321 1 (.node (.node (.node .nil
  18092353 1 .nil) 18092385 1 .nil) 18092417 1 (.node (.node .nil 18092449 1 .nil) 18092481 1 .nil))) 18092513 1
  (.node (.node (.node (.node .nil 18094625 1 .nil) 18094657 1 (.node .nil 18094689 1 .nil)) 18094721 1 (.node
  (.node .nil 18094753 1 .nil) 18094785 1 .nil)) 18094817 1 (.node (.node (.node .nil 18095137 1 .nil) 18095169 1
  .nil) 18095201 1 (.node (.node .nil 18095233 1 .nil) 18095265 1 .nil)))) 18095297 1 (.node (.node (.node (.node
  (.node .nil 18095329 1 .nil) 18095649 1 (.node .nil 18095681 1 .nil)) 18095713 1 (.node (.node .nil 18095745 1
  .nil) 18095777 1 .nil)) 18095809 1 (.node (.node (.node .nil 18095841 1 .nil) 18225217 1 .nil) 18225249 1 (.node
  (.node .nil 18225281 1 .nil) 18225313 1 .nil))) 18225345 1 (.node (.node (.node (.node .nil 18225377 1 .nil)
  18225697 1 (.node .nil 18225729 1 .nil)) 18225761 1 (.node (.node .nil 18225793 1 .nil) 18225825 1 .nil)) 18225857
  1 (.node (.node (.node .nil 18225889 1 .nil) 18226209 1 .nil) 18226241 1 (.node (.node .nil 18226273 1 .nil)
  18226305 1 .nil))))
def forms50 : Tab := .node (.node (.node (.node (.node (.node .nil 18226369 1 .nil) 18226401 1 (.node .nil 18226721
  1 .nil)) 18226753 1 (.node (.node .nil 18226785 1 .nil) 18226817 1 .nil)) 18226849 1 (.node (.node (.node .nil
  18226881 1 .nil) 18226913 1 .nil) 18354465 1 (.node (.node .nil 18354497 1 .nil) 18354529 1 .nil))) 18354561 1
  (.node (.node (.node (.node .nil 18354593 1 .nil) 18354625 1 (.node .nil 18354657 1 .nil)) 18355745 1 (.node
  (.node .nil 18355777 1 .nil) 18355809 1 .nil)) 18355841 1 (.node (.node (.node .nil 18355873 1 .nil) 18355905 1
  .nil) 18355937 1 (.node (.node .nil 18356769 1 .nil) 18356801 1 .nil)))) 18356833 1 (.node (.node (.node (.node
  (.node .nil 18356865 1 .nil) 18356897 1 (.node .nil 18356929 1 .nil)) 18356961 1 (.node (.node .nil 18357281 1
  .nil) 18357313 1 .nil)) 18357345 1 (.node (.node (.node .nil 18357377 1 .nil) 18357409 1 .nil) 18357441 1 (.node
  (.node .nil 18357473 1 .nil) 18357793 1 .nil))) 18357825 1 (.node (.node (.node (.node .nil 18357857 1 .nil)
  18357889 1 (.node .nil 18357921 1 .nil)) 18357953 1 (.node (.node .nil 18357985 1 .nil) 18486817 1 .nil)) 18486849
  1 (.node (.node (.node .nil 18486881 1 .nil) 18486913 1 .nil) 18486945 1 (.node (.node .nil 18486977 1 .nil)
  18487009 1 .nil))))
def forms51 : Tab := .node forms49 18226337 1 forms50
def forms52 : Tab := .node forms48 17964577 1 forms51
def forms53 : Tab := .node (.node (.node (.node (.node (.node .nil 18487873 1 .nil) 18487905 1 (.node .nil 18487937
  1 .nil)) 18487969 1 (.node (.node .nil 18488001 1 .nil) 18488033 1 .nil)) 18488353 1 (.node (.node (.node .nil
  18488385 1 .nil) 18488417 1 .nil) 18488449 1 (.node (.node .nil 18488481 1 .nil) 18488513 1 .nil))) 18488545 1
  (.node (.node (.node (.node .nil 18488865 1 .nil) 18488897 1 (.node .nil 18488929 1 .nil)) 18488961 1 (.node
  (.node .nil 18488993 1 .nil) 18489025 1 .nil)) 18489057 1 (.node (.node (.node .nil 18616609 1 .nil) 18616641 1
  .nil) 18616673 1 (.node (.node .nil 18616705 1 .nil) 18616737 1 .nil)))) 18616769 1 (.node (.node (.node (.node
  (.node .nil 18616801 1 .nil) 18616865 1 (.node .nil 18616897 1 .nil)) 18616929 1 (.node (.node .nil 18616961 1
  .nil) 18616993 1 .nil)) 18617025 1 (.node (.node (.node .nil 18617057 1 .nil) 18617889 1 .nil) 18617921 1 (.node
  (.node .nil 18617953 1 .nil) 18617985 1 .nil))) 18618017 1 (.node (.node (.node (.node .nil 18618049 1 .nil)
  18618081 1 (.node .nil 18618913 1 .nil)) 18618945 1 (.node (.node .nil 18618977 1 .nil) 18619009 1 .nil)) 18619041
  1 (.node (.node (.node .nil 18619073 1 .nil) 18619105 1 .nil) 18619425 1 (.node (.node .nil 18619457 1 .nil)
  18619489 1 .nil))))
def forms54 : Tab := .node (.node (.node (.node (.node (.node .nil 18619553 1 .nil) 18619585 1 (.node .nil 18619617
  1 .nil)) 18619937 1 (.node (.node .nil 18619969 1 .nil) 18620001 1 .nil)) 18620033 1 (.node (.node (.node .nil
  18620065 1 .nil) 18620097 1 .nil) 18620129 1 (.node (.node .nil 18682145 1 .nil) 18682177 1 .nil))) 18682209 1
  (.node (.node (.node (.node .nil 18682241 1 .nil) 18682273 1 (.node .nil 18682305 1 .nil)) 18682337 1 (.node
  (.node .nil 18747681 1 .nil) 18747713 1 .nil)) 18747745 1 (.node (.node (.node .nil 18747777 1 .nil) 18747809 1
  .nil) 18747841 1 (.node (.node .nil 18747873 1 .nil) 18747937 1 .nil)))) 18747969 1 (.node (.node (.node (.node
  (.node .nil 18748001 1 .nil) 18748033 1 (.node .nil 18748065 1 .nil)) 18748097 1 (.node (.node .nil 18748129 1
  .nil) 18748961 1 .nil)) 18748993 1 (.node (.node (.node .nil 18749025 1 .nil) 18749057 1 .nil) 18749089 1 (.node
  (.node .nil 18749121 1 .nil) 18749153 1 .nil))) 18749985 1 (.node (.node (.node (.node .nil 18750017 1 .nil)
  18750049 1 (.node .nil 18750081 1 .nil)) 18750113 1 (.node (.node .nil 18750145 1 .nil) 18750177 1 .nil)) 18750497
  1 (.node (.node (.node .nil 18750529 1 .nil) 18750561 1 .nil) 18750593 1 (.node (.node .nil 18750625 1 .nil)
  18750657 1 .nil))))
def forms55 : Tab := .node forms53 18619521 1 forms54
def forms56 : Tab := .node (.node (.node (.node (.node (.node .nil 18751009 1 .nil) 18751041 1 (.node .nil 18751073
  1 .nil)) 18751105 1 (.node (.node .nil 18751137 1 .nil) 18751169 1 .nil)) 18751201 1 (.node (.node (.node .nil
  18813217 1 .nil) 18813249 1 .nil) 18813281 1 (.node (.node .nil 18813313 1 .nil) 18813345 1 .nil))) 18813377 1
  (.node (.node (.node (.node .nil 18813409 1 .nil) 18989345 1 (.node .nil 18989377 1 .nil)) 18989409 1 (.node
  (.node .nil 18989441 1 .nil) 18989473 1 .nil)) 18989505 1 (.node (.node (.node .nil 18989537 1 .nil) 18997537 1
  .nil) 18997569 1 (.node (.node .nil 18997601 1 .nil) 18997633 1 .nil)))) 18997665 1 (.node (.node (.node (.node
  (.node .nil 18997697 1 .nil) 18997729 1 (.node .nil 21078305 1 .nil)) 21078337 1 (.node (.node .nil 21078369 1
  .nil) 21078401 1 .nil)) 21078433 1 (.node (.node (.node .nil 21078465 1 .nil) 21078497 1 .nil) 21086497 1 (.node
  (.node .nil 21086529 1 .nil) 21086561 1 .nil))) 21086593 1 (.node (.node (.node (.node .nil 21086625 1 .nil)
  21086657 1 (.node .nil 21086689 1 .nil)) 21094689 1 (.node (.node .nil 21094721 1 .nil) 21094753 1 .nil)) 21094785
  1 (.node (.node (.node .nil 21094817 1 .nil) 21094849 1 .nil) 21094881 1 (.node (.node .nil 23175457 1 .nil)
  23175489 1 .nil))))
def forms57 : Tab := .node (.node (.node (.node (.node (.node .nil 23175553 1 .nil) 23175585 1 (.node .nil 23175617
  1 .nil)) 23175649 1 (.node (.node .nil 23183649 1 .nil) 23183681 1 .nil)) 23183713 1 (.node (.node (.node .nil
  23183745 1 .nil) 23183777 1 .nil) 23183809 1 (.node (.node .nil 23183841 1 .nil) 23191841 1 .nil))) 23191873 1
  (.node (.node (.node (.node .nil 23191905 1 .nil) 23191937 1 (.node .nil 23191969 1 .nil)) 23192001 1 (.node
  (.node .nil 23192033 1 .nil) 25272609 1 .nil)) 25272641 1 (.node (.node (.node .nil 25272673 1 .nil) 25272705 1
  .nil) 25272737 1 (.node (.node .nil 25272769 1 .nil) 25272801 1 .nil)))) 25280801 1 (.node (.node (.node (.node
  (.node .nil 25280833 1 .nil) 25280865 1 (.node .nil 25280897 1 .nil)) 25280929 1 (.node (.node .nil 25280961 1
  .nil) 25280993 1 .nil)) 25288993 1 (.node (.node (.node .nil 25289025 1 .nil) 25289057 1 .nil) 25289089 1 (.node
  (.node .nil 25289121 1 .nil) 25289153 1 .nil))) 25289185 1 (.node (.node (.node (.node .nil 27369761 1 .nil)
  27369793 1 (.node .nil 27369825 1 .nil)) 27369857 1 (.node (.node .nil 27369889 1 .nil) 27369921 1 .nil)) 27369953
  1 (.node (.node (.node .nil 27377953 1 .nil) 27377985 1 .nil) 27378017 1 (.node (.node .nil 27378049 1 .nil)
  27378081 1 .nil))))
def forms58 : Tab := .node forms56 23175521 1 forms57
def forms59 : Tab := .node forms55 18750689 1 forms58
def forms60 : Tab := .node forms52 18487841 1 forms59
def forms61 : Tab := .node forms45 4312084 1 forms60
def forms62 : Tab := .node forms30 1972833 1 forms61
def forms63 : Tab := .node (.node (.node (.node (.node (.node .nil 27378145 1 .nil) 27386145 1 (.node .nil 27386177
  1 .nil)) 27386209 1 (.node (.node .nil 27386241 1 .nil) 27386273 1 .nil)) 27386305 1 (.node (.node (.node .nil
  27386337 1 .nil) 29466913 1 (.node .nil 29466945 1 .nil)) 29466977 1 (.node (.node .nil 29467009 1 .nil) 29467041
  1 .nil))) 29467073 1 (.node (.node (.node (.node .nil 29467105 1 .nil) 29475105 1 (.node .nil 29475137 1 .nil))
  29475169 1 (.node (.node .nil 29475201 1 .nil) 29475233 1 .nil)) 29475265 1 (.node (.node (.node .nil 29475297 1
  .nil) 29483297 1 .nil) 29483329 1 (.node (.node .nil 29483361 1 .nil) 29483393 1 .nil)))) 29483425 1 (.node (.node
  (.node (.node (.node .nil 29483457 1 .nil) 29483489 1 (.node .nil 31564065 1 .nil)) 31564097 1 (.node (.node .nil
  31564129 1 .nil) 31564161 1 .nil)) 31564193 1 (.node (.node (.node .nil 31564225 1 .nil) 31564257 1 .nil) 31572257
  1 (.node (.node .nil 31572289 1 .nil) 31572321 1 .nil))) 31572353 1 (.node (.node (.node (.node .nil 31572385 1
  .nil) 31572417 1 (.node .nil 31572449 1 .nil)) 31580449 1 (.node (.node .nil 31580481 1 .nil) 31580513 1 .nil))
  31580545 1 (.node (.node (.node .nil 31580577 1 .nil) 31580609 1 .nil) 31580641 1 (.node (.node .nil 34677185 1
  .nil) 34677217 1 .nil))))
def forms64 : Tab := .node (.node (.node (.node (.node (.node .nil 34685409 1 .nil) 34693569 1 (.node .nil 34693601
  1 .nil)) 34701761 1 (.node (.node .nil 34701793 1 .nil) 34709953 1 .nil)) 34709985 1 (.node (.node (.node .nil
  34718145 1 .nil) 34718177 1 .nil) 34726337 1 (.node (.node .nil 34726369 1 .nil) 51582145 4 .nil))) 51591444 2
  (.node (.node (.node (.node .nil 51591448 5 .nil) 51591452 5 (.node .nil 51591956 2 .nil)) 51592468 2 (.node
  (.node .nil 51592472 5 .nil) 51592476 5 .nil)) 51592980 2 (.node (.node (.node .nil 51844289 4 .nil) 51853588 2
  .nil) 51853592 5 (.node (.node .nil 51853596 5 .nil) 51854100 2 .nil)))) 51854612 2 (.node (.node (.node (.node
  (.node .nil 51854616 5 .nil) 51854620 5 (.node .nil 51855124 2 .nil)) 52106433 4 (.node (.node .nil 52115732 2
  .nil) 52115736 5 .nil)) 52115740 5 (.node (.node (.node .nil 52116244 2 .nil) 52116756 2 .nil) 52116760 5 (.node
  (.node .nil 52116764 5 .nil) 52117268 2 .nil))) 52368577 4 (.node (.node (.node (.node .nil 52377876 2 .nil)
  52377880 5 (.node .nil 52377884 5 .nil)) 52378388 2 (.node (.node .nil 52378900 2 .nil) 52378904 5 .nil)) 52378908
  5 (.node (.node (.node .nil 52379412 2 .nil) 68368408 1 .nil) 68368412 1 (.node (.node .nil 68368659 1 .nil)
  68368663 4 .nil))))
def forms65 : Tab := .node forms63 34685377 1 forms64
def forms66 : Tab := .node (.node (.node (.node (.node (.node .nil 68368671 4 .nil) 68369171 1 (.node .nil 68369428
  1 .nil)) 68369432 1 (.node (.node .nil 68369436 1 .nil) 68369683 1 .nil)) 68369687 4 (.node (.node (.node .nil
  68369691 4 .nil) 68369695 4 .nil) 68370195 1 (.node (.node .nil 68383155 1 .nil) 68383219 1 .nil))) 68399475 1
  (.node (.node (.node (.node .nil 68399539 1 .nil) 68399603 1 (.node .nil 68415795 1 .nil)) 68415859 1 (.node
  (.node .nil 68415923 1 .nil) 68415987 1 .nil)) 68424115 1 (.node (.node (.node .nil 68424179 1 .nil) 68440435 1
  .nil) 68440499 1 (.node (.node .nil 68440563 1 .nil) 68456755 1 .nil)))) 68456819 1 (.node (.node (.node (.node
  (.node .nil 68456883 1 .nil) 68456947 1 (.node .nil 68469043 3 .nil)) 68469107 3 (.node (.node .nil 68469171 3
  .nil) 68469235 3 .nil)) 68473139 1 (.node (.node (.node .nil 68473203 1 .nil) 68473267 1 .nil) 68473331 1 (.node
  (.node .nil 68628755 4 .nil) 68629779 1 .nil))) 68630552 1 (.node (.node (.node (.node .nil 68630556 1 .nil)
  68630803 1 (.node .nil 68630807 4 .nil)) 68630811 4 (.node (.node .nil 68630815 4 .nil) 68631315 1 .nil)) 68631572
  1 (.node (.node (.node .nil 68631576 1 .nil) 68631580 1 .nil) 68631827 1 (.node (.node .nil 68631831 4 .nil)
  68631835 4 .nil))))
def forms67 : Tab := .node (.node (.node (.node (.node (.node .nil 68632339 1 .nil) 68645299 5 (.node .nil 68645363
  5 .nil)) 68661619 5 (.node (.node .nil 68661683 5 .nil) 68661747 5 .nil)) 68677939 5 (.node (.node (.node .nil
  68678003 5 .nil) 68678067 5 .nil) 68678131 5 (.node (.node .nil 68686259 1 .nil) 68686323 1 .nil))) 68702579 1
  (.node (.node (.node (.node .nil 68702643 1 .nil) 68702707 1 (.node .nil 68718899 1 .nil)) 68718963 1 (.node
  (.node .nil 68719027 1 .nil) 68719091 1 .nil)) 68731187 6 (.node (.node (.node .nil 68731251 6 .nil) 68731315 6
  .nil) 68731379 6 (.node (.node .nil 68735283 1 .nil) 68735347 1 .nil)))) 68735411 1 (.node (.node (.node (.node
  (.node .nil 68735475 1 .nil) 68883220 3 (.node .nil 68884244 3 .nil)) 68885268 3 (.node (.node .nil 68886292 3
  .nil) 68890899 4 .nil)) 68891923 1 (.node (.node (.node .nil 68892696 1 .nil) 68892700 1 .nil) 68892947 1 (.node
  (.node .nil 68892951 4 .nil) 68892955 4 .nil))) 68892959 4 (.node (.node (.node (.node .nil 68893459 1 .nil)
  68893716 1 (.node .nil 68893720 1 .nil)) 68893724 1 (.node (.node .nil 68893971 1 .nil) 68893975 4 .nil)) 68893979
  4 (.node (.node (.node .nil 68893983 4 .nil) 68894483 1 .nil) 68907443 5 (.node (.node .nil 68907507 5 .nil)
  68923763 5 .nil))))
def forms68 : Tab := .node forms66 68631839 4 forms67
def forms69 : Tab := .node forms65 68368667 4 forms68
def forms70 : Tab := .node (.node (.node (.node (.node (.node .nil 68923891 5 .nil) 68940083 5 (.node .nil 68940147
  5 .nil)) 68940211 5 (.node (.node .nil 68940275 5 .nil) 68948403 1 .nil)) 68948467 1 (.node (.node (.node .nil
  68948756 3 .nil) 68949780 3 (.node .nil 68950804 3 .nil)) 68951828 3 (.node (.node .nil 68964723 1 .nil) 68964787
  1 .nil))) 68964851 1 (.node (.node (.node (.node .nil 68981043 1 .nil) 68981107 1 (.node .nil 68981171 1 .nil))
  68981235 1 (.node (.node .nil 68993331 6 .nil) 68993395 6 .nil)) 68993459 6 (.node (.node (.node .nil 68993523 6
  .nil) 68997427 1 .nil) 68997491 1 (.node (.node .nil 68997555 1 .nil) 68997619 1 .nil)))) 69145364 3 (.node (.node
  (.node (.node (.node .nil 69146388 3 .nil) 69147412 3 (.node .nil 69148436 3 .nil)) 69153043 4 (.node (.node .nil
  69154067 1 .nil) 69154840 1 .nil)) 69154844 1 (.node (.node (.node .nil 69155091 1 .nil) 69155095 4 .nil) 69155099
  4 (.node (.node .nil 69155103 4 .nil) 69155603 1 .nil))) 69155860 1 (.node (.node (.node (.node .nil 69155864 1
  .nil) 69155868 1 (.node .nil 69156115 1 .nil)) 69156119 4 (.node (.node .nil 69156123 4 .nil) 69156127 4 .nil))
  69156627 1 (.node (.node (.node .nil 69169587 5 .nil) 69169651 5 .nil) 69185907 5 (.node (.node .nil 69185971 5
  .nil) 69186035 5 .nil))))
def forms71 : Tab := .node (.node (.node (.node (.node (.node .nil 69202291 5 .nil) 69202355 5 (.node .nil 69202419
  5 .nil)) 71045908 3 (.node (.node .nil 71046932 3 .nil) 71047956 3 .nil)) 71048980 3 (.node (.node (.node .nil
  286396993 1 .nil) 286397025 1 .nil) 286397057 1 (.node (.node .nil 286397089 1 .nil) 286397121 1 .nil))) 286397153
  1 (.node (.node (.node (.node .nil 286397473 1 .nil) 286397505 1 (.node .nil 286397537 1 .nil)) 286397569 1 (.node
  (.node .nil 286397601 1 .nil) 286397633 1 .nil)) 286397665 1 (.node (.node (.node .nil 286398017 1 .nil) 286398049
  1 .nil) 286398081 1 (.node (.node .nil 286398113 1 .nil) 286398145 1 .nil)))) 286398177 1 (.node (.node (.node
  (.node (.node .nil 286398497 1 .nil) 286398529 1 (.node .nil 286398561 1 .nil)) 286398593 1 (.node (.node .nil
  286398625 1 .nil) 286398657 1 .nil)) 286398689 1 (.node (.node (.node .nil 286399009 1 .nil) 286399041 1 .nil)
  286399073 1 (.node (.node .nil 286399105 1 .nil) 286399137 1 .nil))) 286399169 1 (.node (.node (.node (.node .nil
  286399201 1 .nil) 286399521 1 (.node .nil 286399553 1 .nil)) 286399585 1 (.node (.node .nil 286399617 1 .nil)
  286399649 1 .nil)) 286399681 1 (.node (.node (.node .nil 286399713 1 .nil) 286400033 1 .nil) 286400065 1 (.node
  (.node .nil 286400097 1 .nil) 286400129 1 .nil))))
def forms72 : Tab := .node forms70 69202227 5 forms71
def forms73 : Tab := .node (.node (.node (.node (.node (.node .nil 286400193 1 .nil) 286400225 1 (.node .nil
  286528065 1 .nil)) 286528097 1 (.node (.node .nil 286528129 1 .nil) 286528161 1 .nil)) 286528193 1 (.node (.node
  (.node .nil 286528225 1 .nil) 286529057 1 .nil) 286529089 1 (.node (.node .nil 286529121 1 .nil) 286529153 1
  .nil))) 286529185 1 (.node (.node (.node (.node .nil 286529217 1 .nil) 286529249 1 (.node .nil 286530081 1 .nil))
  286530113 1 (.node (.node .nil 286530145 1 .nil) 286530177 1 .nil)) 286530209 1 (.node (.node (.node .nil
  286530241 1 .nil) 286530273 1 .nil) 286530593 1 (.node (.node .nil 286530625 1 .nil) 286530657 1 .nil))))
  286530689 1 (.node (.node (.node (.node (.node .nil 286530721 1 .nil) 286530753 1 (.node .nil 286530785 1 .nil))
  286531105 1 (.node (.node .nil 286531137 1 .nil) 286531169 1 .nil)) 286531201 1 (.node (.node (.node .nil
  286531233 1 .nil) 286531265 1 .nil) 286531297 1 (.node (.node .nil 286659105 1 .nil) 286659137 1 .nil))) 286659169
  1 (.node (.node (.node (.node .nil 286659201 1 .nil) 286659233 1 (.node .nil 286659265 1 .nil)) 286659297 1 (.node
  (.node .nil 286660129 1 .nil) 286660161 1 .nil)) 286660193 1 (.node (.node (.node .nil 286660225 1 .nil) 286660257
  1 .nil) 286660289 1 (.node (.node .nil 286660321 1 .nil) 286661153 1 .nil))))
def forms74 : Tab := .node (.node (.node (.node (.node (.node .nil 286661217 1 .nil) 286661249 1 (.node .nil
  286661281 1 .nil)) 286661313 1 (.node (.node .nil 286661345 1 .nil) 286661665 1 .nil)) 286661697 1 (.node (.node
  (.node .nil 286661729 1 .nil) 286661761 1 .nil) 286661793 1 (.node (.node .nil 286661825 1 .nil) 286661857 1
  .nil))) 286662177 1 (.node (.node (.node (.node .nil 286662209 1 .nil) 286662241 1 (.node .nil 286662273 1 .nil))
  286662305 1 (.node (.node .nil 286662337 1 .nil) 286662369 1 .nil)) 286790177 1 (.node (.node (.node .nil
  286790209 1 .nil) 286790241 1 .nil) 286790273 1 (.node (.node .nil 286790305 1 .nil) 286790337 1 .nil))))
  286790369 1 (.node (.node (.node (.node (.node .nil 286791201 1 .nil) 286791233 1 (.node .nil 286791265 1 .nil))
  286791297 1 (.node (.node .nil 286791329 1 .nil) 286791361 1 .nil)) 286791393 1 (.node (.node (.node .nil
  286792225 1 .nil) 286792257 1 .nil) 286792289 1 (.node (.node .nil 286792321 1 .nil) 286792353 1 .nil))) 286792385
  1 (.node (.node (.node (.node .nil 286792417 1 .nil) 286792737 1 (.node .nil 286792769 1 .nil)) 286792801 1 (.node
  (.node .nil 286792833 1 .nil) 286792865 1 .nil)) 286792897 1 (.node (.node (.node .nil 286792929 1 .nil) 286793249
  1 .nil) 286793281 1 (.node (.node .nil 286793313 1 .nil) 286793345 1 .nil))))
def forms75 : Tab := .node forms73 286661185 1 forms74
def forms76 : Tab := .node forms72 286400161 1 forms75
def forms77 : Tab := .node forms69 68923827 5 forms76
def forms78 : Tab := .node (.node (.node (.node (.node (.node .nil 286793409 1 .nil) 286793441 1 (.node .nil
  286921249 1 .nil)) 286921281 1 (.node (.node .nil 286921313 1 .nil) 286921345 1 .nil)) 286921377 1 (.node (.node
  (.node .nil 286921409 1 .nil) 286921441 1 (.node .nil 286922273 1 .nil)) 286922305 1 (.node (.node .nil 286922337
  1 .nil) 286922369 1 .nil))) 286922401 1 (.node (.node (.node (.node .nil 286922433 1 .nil) 286922465 1 (.node .nil
  286923297 1 .nil)) 286923329 1 (.node (.node .nil 286923361 1 .nil) 286923393 1 .nil)) 286923425 1 (.node (.node
  (.node .nil 286923457 1 .nil) 286923489 1 .nil) 286923809 1 (.node (.node .nil 286923841 1 .nil) 286923873 1
  .nil)))) 286923905 1 (.node (.node (.node (.node (.node .nil 286923937 1 .nil) 286923969 1 (.node .nil 286924001 1
  .nil)) 286924321 1 (.node (.node .nil 286924353 1 .nil) 286924385 1 .nil)) 286924417 1 (.node (.node (.node .nil
  286924449 1 .nil) 286924481 1 .nil) 286924513 1 (.node (.node .nil 287052321 1 .nil) 287052353 1 .nil))) 287052385
  1 (.node (.node (.node (.node .nil 287052417 1 .nil) 287052449 1 (.node .nil 287052481 1 .nil)) 287052513 1 (.node
  (.node .nil 287053345 1 .nil) 287053377 1 .nil)) 287053409 1 (.node (.node (.node .nil 287053441 1 .nil) 287053473
  1 .nil) 287053505 1 (.node (.node .nil 287053537 1 .nil) 287054369 1 .nil))))
def forms79 : Tab := .node (.node (.node (.node (.node (.node .nil 287054433 1 .nil) 287054465 1 (.node .nil
  287054497 1 .nil)) 287054529 1 (.node (.node .nil 287054561 1 .nil) 287054881 1 .nil)) 287054913 1 (.node (.node
  (.node .nil 287054945 1 .nil) 287054977 1 .nil) 287055009 1 (.node (.node .nil 287055041 1 .nil) 287055073 1
  .nil))) 287055393 1 (.node (.node (.node (.node .nil 287055425 1 .nil) 287055457 1 (.node .nil 287055489 1 .nil))
  287055521 1 (.node (.node .nil 287055553 1 .nil) 287055585 1 .nil)) 287117601 1 (.node (.node (.node .nil
  287117633 1 .nil) 287117665 1 .nil) 287117697 1 (.node (.node .nil 287117729 1 .nil) 287117761 1 .nil))))
  287117793 1 (.node (.node (.node (.node (.node .nil 287183393 1 .nil) 287183425 1 (.node .nil 287183457 1 .nil))
  287183489 1 (.node (.node .nil 287183521 1 .nil) 287183553 1 .nil)) 287183585 1 (.node (.node (.node .nil
  287184417 1 .nil) 287184449 1 .nil) 287184481 1 (.node (.node .nil 287184513 1 .nil) 287184545 1 .nil))) 287184577
  1 (.node (.node (.node (.node .nil 287184609 1 .nil) 287185441 1 (.node .nil 287185473 1 .nil)) 287185505 1 (.node
  (.node .nil 287185537 1 .nil) 287185569 1 .nil)) 287185601 1 (.node (.node (.node .nil 287185633 1 .nil) 287185953
  1 .nil) 287185985 1 (.node (.node .nil 287186017 1 .nil) 287186049 1 .nil))))
def forms80 : Tab := .node forms78 287054401 1 forms79
def forms81 : Tab := .node (.node (.node (.node (.node (.node .nil 287186113 1 .nil) 287186145 1 (.node .nil
  287186465 1 .nil)) 287186497 1 (.node (.node .nil 287186529 1 .nil) 287186561 1 .nil)) 287186593 1 (.node (.node
  (.node .nil 287186625 1 .nil) 287186657 1 .nil) 287248673 1 (.node (.node .nil 287248705 1 .nil) 287248737 1
  .nil))) 287248769 1 (.node (.node (.node (.node .nil 287248801 1 .nil) 287248833 1 (.node .nil 287248865 1 .nil))
  287416609 1 (.node (.node .nil 287416641 1 .nil) 287416673 1 .nil)) 287416705 1 (.node (.node (.node .nil
  287416737 1 .nil) 287416769 1 .nil) 287416801 1 (.node (.node .nil 287424801 1 .nil) 287424833 1 .nil))))
  287424865 1 (.node (.node (.node (.node (.node .nil 287424897 1 .nil) 287424929 1 (.node .nil 287424961 1 .nil))
  287424993 1 (.node (.node .nil 287432993 1 .nil) 287433025 1 .nil)) 287433057 1 (.node (.node (.node .nil
  287433089 1 .nil) 287433121 1 .nil) 287433153 1 (.node (.node .nil 287433185 1 .nil) 289513761 1 .nil))) 289513793
  1 (.node (.node (.node (.node .nil 289513825 1 .nil) 289513857 1 (.node .nil 289513889 1 .nil)) 289513921 1 (.node
  (.node .nil 289513953 1 .nil) 289521953 1 .nil)) 289521985 1 (.node (.node (.node .nil 289522017 1 .nil) 289522049
  1 .nil) 289522081 1 (.node (.node .nil 289522113 1 .nil) 289522145 1 .nil))))
def forms82 : Tab := .node (.node (.node (.node (.node (.node .nil 289530177 1 .nil) 289530209 1 (.node .nil
  289530241 1 .nil)) 289530273 1 (.node (.node .nil 289530305 1 .nil) 289530337 1 .nil)) 291602785 1 (.node (.node
  (.node .nil 291602817 1 .nil) 291602849 1 .nil) 291602881 1 (.node (.node .nil 291602913 1 .nil) 291610913 1
  .nil))) 291610945 1 (.node (.node (.node (.node .nil 291610977 1 .nil) 291611009 1 (.node .nil 291611041 1 .nil))
  291611073 1 (.node (.node .nil 291611105 1 .nil) 291619105 1 .nil)) 291619137 1 (.node (.node (.node .nil
  291619169 1 .nil) 291619201 1 .nil) 291619233 1 (.node (.node .nil 291619265 1 .nil) 291619297 1 .nil))))
  291627297 1 (.node (.node (.node (.node (.node .nil 291627329 1 .nil) 291627361 1 (.node .nil 291627393 1 .nil))
  291627425 1 (.node (.node .nil 291627457 1 .nil) 291627489 1 .nil)) 293691745 1 (.node (.node (.node .nil
  293691777 1 .nil) 293691809 1 .nil) 293691841 1 (.node (.node .nil 293691873 1 .nil) 293708065 1 .nil))) 293708097
  1 (.node (.node (.node (.node .nil 293708129 1 .nil) 293708161 1 (.node .nil 293708193 1 .nil)) 293708225 1 (.node
  (.node .nil 293708257 1 .nil) 293716257 1 .nil)) 293716289 1 (.node (.node (.node .nil 293716321 1 .nil) 293716353
  1 .nil) 293716385 1 (.node (.node .nil 293716417 1 .nil) 293716449 1 .nil))))
def forms83 : Tab := .node forms81 289530145 1 forms82
def forms84 : Tab := .node forms80 287186081 1 forms83
def forms85 : Tab := .node (.node (.node (.node (.node (.node .nil 293724481 1 .nil) 293724513 1 (.node .nil
  293724545 1 .nil)) 293724577 1 (.node (.node .nil 293724609 1 .nil) 293724641 1 .nil)) 295805217 1 (.node (.node
  (.node .nil 295805249 1 .nil) 295805281 1 .nil) 295805313 1 (.node (.node .nil 295805345 1 .nil) 295805377 1
  .nil))) 295805409 1 (.node (.node (.node (.node .nil 295813409 1 .nil) 295813441 1 (.node .nil 295813473 1 .nil))
  295813505 1 (.node (.node .nil 295813537 1 .nil) 295813569 1 .nil)) 295813601 1 (.node (.node (.node .nil
  295821601 1 .nil) 295821633 1 .nil) 295821665 1 (.node (.node .nil 295821697 1 .nil) 295821729 1 .nil))))
  295821761 1 (.node (.node (.node (.node (.node .nil 295821793 1 .nil) 297902369 1 (.node .nil 297902401 1 .nil))
  297902433 1 (.node (.node .nil 297902465 1 .nil) 297902497 1 .nil)) 297902529 1 (.node (.node (.node .nil
  297902561 1 .nil) 297910561 1 .nil) 297910593 1 (.node (.node .nil 297910625 1 .nil) 297910657 1 .nil))) 297910689
  1 (.node (.node (.node (.node .nil 297910721 1 .nil) 297910753 1 (.node .nil 297918753 1 .nil)) 297918785 1 (.node
  (.node .nil 297918817 1 .nil) 297918849 1 .nil)) 297918881 1 (.node (.node (.node .nil 297918913 1 .nil) 297918945
  1 .nil) 299999521 1 (.node (.node .nil 299999553 1 .nil) 299999585 1 .nil))))
def forms86 : Tab := .node (.node (.node (.node (.node (.node .nil 299999649 1 .nil) 299999681 1 (.node .nil
  299999713 1 .nil)) 300007713 1 (.node (.node .nil 300007745 1 .nil) 300007777 1 .nil)) 300007809 1 (.node (.node
  (.node .nil 300007841 1 .nil) 300007873 1 .nil) 300007905 1 (.node (.node .nil 300015905 1 .nil) 300015937 1
  .nil))) 300015969 1 (.node (.node (.node (.node .nil 300016001 1 .nil) 300016033 1 (.node .nil 300016065 1 .nil))
  300016097 1 (.node (.node .nil 303436065 1 .nil) 303436097 1 .nil)) 303436129 1 (.node (.node (.node .nil
  303436161 1 .nil) 303436193 1 .nil) 303436225 1 (.node (.node .nil 303436257 1 .nil) 303567137 1 .nil))))
  303567169 1 (.node (.node (.node (.node (.node .nil 303567201 1 .nil) 303567233 1 (.node .nil 303567265 1 .nil))
  303567297 1 (.node (.node .nil 303567329 1 .nil) 303698209 1 .nil)) 303698241 1 (.node (.node (.node .nil
  303698273 1 .nil) 303698305 1 .nil) 303698337 1 (.node (.node .nil 303698369 1 .nil) 303698401 1 .nil))) 303829281
  1 (.node (.node (.node (.node .nil 303829313 1 .nil) 303829345 1 (.node .nil 303829377 1 .nil)) 303829409 1 (.node
  (.node .nil 303829441 1 .nil) 303829473 1 .nil)) 303960353 1 (.node (.node (.node .nil 303960385 1 .nil) 303960417
  1 .nil) 303960449 1 (.node (.node .nil 303960481 1 .nil) 303960513 1 .nil))))
def forms87 : Tab := .node forms85 299999617 1 forms86
def forms88 : Tab := .node (.node (.node (.node (.node (.node .nil 336859425 1 .nil) 336859457 1 (.node .nil
  336859489 1 .nil)) 336859521 1 (.node (.node .nil 336859553 1 .nil) 336859585 1 .nil)) 336859617 1 (.node (.node
  (.node .nil 336990497 1 .nil) 336990529 1 .nil) 336990561 1 (.node (.node .nil 336990593 1 .nil) 336990625 1
  .nil))) 336990657 1 (.node (.node (.node (.node .nil 336990689 1 .nil) 337121569 1 (.node .nil 337121601 1 .nil))
  337121633 1 (.node (.node .nil 337121665 1 .nil) 337121697 1 .nil)) 337121729 1 (.node (.node (.node .nil
  337121761 1 .nil) 337252641 1 .nil) 337252673 1 (.node (.node .nil 337252705 1 .nil) 337252737 1 .nil))))
  337252769 1 (.node (.node (.node (.node (.node .nil 337252801 1 .nil) 337252833 1 (.node .nil 337383713 1 .nil))
  337383745 1 (.node (.node .nil 337383777 1 .nil) 337383809 1 .nil)) 337383841 1 (.node (.node (.node .nil
  337383873 1 .nil) 337383905 1 .nil) 337514785 1 (.node (.node .nil 337514817 1 .nil) 337514849 1 .nil))) 337514881
  1 (.node (.node (.node (.node .nil 337514913 1 .nil) 337514945 1 (.node .nil 337514977 1 .nil)) 370413857 1 (.node
  (.node .nil 370413889 1 .nil) 370413921 1 .nil)) 370413953 1 (.node (.node (.node .nil 370413985 1 .nil) 370414017
  1 .nil) 370414049 1 (.node (.node .nil 370676001 1 .nil) 370676033 1 .nil))))
def forms89 : Tab := .node (.node (.node (.node (.node (.node .nil 370676097 1 .nil) 370676129 1 (.node .nil
  370676161 1 .nil)) 370676193 1 (.node (.node .nil 370938145 1 .nil) 370938177 1 .nil)) 370938209 1 (.node (.node
  (.node .nil 370938241 1 .nil) 370938273 1 .nil) 370938305 1 (.node (.node .nil 370938337 1 .nil) 371069217 1
  .nil))) 371069249 1 (.node (.node (.node (.node .nil 371069281 1 .nil) 371069313 1 (.node .nil 371069345 1 .nil))
  371069377 1 (.node (.node .nil 371069409 1 .nil) 403968289 1 .nil)) 403968321 1 (.node (.node (.node .nil
  403968353 1 .nil) 403968385 1 .nil) 403968417 1 (.node (.node .nil 403968449 1 .nil) 403968481 1 .nil))))
  404230433 1 (.node (.node (.node (.node (.node .nil 404230465 1 .nil) 404230497 1 (.node .nil 404230529 1 .nil))
  404230561 1 (.node (.node .nil 404230593 1 .nil) 404230625 1 .nil)) 404492577 1 (.node (.node (.node .nil
  404492609 1 .nil) 404492641 1 .nil) 404492673 1 (.node (.node .nil 404492705 1 .nil) 404492737 1 .nil))) 404492769
  1 (.node (.node (.node (.node .nil 404623649 1 .nil) 404623681 1 (.node .nil 404623713 1 .nil)) 404623745 1 (.node
  (.node .nil 404623777 1 .nil) 404623809 1 .nil)) 404623841 1 (.node (.node (.node .nil 437522721 1 .nil) 437522753
  1 .nil) 437522785 1 (.node (.node .nil 437522817 1 .nil) 437522849 1 .nil))))
def forms90 : Tab := .node forms88 370676065 1 forms89
def forms91 : Tab := .node forms87 303960545 1 forms90
def forms92 : Tab := .node forms84 293724449 1 forms91
def forms93 : Tab := .node forms77 286793377 1 forms92
def forms94 : Tab := .node (.node (.node (.node (.node (.node .nil 437522913 1 .nil) 437784865 1 (.node .nil
  437784897 1 .nil)) 437784929 1 (.node (.node .nil 437784961 1 .nil) 437784993 1 .nil)) 437785025 1 (.node (.node
  (.node .nil 437785057 1 .nil) 438047009 1 (.node .nil 438047041 1 .nil)) 438047073 1 (.node (.node .nil 438047105
  1 .nil) 438047137 1 .nil))) 438047169 1 (.node (.node (.node (.node .nil 438047201 1 .nil) 438178081 1 (.node .nil
  438178113 1 .nil)) 438178145 1 (.node (.node .nil 438178177 1 .nil) 438178209 1 .nil)) 438178241 1 (.node (.node
  (.node .nil 438178273 1 .nil) 471077153 1 .nil) 471077185 1 (.node (.node .nil 471077217 1 .nil) 471077249 1
  .nil)))) 471077281 1 (.node (.node (.node (.node (.node .nil 471077313 1 .nil) 471077345 1 (.node .nil 471339297 1
  .nil)) 471339329 1 (.node (.node .nil 471339361 1 .nil) 471339393 1 .nil)) 471339425 1 (.node (.node (.node .nil
  471339457 1 .nil) 471339489 1 .nil) 471601441 1 (.node (.node .nil 471601473 1 .nil) 471601505 1 .nil))) 471601537
  1 (.node (.node (.node (.node .nil 471601569 1 .nil) 471601601 1 (.node .nil 471601633 1 .nil)) 471732513 1 (.node
  (.node .nil 471732545 1 .nil) 471732577 1 .nil)) 471732609 1 (.node (.node (.node .nil 471732641 1 .nil) 471732673
  1 .nil) 471732705 1 (.node (.node .nil 504631585 1 .nil) 504631617 1 .nil))))
def forms95 : Tab := .node (.node (.node (.node (.node (.node .nil 504631681 1 .nil) 504631713 1 (.node .nil
  504631745 1 .nil)) 504631777 1 (.node (.node .nil 504893729 1 .nil) 504893761 1 .nil)) 504893793 1 (.node (.node
  (.node .nil 504893825 1 .nil) 504893857 1 .nil) 504893889 1 (.node (.node .nil 504893921 1 .nil) 505155873 1
  .nil))) 505155905 1 (.node (.node (.node (.node .nil 505155937 1 .nil) 505155969 1 (.node .nil 505156001 1 .nil))
  505156033 1 (.node (.node .nil 505156065 1 .nil) 505286945 1 .nil)) 505286977 1 (.node (.node (.node .nil
  505287009 1 .nil) 505287041 1 .nil) 505287073 1 (.node (.node .nil 505287105 1 .nil) 505287137 1 .nil))))
  554834961 1 (.node (.node (.node (.node (.node .nil 554835473 1 .nil) 554966033 1 (.node .nil 554966545 1 .nil))
  555097105 1 (.node (.node .nil 555097617 1 .nil) 555228177 1 .nil)) 555228689 1 (.node (.node (.node .nil
  555359249 1 .nil) 555359761 1 .nil) 555490321 1 (.node (.node .nil 555490833 1 .nil) 555621393 1 .nil))) 555621905
  1 (.node (.node (.node (.node .nil 825311508 3 .nil) 825312532 4 (.node .nil 825313556 4 .nil)) 825314580 4 (.node
  (.node .nil 829505812 3 .nil) 829506836 4 .nil)) 829507860 4 (.node (.node (.node .nil 829508884 4 .nil) 833700116
  3 .nil) 833701140 4 (.node (.node .nil 833702164 4 .nil) 833703188 4 .nil))))
def forms96 : Tab := .node forms94 504631649 1 forms95
def forms97 : Tab := .node (.node (.node (.node (.node (.node .nil 837895444 4 .nil) 837896468 4 (.node .nil
  837897492 4 .nil)) 1093746963 2 (.node (.node .nil 1093747732 4 .nil) 1093747987 3 .nil)) 1093748756 4 (.node
  (.node (.node .nil 1093749011 3 .nil) 1093749780 4 .nil) 1093750035 3 (.node (.node .nil 1093898547 1 .nil)
  1093898611 1 .nil))) 1093898675 1 (.node (.node (.node (.node .nil 1093898739 1 .nil) 1093914931 1 (.node .nil
  1093914995 1 .nil)) 1093915059 1 (.node (.node .nil 1093915123 1 .nil) 1094062868 3 .nil)) 1094063892 3 (.node
  (.node (.node .nil 1094064916 3 .nil) 1094065940 3 .nil) 1094325012 3 (.node (.node .nil 1094326036 3 .nil)
  1094327060 3 .nil)))) 1094328084 3 (.node (.node (.node (.node (.node .nil 1094587156 3 .nil) 1094588180 3 (.node
  .nil 1094589204 3 .nil)) 1094590228 3 (.node (.node .nil 1094980372 3 .nil) 1094981396 3 .nil)) 1094982420 3
  (.node (.node (.node .nil 1094983444 3 .nil) 1095242516 3 .nil) 1095243540 3 (.node (.node .nil 1095244564 3 .nil)
  1095245588 3 .nil))) 1095439124 3 (.node (.node (.node (.node .nil 1095440148 3 .nil) 1095441172 3 (.node .nil
  1095442196 3 .nil)) 1095504660 3 (.node (.node .nil 1095505684 3 .nil) 1095506708 3 .nil)) 1095507732 3 (.node
  (.node (.node .nil 1095701268 3 .nil) 1095702292 3 .nil) 1095703316 3 (.node (.node .nil 1095704340 3 .nil)
  1097941267 2 .nil))))
def forms98 : Tab := .node (.node (.node (.node (.node (.node .nil 1097942291 3 .nil) 1097943060 4 (.node .nil
  1097943315 3 .nil)) 1097944084 4 (.node (.node .nil 1097944339 3 .nil) 1098076531 1 .nil)) 1098092851 1 (.node
  (.node (.node .nil 1098092915 1 .nil) 1098092979 1 .nil) 1098093043 1 (.node (.node .nil 1098109235 1 .nil)
  1098109299 1 .nil))) 1098109363 1 (.node (.node (.node (.node .nil 1098109427 1 .nil) 1098257172 3 (.node .nil
  1098258196 3 .nil)) 1098259220 3 (.node (.node .nil 1098260244 3 .nil) 1098519316 3 .nil)) 1098520340 3 (.node
  (.node (.node .nil 1098521364 3 .nil) 1098522388 3 .nil) 1098781460 3 (.node (.node .nil 1098782484 3 .nil)
  1098783508 3 .nil)))) 1098784532 3 (.node (.node (.node (.node (.node .nil 1099174676 3 .nil) 1099175700 3 (.node
  .nil 1099176724 3 .nil)) 1099177748 3 (.node (.node .nil 1099436820 3 .nil) 1099437844 3 .nil)) 1099438868 3
  (.node (.node (.node .nil 1099439892 3 .nil) 1099633428 3 .nil) 1099634452 3 (.node (.node .nil 1099635476 3 .nil)
  1099636500 3 .nil))) 1099698964 3 (.node (.node (.node (.node .nil 1099699988 3 .nil) 1099701012 3 (.node .nil
  1099702036 3 .nil)) 1099895572 3 (.node (.node .nil 1099896596 3 .nil) 1099897620 3 .nil)) 1099898644 3 (.node
  (.node (.node .nil 1102135571 2 .nil) 1102136340 4 .nil) 1102136595 3 (.node (.node .nil 1102137364 4 .nil)
  1102137619 3 .nil))))
def forms99 : Tab := .node forms97 1097942036 4 forms98
def forms100 : Tab := .node forms96 837894420 3 forms99
def forms101 : Tab := .node (.node (.node (.node (.node (.node .nil 1102138643 3 .nil) 1102270835 1 (.node .nil
  1102287155 1 .nil)) 1102287219 1 (.node (.node .nil 1102287283 1 .nil) 1102287347 1 .nil)) 1102303539 1 (.node
  (.node (.node .nil 1102303603 1 .nil) 1102303667 1 .nil) 1102303731 1 (.node (.node .nil 1102451476 3 .nil)
  1102452500 3 .nil))) 1102453524 3 (.node (.node (.node (.node .nil 1102454548 3 .nil) 1102713620 3 (.node .nil
  1102714644 3 .nil)) 1102715668 3 (.node (.node .nil 1102716692 3 .nil) 1102975764 3 .nil)) 1102976788 3 (.node
  (.node (.node .nil 1102977812 3 .nil) 1102978836 3 .nil) 1103368980 3 (.node (.node .nil 1103370004 3 .nil)
  1103371028 3 .nil)))) 1103372052 3 (.node (.node (.node (.node (.node .nil 1103631124 3 .nil) 1103632148 3 (.node
  .nil 1103633172 3 .nil)) 1103634196 3 (.node (.node .nil 1103827732 3 .nil) 1103828756 3 .nil)) 1103829780 3
  (.node (.node (.node .nil 1103830804 3 .nil) 1103893268 3 .nil) 1103894292 3 (.node (.node .nil 1103895316 3 .nil)
  1103896340 3 .nil))) 1104089876 3 (.node (.node (.node (.node .nil 1104090900 3 .nil) 1104091924 3 (.node .nil
  1104092948 3 .nil)) 1106329875 2 (.node (.node .nil 1106330644 4 .nil) 1106330899 3 .nil)) 1106331668 4 (.node
  (.node (.node .nil 1106331923 3 .nil) 1106332692 4 .nil) 1106332947 3 (.node (.node .nil 1106465139 1 .nil)
  1106481459 1 .nil))))
def forms102 : Tab := .node (.node (.node (.node (.node (.node .nil 1106481587 1 .nil) 1106481651 1 (.node .nil
  1106497843 1 .nil)) 1106497907 1 (.node (.node .nil 1106497971 1 .nil) 1106498035 1 .nil)) 1106645780 3 (.node
  (.node (.node .nil 1106646804 3 .nil) 1106647828 3 .nil) 1106648852 3 (.node (.node .nil 1106907924 3 .nil)
  1106908948 3 .nil))) 1106909972 3 (.node (.node (.node (.node .nil 1106910996 3 .nil) 1107170068 3 (.node .nil
  1107171092 3 .nil)) 1107172116 3 (.node (.node .nil 1107173140 3 .nil) 4582359393 1 .nil)) 4582359425 1 (.node
  (.node (.node .nil 4582359457 1 .nil) 4582359489 1 .nil) 4582359521 1 (.node (.node .nil 4582375777 1 .nil)
  4582375809 1 .nil)))) 4582375841 1 (.node (.node (.node (.node (.node .nil 4582375873 1 .nil) 4582375905 1 (.node
  .nil 4582383969 1 .nil)) 4582384001 1 (.node (.node .nil 4582384033 1 .nil) 4582384065 1 .nil)) 4582384097 1
  (.node (.node (.node .nil 4582392097 1 .nil) 4582392129 1 .nil) 4582392161 1 (.node (.node .nil 4582392193 1 .nil)
  4582392225 1 .nil))) 4582392257 1 (.node (.node (.node (.node .nil 4582392289 1 .nil) 4582400289 1 (.node .nil
  4582400321 1 .nil)) 4582400353 1 (.node (.node .nil 4582400385 1 .nil) 4582400417 1 .nil)) 4582400449 1 (.node
  (.node (.node .nil 4582400481 1 .nil) 4584448353 1 .nil) 4584448385 1 (.node (.node .nil 4584448417 1 .nil)
  4584448449 1 .nil))))
def forms103 : Tab := .node forms101 1106481523 1 forms102
def forms104 : Tab := .node (.node (.node (.node (.node (.node .nil 4584464737 1 .nil) 4584464769 1 (.node .nil
  4584464801 1 .nil)) 4584464833 1 (.node (.node .nil 4584464865 1 .nil) 4584481057 1 .nil)) 4584481089 1 (.node
  (.node (.node .nil 4584481121 1 .nil) 4584481153 1 .nil) 4584481185 1 (.node (.node .nil 4584481217 1 .nil)
  4584481249 1 .nil))) 4584489249 1 (.node (.node (.node (.node .nil 4584489281 1 .nil) 4584489313 1 (.node .nil
  4584489345 1 .nil)) 4584489377 1 (.node (.node .nil 4584489409 1 .nil) 4584489441 1 .nil)) 4584497441 1 (.node
  (.node (.node .nil 4584497473 1 .nil) 4584497505 1 .nil) 4584497537 1 (.node (.node .nil 4584497569 1 .nil)
  4584497601 1 .nil)))) 4584497633 1 (.node (.node (.node (.node (.node .nil 4586578209 1 .nil) 4586578241 1 (.node
  .nil 4586578273 1 .nil)) 4586578305 1 (.node (.node .nil 4586578337 1 .nil) 4586578369 1 .nil)) 4586578401 1
  (.node (.node (.node .nil 4586586401 1 .nil) 4586586433 1 .nil) 4586586465 1 (.node (.node .nil 4586586497 1 .nil)
  4586586529 1 .nil))) 4586586561 1 (.node (.node (.node (.node .nil 4586586593 1 .nil) 4586594593 1 (.node .nil
  4586594625 1 .nil)) 4586594657 1 (.node (.node .nil 4586594689 1 .nil) 4586594721 1 .nil)) 4586594753 1 (.node
  (.node (.node .nil 4586594785 1 .nil) 4588675361 1 .nil) 4588675393 1 (.node (.node .nil 4588675425 1 .nil)
  4588675457 1 .nil))))
def forms105 : Tab := .node (.node (.node (.node (.node (.node .nil 4588675521 1 .nil) 4588675553 1 (.node .nil
  4588683553 1 .nil)) 4588683585 1 (.node (.node .nil 4588683617 1 .nil) 4588683649 1 .nil)) 4588683681 1 (.node
  (.node (.node .nil 4588683713 1 .nil) 4588683745 1 .nil) 4588691745 1 (.node (.node .nil 4588691777 1 .nil)
  4588691809 1 .nil))) 4588691841 1 (.node (.node (.node (.node .nil 4588691873 1 .nil) 4588691905 1 (.node .nil
  4588691937 1 .nil)) 4590772513 1 (.node (.node .nil 4590772545 1 .nil) 4590772577 1 .nil)) 4590772609 1 (.node
  (.node (.node .nil 4590772641 1 .nil) 4590772673 1 .nil) 4590772705 1 (.node (.node .nil 4590780705 1 .nil)
  4590780737 1 .nil)))) 4590780769 1 (.node (.node (.node (.node (.node .nil 4590780801 1 .nil) 4590780833 1 (.node
  .nil 4590780865 1 .nil)) 4590780897 1 (.node (.node .nil 4590788897 1 .nil) 4590788929 1 .nil)) 4590788961 1
  (.node (.node (.node .nil 4590788993 1 .nil) 4590789025 1 .nil) 4590789057 1 (.node (.node .nil 4590789089 1 .nil)
  4592869665 1 .nil))) 4592869697 1 (.node (.node (.node (.node .nil 4592869729 1 .nil) 4592869761 1 (.node .nil
  4592869793 1 .nil)) 4592869825 1 (.node (.node .nil 4592869857 1 .nil) 4592877857 1 .nil)) 4592877889 1 (.node
  (.node (.node .nil 4592877921 1 .nil) 4592877953 1 .nil) 4592877985 1 (.node (.node .nil 4592878017 1 .nil)
  4592878049 1 .nil))))
def forms106 : Tab := .node forms104 4588675489 1 forms105
def forms107 : Tab := .node forms103 4584448481 1 forms106
def forms108 : Tab := .node forms100 1102138388 4 forms107
def forms109 : Tab := .node (.node (.node (.node (.node (.node .nil 4592886081 1 .nil) 4592886113 1 (.node .nil
  4592886145 1 .nil)) 4592886177 1 (.node (.node .nil 4592886209 1 .nil) 4592886241 1 .nil)) 4594966817 1 (.node
  (.node (.node .nil 4594966849 1 .nil) 4594966881 1 (.node .nil 4594966913 1 .nil)) 4594966945 1 (.node (.node .nil
  4594966977 1 .nil) 4594967009 1 .nil))) 4594975009 1 (.node (.node (.node (.node .nil 4594975041 1 .nil)
  4594975073 1 (.node .nil 4594975105 1 .nil)) 4594975137 1 (.node (.node .nil 4594975169 1 .nil) 4594975201 1
  .nil)) 4594983201 1 (.node (.node (.node .nil 4594983233 1 .nil) 4594983265 1 .nil) 4594983297 1 (.node (.node
  .nil 4594983329 1 .nil) 4594983361 1 .nil)))) 4594983393 1 (.node (.node (.node (.node (.node .nil 4598796577 1
  .nil) 4598796609 1 (.node .nil 4598796641 1 .nil)) 4598796673 1 (.node (.node .nil 4598796705 1 .nil) 4598796737 1
  .nil)) 4598796769 1 (.node (.node (.node .nil 4598927649 1 .nil) 4598927681 1 .nil) 4598927713 1 (.node (.node
  .nil 4598927745 1 .nil) 4598927777 1 .nil))) 4598927809 1 (.node (.node (.node (.node .nil 4598927841 1 .nil)
  4632351009 1 (.node .nil 4632351041 1 .nil)) 4632351073 1 (.node (.node .nil 4632351105 1 .nil) 4632351137 1
  .nil)) 4632351169 1 (.node (.node (.node .nil 4632351201 1 .nil) 4632482081 1 .nil) 4632482113 1 (.node (.node
  .nil 4632482145 1 .nil) 4632482177 1 .nil))))
def forms110 : Tab := .node (.node (.node (.node (.node (.node .nil 4632482241 1 .nil) 4632482273 1 (.node .nil
  4665643297 1 .nil)) 4665643329 1 (.node (.node .nil 4665643361 1 .nil) 4665643393 1 .nil)) 4665643425 1 (.node
  (.node (.node .nil 4665643457 1 .nil) 4665643489 1 .nil) 4665905441 1 (.node (.node .nil 4665905473 1 .nil)
  4665905505 1 .nil))) 4665905537 1 (.node (.node (.node (.node .nil 4665905569 1 .nil) 4665905601 1 (.node .nil
  4665905633 1 .nil)) 4666036513 1 (.node (.node .nil 4666036545 1 .nil) 4666036577 1 .nil)) 4666036609 1 (.node
  (.node (.node .nil 4666036641 1 .nil) 4666036673 1 .nil) 4666036705 1 (.node (.node .nil 4699197729 1 .nil)
  4699197761 1 .nil)))) 4699197793 1 (.node (.node (.node (.node (.node .nil 4699197825 1 .nil) 4699197857 1 (.node
  .nil 4699197889 1 .nil)) 4699197921 1 (.node (.node .nil 4699459873 1 .nil) 4699459905 1 .nil)) 4699459937 1
  (.node (.node (.node .nil 4699459969 1 .nil) 4699460001 1 .nil) 4699460033 1 (.node (.node .nil 4699460065 1 .nil)
  4699590945 1 .nil))) 4699590977 1 (.node (.node (.node (.node .nil 4699591009 1 .nil) 4699591041 1 (.node .nil
  4699591073 1 .nil)) 4699591105 1 (.node (.node .nil 4699591137 1 .nil) 4732752161 1 .nil)) 4732752193 1 (.node
  (.node (.node .nil 4732752225 1 .nil) 4732752257 1 .nil) 4732752289 1 (.node (.node .nil 4732752321 1 .nil)
  4732752353 1 .nil))))
def forms111 : Tab := .node forms109 4632482209 1 forms110
def forms112 : Tab := .node (.node (.node (.node (.node (.node .nil 4733014337 1 .nil) 4733014369 1 (.node .nil
  4733014401 1 .nil)) 4733014433 1 (.node (.node .nil 4733014465 1 .nil) 4733014497 1 .nil)) 4733145377 1 (.node
  (.node (.node .nil 4733145409 1 .nil) 4733145441 1 .nil) 4733145473 1 (.node (.node .nil 4733145505 1 .nil)
  4733145537 1 .nil))) 4733145569 1 (.node (.node (.node (.node .nil 4766044449 1 .nil) 4766044481 1 (.node .nil
  4766044513 1 .nil)) 4766044545 1 (.node (.node .nil 4766044577 1 .nil) 4766044609 1 .nil)) 4766044641 1 (.node
  (.node (.node .nil 4766306593 1 .nil) 4766306625 1 .nil) 4766306657 1 (.node (.node .nil 4766306689 1 .nil)
  4766306721 1 .nil)))) 4766306753 1 (.node (.node (.node (.node (.node .nil 4766306785 1 .nil) 4766568737 1 (.node
  .nil 4766568769 1 .nil)) 4766568801 1 (.node (.node .nil 4766568833 1 .nil) 4766568865 1 .nil)) 4766568897 1
  (.node (.node (.node .nil 4766568929 1 .nil) 4766699809 1 .nil) 4766699841 1 (.node (.node .nil 4766699873 1 .nil)
  4766699905 1 .nil))) 4766699937 1 (.node (.node (.node (.node .nil 4766699969 1 .nil) 4766700001 1 (.node .nil
  4799598881 1 .nil)) 4799598913 1 (.node (.node .nil 4799598945 1 .nil) 4799598977 1 .nil)) 4799599009 1 (.node
  (.node (.node .nil 4799599041 1 .nil) 4799599073 1 .nil) 4799861025 1 (.node (.node .nil 4799861057 1 .nil)
  4799861089 1 .nil))))
def forms113 : Tab := .node (.node (.node (.node (.node (.node .nil 4799861153 1 .nil) 4799861185 1 (.node .nil
  4799861217 1 .nil)) 4800123169 1 (.node (.node .nil 4800123201 1 .nil) 4800123233 1 .nil)) 4800123265 1 (.node
  (.node (.node .nil 4800123297 1 .nil) 4800123329 1 .nil) 4800123361 1 (.node (.node .nil 4800254241 1 .nil)
  4800254273 1 .nil))) 4800254305 1 (.node (.node (.node (.node .nil 4800254337 1 .nil) 4800254369 1 (.node .nil
  4800254401 1 .nil)) 4800254433 1 (.node (.node .nil 17502311188 3 .nil) 17502312212 3 .nil)) 17502313236 3 (.node
  (.node (.node .nil 17502314260 3 .nil) 17502573332 3 .nil) 17502574356 3 (.node (.node .nil 17502575380 3 .nil)
  17502576404 3 .nil)))) 17569420052 3 (.node (.node (.node (.node (.node .nil 17569421076 3 .nil) 17569422100 3
  (.node .nil 17569423124 3 .nil)) 17569682196 3 (.node (.node .nil 17569683220 3 .nil) 17569684244 3 .nil))
  17569685268 3 (.node (.node (.node .nil 17636528916 3 .nil) 17636529940 3 .nil) 17636530964 3 (.node (.node .nil
  17636531988 3 .nil) 17636791060 3 .nil))) 17636792084 3 (.node (.node (.node (.node .nil 17636793108 3 .nil)
  17636794132 3 (.node .nil 17703637780 3 .nil)) 17703638804 3 (.node (.node .nil 17703639828 3 .nil) 17703640852 3
  .nil)) 17703899924 3 (.node (.node (.node .nil 17703900948 3 .nil) 17703901972 3 .nil) 17703902996 3 (.node (.node
  .nil 73317617953 1 .nil) 73317617985 1 .nil))))
def forms114 : Tab := .node forms112 4799861121 1 forms113
def forms115 : Tab := .node forms111 4733014305 1 forms114
def forms116 : Tab := .node (.node (.node (.node (.node (.node .nil 73317618049 1 .nil) 73317618081 1 (.node .nil
  73317618113 1 .nil)) 73317618145 1 (.node (.node .nil 73317880097 1 .nil) 73317880129 1 .nil)) 73317880161 1
  (.node (.node (.node .nil 73317880193 1 .nil) 73317880225 1 .nil) 73317880257 1 (.node (.node .nil 73317880289 1
  .nil) 73318011169 1 .nil))) 73318011201 1 (.node (.node (.node (.node .nil 73318011233 1 .nil) 73318011265 1
  (.node .nil 73318011297 1 .nil)) 73318011329 1 (.node (.node .nil 73318011361 1 .nil) 73318142241 1 .nil))
  73318142273 1 (.node (.node (.node .nil 73318142305 1 .nil) 73318142337 1 .nil) 73318142369 1 (.node (.node .nil
  73318142401 1 .nil) 73318142433 1 .nil)))) 73318273313 1 (.node (.node (.node (.node (.node .nil 73318273345 1
  .nil) 73318273377 1 (.node .nil 73318273409 1 .nil)) 73318273441 1 (.node (.node .nil 73318273473 1 .nil)
  73318273505 1 .nil)) 73318404385 1 (.node (.node (.node .nil 73318404417 1 .nil) 73318404449 1 .nil) 73318404481 1
  (.node (.node .nil 73318404513 1 .nil) 73318404545 1 .nil))) 73318404577 1 (.node (.node (.node (.node .nil
  73351303457 1 .nil) 73351303489 1 (.node .nil 73351303521 1 .nil)) 73351303553 1 (.node (.node .nil 73351303585 1
  .nil) 73351303617 1 .nil)) 73351303649 1 (.node (.node (.node .nil 73351565601 1 .nil) 73351565633 1 .nil)
  73351565665 1 (.node (.node .nil 73351565697 1 .nil) 73351565729 1 .nil))))
def forms117 : Tab := .node (.node (.node (.node (.node (.node .nil 73351565793 1 .nil) 73351827745 1 (.node .nil
  73351827777 1 .nil)) 73351827809 1 (.node (.node .nil 73351827841 1 .nil) 73351827873 1 .nil)) 73351827905 1
  (.node (.node (.node .nil 73351827937 1 .nil) 73351958817 1 .nil) 73351958849 1 (.node (.node .nil 73351958881 1
  .nil) 73351958913 1 .nil))) 73351958945 1 (.node (.node (.node (.node .nil 73351958977 1 .nil) 73351959009 1
  (.node .nil 73384857889 1 .nil)) 73384857921 1 (.node (.node .nil 73384857953 1 .nil) 73384857985 1 .nil))
  73384858017 1 (.node (.node (.node .nil 73384858049 1 .nil) 73384858081 1 .nil) 73385120033 1 (.node (.node .nil
  73385120065 1 .nil) 73385120097 1 .nil)))) 73385120129 1 (.node (.node (.node (.node (.node .nil 73385120161 1
  .nil) 73385120193 1 (.node .nil 73385120225 1 .nil)) 73385382177 1 (.node (.node .nil 73385382209 1 .nil)
  73385382241 1 .nil)) 73385382273 1 (.node (.node (.node .nil 73385382305 1 .nil) 73385382337 1 .nil) 73385382369 1
  (.node (.node .nil 73385513249 1 .nil) 73385513281 1 .nil))) 73385513313 1 (.node (.node (.node (.node .nil
  73385513345 1 .nil) 73385513377 1 (.node .nil 73385513409 1 .nil)) 73385513441 1 (.node (.node .nil 73418412321 1
  .nil) 73418412353 1 .nil)) 73418412385 1 (.node (.node (.node .nil 73418412417 1 .nil) 73418412449 1 .nil)
  73418412481 1 (.node (.node .nil 73418412513 1 .nil) 73418674465 1 .nil))))
def forms118 : Tab := .node forms116 73351565761 1 forms117
def forms119 : Tab := .node (.node (.node (.node (.node (.node .nil 73418674529 1 .nil) 73418674561 1 (.node .nil
  73418674593 1 .nil)) 73418674625 1 (.node (.node .nil 73418674657 1 .nil) 73418936609 1 .nil)) 73418936641 1
  (.node (.node (.node .nil 73418936673 1 .nil) 73418936705 1 .nil) 73418936737 1 (.node (.node .nil 73418936769 1
  .nil) 73418936801 1 .nil))) 73419067681 1 (.node (.node (.node (.node .nil 73419067713 1 .nil) 73419067745 1
  (.node .nil 73419067777 1 .nil)) 73419067809 1 (.node (.node .nil 73419067841 1 .nil) 73419067873 1 .nil))
  73451966753 1 (.node (.node (.node .nil 73451966785 1 .nil) 73451966817 1 .nil) 73451966849 1 (.node (.node .nil
  73451966881 1 .nil) 73451966913 1 .nil)))) 73451966945 1 (.node (.node (.node (.node (.node .nil 73452228897 1
  .nil) 73452228929 1 (.node .nil 73452228961 1 .nil)) 73452228993 1 (.node (.node .nil 73452229025 1 .nil)
  73452229057 1 .nil)) 73452229089 1 (.node (.node (.node .nil 73452491041 1 .nil) 73452491073 1 .nil) 73452491105 1
  (.node (.node .nil 73452491137 1 .nil) 73452491169 1 .nil))) 73452491201 1 (.node (.node (.node (.node .nil
  73452491233 1 .nil) 73452622113 1 (.node .nil 73452622145 1 .nil)) 73452622177 1 (.node (.node .nil 73452622209 1
  .nil) 73452622241 1 .nil)) 73452622273 1 (.node (.node (.node .nil 73452622305 1 .nil) 73485521185 1 .nil)
  73485521217 1 (.node (.node .nil 73485521249 1 .nil) 73485521281 1 .nil))))
def forms120 : Tab := .node (.node (.node (.node (.node (.node .nil 73485521345 1 .nil) 73485521377 1 (.node .nil
  73485783329 1 .nil)) 73485783361 1 (.node (.node .nil 73485783393 1 .nil) 73485783425 1 .nil)) 73485783457 1
  (.node (.node (.node .nil 73485783489 1 .nil) 73485783521 1 .nil) 73486045473 1 (.node (.node .nil 73486045505 1
  .nil) 73486045537 1 .nil))) 73486045569 1 (.node (.node (.node (.node .nil 73486045601 1 .nil) 73486045633 1
  (.node .nil 73486045665 1 .nil)) 73486176545 1 (.node (.node .nil 73486176577 1 .nil) 73486176609 1 .nil))
  73486176641 1 (.node (.node (.node .nil 73486176673 1 .nil) 73486176705 1 .nil) 73486176737 1 (.node (.node .nil
  73519075617 1 .nil) 73519075649 1 .nil)))) 73519075681 1 (.node (.node (.node (.node (.node .nil 73519075713 1
  .nil) 73519075745 1 (.node .nil 73519075777 1 .nil)) 73519075809 1 (.node (.node .nil 73519337761 1 .nil)
  73519337793 1 .nil)) 73519337825 1 (.node (.node (.node .nil 73519337857 1 .nil) 73519337889 1 .nil) 73519337921 1
  (.node (.node .nil 73519337953 1 .nil) 73519599905 1 .nil))) 73519599937 1 (.node (.node (.node (.node .nil
  73519599969 1 .nil) 73519600001 1 (.node .nil 73519600033 1 .nil)) 73519600065 1 (.node (.node .nil 73519600097 1
  .nil) 73519730977 1 .nil)) 73519731009 1 (.node (.node (.node .nil 73519731041 1 .nil) 73519731073 1 .nil)
  73519731105 1 (.node (.node .nil 73519731137 1 .nil) 73519731169 1 .nil))))
def forms121 : Tab := .node forms119 73485521313 1 forms120
def forms122 : Tab := .node forms118 73418674497 1 forms121
def forms123 : Tab := .node forms115 73317618017 1 forms122
def forms124 : Tab := .node forms108 4592886049 1 forms123
def forms125 : Tab := .node forms93 437522881 1 forms124
def forms126 : Tab := .node forms62 27378113 1 forms125
/-- The 3337 forms. -/
def forms : Tab := forms126
theorem ok0 : forms0.all (formOk forms) = true := by decide +kernel
theorem ok1 : forms1.all (formOk forms) = true := by decide +kernel
theorem ok2 : forms2.all (formOk forms) = true := all_node ok0 ok1 (by decide +kernel)
theorem ok3 : forms3.all (formOk forms) = true := by decide +kernel
theorem ok4 : forms4.all (formOk forms) = true := by decide +kernel
theorem ok5 : forms5.all (formOk forms) = true := all_node ok3 ok4 (by decide +kernel)
theorem ok6 : forms6.all (formOk forms) = true := all_node ok2 ok5 (by decide +kernel)
theorem ok7 : forms7.all (formOk forms) = true := by decide +kernel
theorem ok8 : forms8.all (formOk forms) = true := by decide +kernel
theorem ok9 : forms9.all (formOk forms) = true := all_node ok7 ok8 (by decide +kernel)
theorem ok10 : forms10.all (formOk forms) = true := by decide +kernel
theorem ok11 : forms11.all (formOk forms) = true := by decide +kernel
theorem ok12 : forms12.all (formOk forms) = true := all_node ok10 ok11 (by decide +kernel)
theorem ok13 : forms13.all (formOk forms) = true := all_node ok9 ok12 (by decide +kernel)
theorem ok14 : forms14.all (formOk forms) = true := all_node ok6 ok13 (by decide +kernel)
theorem ok15 : forms15.all (formOk forms) = true := by decide +kernel
theorem ok16 : forms16.all (formOk forms) = true := by decide +kernel
theorem ok17 : forms17.all (formOk forms) = true := all_node ok15 ok16 (by decide +kernel)
theorem ok18 : forms18.all (formOk forms) = true := by decide +kernel
theorem ok19 : forms19.all (formOk forms) = true := by decide +kernel
theorem ok20 : forms20.all (formOk forms) = true := all_node ok18 ok19 (by decide +kernel)
theorem ok21 : forms21.all (formOk forms) = true := all_node ok17 ok20 (by decide +kernel)
theorem ok22 : forms22.all (formOk forms) = true := by decide +kernel
theorem ok23 : forms23.all (formOk forms) = true := by decide +kernel
theorem ok24 : forms24.all (formOk forms) = true := all_node ok22 ok23 (by decide +kernel)
theorem ok25 : forms25.all (formOk forms) = true := by decide +kernel
theorem ok26 : forms26.all (formOk forms) = true := by decide +kernel
theorem ok27 : forms27.all (formOk forms) = true := all_node ok25 ok26 (by decide +kernel)
theorem ok28 : forms28.all (formOk forms) = true := all_node ok24 ok27 (by decide +kernel)
theorem ok29 : forms29.all (formOk forms) = true := all_node ok21 ok28 (by decide +kernel)
theorem ok30 : forms30.all (formOk forms) = true := all_node ok14 ok29 (by decide +kernel)
theorem ok31 : forms31.all (formOk forms) = true := by decide +kernel
theorem ok32 : forms32.all (formOk forms) = true := by decide +kernel
theorem ok33 : forms33.all (formOk forms) = true := all_node ok31 ok32 (by decide +kernel)
theorem ok34 : forms34.all (formOk forms) = true := by decide +kernel
theorem ok35 : forms35.all (formOk forms) = true := by decide +kernel
theorem ok36 : forms36.all (formOk forms) = true := all_node ok34 ok35 (by decide +kernel)
theorem ok37 : forms37.all (formOk forms) = true := all_node ok33 ok36 (by decide +kernel)
theorem ok38 : forms38.all (formOk forms) = true := by decide +kernel
theorem ok39 : forms39.all (formOk forms) = true := by decide +kernel
theorem ok40 : forms40.all (formOk forms) = true := all_node ok38 ok39 (by decide +kernel)
theorem ok41 : forms41.all (formOk forms) = true := by decide +kernel
theorem ok42 : forms42.all (formOk forms) = true := by decide +kernel
theorem ok43 : forms43.all (formOk forms) = true := all_node ok41 ok42 (by decide +kernel)
theorem ok44 : forms44.all (formOk forms) = true := all_node ok40 ok43 (by decide +kernel)
theorem ok45 : forms45.all (formOk forms) = true := all_node ok37 ok44 (by decide +kernel)
theorem ok46 : forms46.all (formOk forms) = true := by decide +kernel
theorem ok47 : forms47.all (formOk forms) = true := by decide +kernel
theorem ok48 : forms48.all (formOk forms) = true := all_node ok46 ok47 (by decide +kernel)
theorem ok49 : forms49.all (formOk forms) = true := by decide +kernel
theorem ok50 : forms50.all (formOk forms) = true := by decide +kernel
theorem ok51 : forms51.all (formOk forms) = true := all_node ok49 ok50 (by decide +kernel)
theorem ok52 : forms52.all (formOk forms) = true := all_node ok48 ok51 (by decide +kernel)
theorem ok53 : forms53.all (formOk forms) = true := by decide +kernel
theorem ok54 : forms54.all (formOk forms) = true := by decide +kernel
theorem ok55 : forms55.all (formOk forms) = true := all_node ok53 ok54 (by decide +kernel)
theorem ok56 : forms56.all (formOk forms) = true := by decide +kernel
theorem ok57 : forms57.all (formOk forms) = true := by decide +kernel
theorem ok58 : forms58.all (formOk forms) = true := all_node ok56 ok57 (by decide +kernel)
theorem ok59 : forms59.all (formOk forms) = true := all_node ok55 ok58 (by decide +kernel)
theorem ok60 : forms60.all (formOk forms) = true := all_node ok52 ok59 (by decide +kernel)
theorem ok61 : forms61.all (formOk forms) = true := all_node ok45 ok60 (by decide +kernel)
theorem ok62 : forms62.all (formOk forms) = true := all_node ok30 ok61 (by decide +kernel)
theorem ok63 : forms63.all (formOk forms) = true := by decide +kernel
theorem ok64 : forms64.all (formOk forms) = true := by decide +kernel
theorem ok65 : forms65.all (formOk forms) = true := all_node ok63 ok64 (by decide +kernel)
theorem ok66 : forms66.all (formOk forms) = true := by decide +kernel
theorem ok67 : forms67.all (formOk forms) = true := by decide +kernel
theorem ok68 : forms68.all (formOk forms) = true := all_node ok66 ok67 (by decide +kernel)
theorem ok69 : forms69.all (formOk forms) = true := all_node ok65 ok68 (by decide +kernel)
theorem ok70 : forms70.all (formOk forms) = true := by decide +kernel
theorem ok71 : forms71.all (formOk forms) = true := by decide +kernel
theorem ok72 : forms72.all (formOk forms) = true := all_node ok70 ok71 (by decide +kernel)
theorem ok73 : forms73.all (formOk forms) = true := by decide +kernel
theorem ok74 : forms74.all (formOk forms) = true := by decide +kernel
theorem ok75 : forms75.all (formOk forms) = true := all_node ok73 ok74 (by decide +kernel)
theorem ok76 : forms76.all (formOk forms) = true := all_node ok72 ok75 (by decide +kernel)
theorem ok77 : forms77.all (formOk forms) = true := all_node ok69 ok76 (by decide +kernel)
theorem ok78 : forms78.all (formOk forms) = true := by decide +kernel
theorem ok79 : forms79.all (formOk forms) = true := by decide +kernel
theorem ok80 : forms80.all (formOk forms) = true := all_node ok78 ok79 (by decide +kernel)
theorem ok81 : forms81.all (formOk forms) = true := by decide +kernel
theorem ok82 : forms82.all (formOk forms) = true := by decide +kernel
theorem ok83 : forms83.all (formOk forms) = true := all_node ok81 ok82 (by decide +kernel)
theorem ok84 : forms84.all (formOk forms) = true := all_node ok80 ok83 (by decide +kernel)
theorem ok85 : forms85.all (formOk forms) = true := by decide +kernel
theorem ok86 : forms86.all (formOk forms) = true := by decide +kernel
theorem ok87 : forms87.all (formOk forms) = true := all_node ok85 ok86 (by decide +kernel)
theorem ok88 : forms88.all (formOk forms) = true := by decide +kernel
theorem ok89 : forms89.all (formOk forms) = true := by decide +kernel
theorem ok90 : forms90.all (formOk forms) = true := all_node ok88 ok89 (by decide +kernel)
theorem ok91 : forms91.all (formOk forms) = true := all_node ok87 ok90 (by decide +kernel)
theorem ok92 : forms92.all (formOk forms) = true := all_node ok84 ok91 (by decide +kernel)
theorem ok93 : forms93.all (formOk forms) = true := all_node ok77 ok92 (by decide +kernel)
theorem ok94 : forms94.all (formOk forms) = true := by decide +kernel
theorem ok95 : forms95.all (formOk forms) = true := by decide +kernel
theorem ok96 : forms96.all (formOk forms) = true := all_node ok94 ok95 (by decide +kernel)
theorem ok97 : forms97.all (formOk forms) = true := by decide +kernel
theorem ok98 : forms98.all (formOk forms) = true := by decide +kernel
theorem ok99 : forms99.all (formOk forms) = true := all_node ok97 ok98 (by decide +kernel)
theorem ok100 : forms100.all (formOk forms) = true := all_node ok96 ok99 (by decide +kernel)
theorem ok101 : forms101.all (formOk forms) = true := by decide +kernel
theorem ok102 : forms102.all (formOk forms) = true := by decide +kernel
theorem ok103 : forms103.all (formOk forms) = true := all_node ok101 ok102 (by decide +kernel)
theorem ok104 : forms104.all (formOk forms) = true := by decide +kernel
theorem ok105 : forms105.all (formOk forms) = true := by decide +kernel
theorem ok106 : forms106.all (formOk forms) = true := all_node ok104 ok105 (by decide +kernel)
theorem ok107 : forms107.all (formOk forms) = true := all_node ok103 ok106 (by decide +kernel)
theorem ok108 : forms108.all (formOk forms) = true := all_node ok100 ok107 (by decide +kernel)
theorem ok109 : forms109.all (formOk forms) = true := by decide +kernel
theorem ok110 : forms110.all (formOk forms) = true := by decide +kernel
theorem ok111 : forms111.all (formOk forms) = true := all_node ok109 ok110 (by decide +kernel)
theorem ok112 : forms112.all (formOk forms) = true := by decide +kernel
theorem ok113 : forms113.all (formOk forms) = true := by decide +kernel
theorem ok114 : forms114.all (formOk forms) = true := all_node ok112 ok113 (by decide +kernel)
theorem ok115 : forms115.all (formOk forms) = true := all_node ok111 ok114 (by decide +kernel)
theorem ok116 : forms116.all (formOk forms) = true := by decide +kernel
theorem ok117 : forms117.all (formOk forms) = true := by decide +kernel
theorem ok118 : forms118.all (formOk forms) = true := all_node ok116 ok117 (by decide +kernel)
theorem ok119 : forms119.all (formOk forms) = true := by decide +kernel
theorem ok120 : forms120.all (formOk forms) = true := by decide +kernel
theorem ok121 : forms121.all (formOk forms) = true := all_node ok119 ok120 (by decide +kernel)
theorem ok122 : forms122.all (formOk forms) = true := all_node ok118 ok121 (by decide +kernel)
theorem ok123 : forms123.all (formOk forms) = true := all_node ok115 ok122 (by decide +kernel)
theorem ok124 : forms124.all (formOk forms) = true := all_node ok108 ok123 (by decide +kernel)
theorem ok125 : forms125.all (formOk forms) = true := all_node ok93 ok124 (by decide +kernel)
theorem ok126 : forms126.all (formOk forms) = true := all_node ok62 ok125 (by decide +kernel)
theorem all_forms : forms.all (formOk forms) = true := ok126
-- generated by units/grouplean.py: end

end H138104
