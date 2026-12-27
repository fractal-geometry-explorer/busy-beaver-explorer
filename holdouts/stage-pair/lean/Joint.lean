import TM

/-!
# A joint machine given by rules, and a closed tape language for it

One tape carries the tapes of two machines.  Its symbols are numbers: `0` and `1` where the machines agree, `2` where
the first has a 1 and the second a 0, `3` where the first has a 0 and the second a 1.  A state is `6 p + q` for the
states `p` and `q` of the two machines.  A rule replaces a word around the head; the first rule that fits is used.

The closed language is given by the allowed words of `kl + 1` cells left of the head and of `kr + 1` cells right of
it (bit sets) and by the allowed windows around the head (a search tree).  `Cert.ok` is a computation, and `Inv.step`
says that a rule applied inside the language stays inside it.
-/

namespace StagePair

/-- One side of the tape, nearest cell first; symbols are `0`-`3`. -/
abbrev JT := Nat → Nat

def japp : List Nat → JT → JT
  | [], t => t
  | a :: w, t => fun n => match n with
    | 0 => a
    | n + 1 => japp w t n

def jdrop (k : Nat) (t : JT) : JT := fun n => t (n + k)

def pre : Nat → JT → List Nat
  | 0, _ => []
  | n + 1, t => t 0 :: pre n (jdrop 1 t)

def jblank : JT := fun _ => 0

theorem jdrop_jdrop (a b : Nat) (t : JT) : jdrop a (jdrop b t) = jdrop (b + a) t := by
  funext n; simp only [jdrop]; congr 1; omega

theorem jdrop_zero (t : JT) : jdrop 0 t = t := rfl

theorem pre_append : ∀ (a b : Nat) (t : JT), pre (a + b) t = pre a t ++ pre b (jdrop a t)
  | 0, b, t => by simp [pre, jdrop_zero]
  | a + 1, b, t => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [pre, List.cons_append]
    rw [pre_append a b, jdrop_jdrop, Nat.add_comm 1 a]

theorem pre_length : ∀ (a : Nat) (t : JT), (pre a t).length = a
  | 0, _ => rfl
  | a + 1, t => by simp [pre, pre_length a]

theorem pre_take (a b : Nat) (t : JT) : (pre (a + b) t).take a = pre a t := by
  rw [pre_append, List.take_append_of_le_length (by rw [pre_length]; exact Nat.le_refl _),
    List.take_of_length_le (by rw [pre_length]; exact Nat.le_refl _)]

theorem pre_drop (a b : Nat) (t : JT) : (pre (a + b) t).drop a = pre b (jdrop a t) := by
  rw [pre_append, List.drop_append_of_le_length (by rw [pre_length]; exact Nat.le_refl _),
    List.drop_of_length_le (by rw [pre_length]; exact Nat.le_refl _), List.nil_append]

theorem jdrop_japp : ∀ (w : List Nat) (t : JT), jdrop w.length (japp w t) = t
  | [], _ => rfl
  | _ :: w, t => jdrop_japp w t

theorem pre_japp : ∀ (w : List Nat) (b : Nat) (t : JT), pre (w.length + b) (japp w t) = w ++ pre b t
  | [], b, t => by simp [japp]
  | a :: w, b, t => by
    rw [show (a :: w).length + b = (w.length + b) + 1 by simp; omega]
    simp only [pre, List.cons_append]
    exact congrArg _ (pre_japp w b t)

/-- A tape that begins with `w` is `w` in front of the rest. -/
theorem japp_of_pre : ∀ (w : List Nat) (t : JT), pre w.length t = w → t = japp w (jdrop w.length t)
  | [], _, _ => rfl
  | a :: w, t, h => by
    simp only [List.length_cons, pre, List.cons.injEq] at h
    funext n
    cases n with
    | zero => exact h.1
    | succ n =>
      show jdrop 1 t n = japp w (jdrop (w.length + 1) t) n
      rw [show jdrop (w.length + 1) t = jdrop w.length (jdrop 1 t) by rw [jdrop_jdrop, Nat.add_comm]]
      exact congrFun (japp_of_pre w _ h.2) n

theorem pre_blank (n : Nat) : pre n jblank = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pre, List.replicate_succ]; exact congrArg _ ih

structure JC where
  st : Nat
  l : JT
  r : JT

/-- In state `st`, with `lp` left of the head (nearest first) and `rp` from the head on, go to state `st'` with these
words replaced by `ln` and `rn`; `a` and `b` count the steps of the two machines. -/
structure Rl where
  st : Nat
  lp : List Nat
  rp : List Nat
  st' : Nat
  ln : List Nat
  rn : List Nat
  a : Nat
  b : Nat

def Rl.fits (R : Rl) (st : Nat) (l r : List Nat) : Bool :=
  R.st == st && (l.take R.lp.length == R.lp && r.take R.rp.length == R.rp)

/-- Search trees of numbers. -/
inductive Tr where
  | e
  | n (l : Tr) (k : Nat) (r : Tr)

def Tr.mem (x : Nat) : Tr → Bool
  | .e => false
  | .n l k r => x == k || (if Nat.blt x k then l.mem x else r.mem x)

def Tr.all (p : Nat → Bool) : Tr → Bool
  | .e => true
  | .n l k r => p k && (l.all p && r.all p)

theorem Tr.all_mem {p : Nat → Bool} {x : Nat} : ∀ {t : Tr}, t.all p = true → t.mem x = true → p x = true
  | .e, _, h => by cases h
  | .n l k r, ha, h => by
    simp only [Tr.all, Bool.and_eq_true] at ha
    simp only [Tr.mem, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact h ▸ ha.1
    · split at h
      · exact Tr.all_mem ha.2.1 h
      · exact Tr.all_mem ha.2.2 h

/-- A word as a number, base 4. -/
def code : List Nat → Nat
  | [] => 0
  | a :: w => a + 4 * code w

def digits : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => x % 4 :: digits n (x / 4)

structure Cert where
  kl : Nat
  kr : Nat
  gl : Nat
  gr : Nat
  s : Tr

/-- `w` is an allowed word. -/
def gram (g : Nat) (w : List Nat) : Bool := g.testBit (code w)

/-- Every `k + 1` cells in a row of `t` form an allowed word. -/
def Side (g k : Nat) (t : JT) : Prop := ∀ i, gram g (pre (k + 1) (jdrop i t)) = true

/-- The key of a window: `kl` cells left, the head and `kr` cells right, the state. -/
def Cert.key (C : Cert) (st : Nat) (l r : List Nat) : Nat := code (l ++ r) + 4 ^ (C.kl + (C.kr + 1)) * st

/-- The window is in the set, and its key can be read back. -/
def Cert.has (C : Cert) (st : Nat) (l r : List Nat) : Bool :=
  C.s.mem (C.key st l r) && (C.key st l r / 4 ^ (C.kl + (C.kr + 1)) == st &&
    digits (C.kl + (C.kr + 1)) (C.key st l r) == l ++ r)

structure Inv (C : Cert) (c : JC) : Prop where
  win : C.has c.st (pre C.kl c.l) (pre (C.kr + 1) c.r) = true
  left : Side C.gl C.kl c.l
  right : Side C.gr C.kr (jdrop 1 c.r)

/-- All ways to read `n` cells more behind the word `w`, whose last `k` cells matter. -/
def ext (g k : Nat) : Nat → List Nat → List (List Nat)
  | 0, w => [w]
  | n + 1, w => (([0, 1, 2, 3].map (fun s => w ++ [s])).filter (fun v => gram g (v.drop (v.length - (k + 1))))).flatMap
      (ext g k n)

theorem pre_succ_end (n : Nat) (t : JT) : pre (n + 1) t = pre n t ++ [t n] := by
  rw [pre_append]; simp [pre, jdrop]

theorem mem_ext {g k : Nat} {t : JT} (h : Side g k t) (h4 : ∀ i, t i < 4) :
    ∀ (n m : Nat), k ≤ m → pre (m + n) t ∈ ext g k n (pre m t)
  | 0, m, _ => by simp [ext]
  | n + 1, m, hm => by
    simp only [ext, List.mem_flatMap, List.mem_filter, List.mem_map]
    refine ⟨pre (m + 1) t, ⟨⟨t m, ?_, (pre_succ_end m t).symm⟩, ?_⟩, ?_⟩
    · have := h4 m
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · rw [pre_length, show m + 1 = (m - k) + (k + 1) by omega, Nat.add_sub_cancel, pre_drop]
      exact h (m - k)
    · rw [show m + (n + 1) = (m + 1) + n by omega]
      exact mem_ext h h4 n (m + 1) (by omega)

/-- Every word of `k + 1` cells of `w` that starts at a place in `[i, i + n)` is allowed. -/
def grams (g k : Nat) (w : List Nat) (i : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => gram g ((w.drop i).take (k + 1)) && grams g k w (i + 1) n

theorem grams_spec {g k : Nat} {w : List Nat} : ∀ {n i : Nat}, grams g k w i n = true →
    ∀ j, i ≤ j → j < i + n → gram g ((w.drop j).take (k + 1)) = true
  | 0, _, _, j, h1, h2 => by omega
  | n + 1, i, h, j, h1, h2 => by
    simp only [grams, Bool.and_eq_true] at h
    by_cases e : j = i
    · exact e ▸ h.1
    · exact grams_spec h.2 j (by omega) (by omega)

/-- All cells are symbols. -/
def small (w : List Nat) : Bool := w.all (fun a => Nat.blt a 4)

/-- What the check asks for one window and the rule that fits it. -/
def Cert.okRule (C : Cert) (L R : List Nat) (ρ : Rl) : Bool :=
  (ρ.lp.length.ble C.kl && ρ.rp.length.ble (C.kr + 1)) && (Nat.blt 0 ρ.rp.length && (small ρ.ln && small ρ.rn)) &&
  (ext C.gl C.kl ρ.lp.length L).all (fun L1 =>
    let l2 := ρ.ln ++ L1.drop ρ.lp.length
    grams C.gl C.kl l2 0 ρ.ln.length &&
    (ext C.gr C.kr ρ.rp.length (R.drop 1)).all (fun R1 =>
      let r2 := ρ.rn ++ R1.drop (ρ.rp.length - 1)
      grams C.gr C.kr r2 1 (ρ.rn.length - 1) && C.has ρ.st' (l2.take C.kl) (r2.take (C.kr + 1))))

/-- The check: every window has a rule that keeps the language, or is a place where J may stop. -/
def Cert.ok (C : Cert) (rs : List Rl) (stop : Nat → List Nat → List Nat → Bool) : Bool :=
  C.s.all (fun x =>
    let st := x / 4 ^ (C.kl + (C.kr + 1))
    let w := digits (C.kl + (C.kr + 1)) x
    let L := w.take C.kl
    let R := w.drop C.kl
    match rs.find? (fun ρ => ρ.fits st L R) with
    | none => stop st L R
    | some ρ => C.okRule L R ρ)

/-- One rule of J, chosen by the window around the head. -/
def jstep (C : Cert) (rs : List Rl) (c : JC) : Option (Rl × JC) :=
  match rs.find? (fun ρ => ρ.fits c.st (pre C.kl c.l) (pre (C.kr + 1) c.r)) with
  | none => none
  | some ρ => some (ρ, ⟨ρ.st', japp ρ.ln (jdrop ρ.lp.length c.l), japp ρ.rn (jdrop ρ.rp.length c.r)⟩)

/-- The configuration as the checker sees it. -/
theorem ok_at {C : Cert} {rs : List Rl} {stop : Nat → List Nat → List Nat → Bool} (hC : C.ok rs stop = true) {st : Nat}
    {l r : JT} (h : C.has st (pre C.kl l) (pre (C.kr + 1) r) = true) :
    (match rs.find? (fun ρ => ρ.fits st (pre C.kl l) (pre (C.kr + 1) r)) with
      | none => stop st (pre C.kl l) (pre (C.kr + 1) r)
      | some ρ => C.okRule (pre C.kl l) (pre (C.kr + 1) r) ρ) = true := by
  simp only [Cert.has, Bool.and_eq_true, beq_iff_eq] at h
  have h1 := Tr.all_mem hC h.1
  simp only [h.2.1, h.2.2] at h1
  have e1 : (pre C.kl l ++ pre (C.kr + 1) r).take C.kl = pre C.kl l := by
    rw [List.take_append_of_le_length (by rw [pre_length]; exact Nat.le_refl _),
      List.take_of_length_le (by rw [pre_length]; exact Nat.le_refl _)]
  have e2 : (pre C.kl l ++ pre (C.kr + 1) r).drop C.kl = pre (C.kr + 1) r := by
    rw [List.drop_append_of_le_length (by rw [pre_length]; exact Nat.le_refl _),
      List.drop_of_length_le (by rw [pre_length]; exact Nat.le_refl _), List.nil_append]
  rw [e1, e2] at h1
  exact h1

/-- All cells of the tape are symbols. -/
def Small (c : JC) : Prop := (∀ i, c.l i < 4) ∧ ∀ i, c.r i < 4

theorem small_japp : ∀ {w : List Nat} {t : JT}, small w = true → (∀ i, t i < 4) → ∀ i, japp w t i < 4
  | [], _, _, h, i => h i
  | a :: w, t, hw, h, i => by
    simp only [small, List.all_cons, Bool.and_eq_true] at hw
    cases i with
    | zero => exact Nat.blt_eq.mp hw.1
    | succ i => exact small_japp (w := w) hw.2 h i

theorem jdrop_japp_lt {w : List Nat} {t : JT} {j : Nat} (h : w.length ≤ j) :
    jdrop j (japp w t) = jdrop (j - w.length) t := by
  rw [show j = w.length + (j - w.length) by omega, ← jdrop_jdrop, jdrop_japp]
  congr 1; omega

/-- The words of a new side: those that start in the new part are checked, the others are old. -/
theorem side_new {g k i0 : Nat} {w : List Nat} {t : JT} (hold : ∀ i, gram g (pre (k + 1) (jdrop i t)) = true)
    (hg : grams g k (w ++ pre k t) i0 (w.length - i0) = true) :
    Side g k (jdrop i0 (japp w t)) := by
  intro i
  rw [jdrop_jdrop]
  by_cases h : i0 + i < w.length
  · have h1 := grams_spec hg (i0 + i) (by omega) (by omega)
    rw [← pre_japp] at h1
    rw [show w.length + k = (i0 + i) + ((k + 1) + (w.length - (i0 + i) - 1)) by omega, pre_drop, pre_take] at h1
    exact h1
  · rw [jdrop_japp_lt (by omega)]
    exact hold _

theorem Inv.step {C : Cert} {rs : List Rl} {stop : Nat → List Nat → List Nat → Bool} (hC : C.ok rs stop = true)
    {c c' : JC} {ρ : Rl} (hc : Inv C c) (h4 : Small c) (hs : jstep C rs c = some (ρ, c')) : Inv C c' ∧ Small c' := by
  have h := ok_at hC hc.win
  unfold jstep at hs
  split at hs
  · cases hs
  rename_i ρ' hf
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  rw [hf] at h
  simp only [Cert.okRule, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hl, hr⟩, hr0, hsl, hsr⟩, h⟩ := h
  have hr0 := Nat.blt_eq.mp hr0
  have hL := List.all_eq_true.mp h _ (mem_ext hc.left h4.1 ρ'.lp.length C.kl (Nat.le_refl _))
  simp only [Bool.and_eq_true] at hL
  obtain ⟨hgl, hL⟩ := hL
  have e : (pre (C.kr + 1) c.r).drop 1 = pre C.kr (jdrop 1 c.r) := by
    rw [Nat.add_comm, pre_drop]
  rw [e] at hL
  have hR := List.all_eq_true.mp hL _
    (mem_ext hc.right (fun i => h4.2 (i + 1)) ρ'.rp.length C.kr (Nat.le_refl _))
  simp only [Bool.and_eq_true] at hR
  obtain ⟨hgr, hwin⟩ := hR
  have el : (pre (C.kl + ρ'.lp.length) c.l).drop ρ'.lp.length = pre C.kl (jdrop ρ'.lp.length c.l) := by
    rw [Nat.add_comm, pre_drop]
  have er : (pre (C.kr + ρ'.rp.length) (jdrop 1 c.r)).drop (ρ'.rp.length - 1) =
      pre (C.kr + 1) (jdrop ρ'.rp.length c.r) := by
    rw [show C.kr + ρ'.rp.length = (ρ'.rp.length - 1) + (C.kr + 1) by omega, pre_drop, jdrop_jdrop]
    congr 2; omega
  rw [el] at hgl hwin
  rw [er] at hgr hwin
  have key : ∀ (w : List Nat) (k : Nat) (t : JT), (w ++ pre k t).take k = pre k (japp w t) := by
    intro w k t
    rw [← pre_japp, Nat.add_comm, pre_take]
  rw [key, key] at hwin
  refine ⟨⟨hwin, ?_, ?_⟩, small_japp hsl (fun i => h4.1 _), small_japp hsr (fun i => h4.2 _)⟩
  · refine side_new (i0 := 0) (fun i => ?_) (by simpa using hgl)
    rw [jdrop_jdrop]; exact hc.left _
  · by_cases hn : ρ'.rn = []
    · show Side C.gr C.kr (jdrop 1 (japp ρ'.rn (jdrop ρ'.rp.length c.r)))
      rw [hn]
      intro i
      have := hc.right (ρ'.rp.length + i)
      rw [jdrop_jdrop] at this
      simp only [japp, jdrop_jdrop]
      rw [show ρ'.rp.length + 1 + i = 1 + (ρ'.rp.length + i) by omega]
      exact this
    · have hpos : 0 < ρ'.rn.length := List.length_pos_iff.mpr hn
      intro i
      rw [jdrop_jdrop]
      by_cases hi : 1 + i < ρ'.rn.length
      · have h1 := grams_spec hgr (1 + i) (by omega) (by omega)
        rw [← pre_japp] at h1
        rw [show ρ'.rn.length + (C.kr + 1) = (1 + i) + ((C.kr + 1) + (ρ'.rn.length - (1 + i))) by omega, pre_drop,
          pre_take] at h1
        exact h1
      · rw [jdrop_japp_lt (by omega), jdrop_jdrop]
        have := hc.right (ρ'.rp.length - 1 + (1 + i - ρ'.rn.length))
        rw [jdrop_jdrop] at this
        rw [show ρ'.rp.length + (1 + i - ρ'.rn.length) = 1 + (ρ'.rp.length - 1 + (1 + i - ρ'.rn.length)) by omega]
        exact this

/-- Inside the language J stops only where `stop` allows it. -/
theorem Inv.stops {C : Cert} {rs : List Rl} {stop : Nat → List Nat → List Nat → Bool} (hC : C.ok rs stop = true)
    {c : JC} (hc : Inv C c) (hs : jstep C rs c = none) :
    stop c.st (pre C.kl c.l) (pre (C.kr + 1) c.r) = true := by
  have h := ok_at hC hc.win
  unfold jstep at hs
  split at hs
  · rename_i hf
    rw [hf] at h
    exact h
  · cases hs

/-- What a rule of J does to the tape, word by word. -/
theorem jstep_words {C : Cert} {rs : List Rl} {c c' : JC} {ρ : Rl} (hs : jstep C rs c = some (ρ, c'))
    (hk : ρ.lp.length ≤ C.kl ∧ ρ.rp.length ≤ C.kr + 1) :
    ρ ∈ rs ∧ ∃ L R, c = ⟨ρ.st, japp ρ.lp L, japp ρ.rp R⟩ ∧ c' = ⟨ρ.st', japp ρ.ln L, japp ρ.rn R⟩ := by
  unfold jstep at hs
  split at hs
  · cases hs
  rename_i ρ' hf
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  refine ⟨List.mem_of_find?_eq_some hf, _, _, ?_, rfl⟩
  have h := List.find?_some hf
  simp only [Rl.fits, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h0, h1, h2⟩ := h
  rw [show C.kl = ρ'.lp.length + (C.kl - ρ'.lp.length) by omega, pre_take] at h1
  rw [show C.kr + 1 = ρ'.rp.length + (C.kr + 1 - ρ'.rp.length) by omega, pre_take] at h2
  rw [← japp_of_pre _ _ h1, ← japp_of_pre _ _ h2, h0]

end StagePair
