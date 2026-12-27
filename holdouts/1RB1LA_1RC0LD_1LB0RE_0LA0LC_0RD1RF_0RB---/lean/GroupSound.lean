import Rules
import GroupRun
import TM.MapOrbit

/-! # 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---: the program for groups of runs is right

`next_sound`: the machine makes every move of `GroupRun.lean`, for all lists.  A marker with nothing to its right and at
least B words t to its left keeps the machine busy for at least 24 B² steps (`nods`), so when the program meets one, the
machine does not halt in its first 24 B² steps (`no_halt`).  This holds for blank tape and any start state.
Kernel only; the evaluations are in `GroupBounds.lean` and `GroupFar*.lean`. -/

namespace H162730

open TM

abbrev Go := Star trans

/-! ## What the lists mean -/

/-- The runs of a list of groups, one by one. -/
def ex : List (Nat × Nat) → List Nat
  | [] => []
  | (w, m) :: g => List.replicate m w ++ ex g

/-- The runs of the stretch `m h k`. -/
def lis (h k : List (Nat × Nat)) : List Nat := ex h ++ (ex k).reverse

/-- The tape of a list, with the word of a run and the meaning of a stretch given. -/
def denG (w : List Bool) (M : List Nat → Tape → Tape) : List It → Tape
  | [] => blank
  | .b x :: l => cons x (denG w M l)
  | .t n :: l => rep n w (denG w M l)
  | .m h k :: l => M (lis h k) (denG w M l)

/-- On the left of the head. -/
abbrev den : List It → Tape := denG tL Mid
/-- On the right of the head, where a sweep to the left has rewritten the words. -/
abbrev denR : List It → Tape := denG tI MidI

theorem ex_append (a b : List (Nat × Nat)) : ex (a ++ b) = ex a ++ ex b := by
  induction a with
  | nil => rfl
  | cons p a ih => obtain ⟨w, m⟩ := p; simp [ex, ih]

theorem ex_reverse (a : List (Nat × Nat)) : ex a.reverse = (ex a).reverse := by
  induction a with
  | nil => rfl
  | cons p a ih => obtain ⟨w, m⟩ := p; simp [ex, ex_append, ih]

theorem ex_addG (w m : Nat) (k : List (Nat × Nat)) : ex (addG w m k) = List.replicate m w ++ ex k := by
  unfold addG
  split
  · subst_vars; rfl
  · split
    · split
      · subst_vars; simp [ex, ← List.replicate_append_replicate]
      · rfl
    · rfl

theorem Mid_append (ws : List Nat) (w : Nat) (ws' : List Nat) (L : Tape) :
    Mid (ws ++ w :: ws') L = Mid ws (rep (w + 2) tL (Mid ws' L)) := by
  induction ws with
  | nil => rfl
  | cons v ws ih => exact congrArg (fun T => app DL (rep (v + 2) tL T)) ih

theorem consT_den (w : List Bool) (M : List Nat → Tape → Tape) (n : Nat) (l : List It) :
    denG w M (consT n l) = rep n w (denG w M l) := by
  unfold consT
  split
  · subst_vars; rfl
  · split
    · show rep _ w _ = rep n w (rep _ w _); rw [rep_add]
    · rfl

theorem consT_l (n : Nat) (l : List It) : den (consT n l) = rep n tL (den l) := consT_den ..
theorem consT_r (n : Nat) (l : List It) : denR (consT n l) = rep n tI (denR l) := consT_den ..

theorem consM_den (h k : List (Nat × Nat)) (l : List It) : den (consM h k l) = Mid (lis h k) (den l) := by
  unfold consM
  split
  · rename_i w h' k' l
    show Mid (lis h _) (den l) = Mid (lis h k) (rep (w + 2) tL (Mid (lis h' k') (den l)))
    rw [← Mid_append]
    congr 1
    simp [lis, ex_append, ex_reverse, ex_addG]
  · rfl

theorem pushb_den (x : Bool) (l : List It) : den (pushb x l) = cons x (den l) := by
  unfold pushb
  split
  · rw [consT_l]; rfl
  · rw [consM_den]; rfl
  · exact cons_false_blank.symm
  · rfl

theorem pushR_den (x : Bool) (l : List It) : denR (pushR x l) = cons x (denR l) := by
  unfold pushR
  split
  · exact cons_false_blank.symm
  · rfl

theorem grp_den (w m : Nat) (h : List (Nat × Nat)) :
    w :: ex (if m = 0 then h else (w, m) :: h) = List.replicate (m + 1) w ++ ex h := by
  split
  · subst_vars; rfl
  · simp [ex, List.replicate_succ]

theorem popM_den {h k : List (Nat × Nat)} {l l' : List It} (e : popM h k l = some l') :
    Mid (lis h k) (den l) = app DL (den l') := by
  unfold popM at e
  split at e
  · cases e
    rename_i w m h
    show _ = app DL (rep (w + 2) tL (Mid (lis _ k) (den l)))
    have := grp_den w m h
    rw [lis, ex, ← this, lis]; rfl
  · cases e
  · split at e
    · cases e; rename_i hk
      have : k = [] := by simpa using hk
      subst this; rfl
    · cases e
      rename_i w m h hk
      show _ = app DL (rep (w + 2) tL (Mid (lis _ []) (den l)))
      have h1 := grp_den w m h
      have h2 : (ex k).reverse = ex ((w, m + 1) :: h) := by rw [← ex_reverse, hk]
      rw [lis, h2, show ex [] ++ ex ((w, m + 1) :: h) = List.replicate (m + 1) w ++ ex h from rfl, ← h1]
      simp [lis, ex, Mid]
    · cases e

theorem popL_den {l l' : List It} {x : Bool} (e : popL l = some (x, l')) : den l = cons x (den l') := by
  unfold popL at e
  split at e
  · cases e; exact cons_false_blank.symm
  · cases e; rfl
  · cases e
  · cases e; rename_i n l
    show app tL (rep n tL (den l)) = cons false (cons true (cons true (den (consT n l))))
    rw [consT_l]; rfl
  · rename_i h k l
    cases hp : popM h k l with
    | none => rw [hp] at e; cases e
    | some l₂ =>
      rw [hp] at e; cases e
      show Mid (lis h k) (den l) = _
      rw [popM_den hp]; rfl

theorem popR_den {l l' : List It} {x : Bool} (e : popR l = some (x, l')) : denR l = cons x (denR l') := by
  unfold popR at e
  split at e
  · cases e; exact cons_false_blank.symm
  · cases e; rfl
  · cases e
  · cases e; rename_i n l
    split
    · subst_vars; rfl
    · rfl
  · cases e

/-! ## The moves -/

abbrev At (l : List It) (q : St) (r : List It) : Config := ⟨den l, denR r, q⟩

theorem cell_sound {l l' r r' : List It} {q q' : St} (e : cell l q r = some (l', q', r')) : Go (At l q r) (At l' q' r') := by
  unfold cell at e
  split at e
  · cases e
  · rename_i h r₁ hr
    have hr := popR_den hr
    split at e
    · cases e
    · rename_i w s ht; cases e
      refine ⟨1, ?_⟩
      show steps 1 ⟨den l, denR r, q⟩ = some ⟨den (pushb w l), denR r', q'⟩
      rw [hr, pushb_den]
      simp [steps, TM.steps, TM.step, ht]
    · rename_i w s ht
      split at e
      · cases e
      · rename_i x l₁ hl; cases e
        have hl := popL_den hl
        refine ⟨1, ?_⟩
        show steps 1 ⟨den l, denR r, q⟩ = some ⟨den l', denR (pushR x (pushR w r₁)), q'⟩
        rw [hr, hl, pushR_den, pushR_den]
        simp [steps, TM.steps, TM.step, ht]

theorem move_sound {l l' r r' : List It} {q q' : St} (e : move l q r = some (l', q', r')) : Go (At l q r) (At l' q' r') := by
  unfold move at e
  split at e
  · cases e; rename_i l n r
    refine ⟨_, (cross_l trans t_left n (den l') (denR r)).trans ?_⟩
    show _ = some (⟨den l', cons true (denR (consT n r)), .D⟩ : Config)
    rw [consT_r]; rfl
  · cases e; rename_i l h k r
    exact ⟨_, left_mid (lis h k) (den l') (denR r)⟩
  · split at e
    · rename_i hl; cases e; rename_i n _ l₁
      have hl := popL_den hl
      refine ⟨n * 5, ?_⟩
      show steps _ ⟨den l, rep n tI (denR r'), .D⟩ = some ⟨cons false (den (consT n l₁)), denR r', .D⟩
      rw [hl, consT_l]
      exact cross_r trans t_right n (den l₁) (denR r')
    · exact cell_sound e
  · split at e
    · rename_i hl; cases e; rename_i h k n r _ l₁
      have hl := popL_den hl
      refine ⟨costR (lis h k), ?_⟩
      show steps _ ⟨den l, MidI (lis h k) (rep (n + 2) tI (denR r)), .D⟩ =
        some ⟨cons false (den (consM h k (consT 2 l₁))), denR (consT n r), .D⟩
      rw [hl, consM_den, consT_l, consT_r, rep_two_add]
      exact right_mid _ _ _
    · cases e
  · exact cell_sound e

theorem go_sound : ∀ {n : Nat} {l r l' : List It} {q : St}, go n l q r = some l' → Go (At l q r) (At l' .E [])
  | 0, _, _, _, _, e => by cases e
  | n + 1, l, r, l', q, e => by
    unfold go at e
    split at e
    · cases e
    · rename_i h; cases e; exact move_sound h
    · rename_i h; exact (move_sound h).trans (go_sound e)

theorem split_den {l l' : List It} (e : split l = some l') : den l = den l' := by
  unfold split at e
  split at e
  · rename_i h k l
    cases hp : popM h k l with
    | none => rw [hp] at e; cases e
    | some l₂ =>
      rw [hp] at e; cases e
      show app tL (Mid (lis h k) (den l)) = _
      rw [popM_den hp]; rfl
  · rename_i h k l
    cases hp : popM h k l with
    | none => rw [hp] at e; cases e
    | some l₂ =>
      rw [hp] at e; cases e
      show Mid (lis h k) (den l) = _
      rw [popM_den hp]; rfl
  · cases e; rfl

theorem round_sound {l l' : List It} (e : round l = some l') : Go (At l .E []) (At l' .E []) := by
  unfold round at e
  cases hs : split l with
  | none => rw [hs] at e; cases e
  | some l₁ =>
    rw [hs] at e
    have := go_sound e
    show Go ⟨den l, _, _⟩ _
    rw [split_den hs]; exact this

/-! ## Many rounds at once -/

abbrev Snap (T : Tape) : Config := ⟨T, blank, .E⟩

/-- Two rounds of a marker with nothing to its right, j times: at least 24 j² steps. -/
theorem nods (L : Tape) (a : Nat) : ∀ (j b : Nat), ∃ m, 24 * (j * j) + 16 * (b * j) ≤ m ∧
    steps m (Snap (rep b tL (cons true (rep (a + j) tL L)))) =
      some (Snap (rep (b + 3 * j) tL (cons true (rep a tL L))))
  | 0, b => ⟨0, by simp, rfl⟩
  | j + 1, b => by
    obtain ⟨m, h₁, h₂⟩ := nods L a j (b + 3)
    have r₁ := drift_one_nod (a + j) b L
    have r₂ := drift_zero_nod (a + j) (b + 1) L
    have r := steps_seq trans r₁ r₂
    refine ⟨(8 * b + 13) + (8 * (b + 1) + 15) + m, ?_, ?_⟩
    · have e₁ : (j + 1) * (j + 1) = j * j + 2 * j + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
      have e₂ : (b + 3) * j = b * j + 3 * j := Nat.add_mul ..
      have e₃ : b * (j + 1) = b * j + b := Nat.mul_succ ..
      omega
    · refine steps_seq trans (r.trans ?_) (h₂.trans ?_)
      · congr 2
        exact congrArg (app tL) (rep_app_comm (b + 1) tL (cons true (rep (a + j) tL L)))
      · congr 3; omega

/-- The snapshot `W t^b D … D t^c`. -/
abbrev Sn (c : Nat) (ws : List Nat) (b : Nat) (W : Tape) : Config := Snap (rep c tL (Mid ws (rep b tL W)))

theorem Sn_snoc (c : Nat) (ws : List Nat) (w b : Nat) (W : Tape) :
    Snap (rep c tL (Mid ws (rep (w + 2) tL (app DL (rep b tL W))))) = Sn c (ws ++ [w]) b W := by
  unfold Sn; rw [Mid_append]; rfl

/-- One round from what the head does at the wall. -/
theorem lift {g : Nat} {G G' : Tape} (h : Gadget g G G') (c : Nat) (ws : List Nat) (b : Nat) :
    Go (Sn (c + 2) ws b G) (Sn (c + 1) ws (b + 2) G') := by
  have hb : Gadget (b * 3 + g + b * 5) (rep b tL G) (rep b tL G') := fun R =>
    steps_seq trans (steps_seq trans (cross_l trans t_left b G R) (h _)) (cross_r trans t_right b G' R)
  exact ⟨_, (round_lift hb ws c).trans (by unfold Sn; rw [← rep_add, Nat.add_comm 2 b])⟩

theorem g_one (L : Tape) : Gadget 3 (cons true L) (cons false L) := fun _ => rfl
theorem g_zero (L : Tape) : Gadget 5 (cons false (app tL L)) (app tL (cons true L)) := fun _ => rfl
theorem g_fast (L : Tape) : Gadget 21 (cons false (cons true (rep 2 tL L))) (rep 2 tL (cons false (cons true L))) :=
  fun _ => rfl

theorem one (c : Nat) (ws : List Nat) (b : Nat) (L : Tape) :
    Go (Sn (c + 2) ws b (cons true L)) (Sn (c + 1) ws (b + 2) (cons false L)) := lift (g_one L) c ws b

theorem zero (c : Nat) (ws : List Nat) (b : Nat) (L : Tape) :
    Go (Sn (c + 2) ws b (cons false (app tL L))) (Sn (c + 1) ws (b + 3) (cons true L)) := by
  have h := lift (g_zero L) c ws b
  unfold Sn at h ⊢; rw [rep_app_comm] at h; exact h

theorem ones (L : Tape) (a c : Nat) (ws : List Nat) : ∀ (j b : Nat),
    Go (Sn (c + 1 + 2 * j) ws b (cons true (rep (a + j) tL L))) (Sn (c + 1) ws (b + 5 * j) (cons true (rep a tL L)))
  | 0, b => Star.refl _
  | j + 1, b => by
    have h₁ := one (c + 1 + 2 * j) ws b (rep (a + j + 1) tL L)
    have h₂ := zero (c + 2 * j) ws (b + 2) (rep (a + j) tL L)
    rw [show c + 1 + 2 * j + 1 = c + 2 * j + 2 by omega] at h₁
    have h := h₁.trans h₂
    have h' := ones L a c ws j (b + 5)
    rw [show c + 2 * j + 1 = c + 1 + 2 * j by omega] at h
    rw [show b + 5 * (j + 1) = b + 5 + 5 * j by omega]
    exact h.trans h'

theorem zeros (L : Tape) (c : Nat) (ws : List Nat) : ∀ (j b : Nat),
    Go (Sn (c + 1 + 2 * j) ws b (cons false (rep j tL L))) (Sn (c + 1) ws (b + 5 * j) (cons false L))
  | 0, b => Star.refl _
  | j + 1, b => by
    have h₁ := zero (c + 1 + 2 * j) ws b (rep j tL L)
    have h₂ := one (c + 2 * j) ws (b + 3) (rep j tL L)
    rw [show c + 1 + 2 * j + 1 = c + 2 * j + 2 by omega] at h₁
    have h := h₁.trans h₂
    have h' := zeros L c ws j (b + 5)
    rw [show c + 2 * j + 1 = c + 1 + 2 * j by omega] at h
    rw [show b + 5 * (j + 1) = b + 5 + 5 * j by omega]
    exact h.trans h'

theorem fasts (L : Tape) (a c : Nat) (ws : List Nat) : ∀ (j b : Nat),
    Go (Sn (c + 1 + j) ws b (cons false (cons true (rep (a + 2 * j) tL L))))
      (Sn (c + 1) ws (b + 4 * j) (cons false (cons true (rep a tL L))))
  | 0, b => Star.refl _
  | j + 1, b => by
    have h := lift (g_fast (rep (a + 2 * j) tL L)) (c + j) ws b
    have h' := fasts L a c ws j (b + 4)
    unfold Sn at h
    rw [← rep_add, ← rep_add] at h
    rw [show b + 2 + 2 = b + 4 from rfl, show 2 + (a + 2 * j) = a + 2 * (j + 1) by omega] at h
    rw [show c + j + 1 = c + 1 + j by omega] at h
    rw [show b + 4 * (j + 1) = b + 4 + 4 * j by omega]
    rw [show c + j + 2 = c + 1 + (j + 1) by omega] at h
    exact h.trans h'

theorem fast_nod (b : Nat) (L : Tape) : Go (Snap (rep b tL (cons false (cons true (rep 2 tL L)))))
    (Snap (rep (b + 3) tL (cons false (cons true L)))) := by
  have h0 : steps 6 (Snap (rep b tL (cons false (cons true (rep 2 tL L))))) =
      some ⟨rep b tL (cons false (cons true (rep 2 tL L))), app [true] (app [false, true] blank), .D⟩ := rfl
  have h1 := cross_l trans t_left b (cons false (cons true (rep 2 tL L))) (app [false, true] blank)
  have h2 := g_fast L (rep b tI (app [false, true] blank))
  have h3 := cross_r trans t_right b (rep 2 tL (cons false (cons true L))) (app [false, true] blank)
  have h4 : steps 4 ⟨app [false] (rep b tL (rep 2 tL (cons false (cons true L)))), app [false, true] blank, .D⟩ =
      some ⟨rep (b + 1) tL (rep 2 tL (cons false (cons true L))), blank, .E⟩ := rfl
  rw [← rep_add (b + 1) 2] at h4
  exact ⟨_, steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4)))⟩

theorem fast_nods (L : Tape) (a : Nat) : ∀ (j b : Nat),
    Go (Snap (rep b tL (cons false (cons true (rep (a + 2 * j) tL L)))))
      (Snap (rep (b + 3 * j) tL (cons false (cons true (rep a tL L)))))
  | 0, b => Star.refl _
  | j + 1, b => by
    have h := fast_nod b (rep (a + 2 * j) tL L)
    rw [← rep_add, show 2 + (a + 2 * j) = a + 2 * (j + 1) by omega] at h
    have h' := fast_nods L a j (b + 3)
    rw [show b + 3 * (j + 1) = b + 3 + 3 * j by omega]
    exact h.trans h'

theorem pass (b y c : Nat) (ws : List Nat) (L : Tape) :
    Go (Sn (c + 18) ws (b + 10) (cons false (app DL (rep (y + 8) tL L))))
      (Sn (c + 9) (ws ++ [b + 16]) 18 (cons false (rep y tL L))) := by
  rw [← Sn_snoc]; exact ⟨_, passage_many b y c ws L⟩

/-- The marker crosses j equal runs of w + 2 = x + 8 words t. -/
theorem passes (x c : Nat) (L : List Nat → Tape) (hL : ∀ ws, L ((x + 6) :: ws) = app DL (rep (x + 8) tL (L ws)))
    (rs : List Nat) : ∀ (j : Nat) (ws : List Nat),
    Go (Sn (c + 18 + j * (2 * x + 9)) ws (5 * x + 18) (cons false (L (List.replicate j (x + 6) ++ rs))))
      (Sn (c + 18) (ws ++ List.replicate j (5 * x + 24)) (5 * x + 18) (cons false (L rs)))
  | 0, ws => by simp only [Nat.zero_mul, Nat.add_zero, List.replicate_zero, List.append_nil, List.nil_append]; exact Star.refl _
  | j + 1, ws => by
    have h := pass (5 * x + 8) x (c + (j + 1) * (2 * x + 9)) ws (L (List.replicate j (x + 6) ++ rs))
    have h' := zeros (L (List.replicate j (x + 6) ++ rs)) (c + 17 + j * (2 * x + 9)) (ws ++ [5 * x + 24]) x 18
    have h'' := passes x c L hL rs j (ws ++ [5 * x + 24])
    rw [List.replicate_succ, List.cons_append, hL]
    have e : (j + 1) * (2 * x + 9) = j * (2 * x + 9) + (2 * x + 9) := Nat.succ_mul ..
    rw [show c + 18 + (j + 1) * (2 * x + 9) = c + (j + 1) * (2 * x + 9) + 18 by omega]
    refine h.trans ?_
    rw [show c + (j + 1) * (2 * x + 9) + 9 = c + 17 + j * (2 * x + 9) + 1 + 2 * x by omega]
    refine h'.trans ?_
    rw [show c + 17 + j * (2 * x + 9) + 1 = c + 18 + j * (2 * x + 9) by omega, show 18 + 5 * x = 5 * x + 18 by omega]
    rw [List.replicate_succ, show ws ++ (5 * x + 24) :: List.replicate j (5 * x + 24) =
      ws ++ [5 * x + 24] ++ List.replicate j (5 * x + 24) by simp]
    exact h''

def Gen : Tape := cons false (cons true (cons false (cons true (app tL (cons false (cons true blank))))))

theorem gens (c : Nat) : ∀ (j : Nat) (ws : List Nat),
    Go (Sn (c + 6 + 6 * j) ws 13 Gen) (Sn (c + 6) (ws ++ List.replicate j 11) 13 Gen)
  | 0, ws => by simp only [Nat.mul_zero, Nat.add_zero, List.replicate_zero, List.append_nil]; exact Star.refl _
  | j + 1, ws => by
    have h : Go (Sn (c + 6 * j + 12) ws 13 Gen) _ := ⟨_, generator_many 1 (c + 6 * j) ws⟩
    have e := Sn_snoc (c + 6 * j + 6) ws 11 13 Gen
    have h' := gens c j (ws ++ [11])
    rw [show c + 6 + 6 * (j + 1) = c + 6 * j + 12 by omega, List.replicate_succ,
      show ws ++ 11 :: List.replicate j 11 = ws ++ [11] ++ List.replicate j 11 by simp]
    refine h.trans ?_
    rw [show c + 6 * j + 6 = c + 6 + 6 * j by omega] at e ⊢
    rw [← e] at h'
    exact h'

/-! ## The jumps of the program -/

theorem lis_addG (h k : List (Nat × Nat)) (w j : Nat) : lis h (addG w j k) = lis h k ++ List.replicate j w := by
  simp [lis, ex_addG]

theorem jump_sound {l l' : List It} (e : jump l = some l') : Go (At l .E []) (At l' .E []) := by
  unfold jump at e
  split at e
  · cases e; rename_i b a l
    obtain ⟨m, _, h⟩ := nods (den l) 0 a b
    rw [Nat.zero_add] at h
    refine ⟨m, h.trans ?_⟩
    show _ = some (Snap (den (consT (b + 3 * a) (.b true :: l))))
    rw [consT_l]; rfl
  · rename_i b a l
    dsimp only at e
    split at e
    · cases e
    · cases e
      have h := fast_nods (den l) (a - 2 * (a / 2)) (a / 2) b
      rw [show a - 2 * (a / 2) + 2 * (a / 2) = a by omega, ← consT_l (a - 2 * (a / 2))] at h
      exact h
  · rename_i c h k b a l
    dsimp only at e
    generalize hj : min ((c - 1) / 2) a = j at e
    split at e
    · cases e
    · cases e
      have t := ones (den l) (a - j) (c - 2 * j - 1) (lis h k) j b
      rw [show a - j + j = a by omega, show c - 2 * j - 1 + 1 + 2 * j = c by omega,
        show c - 2 * j - 1 + 1 = c - 2 * j by omega, ← consT_l (a - j)] at t
      exact t
  · rename_i c h k b a l
    dsimp only at e
    generalize hj : min (c - 1) (a / 2) = j at e
    split at e
    · cases e
    · cases e
      have t := fasts (den l) (a - 2 * j) (c - j - 1) (lis h k) j b
      rw [show a - 2 * j + 2 * j = a by omega, show c - j - 1 + 1 + j = c by omega,
        show c - j - 1 + 1 = c - j by omega, ← consT_l (a - 2 * j)] at t
      exact t
  · rename_i c h k b w n h' k' l
    split at e
    · rename_i hc
      obtain ⟨x, rfl⟩ : ∃ x, w = x + 6 := ⟨w - 6, by omega⟩
      dsimp only at e
      have run : ∀ j, j ≤ n → lis (if n - j = 0 then h' else (x + 6, n - j) :: h') k' =
          List.replicate (n - j) (x + 6) ++ lis h' k' := by
        intro j _
        split
        · rename_i hz; rw [hz]; rfl
        · simp [lis, ex]
      have full : lis ((x + 6, n) :: h') k' = List.replicate n (x + 6) ++ lis h' k' := by simp [lis, ex]
      generalize hj : min n ((c - 18) / (2 * (x + 6) - 3)) = j at e
      split at e
      · rename_i hb; cases e
        have hm : j * (2 * x + 9) ≤ c - 18 := by
          have h1 : j ≤ (c - 18) / (2 * x + 9) := by
            rw [show 2 * x + 9 = 2 * (x + 6) - 3 by omega]; omega
          exact Nat.le_trans (Nat.mul_le_mul_right _ h1) (Nat.div_mul_le_self _ _)
        have t := passes x (c - 18 - j * (2 * x + 9)) (fun ws => Mid ws (den l)) (fun _ => rfl)
          (List.replicate (n - j) (x + 6) ++ lis h' k') j (lis h k)
        rw [show c - 18 - j * (2 * x + 9) + 18 + j * (2 * x + 9) = c by omega,
          show c - 18 - j * (2 * x + 9) + 18 = c - j * (2 * (x + 6) - 3) by
            rw [show 2 * (x + 6) - 3 = 2 * x + 9 by omega]; omega,
          ← List.append_assoc, List.replicate_append_replicate, show j + (n - j) = n by omega, ← full,
          ← run j (by omega), show 5 * x + 24 = 5 * (x + 6) - 6 by omega, ← lis_addG,
          show 5 * x + 18 = b by omega] at t
        exact t
      · cases e
        obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have t := pass (b - 10) x (c - 18) (lis h k) (Mid (List.replicate n (x + 6) ++ lis h' k') (den l))
        have r1 := run 1 (by omega)
        rw [show n + 1 - 1 = n from rfl] at r1
        rw [← r1, show c - 18 + 18 = c by omega, show b - 10 + 10 = b by omega, show c - 18 + 9 = c - 9 by omega,
          show b - 10 + 16 = b + 6 by omega,
          show lis h k ++ [b + 6] = lis h (addG (b + 6) 1 k) from (lis_addG h k (b + 6) 1).symm] at t
        have e₁ : At (.t c :: .m h k :: .t b :: .b false :: .m ((x + 6, n + 1) :: h') k' :: l) .E [] =
            Sn c (lis h k) b (cons false (app DL (rep (x + 8) tL
              (Mid (lis (if n = 0 then h' else (x + 6, n) :: h') k') (den l))))) := by
          show Sn c (lis h k) b (cons false (Mid (lis ((x + 6, n + 1) :: h') k') (den l))) = _
          rw [full, r1, List.replicate_succ]; rfl
        rw [e₁]
        refine t.trans ?_
        show Go _ (Sn (c - 9) _ 18 (cons false (den (consT x (.m _ k' :: l)))))
        rw [consT_l]; exact Star.refl _
    · cases e
  · rename_i c h k
    dsimp only at e
    split at e
    · cases e
    · cases e
      have t := gens (c - 6 * ((c - 6) / 6) - 6) ((c - 6) / 6) (lis h k)
      rw [show c - 6 * ((c - 6) / 6) - 6 + 6 + 6 * ((c - 6) / 6) = c by omega,
        show c - 6 * ((c - 6) / 6) - 6 + 6 = c - 6 * ((c - 6) / 6) by omega, ← lis_addG] at t
      exact t
  · cases e

/-! ## The whole run -/

/-- A marker with nothing to its right and at least B words t to its left. -/
def long (B : Nat) : List It → Bool
  | .t _ :: .b true :: .t a :: _ => decide (B ≤ a)
  | _ => false

/-- One move of the program. -/
def next (l : List It) : Option (List It) :=
  match jump l with
  | some l => some l
  | none => round l

theorem next_sound {l l' : List It} (e : next l = some l') : Go (At l .E []) (At l' .E []) := by
  unfold next at e
  split at e
  · rename_i h; cases e; exact jump_sound h
  · exact round_sound e

theorem long_sound {B : Nat} {l : List It} (h : long B l = true) :
    ∃ m c, 24 * (B * B) ≤ m ∧ steps m (At l .E []) = some c := by
  unfold long at h
  split at h
  · rename_i b a l
    have hB : B ≤ a := of_decide_eq_true h
    obtain ⟨m, h₁, h₂⟩ := nods (den l) 0 a b
    rw [Nat.zero_add] at h₂
    have := Nat.mul_le_mul hB hB
    exact ⟨m, _, by omega, h₂⟩
  · cases h

/-- Does the program meet a marker with nothing to its right and at least B words t to its left, in n moves? -/
def meets (B : Nat) : Nat → List It → Bool
  | 0, _ => false
  | n + 1, l =>
    if long B l then true
    else match next l with
      | none => false
      | some l => meets B n l

theorem meets_sound {B : Nat} : ∀ {n : Nat} {l : List It}, meets B n l = true →
    ∃ m c, 24 * (B * B) ≤ m ∧ steps m (At l .E []) = some c
  | 0, _, h => by cases h
  | n + 1, l, h => by
    unfold meets at h
    split at h
    · rename_i hB; exact long_sound hB
    · split at h
      · cases h
      · rename_i l' hl
        obtain ⟨m, c, hm, hc⟩ := meets_sound h
        obtain ⟨a, ha⟩ := next_sound hl
        exact ⟨a + m, c, by omega, steps_seq trans ha hc⟩

/-- A run that is long enough passes every step number before its end. -/
theorem steps_prefix : ∀ (a m : Nat) {c d : Config}, steps (a + m) c = some d → ∃ e, steps a c = some e
  | 0, _, c, _, _ => ⟨c, rfl⟩
  | a + 1, m, c, d, h => by
    cases hs : TM.step trans c with
    | none => rw [show a + 1 + m = a + m + 1 by omega] at h; simp [steps, TM.steps, hs] at h
    | some c' =>
      rw [show a + 1 + m = a + m + 1 by omega, steps, steps_succ_of_step trans _ hs] at h
      rw [steps, steps_succ_of_step trans _ hs]
      exact steps_prefix a m h

/-- The run from blank tape in state q, to the first snapshot and on. -/
def runs (q : St) (B n : Nat) : Bool :=
  match go 1000 [] q [] with
  | none => false
  | some l => meets B n l

/-- No halt in the first 24 B² steps from blank tape in state q. -/
theorem no_halt {q : St} {B n : Nat} (h : runs q B n = true) : ∃ c, steps (24 * (B * B)) (TM.blankCfg q) = some c := by
  unfold runs at h
  split at h
  · cases h
  · rename_i l hl
    obtain ⟨m, c, hm, hc⟩ := meets_sound h
    obtain ⟨a, ha⟩ := go_sound hl
    have t : steps (a + m) (TM.blankCfg q) = some c := steps_seq trans ha hc
    exact steps_prefix (24 * (B * B)) (a + m - 24 * (B * B))
      (by rw [show 24 * (B * B) + (a + m - 24 * (B * B)) = a + m by omega]; exact t)

end H162730
