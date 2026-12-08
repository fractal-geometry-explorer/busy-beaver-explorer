import PP

/-!
# 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB: the reset map as a function

The tape left of the cursor is a list of tokens, nearest the cursor first: x^n, z, a park P (`0 1`), a park Pm
(`0 1 0 1 1 1`), and a run of k digits c + 2 (k words `z x^c`).  Digit lists are kept as runs (value, count).  `actStep` is what happens at the cursor in one bounce (`Steps.lean`, `PP.lean`); `stepSt` does a
whole bounce or a park; `run` repeats it until D reaches the left end.  `resetMap` starts from a trigger visit.

**`resetMap_sound`**: if `resetMap fuel bs b = some ks`, the machine goes from the visit
`[1, b₁+2, …, bₙ+2, b+2, 1]` (bs as runs) to the visit `[1] ++ (ex ks).map (· + 1)` (`visit` of `Round.lean`).
The function returns `none` for cases no lemma covers, so every answer it gives is proved.
-/

namespace H140963

open TM

inductive Tok where
  | x (n : Nat)
  | z
  | p
  | pm
  | d (c k : Nat)

def tL : Tok → Tape → Tape
  | .x n, T => rep n xr T
  | .z, T => zL T
  | .p, T => dng T
  | .pm, T => m1 (dng T)
  | .d c k, T => pushZX (List.replicate k c) T

/-- Runs (value, count) of a list. -/
def ex : List (Nat × Nat) → List Nat
  | [] => []
  | (v, n) :: l => List.replicate n v ++ ex l

theorem ex_append : ∀ (a b : List (Nat × Nat)), ex (a ++ b) = ex a ++ ex b
  | [], _ => rfl
  | (v, n) :: a, b => by simp only [List.cons_append, ex, ex_append a b, List.append_assoc]

/-- n copies of v put first, merged with the first run. -/
def consRL (v n : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | (w, m) :: l => if v = w then (w, n + m) :: l else (v, n) :: (w, m) :: l
  | [] => [(v, n)]

theorem repl_add (v : Nat) : ∀ n m : Nat, List.replicate (n + m) v = List.replicate n v ++ List.replicate m v
  | 0, _ => by simp
  | n + 1, m => by
    rw [Nat.add_right_comm, List.replicate_succ, List.replicate_succ, repl_add v n m]; rfl

theorem ex_consRL (v n : Nat) : ∀ l : List (Nat × Nat), ex (consRL v n l) = List.replicate n v ++ ex l
  | [] => rfl
  | (w, m) :: l => by
    show ex (if v = w then _ else _) = _
    by_cases h : v = w
    · subst h; rw [if_pos rfl]; simp only [ex, repl_add, List.append_assoc]
    · rw [if_neg h]; rfl

theorem pushZX_append : ∀ (a b : List Nat) (T : Tape), pushZX (a ++ b) T = pushZX b (pushZX a T)
  | [], _, _ => rfl
  | x :: a, b, T => pushZX_append a b (rep x xr (zL T))

theorem pushZX_rep_succ (c k : Nat) (T : Tape) :
    pushZX (List.replicate (k + 1) c) T = rep c xr (zL (pushZX (List.replicate k c) T)) := by
  rw [List.replicate_succ', pushZX_snoc]

/-- Tokens on the blank, nearest the head first. -/
def sL : List Tok → Tape
  | [] => blank
  | t :: s => tL t (sL s)

/-- D right of the cursor, mid-bounce. -/
def mid (q : Part) (out : List (Nat × Nat)) (s : List Tok) (R : Tape) : Config :=
  ⟨dng (sL s), cons false (sw q (ex out) R), .D⟩

def takeX : List Tok → Nat × List Tok
  | [] => (0, [])
  | .x n :: t => (n + (takeX t).1, (takeX t).2)
  | .z :: t => (0, .z :: t)
  | .p :: t => (0, .p :: t)
  | .pm :: t => (0, .pm :: t)
  | .d c k :: t => (0, .d c k :: t)

theorem takeX_sL : ∀ s : List Tok, sL s = rep (takeX s).1 xr (sL (takeX s).2)
  | [] => rfl
  | .x n :: t => by
    show rep n xr (sL t) = rep (n + (takeX t).1) xr (sL (takeX t).2)
    rw [rep_add, ← takeX_sL t]
  | .z :: _ => rfl
  | .p :: _ => rfl
  | .pm :: _ => rfl
  | .d _ _ :: _ => rfl

inductive WR where
  | atP (b : Nat) (cs : List (Nat × Nat)) (t : List Tok)
  | atPm (cs : List (Nat × Nat)) (t : List Tok)
  | atEnd (cs : List (Nat × Nat))

/-- Read raw blocks x^c z leftwards (a: x's of the open block, cs: closed blocks as runs, leftmost first). -/
def walk : List Tok → Nat → List (Nat × Nat) → Option WR
  | [], a, cs => if a = 0 then some (.atEnd cs) else none
  | .x n :: t, a, cs => walk t (a + n) cs
  | .z :: t, a, cs => walk t 0 (consRL a 1 cs)
  | .p :: t, a, cs => some (.atP a cs t)
  | .pm :: t, a, cs => some (.atPm (consRL a 1 cs) t)
  | .d _ 0 :: t, a, cs => walk t a cs
  | .d c (k + 1) :: t, a, cs => walk t 0 (consRL c k (consRL (a + c) 1 cs))

def WR.tape : WR → Tape
  | .atP b cs t => blocksL (b :: ex cs) (dng (sL t))
  | .atPm cs t => blocksL (ex cs) (m1 (dng (sL t)))
  | .atEnd cs => blocksL (0 :: ex cs) blank

theorem blocksL_append : ∀ (a b : List Nat) (T : Tape), blocksL (a ++ b) T = blocksL b (blocksL a T)
  | [], _, _ => rfl
  | x :: a, b, T => blocksL_append a b (zL (rep x xr T))

theorem blocksL_pushZX : ∀ (k c : Nat) (L : List Nat) (T : Tape),
    blocksL L (zL (pushZX (List.replicate k c) T)) = blocksL (List.replicate k c ++ L) (zL T)
  | 0, _, _, _ => rfl
  | k + 1, c, L, T => by
    rw [pushZX_rep_succ]
    show blocksL (c :: L) (zL (pushZX (List.replicate k c) T)) = _
    rw [blocksL_pushZX k c (c :: L) T, List.replicate_succ', List.append_assoc]; rfl

theorem walk_ok : ∀ (s : List Tok) (a : Nat) (cs : List (Nat × Nat)) (w : WR), walk s a cs = some w →
    blocksL (ex cs) (zL (rep a xr (sL s))) = w.tape
  | [], a, cs, w, h => by
    unfold walk at h
    split at h
    · subst a; cases h; rfl
    · cases h
  | .x n :: t, a, cs, w, h => by
    rw [← walk_ok t (a + n) cs w h, rep_add]; rfl
  | .z :: t, a, cs, w, h => by
    rw [← walk_ok t 0 _ w h, ex_consRL]; rfl
  | .p :: t, a, cs, w, h => by cases h; rfl
  | .pm :: t, a, cs, w, h => by cases h; show _ = blocksL (ex (consRL a 1 cs)) _; rw [ex_consRL]; rfl
  | .d c 0 :: t, a, cs, w, h => by
    rw [← walk_ok t a cs w h]; rfl
  | .d c (k + 1) :: t, a, cs, w, h => by
    rw [← walk_ok t 0 _ w h, ex_consRL, ex_consRL]
    show blocksL (ex cs) (zL (rep a xr (pushZX (List.replicate (k + 1) c) (sL t)))) = _
    rw [pushZX_rep_succ, ← rep_add]
    show blocksL ((a + c) :: ex cs) (zL (pushZX (List.replicate k c) (sL t))) = _
    rw [blocksL_pushZX]; rfl

/-- What one bounce does at the cursor. -/
inductive AR where
  | fin (nb : Bool) (k : Nat) (bs : List (Nat × Nat)) (s : List Tok)  -- the action ends: new partial, as in `Act`
  | again (q : Part) (out : List (Nat × Nat)) (s : List Tok)          -- D goes on to an older cursor
  | endv (ks : List (Nat × Nat))                                       -- D reached the left end: the visit

def AR.ok (q : Part) (out : List (Nat × Nat)) (s : List Tok) : AR → Prop
  | .fin nb k bs s' => Act (dng (sL s)) q (ex out) nb k (ex bs) (sL s')
  | .again q' out' s' => ∀ R, Reach (mid q out s R) (mid q' out' s' R)
  | .endv ks => ∀ C, Reach (mid q out s (cnt C)) (visit ((ex ks).map (· + 1) ++ [C]))

def pval : Part → Nat
  | .neg => 2
  | .pos p => p + 3

def actPP (p0 r : Nat) (out : List (Nat × Nat)) (s2 : List Tok) : Option AR :=
  match takeX s2 with
  | (r2, .p :: s4) => some (.again (.pos (r2 + r + 2 + p0)) out s4)
  | (r2, .z :: s4) =>
    match walk s4 0 [] with
    | some (.atP b cs t) => some (.again (.pos b) (cs ++ consRL (r2 + r + 2 + p0) 1 out) t)
    | some (.atPm cs t) => some (.again .neg (cs ++ consRL (r2 + r + 2 + p0) 1 out) t)
    | some (.atEnd cs) => some (.endv (cs ++ consRL (r2 + r + 2 + p0) 1 out))
    | none => none
  | _ => none

def actP (p0 : Nat) (out : List (Nat × Nat)) (t : List Tok) : Option AR :=
  match takeX t with
  | (r, .z :: s2) => some (.fin false (p0 + r + 5) out s2)
  | (r, .p :: s2) => actPP p0 r out s2
  | _ => none

def actStep (q : Part) (out : List (Nat × Nat)) : List Tok → Option AR
  | [] => none
  | .d _ 0 :: t => some (.again q out t)
  | .d c (k + 1) :: t => some (.again q out (.x c :: .z :: .d c k :: t))
  | .x 0 :: t => some (.again q out t)
  | .x (n + 1) :: t => some (.fin false (pval q) out (.x n :: t))
  | .z :: t => some (.fin true (pval q) out t)
  | .pm :: t => match q with
    | .pos p => some (.fin false (p + 4) out t)
    | .neg => none
  | .p :: t => match q with
    | .pos p => actP p out t
    | .neg => none

theorem ex_PP (cs out : List (Nat × Nat)) (v : Nat) : ex (cs ++ consRL v 1 out) = ex cs ++ v :: ex out := by
  rw [ex_append, ex_consRL]; rfl

theorem actPP_ok (p0 r : Nat) (out : List (Nat × Nat)) (s2 : List Tok) (ar : AR) (h : actPP p0 r out s2 = some ar) :
    ar.ok (.pos p0) out (.p :: .x r :: .p :: s2) := by
  have e2 := takeX_sL s2
  unfold actPP at h
  split at h
  · rename_i r2 s4 hx
    cases h
    rw [hx] at e2
    intro R
    show Reach ⟨dng (dng (rep r xr (dng (sL s2)))), _, .D⟩ _
    rw [e2]
    exact pass_PP p0 r r2 [] (ex out) (dng (sL s4)) R
  · rename_i r2 s4 hx
    rw [hx] at e2
    have hw := walk_ok s4 0 []
    split at h <;> cases h
    · rename_i b cs t hwk
      have e := hw _ hwk
      intro R
      show Reach ⟨dng (dng (rep r xr (dng (sL s2)))), _, .D⟩ _
      rw [e2]
      show Reach ⟨dng (dng (rep r xr (dng (rep r2 xr (blocksL (ex []) (zL (rep 0 xr (sL s4)))))))), _, .D⟩ _
      rw [e]
      show Reach _ ⟨dng (sL t), cons false (swR (b :: ex (cs ++ consRL (r2 + r + 2 + p0) 1 out)) R), .D⟩
      rw [ex_PP]
      exact pass_PP p0 r r2 (b :: ex cs) (ex out) (dng (sL t)) R
    · rename_i cs t hwk
      have e := hw _ hwk
      intro R
      show Reach ⟨dng (dng (rep r xr (dng (sL s2)))), _, .D⟩ _
      rw [e2]
      show Reach ⟨dng (dng (rep r xr (dng (rep r2 xr (blocksL (ex []) (zL (rep 0 xr (sL s4)))))))), _, .D⟩ _
      rw [e]
      show Reach _ ⟨_, cons false (cons true (cons true (cons false (cons false (swR (ex (cs ++ consRL _ 1 out)) R))))), .D⟩
      rw [ex_PP]
      exact (pass_PP p0 r r2 (ex cs) (ex out) (m1 (dng (sL t))) R).trans (reach_of (b_ml (dng (sL t)) _))
    · rename_i cs hwk
      have e := hw _ hwk
      intro C
      show Reach ⟨dng (dng (rep r xr (dng (sL s2)))), _, .D⟩ _
      rw [e2]
      show Reach ⟨dng (dng (rep r xr (dng (rep r2 xr (blocksL (ex []) (zL (rep 0 xr (sL s4)))))))), _, .D⟩ _
      rw [e]
      refine reach_eq (pass_PP p0 r r2 (0 :: ex cs) (ex out) blank (cnt C)) ?_
      show (⟨blank, _, .D⟩ : Config) = ⟨blank, _, .D⟩
      rw [ex_PP, ← digs_swR]; rfl
  · cases h

theorem actStep_ok (q : Part) (out : List (Nat × Nat)) (s : List Tok) (ar : AR) (h : actStep q out s = some ar) :
    ar.ok q out s := by
  match s, q, h with
  | .x 0 :: t, q, h => cases h; exact fun R => ⟨0, rfl⟩
  | .d c 0 :: t, q, h => cases h; exact fun R => ⟨0, rfl⟩
  | .d c (k + 1) :: t, q, h =>
    cases h
    intro R
    show Reach ⟨dng (pushZX (List.replicate (k + 1) c) (sL t)), _, _⟩ _
    rw [pushZX_rep_succ]
    exact ⟨0, rfl⟩
  | .x (n + 1) :: t, .pos p, h => cases h; exact act_px p (ex out) (sL (.x n :: t))
  | .x (n + 1) :: t, .neg, h => cases h; exact act_mx (ex out) (sL (.x n :: t))
  | .z :: t, .pos p, h => cases h; exact act_pz p (ex out) (sL t)
  | .z :: t, .neg, h => cases h; exact act_mz (ex out) (sL t)
  | .pm :: t, .pos p, h => cases h; exact act_Pm p (ex out) (sL t)
  | .p :: t, .pos p, h =>
    have e1 := takeX_sL t
    have h' : actP p out t = some ar := h
    unfold actP at h'
    split at h'
    · rename_i r s2 hx
      cases h'
      rw [hx] at e1
      show Act (dng (dng (sL t))) _ _ _ _ _ _
      rw [e1]
      exact act_P p r (ex out) (sL s2)
    · rename_i r s2 hx
      have e := actPP_ok p r out s2 ar h'
      rw [hx] at e1
      cases ar with
      | fin nb k bs s' =>
        intro R; have := e R; show Reach ⟨dng (dng (sL t)), _, _⟩ _; rw [e1]; exact this
      | again q' out' s' =>
        intro R; have := e R; show Reach ⟨dng (dng (sL t)), _, _⟩ _; rw [e1]; exact this
      | endv ks =>
        intro C; have := e C; show Reach ⟨dng (dng (sL t)), _, _⟩ _; rw [e1]; exact this
    · cases h'

theorem AR.ok_again {q q' : Part} {out out' : List (Nat × Nat)} {s s' : List Tok} {ar : AR}
    (h1 : AR.ok q out s (.again q' out' s')) (h2 : ar.ok q' out' s') : ar.ok q out s := by
  cases ar with
  | fin nb k bs s'' => intro R; exact (h1 R).trans (h2 R)
  | again q'' out'' s'' => intro R; exact (h1 R).trans (h2 R)
  | endv ks => intro C; exact (h1 (cnt C)).trans (h2 C)

/-- One bounce: act at the cursor, following D past old cursors, until the action ends. -/
def bounce : Nat → Part → List (Nat × Nat) → List Tok → Option AR
  | 0, _, _, _ => none
  | f + 1, q, out, s => match actStep q out s with
    | some (.again q' out' s') => bounce f q' out' s'
    | r => r

theorem bounce_ok : ∀ (f : Nat) (q : Part) (out : List (Nat × Nat)) (s : List Tok) (ar : AR),
    bounce f q out s = some ar → ar.ok q out s
  | 0, _, _, _, _, h => by cases h
  | f + 1, q, out, s, ar, h => by
    unfold bounce at h
    split at h
    · rename_i q' out' s' ha
      exact AR.ok_again (actStep_ok q out s _ ha) (bounce_ok f q' out' s' ar h)
    · rename_i r hr
      exact actStep_ok q out s ar h

/-- Between bounces: partial, digits emitted (as runs, leftmost first), counter, tokens left of the cursor. -/
structure RS where
  q : Part
  out : List (Nat × Nat)
  C : Nat
  s : List Tok

def RS.cfg (st : RS) : Config := cfgS st.q (ex st.out) st.C (dng (sL st.s))

def baseToks : Bool → Nat → List Tok → List Tok
  | false, k, s => .x k :: .p :: s
  | true, k, s => .x k :: .pm :: s

/-- Digits (runs, leftmost first) put back on the tape. -/
def pushToks : List (Nat × Nat) → List Tok → List Tok
  | [], t => t
  | (v, n) :: bs, t => pushToks bs (.d v n :: t)

theorem sL_pushToks : ∀ (bs : List (Nat × Nat)) (t : List Tok), sL (pushToks bs t) = pushZX (ex bs) (sL t)
  | [], _ => rfl
  | (v, n) :: bs, t => by
    show sL (pushToks bs (.d v n :: t)) = pushZX (List.replicate n v ++ ex bs) (sL t)
    rw [sL_pushToks bs, pushZX_append]; rfl

theorem sL_baseToks (nb : Bool) (k : Nat) (s : List Tok) :
    sL (baseToks nb k s) = rep k xr (base nb (dng (sL s))) := by
  cases nb <;> rfl

def afterAct : Bool → Nat → List (Nat × Nat) → Nat → List Tok → RS
  | false, k, bs, C, s => ⟨.pos k, bs, C, s⟩
  | true, k, bs, C, s => ⟨.neg, consRL k 1 bs, C, s⟩

/-- The last digit of a run list and the rest. -/
def splitLast (bs : List (Nat × Nat)) : Option (List (Nat × Nat) × Nat) :=
  match bs.reverse with
  | (v, n + 2) :: rb => some (rb.reverse ++ [(v, n + 1)], v)
  | (v, 1) :: rb => some (rb.reverse, v)
  | _ => none

theorem splitLast_ok (bs rest : List (Nat × Nat)) (b : Nat) (h : splitLast bs = some (rest, b)) :
    ex bs = ex rest ++ [b] := by
  unfold splitLast at h
  split at h
  · rename_i v n rb hr
    cases h
    have e : bs = rb.reverse ++ [(b, n + 2)] := by rw [← List.reverse_reverse bs, hr]; simp
    rw [e, ex_append, ex_append]
    simp only [ex, List.append_nil, List.append_assoc]
    rw [show n + 2 = (n + 1) + 1 from rfl, List.replicate_succ']
  · rename_i v rb hr
    cases h
    have e : bs = rb.reverse ++ [(b, 1)] := by rw [← List.reverse_reverse bs, hr]; simp
    rw [e, ex_append]; rfl
  · cases h

inductive SR where
  | next (st : RS)
  | done (ks : List (Nat × Nat))

def mapRL (l : List (Nat × Nat)) : List (Nat × Nat) := l.map fun (v, n) => (v + 1, n)

theorem ex_mapRL : ∀ l : List (Nat × Nat), ex (mapRL l) = (ex l).map (· + 1)
  | [] => rfl
  | (v, n) :: l => by
    show List.replicate n (v + 1) ++ ex (mapRL l) = (List.replicate n v ++ ex l).map (· + 1)
    rw [ex_mapRL l, List.map_append, List.map_replicate]

/-- One bounce or a park, by `bounce`. -/
def stepGen (f : Nat) (st : RS) : Option SR :=
  match bounce f st.q st.out st.s with
  | some (.fin nb k bs s') => match st.C with
    | C' + 1 => some (.next (afterAct nb k bs C' s'))
    | 0 => match splitLast bs with
      | some (rest, b) => some (.next ⟨.neg, [], 2 * b + 3, pushToks rest (baseToks nb k s')⟩)
      | none => none
  | some (.endv ks) => some (.done (mapRL ks ++ [(st.C, 1)]))
  | _ => none

/-- One step: the end of the reset, a run of x's or of digits eaten at once, or one bounce. -/
def stepSt (f : Nat) : RS → Option SR
  | ⟨.neg, out, C, []⟩ => some (.done (mapRL out ++ [(C, 1)]))
  | ⟨.pos p, out, C, .x n :: t⟩ =>
    if 0 < min n C then some (.next ⟨.pos (p + 3 * min n C), out, C - min n C, .x (n - min n C) :: t⟩)
    else stepGen f ⟨.pos p, out, C, .x n :: t⟩
  | ⟨.neg, out, C, .d c k :: t⟩ =>
    if 0 < min k (C / (c + 1)) then
      some (.next ⟨.neg, consRL (3 * c + 2) (min k (C / (c + 1))) out, C - min k (C / (c + 1)) * (c + 1),
        .d c (k - min k (C / (c + 1))) :: t⟩)
    else stepGen f ⟨.neg, out, C, .d c k :: t⟩
  | st => stepGen f st

def SR.ok (st : RS) : SR → Prop
  | .next st' => Reach st.cfg st'.cfg
  | .done ks => Reach st.cfg (visit (ex ks))

/-- The cursor eats x^n in n bounces. -/
theorem bounce_pxs (p : Nat) (out : List Nat) (C : Nat) (L : Tape) :
    ∀ n, Reach (posCfg p out (C + n) (dng (rep n xr L))) (posCfg (p + 3 * n) out C (dng L))
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    have h1 := bounce_px p out (C + n) (rep n xr L)
    have h2 := bounce_pxs (p + 3) out C L n
    refine reach_eq (h1.trans h2) ?_
    congr 1; omega

/-- With the partial -1 the cursor eats a digit c + 2 (`z x^c`) in c + 1 bounces and emits 3c + 4. -/
theorem eat_digit (c : Nat) (as : List Nat) (C : Nat) (L : Tape) :
    Reach (negCfg as (C + (c + 1)) (dng (rep c xr (zL L)))) (negCfg ((3 * c + 2) :: as) C (dng L)) := by
  match c with
  | 0 => exact bounce_mz as C L
  | c + 1 =>
    have h1 := bounce_mx as (C + (c + 1)) (rep c xr (zL L))
    have h2 := bounce_pxs 2 as (C + 1) (zL L) c
    have h3 := bounce_pz (2 + 3 * c) as C L
    rw [show C + 1 + c = C + (c + 1) from by omega] at h2
    refine h1.trans (h2.trans (reach_eq h3 ?_))
    congr 2; omega

theorem eat_digits (c : Nat) (C : Nat) (L : Tape) : ∀ (j : Nat) (as : List Nat),
    Reach (negCfg as (C + j * (c + 1)) (dng (pushZX (List.replicate j c) L)))
      (negCfg (List.replicate j (3 * c + 2) ++ as) C (dng L))
  | 0, _ => by simp only [Nat.zero_mul, Nat.add_zero]; exact ⟨0, rfl⟩
  | j + 1, as => by
    have h1 := eat_digit c as (C + j * (c + 1)) (pushZX (List.replicate j c) L)
    have h2 := eat_digits c C L j ((3 * c + 2) :: as)
    rw [pushZX_rep_succ, show C + (j + 1) * (c + 1) = C + j * (c + 1) + (c + 1) from by rw [Nat.succ_mul]; omega]
    refine h1.trans (reach_eq h2 ?_)
    rw [List.replicate_succ', List.append_assoc]; rfl

theorem stepGen_ok (f : Nat) (st : RS) (sr : SR) (h : stepGen f st = some sr) : sr.ok st := by
  obtain ⟨q, out, C, s⟩ := st
  unfold stepGen at h
  split at h
  · rename_i nb k bs s' hb
    have ha : Act (dng (sL s)) q (ex out) nb k (ex bs) (sL s') := bounce_ok f q out s _ hb
    split at h
    · rename_i C' hC
      cases h
      simp only at hC; subst hC
      have := bounce_of_act ha C'
      cases nb
      · exact this
      · show Reach _ (negCfg (ex (consRL k 1 bs)) C' (dng (sL s')))
        rw [ex_consRL]; exact this
    · rename_i hC
      simp only at hC; subst hC
      split at h
      · rename_i rest b hr
        cases h
        rw [splitLast_ok bs rest b hr] at ha
        have := park_of_act ha
        show Reach _ (negCfg [] (2 * b + 3) (dng (sL (pushToks rest (baseToks nb k s')))))
        rw [sL_pushToks, sL_baseToks]
        exact this
      · cases h
  · rename_i ks hb
    cases h
    have ha := bounce_ok f q out s _ hb
    show Reach (cfgS q (ex out) C (dng (sL s))) _
    have e : ex (mapRL ks ++ [(C, 1)]) = (ex ks).map (· + 1) ++ [C] := by rw [ex_append, ex_mapRL]; rfl
    rw [e]
    exact (left_half_gen q (ex out) C (dng (sL s))).trans (ha C)
  · cases h

theorem stepSt_ok (f : Nat) (st : RS) (sr : SR) (h : stepSt f st = some sr) : sr.ok st := by
  unfold stepSt at h
  split at h
  · rename_i out C
    cases h
    show Reach (negCfg (ex out) C (dng blank)) _
    have e : ex (mapRL out ++ [(C, 1)]) = (ex out).map (· + 1) ++ [C] := by rw [ex_append, ex_mapRL]; rfl
    rw [e]
    exact reset_end _ _
  · rename_i p out C n t
    split at h
    · cases h
      have hn : min n C ≤ n := Nat.min_le_left _ _
      have hc : min n C ≤ C := Nat.min_le_right _ _
      have := bounce_pxs p (ex out) (C - min n C) (rep (n - min n C) xr (sL t)) (min n C)
      rw [Nat.sub_add_cancel hc, ← rep_add, Nat.add_sub_cancel' hn] at this
      exact this
    · exact stepGen_ok f _ sr h
  · rename_i out C c k t
    split at h
    · rename_i hj
      cases h
      have hk : min k (C / (c + 1)) ≤ k := Nat.min_le_left _ _
      have hC : min k (C / (c + 1)) * (c + 1) ≤ C :=
        Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) (Nat.div_mul_le_self C (c + 1))
      have := eat_digits c (C - min k (C / (c + 1)) * (c + 1))
        (pushZX (List.replicate (k - min k (C / (c + 1))) c) (sL t)) (min k (C / (c + 1))) (ex out)
      rw [Nat.sub_add_cancel hC, ← pushZX_append, ← repl_add, Nat.sub_add_cancel hk] at this
      show Reach (negCfg (ex out) C (dng (pushZX (List.replicate k c) (sL t))))
        (negCfg (ex (consRL (3 * c + 2) (min k (C / (c + 1))) out)) _ _)
      rw [ex_consRL]
      exact this
    · exact stepGen_ok f _ sr h
  · exact stepGen_ok f _ sr h

def run : Nat → RS → Option (List (Nat × Nat))
  | 0, _ => none
  | f + 1, st => match stepSt (f + 1) st with
    | some (.next st') => run f st'
    | some (.done ks) => some ks
    | none => none

theorem run_ok : ∀ (f : Nat) (st : RS) (ks : List (Nat × Nat)), run f st = some ks → Reach st.cfg (visit (ex ks))
  | 0, _, _, h => by cases h
  | f + 1, st, ks, h => by
    unfold run at h
    split at h
    · rename_i st' hs
      exact (stepSt_ok _ st _ hs).trans (run_ok f st' ks h)
    · rename_i ks' hs
      cases h
      exact stepSt_ok _ st _ hs
    · cases h

/-- The reset from the trigger visit `[1, b₁+2, …, bₙ+2, b+2, 1]` (bs as runs). -/
def resetMap (f : Nat) (bs : List (Nat × Nat)) (b : Nat) : Option (List (Nat × Nat)) :=
  run f ⟨.neg, [], 2 * b + 3, pushToks bs [.z]⟩

/-- **The reset map is sound**: whatever `resetMap` answers, the machine does. -/
theorem resetMap_sound (f : Nat) (bs : List (Nat × Nat)) (b : Nat) (ks : List (Nat × Nat))
    (h : resetMap f bs b = some ks) :
    Reach (visit ((ex bs ++ [b]).map (· + 1) ++ [0])) (visit (ex ks)) := by
  have h1 := reset_start (ex bs) b
  have h2 := run_ok f _ ks h
  refine h1.trans ?_
  have h3 : Reach (negCfg [] (2 * b + 3) (dng (sL (pushToks bs [.z])))) (visit (ex ks)) := h2
  rw [sL_pushToks] at h3
  exact h3

end H140963
