import Block

/-!
# The packed state

Sixth piece of the certificate (`CERT_PLAN.md`).  The bulk and the tail of the frozen word are the bits of two big
numbers.  `blockN` is `wrun` followed by the bulk check; the retile operations move letters between the lists and
the numbers without changing the state they stand for.
-/

namespace H58953

structure PS where
  st : AS
  m : Nat
  u : Nat
  k : Nat
  sN : Nat
  deriving DecidableEq

/-- The list state a packed state stands for. -/
def absP (ps : PS) : AS := addS (bitsL ps.k ps.sN) (addB (il (bitsL ps.m ps.u)).reverse ps.st)

theorem rnL_append (a : List Bool) : ∀ (b U : List Bool), rnL (a ++ b) U = rnL b (rnL a U) := by
  induction a with
  | nil => intro b U; rfl
  | cons c a ih => intro b U; exact ih b (qs c U)

theorem parsL_append (a : List Bool) : ∀ (b U : List Bool), parsL (a ++ b) U = parsL a U ++ parsL b (rnL a U) := by
  induction a with
  | nil => intro b U; rfl
  | cons c a ih => intro b U; show par c U :: parsL (a ++ b) (qs c U) = _; rw [ih]; rfl

/-- `CsN` with the length carried along (the definition of `CsN` walks the list at every step). -/
def CsA : List Bool → Nat × Nat
  | [] => (0, 0)
  | c :: cs => ((c.toNat <<< (CsA cs).2) ^^^ ((CsA cs).1 ^^^ ((CsA cs).1 <<< 1)), (CsA cs).2 + 1)

theorem CsA_eq (cs : List Bool) : CsA cs = (CsN cs, cs.length) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show ((c.toNat <<< (CsA cs).2) ^^^ ((CsA cs).1 ^^^ ((CsA cs).1 <<< 1)), (CsA cs).2 + 1) = _
    rw [ih]; rfl

/-- The candidate (not trusted): `A (1+y)^e` with `e = 2^T - J`, which is `A / (1+y)^J` below `y^M` when
`2^T ≥ M`, because `(1+y)^(2^T) = 1 + y^(2^T)`. -/
def candA : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, M, Y => Y % 2 ^ M
  | f + 1, k, e, M, Y =>
    if e = 0 then Y % 2 ^ M
    else candA f (k + 1) (e / 2) M
      (if e % 2 = 1 then (if M ≤ 8 * 2 ^ k then (Y ^^^ (Y <<< 2 ^ k)) % 2 ^ M else Y ^^^ (Y <<< 2 ^ k)) else Y)
def candG (J M A : Nat) : Nat := candA 64 0 (2 ^ (Nat.log2 M + 1) - J) M A

/-- The bulk `(m, u)` through the sweeps `cs`: the new bulk and the parity each sweep carries out of it. -/
def bulkN (_f m u : Nat) (cs : List Bool) : Option (Nat × List Bool) :=
  if cs.length < 2 ^ 64 ∧
      DpN cs.length (candG cs.length (m + cs.length) (((u <<< cs.length) ^^^ (CsA cs).1) % 2 ^ (m + cs.length)))
        % 2 ^ (m + cs.length) = ((u <<< cs.length) ^^^ (CsA cs).1) % 2 ^ (m + cs.length) then
    some (candG cs.length (m + cs.length) (((u <<< cs.length) ^^^ (CsA cs).1) % 2 ^ (m + cs.length)),
      backA cs.length (candG cs.length (m + cs.length) (((u <<< cs.length) ^^^ (CsA cs).1) % 2 ^ (m + cs.length)) >>> m) [])
  else none

theorem bulkN_sound (f m u : Nat) (cs : List Bool) (u' : Nat) (ps : List Bool)
    (h : bulkN f m u cs = some (u', ps)) : rnL cs (bitsL m u) = bitsL m u' ∧ parsL cs (bitsL m u) = ps := by
  simp only [bulkN] at h
  split at h
  · rename_i hchk
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [CsA_eq] at hchk h1 h2
    have := bulk_blockG m u _ cs hchk.1 hchk.2
    rw [h1] at this h2
    rw [h2] at this
    exact this
  · simp at h

theorem addB_nil (st : AS) : addB [] st = st := by
  cases st with
  | EO W Z p => cases Z <;> simp [addB]
  | _ => simp [addB]

/-- The run while there is no bulk: `astep` itself, at most `n` steps. -/
def prun (kz : Bool) : Nat → AS → AS × Nat
  | 0, st => (st, 0)
  | n + 1, st =>
    match astep st with
    | none => (st, 0)
    | some st' =>
      if kz || (hasS st && !(sOf st').isEmpty) then ((prun kz n st').1, (prun kz n st').2 + 1)
      else (st, 0)

theorem prun_sound (kz : Bool) (S : List Bool) (hS : kz = true → S = []) :
    ∀ (n : Nat) (st sf : AS) (cnt : Nat), prun kz n st = (sf, cnt) →
    arun cnt (addS S st) = some (addS S sf) := by
  intro n
  induction n with
  | zero =>
    intro st sf cnt h
    simp only [prun, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h; subst h1; subst h2; rfl
  | succ n ih =>
    intro st sf cnt h
    simp only [prun] at h
    split at h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h; subst h1; subst h2; rfl
    · rename_i st' ha
      split at h
      · rename_i hcond
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have hr := ih st' (prun kz n st').1 (prun kz n st').2 rfl
        rw [← h2, arun_front, lift_S st st' S kz hS ha (cond_of kz st st' hcond), ← h1]
        exact hr
      · simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h; subst h1; subst h2; rfl

theorem length_parsL (cs : List Bool) : ∀ U, (parsL cs U).length = cs.length := by
  induction cs with
  | nil => intro U; rfl
  | cons c cs ih => intro U; simp only [parsL, List.length_cons, ih]

theorem rnL_app2 (cs : List Bool) : ∀ A B, rnL cs (A ++ B) = rnL cs A ++ rnL (parsL cs A) B := by
  induction cs with
  | nil => intro A B; rfl
  | cons c cs ih =>
    intro A B
    show rnL cs (qs c (A ++ B)) = rnL cs (qs c A) ++ rnL (parsL cs (qs c A)) (qs (par c A) B)
    rw [qs_append, ih]

theorem parsL_app2 (cs : List Bool) : ∀ A B, parsL cs (A ++ B) = parsL (parsL cs A) B := by
  induction cs with
  | nil => intro A B; rfl
  | cons c cs ih =>
    intro A B
    show par c (A ++ B) :: parsL cs (qs c (A ++ B)) = par (par c A) B :: parsL (parsL cs (qs c A)) (qs (par c A) B)
    rw [qs_append, ih, par_append]

theorem rnL_nil (cs : List Bool) : rnL cs [] = [] := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact ih

/-! ## Two levels

The bulk is cut once more: a far part `(m0, u0)`, whose sweeps are put off (`pc`, with the parities `pp` it is
claimed to give), and a middle part `(m1, u1)` that is kept up to date.  A block is then right if the claims are
(`Good`), and `flush3` decides the claims. -/

structure PS3 where
  st : AS
  m0 : Nat
  u0 : Nat
  pc : List Bool
  pp : List Bool
  m1 : Nat
  u1 : Nat
  k : Nat
  sN : Nat
  deriving DecidableEq

def far0 (ps : PS3) : List Bool := rnL ps.pc (bitsL ps.m0 ps.u0)
def abs3 (ps : PS3) : AS :=
  addS (bitsL ps.k ps.sN) (addB (il (far0 ps ++ bitsL ps.m1 ps.u1)).reverse ps.st)
def Good (ps : PS3) : Prop := parsL ps.pc (bitsL ps.m0 ps.u0) = ps.pp

def zipB : List Bool → List Bool → List Bool
  | c :: cs, h :: hs => bne c h :: zipB cs hs
  | _, _ => []

/-- A block: the truncated run, then the middle part through the same sweeps with the claimed parities of the far
part, then the parity checks. -/
def block3 (n ns : Nat) (ps : PS3) (hl : List (Bool × Bool)) : Option (PS3 × Nat) :=
  if ps.m0 = 0 ∧ ps.m1 = 0 then
    some ({ ps with st := (prun (ps.k == 0) n ps.st).1 }, (prun (ps.k == 0) n ps.st).2)
  else
    match wrun (ps.k == 0) n ns ps.st hl with
    | (sf, cs, pws, cnt, g2) =>
      match bulkN 64 ps.m1 ps.u1 (zipB cs g2) with
      | none => none
      | some b =>
        if b.2 = pws ∧ (zipB cs g2).length = cs.length ∧ ps.pc.length = ps.pp.length then
          some ({ ps with st := sf, u1 := b.1, pc := ps.pc ++ cs, pp := ps.pp ++ zipB cs g2 }, cnt)
        else none

theorem block3_sound (n ns : Nat) (ps ps' : PS3) (hl : List (Bool × Bool)) (cnt : Nat)
    (h : block3 n ns ps hl = some (ps', cnt)) (hg : Good ps') :
    Good ps ∧ arun cnt (abs3 ps) = some (abs3 ps') := by
  have hS : (ps.k == 0) = true → bitsL ps.k ps.sN = [] := by
    intro hk
    have : ps.k = 0 := by simpa using hk
    rw [this]; rfl
  simp only [block3] at h
  split at h
  · rename_i hm
    obtain ⟨hm0, hm1⟩ := hm
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have := prun_sound (ps.k == 0) (bitsL ps.k ps.sN) hS n ps.st _ _ rfl
    subst h1; subst h2
    refine ⟨hg, ?_⟩
    have e : far0 ps ++ bitsL ps.m1 ps.u1 = [] := by
      show rnL ps.pc (bitsL ps.m0 ps.u0) ++ bitsL ps.m1 ps.u1 = []
      rw [hm0, hm1]
      show rnL ps.pc [] ++ [] = []
      rw [rnL_nil]; rfl
    show arun _ (addS _ (addB (il (far0 ps ++ bitsL ps.m1 ps.u1)).reverse ps.st)) =
      some (addS _ (addB (il (far0 ps ++ bitsL ps.m1 ps.u1)).reverse _))
    rw [e]
    show arun _ (addS _ (addB [] ps.st)) = some (addS _ (addB [] _))
    rw [addB_nil, addB_nil]
    exact this
  · rcases hw : wrun (ps.k == 0) n ns ps.st hl with ⟨sf, cs, pws, c, g2⟩
    rw [hw] at h
    simp only at h
    split at h
    · simp at h
    · rename_i b hb
      split at h
      · rename_i hchk
        obtain ⟨hpar, hlen, hpl⟩ := hchk
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        subst h1; subst h2
        obtain ⟨g1, g2'⟩ := bulkN_sound 64 ps.m1 ps.u1 (zipB cs g2) b.1 b.2 hb
        -- the claims, split
        have hg' : parsL ps.pc (bitsL ps.m0 ps.u0) ++ parsL cs (far0 ps) = ps.pp ++ zipB cs g2 := by
          have : parsL (ps.pc ++ cs) (bitsL ps.m0 ps.u0) = ps.pp ++ zipB cs g2 := hg
          rw [parsL_append] at this
          exact this
        have hl1 : (parsL ps.pc (bitsL ps.m0 ps.u0)).length = ps.pp.length := by rw [length_parsL, hpl]
        obtain ⟨ha, hbb⟩ := List.append_inj hg' hl1
        refine ⟨ha, ?_⟩
        have hp : parsL cs (far0 ps ++ bitsL ps.m1 ps.u1) = pws := by
          rw [parsL_app2, hbb, g2', hpar]
        have := wrun_sound (ps.k == 0) (bitsL ps.k ps.sN) hS n ns ps.st hl sf cs pws c g2
          (far0 ps ++ bitsL ps.m1 ps.u1) hw hp
        rw [rnL_app2, hbb, g1] at this
        have e : rnL cs (far0 ps) = rnL (ps.pc ++ cs) (bitsL ps.m0 ps.u0) := by
          rw [rnL_append]; rfl
        rw [e] at this
        exact this
      · simp at h

/-- Take the far part through the sweeps that were put off, and check the claims. -/
def flush3 (ps : PS3) : Option PS3 :=
  match bulkN 64 ps.m0 ps.u0 ps.pc with
  | none => none
  | some b => if b.2 = ps.pp then some { ps with u0 := b.1, pc := [], pp := [] } else none

theorem flush3_sound (ps ps' : PS3) (h : flush3 ps = some ps') :
    Good ps ∧ abs3 ps' = abs3 ps ∧ ps'.pc = [] ∧ ps'.pp = [] := by
  simp only [flush3] at h
  split at h
  · simp at h
  · rename_i b hb
    split at h
    · rename_i hpp
      simp only [Option.some.injEq] at h
      obtain ⟨g1, g2⟩ := bulkN_sound 64 ps.m0 ps.u0 ps.pc b.1 b.2 hb
      subst h
      refine ⟨by show parsL ps.pc (bitsL ps.m0 ps.u0) = ps.pp; rw [g2, hpp], ?_, rfl, rfl⟩
      show addS _ (addB (il (rnL [] (bitsL ps.m0 b.1) ++ _)).reverse _) =
        addS _ (addB (il (rnL ps.pc (bitsL ps.m0 ps.u0) ++ _)).reverse _)
      rw [g1]; rfl
    · simp at h

end H58953
