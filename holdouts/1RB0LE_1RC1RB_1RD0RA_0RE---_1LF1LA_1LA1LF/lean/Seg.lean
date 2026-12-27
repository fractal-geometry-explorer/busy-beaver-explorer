import Retile

/-!
# A segment of the run

Eighth piece of the certificate (`CERT_PLAN.md`).  `runSeg` alternates a normalisation (which letters are unpacked;
a policy, not trusted, built from the operations of `Retile.lean`) with `blockN`, until `N` list steps are done.
`segRun_sound`: if `segRun P N H H2 ps = some ps'` then `arun N (absP ps)` is `absP ps'` up to the normal form of a
crossing state, whatever the parameters `P` and the hints `H`, `H2` are.
-/

namespace H58953

structure Par where
  muT : Nat
  loX : Nat
  hiX : Nat
  sLo : Nat
  sChunk : Nat
  blkSteps : Nat
  blkSweeps : Nat
  mu0 : Nat
  D : Nat
  per : Nat
  rnd : Nat

/-- The number of leading pairs `a x` of a list. -/
def ilRun : Nat → List Bool → Nat
  | acc, false :: _ :: l => ilRun (acc + 1) l
  | acc, _ => acc

def normFar (P : Par) (ps : PS) : PS :=
  if cross ps.st then
    if (far ps.st).length < P.loX then fromBulk (min ps.m ((P.hiX - (far ps.st).length) / 2)) ps
    else if P.hiX + P.loX < (far ps.st).length then
      toBulk (min (ilRun 0 (far ps.st).reverse) (((far ps.st).length - P.hiX) / 2)) ps
    else ps
  else if 2 * P.muT < (far ps.st).length then
    toBulk (min (ilRun 0 (far ps.st).reverse) (((far ps.st).length - P.muT) / 2)) ps
  else ps

theorem normFar_abs (P : Par) (ps : PS) : absP (normFar P ps) = absP ps := by
  unfold normFar
  split
  · split
    · exact fromBulk_abs _ _
    · split
      · exact toBulk_abs _ _
      · rfl
  · split
    · exact toBulk_abs _ _
    · rfl

def normS (P : Par) (ps : PS) : PS :=
  if (sOf ps.st).length < P.sLo then refillS (min ps.k P.sChunk) ps
  else if P.sLo + 2 * P.sChunk < (sOf ps.st).length then stashS ((sOf ps.st).length - (P.sLo + P.sChunk)) ps
  else ps

theorem normS_abs (P : Par) (ps : PS) : absP (normS P ps) = absP ps := by
  unfold normS
  split
  · exact refillS_abs _ _
  · split
    · exact stashS_abs _ _
    · rfl

/-- After a block that made no step: unpack more. -/
def force (P : Par) (ps : PS) : PS :=
  refillS (min ps.k P.sChunk) (fromBulk (min ps.m P.loX) ps)

theorem force_abs (P : Par) (ps : PS) : absP (force P ps) = absP ps := by
  unfold force
  rw [refillS_abs, fromBulk_abs]

/-- The packing used at segment boundaries: the whole frozen word packed, the bulk as long as it can be with
`mu0` letters left in the window. -/
def canon (P : Par) (ps : PS) : PS :=
  let ps1 := fromBulk (min (stashS (sOf ps.st).length ps).m P.mu0) (stashS (sOf ps.st).length ps)
  toBulk (min (ilRun 0 (far ps1.st).reverse) (((far ps1.st).length - P.mu0) / 2)) ps1

theorem canon_abs (P : Par) (ps : PS) : absP (canon P ps) = absP ps := by
  unfold canon
  simp only [toBulk_abs, fromBulk_abs, stashS_abs]

/-! ## The normal form of a crossing state

`coreO N (false :: O) = coreO (N ++ [false]) O` by definition, and `c/jump.cpp` stores crossing states with the
leading `a` letters of `O` moved to `N`.  `nfA` does the same; `astep` does not see the difference. -/

def nfO : List Bool → List Bool → List Bool × List Bool
  | N, false :: O => nfO (N ++ [false]) O
  | N, O => (N, O)

def nfA : AS → AS
  | .T2 N O p s r => .T2 (nfO N O).1 (nfO N O).2 p s r
  | .EO N (some O) p => .EO (nfO N O).1 (some (nfO N O).2) p
  | a => a

theorem coreO_nf (O : List Bool) : ∀ (N : List Bool) (p : Bool) (t : List Bool) (r : Bool),
    coreO (nfO N O).1 (nfO N O).2 p t r = coreO N O p t r := by
  induction O with
  | nil => intro N p t r; rfl
  | cons a O ih =>
    intro N p t r
    cases a with
    | false => exact ih (N ++ [false]) p t r
    | true => rfl

theorem astep_nf (a : AS) : astep (nfA a) = astep a := by
  cases a with
  | T w p s r => rfl
  | T2 N O p s r => exact coreO_nf O N p (true :: s) r
  | EO W Z p =>
    cases Z with
    | none => rfl
    | some O => exact coreO_nf O W p [] false

theorem arun_nf (n : Nat) (a : AS) : arun (n + 1) (nfA a) = arun (n + 1) a := by
  rw [arun_front, arun_front, astep_nf]

theorem nfO_idem (O : List Bool) : ∀ N, nfO (nfO N O).1 (nfO N O).2 = nfO N O := by
  induction O with
  | nil => intro N; rfl
  | cons a O ih =>
    intro N
    cases a with
    | false => exact ih (N ++ [false])
    | true => rfl

theorem nfA_idem (a : AS) : nfA (nfA a) = nfA a := by
  cases a with
  | T w p s r => rfl
  | T2 N O p s r => show AS.T2 _ _ p s r = AS.T2 _ _ p s r; rw [nfO_idem]
  | EO W Z p =>
    cases Z with
    | none => rfl
    | some O => show AS.EO _ (some _) p = AS.EO _ (some _) p; rw [nfO_idem]

theorem nfO_app (O : List Bool) : ∀ (N B : List Bool), O.any id = true →
    nfO N (O ++ B) = ((nfO N O).1, (nfO N O).2 ++ B) := by
  induction O with
  | nil => intro N B h; simp at h
  | cons a O ih =>
    intro N B h
    cases a with
    | false => exact ih (N ++ [false]) B (by simpa using h)
    | true => rfl

def nfP (ps : PS) : PS :=
  if (cross ps.st && (far ps.st).any id) = true then { ps with st := nfA ps.st } else ps

theorem nfP_rel (ps : PS) : nfA (absP (nfP ps)) = nfA (absP ps) := by
  unfold nfP
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, ha⟩ := h
    rcases ps with ⟨st, m, u, k, sN⟩
    cases st with
    | T w p s r => simp [cross] at hc
    | T2 N O p s r =>
      have ha' : O.any id = true := ha
      have e : absP ⟨nfA (.T2 N O p s r), m, u, k, sN⟩ = nfA (absP ⟨.T2 N O p s r, m, u, k, sN⟩) := by
        show AS.T2 (nfO N O).1 ((nfO N O).2 ++ _) p _ r = AS.T2 (nfO N (O ++ _)).1 (nfO N (O ++ _)).2 p _ r
        rw [nfO_app O N _ ha']
      show nfA (absP ⟨nfA (.T2 N O p s r), m, u, k, sN⟩) = _
      rw [e, nfA_idem]
    | EO W Z p =>
      cases Z with
      | none => simp [cross] at hc
      | some O =>
        have ha' : O.any id = true := ha
        have e : absP ⟨nfA (.EO W (some O) p), m, u, k, sN⟩ = nfA (absP ⟨.EO W (some O) p, m, u, k, sN⟩) := by
          show AS.EO (nfO W O).1 (some ((nfO W O).2 ++ _)) p = AS.EO (nfO W (O ++ _)).1 (some (nfO W (O ++ _)).2) p
          rw [nfO_app O W _ ha']
        show nfA (absP ⟨nfA (.EO W (some O) p), m, u, k, sN⟩) = _
        rw [e, nfA_idem]
  · rfl

/-! ## The driver -/

def norm3 (P : Par) (ps : PS3) : PS3 := setLow ps (normS P (normFar P (low ps)))
def force3 (P : Par) (ps : PS3) : PS3 := setLow ps (force P (low ps))

theorem norm3_abs (P : Par) (ps : PS3) : abs3 (norm3 P ps) = abs3 ps :=
  lift_abs ps _ (by rw [normS_abs, normFar_abs])
theorem force3_abs (P : Par) (ps : PS3) : abs3 (force3 P ps) = abs3 ps :=
  lift_abs ps _ (force_abs P _)

/-- At the list steps that are multiples of `P.per`: take the far part through the sweeps put off, then put the cut
between the far and the middle part `P.D` pairs from the near end of the far list, rounded down to `P.rnd`.  The
length used is that of the far list, plus the near part in a crossing: it does not depend on the packing or on the
normal form, so that another program can find the same cut. -/
def cut0 (P : Par) (q : PS3) : Nat :=
  (((far q.st).length + 2 * (q.m0 + q.m1) + (if cross q.st then (nearN q.st).length else 0)) / 2 - P.D) / P.rnd * P.rnd

def sched3 (P : Par) (ps : PS3) : Option PS3 :=
  match flush3 ps with
  | none => none
  | some q => some (if cut0 P q ≤ q.m0 then farToMid (q.m0 - cut0 P q) q else midToFar (cut0 P q - q.m0) q)

theorem sched3_sound (P : Par) (ps ps' : PS3) (h : sched3 P ps = some ps') : Good ps ∧ abs3 ps' = abs3 ps := by
  simp only [sched3] at h
  split at h
  · simp at h
  · rename_i q hq
    obtain ⟨hg, ha, _, _⟩ := flush3_sound ps q hq
    simp only [Option.some.injEq] at h
    refine ⟨hg, ?_⟩
    rw [← h, ← ha]
    split
    · exact farToMid_abs _ _
    · exact midToFar_abs _ _

def runSeg3 (P : Par) (N H H2 : Nat) : Nat → Nat → PS3 → Nat → Bool → Option (PS3 × Nat)
  | 0, done, ps, _, _ => some (ps, done)
  | f + 1, done, ps, stall, sch =>
    if N ≤ done then some (ps, done) else
      if done % P.per = 0 ∧ sch = false then
        match sched3 P ps with
        | none => none
        | some q => runSeg3 P N H H2 f done q stall true
      else
        match block3 (min (N - done) (min P.blkSteps (P.per - done % P.per))) P.blkSweeps (norm3 P ps)
            ((bitsL (min (N - done) (min P.blkSteps (P.per - done % P.per)))
                ((H >>> done) % 2 ^ (min (N - done) (min P.blkSteps (P.per - done % P.per))))).zip
              (bitsL (min (N - done) (min P.blkSteps (P.per - done % P.per)))
                ((H2 >>> done) % 2 ^ (min (N - done) (min P.blkSteps (P.per - done % P.per)))))) with
        | none => none
        | some r =>
          if r.2 = 0 then (if 40 < stall then none else runSeg3 P N H H2 f done (force3 P r.1) (stall + 1) sch)
          else runSeg3 P N H H2 f (done + r.2) r.1 0 false

theorem runSeg3_sound (P : Par) (N H H2 : Nat) :
    ∀ (f done : Nat) (ps : PS3) (stall : Nat) (sch : Bool) (ps' : PS3) (tot : Nat),
    runSeg3 P N H H2 f done ps stall sch = some (ps', tot) → Good ps' →
    Good ps ∧ ∃ d, tot = done + d ∧ arun d (abs3 ps) = some (abs3 ps') := by
  intro f
  induction f with
  | zero =>
    intro done ps stall sch ps' tot h hg
    simp only [runSeg3, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    exact ⟨hg, 0, by omega, rfl⟩
  | succ f ih =>
    intro done ps stall sch ps' tot h hg
    simp only [runSeg3] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1
      exact ⟨hg, 0, by omega, rfl⟩
    · split at h
      · split at h
        · simp at h
        · rename_i q hq
          obtain ⟨hgp, ha⟩ := sched3_sound P ps q hq
          obtain ⟨_, d, hd, hrun⟩ := ih _ _ _ _ _ _ h hg
          rw [ha] at hrun
          exact ⟨hgp, d, hd, hrun⟩
      · split at h
        · simp at h
        · rename_i r hr
          split at h
          · rename_i h0
            split at h
            · simp at h
            · obtain ⟨hg1, d, hd, hrun⟩ := ih _ _ _ _ _ _ h hg
              have hg1' : Good r.1 := hg1
              obtain ⟨hg0, hb⟩ := block3_sound _ _ _ r.1 _ r.2 hr hg1'
              rw [norm3_abs] at hb
              rw [force3_abs] at hrun
              rw [h0] at hb
              have e : abs3 ps = abs3 r.1 := Option.some.inj hb
              exact ⟨hg0, d, hd, by rw [e]; exact hrun⟩
          · obtain ⟨hg1, d, hd, hrun⟩ := ih _ _ _ _ _ _ h hg
            obtain ⟨hg0, hb⟩ := block3_sound _ _ _ r.1 _ r.2 hr hg1
            rw [norm3_abs] at hb
            refine ⟨hg0, r.2 + d, by omega, ?_⟩
            rw [arun_add, hb]
            exact hrun

/-- A segment: `N` list steps from the packed state `ps`, then the canonical packing, the normal form, and the
canonical packing again (the normal form moves letters from the window to the near part). -/
def segRun (P : Par) (N H H2 : Nat) (ps : PS) : Option PS :=
  match runSeg3 P N H H2 (3 * N + 100) 0 ⟨ps.st, ps.m, ps.u, [], [], 0, 0, ps.k, ps.sN⟩ 0 false with
  | none => none
  | some r =>
    if r.2 = N then
      match flush3 (setLow r.1 (canon P (low r.1))) with
      | none => none
      | some q =>
        if (midToFar q.m1 q).m1 = 0 then
          some (canon P (nfP ⟨(midToFar q.m1 q).st, (midToFar q.m1 q).m0, (midToFar q.m1 q).u0, (midToFar q.m1 q).k,
            (midToFar q.m1 q).sN⟩))
        else none
    else none

theorem abs3_of_PS (ps : PS) : abs3 ⟨ps.st, ps.m, ps.u, [], [], 0, 0, ps.k, ps.sN⟩ = absP ps := by
  show addS _ (addB (il (bitsL ps.m ps.u ++ [])).reverse ps.st) = _
  rw [List.append_nil]; rfl

theorem segRun_sound (P : Par) (N H H2 : Nat) (ps ps' : PS) (h : segRun P N H H2 ps = some ps') :
    ∃ X, arun N (absP ps) = some X ∧ nfA X = nfA (absP ps') := by
  simp only [segRun] at h
  split at h
  · simp at h
  · rename_i r hr
    split at h
    · rename_i hN
      split at h
      · simp at h
      · rename_i q hq
        split at h
        · rename_i hm1
          simp only [Option.some.injEq] at h
          obtain ⟨hgc, hac, hpc, hpp⟩ := flush3_sound _ q hq
          have hgr : Good r.1 := hgc
          obtain ⟨_, d, hd, hrun⟩ := runSeg3_sound P N H H2 _ _ _ _ _ r.1 r.2 hr hgr
          have hdN : d = N := by omega
          rw [abs3_of_PS, hdN] at hrun
          refine ⟨abs3 r.1, hrun, ?_⟩
          rw [← h, canon_abs, nfP_rel]
          have e1 : abs3 (setLow r.1 (canon P (low r.1))) = abs3 r.1 := lift_abs r.1 _ (canon_abs P _)
          have e2 := midToFar_abs q.m1 q
          have e3 : (midToFar q.m1 q).pc = [] := by rw [(midToFar_pc q.m1 q).1]; exact hpc
          have e4 : abs3 (midToFar q.m1 q) = absP ⟨(midToFar q.m1 q).st, (midToFar q.m1 q).m0,
              (midToFar q.m1 q).u0, (midToFar q.m1 q).k, (midToFar q.m1 q).sN⟩ := by
            show addS _ (addB (il (rnL (midToFar q.m1 q).pc _ ++ bitsL (midToFar q.m1 q).m1 _)).reverse _) = _
            rw [e3, hm1]
            show addS _ (addB (il (bitsL _ _ ++ [])).reverse _) = _
            rw [List.append_nil]; rfl
          rw [← e4, e2, hac, e1]
        · simp at h
    · simp at h

/-- The start of the list run, packed. -/
def P0 : PS := { st := .EO [true, false, true, false, false, false] none true, m := 0, u := 0, k := 0, sN := 0 }

theorem absP_P0 : absP P0 = .EO [true, false, true, false, false, false] none true := rfl

end H58953
