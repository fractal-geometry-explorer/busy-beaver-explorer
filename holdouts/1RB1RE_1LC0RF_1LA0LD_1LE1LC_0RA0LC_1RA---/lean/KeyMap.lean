import Timers

/-! # The whole run as one map on timer states

Machine: 1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---.  `next` makes the ordinary counts up to the next event in one go
(`bulk`) and then the event (a fusion, a top merge or an overflow).  Every branch is proved (`next_sound`), so the machine
never halts from blank tape as soon as `next` never returns `none` from `sInit` (`not_halts_of_keymap`). -/

namespace Q175626
open H175626 TM

/-- Fusion T3 with everything above the digit 3: picks the case. -/
def fuse3E (s : St) (low : List Nat) (M : Nat) (rest : List Dg) : Option St :=
  match rest with
  | [] => fuseTop0E s low M
  | (d, K) :: rest0 =>
    if d = 3 then
      match span3 rest with
      | (U :: Us, (d', K') :: rest3) => fuse3aE s low M U Us d' K' rest3
      | (U :: Us, []) => fuseTop1E s low M U Us
      | _ => none
    else
      match span3 ((d + 1, K) :: rest0) with
      | (Vs, (e, J) :: rest') => fuse3bcE s low M d K Vs e J rest'
      | _ => none

theorem fuse3E_sound {s s' : St} {low : List Nat} {M : Nat} {rest : List Dg}
    (hs : s.ds = low.map (fun N => (3, N)) ++ (2, 2) :: (3, M) :: rest) (h : fuse3E s low M rest = some s') :
    Run 1 s.cs s'.cs := by
  unfold fuse3E at h
  split at h
  · exact fuseTop0E_sound (by simpa using hs) h
  · rename_i d K rest0
    split at h
    · rename_i hd
      subst hd
      have sp := span3_spec ((3, K) :: rest0)
      split at h
      · rename_i U Us d' K' rest3 heq
        rw [heq] at sp
        exact fuse3aE_sound (by rw [hs, ← sp]; simp) h
      · rename_i U Us heq
        rw [heq] at sp
        exact fuseTop1E_sound (by rw [hs, ← sp]; simp) h
      · cases h
    · rename_i hd
      have sp := span3_spec ((d + 1, K) :: rest0)
      split at h
      · rename_i Vs e J rest' heq
        rw [heq] at sp
        have hd3 : d < 3 := by
          simp only [fuse3bcE] at h; split at h
          · rename_i hc; exact hc.2.2.1
          · cases h
        exact fuse3bcE_sound hs sp.symm h
      · cases h

/-- The event at a sweep start where an ordinary count is not possible. -/
def event (s : St) : Option St :=
  match span3 s.ds with
  | (Ns, []) => overE s Ns
  | (Ns, [(d, N)]) => topE s Ns d N
  | (Ns, (d, N) :: (q, M) :: rest) =>
    if d = 2 ∧ N = 2 then
      if q = 0 then fuse0E s Ns M rest
      else if q = 1 then fuse1E s Ns M rest
      else if q = 2 then fuse2E s Ns M rest
      else if q = 3 then fuse3E s Ns M rest
      else none
    else none

theorem event_sound {s s' : St} (h : event s = some s') : Run 1 s.cs s'.cs := by
  have sp := span3_spec s.ds
  unfold event at h
  split at h
  · rename_i Ns heq
    rw [heq] at sp
    exact overE_sound (by rw [← sp]; simp) h
  · rename_i Ns d N heq
    rw [heq] at sp
    exact topE_sound sp.symm h
  · rename_i Ns d N q M rest heq
    rw [heq] at sp
    split at h
    · rename_i hdN
      obtain ⟨rfl, rfl⟩ := hdN
      split at h
      · subst_vars; exact fuse0E_sound sp.symm h
      split at h
      · subst_vars; exact fuse1E_sound sp.symm h
      split at h
      · subst_vars; exact fuse2E_sound sp.symm h
      split at h
      · subst_vars; exact fuse3E_sound sp.symm h
      · cases h
    · cases h

/-- The value of the counter. -/
def val : List Dg → Nat
  | [] => 0
  | (d, _) :: r => d + 4 * val r

/-- Candidates for the next event, digit by digit (`q = 4^i`): the counter value at whose sweep start block `i` would run
out (digit `i` reaches 3 with timer 2, or 1 with timer 1); the minimum is kept in `m`. -/
def tAux (V top : Nat) : List Dg → Nat → Nat → Nat
  | [], _, m => m
  | (_, N) :: r, q, m =>
    let hi := V / (4 * q)
    let v := if 2 ≤ N then (hi + (N - 2)) * (4 * q) + 3 * q - 1 else hi * (4 * q) + q - 1
    tAux V top r (4 * q) (if v < top ∨ (v = top ∧ r = []) then min m v else m)

/-- The number of ordinary counts before the next event: the first run-out or the overflow.  Any value is sound: a wrong
one only makes `next` return `none`. -/
def tNext (ds : List Dg) : Nat :=
  tAux (val ds) (4 ^ ds.length - 1) ds 1 (4 ^ ds.length - 1) - val ds

/-- One step of the map: the counts up to the next event, then the event. -/
def next (s : St) : Option St :=
  match bulk s.ds (tNext s.ds) with
  | some ds' => event ⟨s.p + tNext s.ds, ds', s.e⟩
  | none => none

theorem bulk_run {s : St} {t : Nat} {ds' : List Dg} (h : bulk s.ds t = some ds') :
    Run 0 s.cs (⟨s.p + t, ds', s.e⟩ : St).cs := by
  have r := (bulk_sound _ _ _ h).run s.p (endW s.e)
  simp only [St.cs, List.cons_append] at r ⊢
  rw [show s.p + t + 2 = s.p + 2 + t by omega]
  exact r.le (Nat.zero_le _)

theorem next_sound {s s' : St} (h : next s = some s') : Run 1 s.cs s'.cs := by
  unfold next at h
  split at h
  · rename_i ds' hb
    have := (bulk_run hb).trans (event_sound h)
    simpa using this
  · cases h

def iterS : Nat → St → Option St
  | 0, s => some s
  | k + 1, s =>
    match next s with
    | some s' => iterS k s'
    | none => none

theorem iterS_sound : ∀ (k : Nat) (s s' : St), iterS k s = some s' → Run k s.cs s'.cs
  | 0, s, s', h => by simp only [iterS, Option.some.injEq] at h; subst h; exact Run.refl _
  | k + 1, s, s', h => by
    simp only [iterS] at h
    split at h
    · rename_i s1 h1
      have := (next_sound h1).trans (iterS_sound k s1 s' h)
      simpa [Nat.add_comm] using this
    · cases h

/-- The state at step 178: lead 2, one digit 1 with timer 5, end word `01`. -/
def sInit : St := ⟨0, [(1, 5)], 0⟩

theorem start_s0 : ∃ n, steps n init = some (tape sInit.cs) := by
  obtain ⟨n, _, g⟩ := g_L 3 [([false, true], 0)]
  refine ⟨176 + n, ?_⟩
  refine steps_seq trans start ?_
  simpa [sInit, St.cs, dgp, dg, sep, off, endW, c0] using g

/-- **The machine never halts from blank tape if the timer map never gets stuck.** -/
theorem not_halts_of_keymap (h : ∀ k, iterS k sInit ≠ none) : ¬ HaltsFromBlank := by
  obtain ⟨n0, h0⟩ := start_s0
  apply not_halts_of_forall
  apply forall_of_unbounded trans (fun n => ∃ c, steps n init = some c)
  · intro n
    cases e : iterS n sInit with
    | none => exact absurd e (h n)
    | some s =>
      obtain ⟨m, hm, hs⟩ := iterS_sound n sInit s e
      exact ⟨n0 + m, by omega, _, steps_seq trans h0 hs⟩
  · intro m hm; exact hm

/-- The map runs (compiled evaluation): its first 1,677 events, the run up to about 10^300 steps, where `py/keymap.py`
matches the simulator `py/accel2.py` at every event. -/
theorem keymap_runs : (iterS 1677 sInit).isSome := by native_decide

end Q175626
