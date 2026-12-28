import TM.CarryRun

/-!
# A checked run on blocks of 12 cells in one flat array

The tape is an array of blocks of 12 cells, changed in place. The head stands at an edge of a block and moves into it; the machine runs inside
this block alone until it leaves it, on either side. All moves are looked up in one table of 6 * 2 * 4096 entries of 32 bits (`Tab.make`),
checked once by `ok`: each entry is the result of a run of the machine inside its block (`lrun` of `TM/MacroRun.lean`).

Unlike `TM/CarryRun.lean` it takes no block along and does not cross equal blocks in one move, so a tape of long equal stretches is slow.
On an irregular tape it is about 20 times faster: 10^8 moves, 10^9 or more steps of the machine, a second (compiled).

`far_ok`: if the run accounts for `N` steps, the machine makes `N` steps from blank tape without halting. A missing entry or the
end of the array stops the run; both can only make the check fail.
-/

namespace TM.FlatRun

open TM TM.MR TM.CarryRun

variable (δ : Fin 6 → Bool → Option (Bool × Dir × Fin 6))

/-! ## The table

A node is `2 q + s`: state `q`, moving into the next block on the right (`s = 0`) or on the left (`s = 1`). The entry of node `d` and
block `b` is at `4096 d + b`. It is `65536 n + 16 b' + d'`: after `n` steps the head leaves the block, now `b'`, in node `d'`. `0` stands for
no entry. -/

/-- The state of a node. -/
def st (d : Nat) : Fin 6 := ⟨d / 2 % 6, Nat.mod_lt _ (by decide)⟩

/-- The run inside block `b` from node `d`. -/
def inside (d b : Nat) : Option (LR (Fin 6)) :=
  if d % 2 = 1 then
    match near 12 true b with
    | [] => none
    | a :: l => lrun δ 65535 0 l [a] (st d)
  else lrun δ 65535 0 [] (near 12 false b) (st d)

/-- What an entry claims about the run inside the block. -/
def fits (e : UInt32) : LR (Fin 6) → Bool
  | .exR n l q => decide ((e &&& 15).toNat % 2 = 0) && decide (st (e &&& 15).toNat = q) && decide ((e >>> 16).toNat = n) &&
      decide (near 12 true (e >>> 4 &&& 4095).toNat = l)
  | .exL n r q => decide ((e &&& 15).toNat % 2 = 1) && decide (st (e &&& 15).toNat = q) && decide ((e >>> 16).toNat = n) &&
      decide (near 12 false (e >>> 4 &&& 4095).toNat = r)
  | .halt => false

/-- Every entry is right. -/
def ok (T : Array UInt32) : Bool :=
  DfaPair.allBelow (fun i => T.getD i 0 == 0 || match inside δ (i / 4096) (i % 4096) with
    | some r => fits (T.getD i 0) r
    | none => false) T.size

/-- The table. Nothing is proved about it: `ok` checks it. -/
def make : Array UInt32 :=
  (List.range (12 * 4096)).foldl (fun T i => T.push (match inside δ (i / 4096) (i % 4096) with
    | some (.exR n l q) => (n <<< 16 ||| num l.reverse <<< 4 ||| 2 * q.val).toUInt32
    | some (.exL n r q) => (n <<< 16 ||| num r <<< 4 ||| (2 * q.val + 1)).toUInt32
    | _ => 0)) #[]

/-! ## The run -/

/-- Moves until `N` steps are reached, at most as many as the third number: the table, `N`, the tape, the place of the head's next block, the node, the steps so far. -/
def go (T : Array UInt32) (N : Nat) : Nat → Array UInt32 → Nat → UInt32 → Nat → Nat
  | 0, _, _, _, n => n
  | f + 1, t, p, d, n =>
    if N ≤ n then n else
    if hp : p < t.size then
      let i := (d <<< 12 ||| t[p]).toNat
      if hi : i < T.size then
        let e := T[i]
        if e = 0 then n else
        let t := t.set p (e >>> 4 &&& 4095)
        let d := e &&& 15
        let n := n + (e >>> 16).toNat
        if d &&& 1 = 0 then go T N f t (p + 1) d n else
        if p = 0 then n else go T N f t (p - 1) d n
      else n
    else n

/-- Do at most `moves` moves from blank tape account for `N` steps? -/
def goTo (T : Array UInt32) (N : Nat) (size moves : Nat) : Bool :=
  decide (N ≤ go T N moves (Array.replicate size 0) (size / 2) 0 0)

/-- The whole check: an array of `size` blocks, `moves` moves. -/
def far (size moves N : Nat) : Bool := let T := make δ; ok δ T && goTo T N size moves

/-! ## Soundness -/

variable {δ}

/-- The cells left of block `p`. -/
def Lt (t : List UInt32) (p : Nat) : Tape := app ((t.take p).reverse.flatMap fun b => near 12 true b.toNat) blank

/-- The cells from block `p` on. -/
def Rt (t : List UInt32) (p : Nat) : Tape := app ((t.drop p).flatMap fun b => near 12 false b.toNat) blank

/-- The configuration: node `d` about to enter block `p`. -/
def cfg (t : List UInt32) (p d : Nat) : Cfg (Fin 6) :=
  if d % 2 = 1 then lcfg (Lt t (p + 1)) (Rt t (p + 1)) (st d) else ⟨Lt t p, Rt t p, st d⟩

theorem Rt_at {t : List UInt32} {p : Nat} (h : p < t.length) : Rt t p = app (near 12 false t[p].toNat) (Rt t (p + 1)) := by
  unfold Rt; rw [List.drop_eq_getElem_cons h, List.flatMap_cons, app_app]

theorem Lt_at {t : List UInt32} {p : Nat} (h : p < t.length) : Lt t (p + 1) = app (near 12 true t[p].toNat) (Lt t p) := by
  unfold Lt; rw [List.take_succ_eq_append_getElem h, List.reverse_append, List.reverse_singleton, List.singleton_append, List.flatMap_cons, app_app]

theorem Rt_set (t : List UInt32) (p : Nat) (v : UInt32) : Rt (t.set p v) (p + 1) = Rt t (p + 1) := by
  unfold Rt; rw [List.drop_set_of_lt (by omega)]

theorem Lt_set (t : List UInt32) (p : Nat) (v : UInt32) : Lt (t.set p v) p = Lt t p := by
  unfold Lt; rw [List.take_set_of_le (by omega)]

/-- One entry is a run of the machine, for all tapes on both sides. -/
theorem entry_sound {d b : Nat} {e : UInt32} {r : LR (Fin 6)} (h : inside δ d b = some r) (hf : fits e r = true) (L R : Tape) :
    steps δ (e >>> 16).toNat (if d % 2 = 1 then lcfg (app (near 12 true b) L) R (st d) else ⟨L, app (near 12 false b) R, st d⟩) =
      some (if (e &&& 15).toNat % 2 = 1 then lcfg L (app (near 12 false (e >>> 4 &&& 4095).toNat) R) (st (e &&& 15).toNat)
        else ⟨app (near 12 true (e >>> 4 &&& 4095).toNat) L, R, st (e &&& 15).toNat⟩) := by
  have start : ∃ l₀ r₀, lrun δ 65535 0 l₀ r₀ (st d) = some r ∧
      (if d % 2 = 1 then lcfg (app (near 12 true b) L) R (st d) else (⟨L, app (near 12 false b) R, st d⟩ : Cfg (Fin 6))) =
        ⟨app l₀ L, app r₀ R, st d⟩ := by
    unfold inside at h
    split at h
    · rename_i hd
      split at h
      · cases h
      · rename_i a l e
        exact ⟨l, [a], h, by rw [ite_eq_left hd, e]; rfl⟩
    · rename_i hd
      exact ⟨[], _, h, by rw [ite_eq_right hd]; rfl⟩
  obtain ⟨l₀, r₀, hr, hc⟩ := start
  have key := lrun_sound δ _ _ _ _ _ _ hr
  rw [hc]
  cases r with
  | halt => cases hf
  | exR n l q =>
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hf
    rw [ite_eq_right (by omega), h2, h3, h4]; exact key L R
  | exL n r q =>
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hf
    rw [ite_eq_left h1, h2, h3, h4]; exact key L R

/-- Where the entry stands: the node and the block can be read off the index, because a block has 12 bits. -/
theorem index {d b : UInt32} (hd : d.toNat < 16) (hb : b.toNat < 4096) :
    (d <<< 12 ||| b).toNat / 4096 = d.toNat ∧ (d <<< 12 ||| b).toNat % 4096 = b.toNat := by
  have h : (d <<< 12 ||| b).toNat = d.toNat * 4096 + b.toNat := by
    rw [UInt32.toNat_or, UInt32.toNat_shiftLeft]
    have : d.toNat <<< (UInt32.toNat 12 % 32) % 2 ^ 32 = d.toNat <<< 12 := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by show d.toNat * 4096 < _; omega)
    rw [this, ← Nat.shiftLeft_add_eq_or_of_lt (show b.toNat < 2 ^ 12 from hb), Nat.shiftLeft_eq]
  rw [h]; omega

theorem go_sound {T : Array UInt32} {N : Nat} (hT : ok δ T = true) {c₀ : Cfg (Fin 6)} :
    ∀ (f : Nat) (t : Array UInt32) (p : Nat) (d : UInt32) (n : Nat), (∀ b ∈ t.toList, b.toNat < 4096) → d.toNat < 16 →
      steps δ n c₀ = some (cfg t.toList p d.toNat) → ∃ c, steps δ (go T N f t p d n) c₀ = some c
  | 0, _, _, _, _, _, _, h => ⟨_, h⟩
  | f + 1, t, p, d, n, hb, hd, h => by
    unfold go
    split
    · exact ⟨_, h⟩
    split
    · rename_i hp
      simp only
      split
      · rename_i hi
        split
        · exact ⟨_, h⟩
        · rename_i he
          have hp' : p < t.toList.length := hp
          have hbp : t[p].toNat < 4096 := hb _ (Array.getElem_mem_toList hp)
          have hx := index hd hbp
          have hk := DfaPair.allBelow_spec hT _ hi
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some, Bool.or_eq_true, beq_iff_eq, he, false_or] at hk
          rw [hx.1, hx.2] at hk
          split at hk
          case h_2 => cases hk
          rename_i r hr
          have key := entry_sound hr hk (Lt t.toList p) (Rt t.toList (p + 1))
          have hcfg : (if d.toNat % 2 = 1 then lcfg (app (near 12 true t[p].toNat) (Lt t.toList p)) (Rt t.toList (p + 1)) (st d.toNat)
              else ⟨Lt t.toList p, app (near 12 false t[p].toNat) (Rt t.toList (p + 1)), st d.toNat⟩) = cfg t.toList p d.toNat := by
            unfold cfg
            rw [Lt_at hp', Rt_at hp']; rfl
          rw [hcfg] at key
          have hn := steps_seq δ h key
          generalize T[(d <<< 12 ||| t[p]).toNat] = e at *
          have hv : (e >>> 4 &&& 4095).toNat < 4096 := by
            rw [UInt32.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
          have hd' : (e &&& 15).toNat < 16 := by
            rw [UInt32.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
          have hb' : ∀ b ∈ (t.set p (e >>> 4 &&& 4095)).toList, b.toNat < 4096 := by
            intro b hm
            rw [Array.toList_set] at hm
            rcases List.mem_or_eq_of_mem_set hm with hm | rfl
            · exact hb b hm
            · exact hv
          have par : (e &&& 15) &&& 1 = 0 ↔ (e &&& 15).toNat % 2 = 0 := by
            rw [← UInt32.toNat_inj, UInt32.toNat_and]
            show (e &&& 15).toNat &&& 1 = 0 ↔ _
            rw [Nat.and_one_is_mod]
          have hl : (t.toList.set p (e >>> 4 &&& 4095)).length = t.toList.length := List.length_set
          split
          · rename_i h0
            refine go_sound hT f _ _ _ _ hb' hd' ?_
            rw [hn, Array.toList_set]; unfold cfg
            have h0 := par.1 h0
            rw [ite_eq_right (by omega), ite_eq_right (by omega), Lt_at (by omega), Rt_set, Lt_set, List.getElem_set_self]
          · rename_i h0
            have h1 : (e &&& 15).toNat % 2 = 1 := by have := mt par.2 h0; omega
            split
            · exact ⟨_, hn⟩
            · rename_i hp0
              refine go_sound hT f _ _ _ _ hb' hd' ?_
              rw [hn, Array.toList_set]; unfold cfg
              rw [ite_eq_left h1, ite_eq_left h1, show p - 1 + 1 = p by omega, Lt_set, Rt_at (p := p) (by rw [hl]; exact hp'), Rt_set, List.getElem_set_self]
      · exact ⟨_, h⟩
    · exact ⟨_, h⟩

theorem near_zeros (left : Bool) : ∀ n, ((List.replicate n (0 : UInt32)).flatMap fun b => near 12 left b.toNat) = List.replicate (12 * n) false
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, List.flatMap_cons, near_zeros left n, show 12 * (n + 1) = 12 + 12 * n by omega, ← List.replicate_append_replicate]
    congr 1; cases left <;> decide

theorem zeros (n : Nat) : app (List.replicate n false) blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, app_cons, ih]; funext i; cases i <;> rfl

/-- **If the check passes, the machine makes `N` steps from blank tape without halting.** -/
theorem far_ok {size moves N : Nat} (h : far δ size moves N = true) : ∃ c, steps δ N (blankCfg 0) = some c := by
  simp only [far, goTo, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨c, hc⟩ := go_sound h.1 (c₀ := blankCfg 0) moves (Array.replicate size 0) (size / 2) 0 0
    (by intro b hb; rw [Array.toList_replicate] at hb; rw [List.eq_of_mem_replicate hb]; decide) (by decide) (by
      show some _ = some _
      congr 1
      unfold cfg Lt Rt
      simp only [Array.toList_replicate, List.take_replicate, List.drop_replicate, List.reverse_replicate, near_zeros, zeros]
      rfl)
  exact enough h.2 hc

end TM.FlatRun
