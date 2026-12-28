import ZeroRun

/-!
# Few sizes of a block of zeros are dangerous

A fresh head block on a block of `s` zeros, with any word `w` on its left, follows the fixed run T of `ZeroRun.lean` as long as the zeros
last.  Here T is followed once more, now with a list of the places `c` (zeros used so far) where a rule needs 5 or 8 zeros at once: a
restart on the zeros, or a spawn (`event`).

* `Cover.few` (**few sizes are dangerous**): for every other size, up to the zeros T has used, the machine uses up all but one or two of the zeros without a halt and
  still has ones left in its head block (`Safe`), whatever the word on the left is.  Dangerous are only the 8 sizes after each place.
* `Cover.some_halt` (**and some of them halt**): for each place `c` the size `c + 2` halts, on every word that ends in a 1.

`small_halt`, `small_safe` (sizes up to 4,000) and `sizes_12` (up to `10^12`) are evaluated by the kernel, `sizes_40` and `sizes_10000` (`SizesLong.lean`) by compiled code.
-/

set_option autoImplicit false

namespace H10442

open TM

/-- The zeros used of the bottom. -/
def bottom : List B → Option Nat
  | [] => none
  | .H c :: _ => some c
  | _ :: L => bottom L

/-- The block of `s` zeros in front of `w` is used up without a halt: the machine comes to a state in which one or two of the zeros are left and the head
block has ones. -/
def Safe (s : Nat) (w : List Blk) : Prop := ∃ (L : List B) (q r c : Nat), bottom L = some c ∧ c < s ∧ s ≤ c + 2 ∧ 1 ≤ r ∧
  Run 0 (enc ⟨.Z s :: w, 1, 0⟩) (enc ⟨word s w L, q, r⟩)

theorem fit_of {s c : Nat} : ∀ {L : List B}, bottom L = some c → c < s → Fit s L
  | .H _ :: _, h, h' => by cases h; exact h'
  | .O :: L, h, h' => fit_of (L := L) h h'
  | .P _ :: L, h, h' => fit_of (L := L) h h'
  | .Z _ :: L, h, h' => fit_of (L := L) h h'

@[simp] theorem bottom_cP (n : Nat) (L : List B) : bottom (cP n L) = bottom L := by
  unfold cP
  split
  · rfl
  · split <;> rfl

@[simp] theorem bottom_cZ (n : Nat) (L : List B) : bottom (cZ n L) = bottom L := by
  unfold cZ
  split
  · rfl
  · split <;> rfl

theorem bottom_cO {L : List B} {c c' : Nat} (h : bottom L = some c) (h' : bottom (cO L) = some c') : c' = c ∨ c' = c + 1 := by
  unfold cO at h'
  split at h'
  · simp only [bottom, bottom_cZ] at h h'; rw [h] at h'; cases h'; exact .inl rfl
  · simp only [bottom] at h h'; cases h; cases h'; exact .inr rfl
  · simp only [bottom] at h'; rw [h] at h'; cases h'; exact .inl rfl

theorem bottom_takeZ {n : Nat} {L L' : List B} {c c' : Nat} (e : takeZ n L = some L') (h : bottom L = some c) (h' : bottom L' = some c') :
    c' = c ∨ c' = c + n ∧ ∃ T, L = .H c :: T := by
  unfold takeZ at e
  split at e
  · split at e <;> simp only [Option.some.injEq, reduceCtorEq] at e
    subst e
    simp only [bottom, bottom_cZ] at h h'; rw [h] at h'; cases h'; exact .inl rfl
  · simp only [Option.some.injEq] at e
    subst e
    simp only [bottom] at h h'; cases h; cases h'; exact .inr ⟨rfl, _, rfl⟩
  · cases e

/-- The place of a rule that needs 5 or 8 zeros of the bottom at once. -/
def event : Sit → Option Nat
  | ⟨.H c :: _, _, 0, _⟩ => some c
  | ⟨.P 1 :: .H c :: _, _, _ + 3, _⟩ => some c
  | _ => none

/-- How a rule uses the bottom. -/
theorem move_uses {x y : Sit} {c c' : Nat} (h : move x = some y) (hx : bottom x.L = some c) (hy : bottom y.L = some c') :
    c' = c ∨ (1 ≤ x.r ∧ c' ≤ c + 2) ∨ (event x = some c ∧ c' ≤ c + 8) ∨ ((∃ T, x.L = .H c :: T) ∧ c' = c + 2 * (x.r / 2)) := by
  unfold move at h
  split at h <;> (first
    | (cases h; simp only [bottom, bottom_cP, reduceCtorEq] at hx hy; done)
    | (cases h; simp only [bottom, bottom_cP] at hx hy; rw [hx] at hy; cases hy; exact .inl rfl)
    | skip)
  case h_1 L q t _ =>
    cases h
    simp only [bottom_cP] at hy
    rcases bottom_cO hx hy with h | h
    · exact .inl h
    · exact .inr (.inl ⟨Nat.le_refl _, by omega⟩)
  case h_5 L q t _ _ _ _ =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨L', e, rfl⟩ := h
    rcases bottom_takeZ e hx hy with h | ⟨h, T, rfl⟩
    · exact .inl h
    · cases hx; exact .inr (.inr (.inl ⟨rfl, by omega⟩))
  case h_7 d T q r t _ _ _ => cases h; cases hx; cases hy; exact .inr (.inr (.inr ⟨⟨_, rfl⟩, rfl⟩))
  case h_14 | h_18 =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨L', e, rfl⟩ := h
    simp only [bottom] at hx
    rcases bottom_takeZ e hx hy with h | ⟨h, -⟩
    · exact .inl h
    · exact .inr (.inl ⟨by simp only [Nat.succ_eq_add_one]; omega, by omega⟩)
  case h_19 => cases hx
  case h_20 _ a L q r t =>
    simp only [bottom] at hx
    have k : ∀ {c'}, bottom (cO (cP a L)) = some c' → c' = c ∨ c' = c + 1 := bottom_cO (by rw [bottom_cP]; exact hx)
    split at h <;> cases h <;> simp only [bottom_cP, bottom_cZ] at hy <;> rcases k hy with h | h
    all_goals first
      | exact .inl h
      | exact .inr (.inl ⟨by simp only [Nat.succ_eq_add_one]; omega, by omega⟩)
  case h_21 L q r t _ _ _ _ _ =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨L', e, rfl⟩ := h
    simp only [bottom] at hx
    have k : bottom L' = some c' := by split at hy <;> simpa only [bottom_cP, bottom_cZ] using hy
    rcases bottom_takeZ e hx k with h | ⟨h, T, rfl⟩
    · exact .inl h
    · cases hx; exact .inr (.inr (.inl ⟨rfl, by omega⟩))
  case h_22 => cases h

theorem chain_uses {x y : Sit} (h : chain x = some y) : bottom y.L = bottom x.L := by
  have k : ∀ {m u t : Nat} {L : List B} {k : Nat} {y : Sit}, chainTry m u t L k = some y → bottom y.L = bottom L := by
    intro m u t L k y h
    unfold chainTry at h
    simp only at h
    split at h
    · cases h; simp only [bottom_cP]
    · cases h
  unfold chain at h
  split at h
  · simp only at h
    split at h
    · split at h
      · rename_i e; cases h; exact Eq.trans (k e) rfl
      · split at h
        · rename_i e; cases h; exact Eq.trans (k e) rfl
        · exact Eq.trans (k h) rfl
    · cases h
  · cases h

/-- A state of T that is reached for every block with zeros left settles every size up to the next state. -/
theorem settle {x y : Sit} {c c' s : Nat} (hx : Life x) (h : next x = some y) (bx : bottom x.L = some c) (bc : bottom y.L = some c')
    (h1 : c < s) (h2 : s ≤ c') (w : List Blk) : Safe s w ∨ event x = some c ∧ s ≤ c + 8 := by
  have hx := hx s w (fit_of bx h1)
  unfold next at h
  split at h
  · rename_i e
    cases h; have := chain_uses e; rw [bx, bc] at this; cases this; omega
  · rcases move_uses h bx bc with h | ⟨h, k⟩ | ⟨h, k⟩ | ⟨⟨T, e⟩, k⟩
    · omega
    · exact .inl ⟨x.L, x.q, x.r, c, bx, h1, by omega, h, hx⟩
    · exact .inr ⟨h, by omega⟩
    · obtain ⟨j, a, ha, hs⟩ : ∃ j a, a ≤ 1 ∧ s = c + 2 * j + a + 1 := ⟨(s - c - 1) / 2, (s - c - 1) % 2, by omega, by omega⟩
      obtain ⟨r, hr⟩ : ∃ r, x.r = r + 1 + 2 * j := ⟨x.r - 1 - 2 * j, by omega⟩
      have z := z_rounds w j a x.q (r + 1)
      rw [e, hr] at hx
      have e2 : word s w (.H c :: T) = .Z (a + 1 + 2 * j) :: w := by simp only [word]; congr 2; omega
      rw [e2] at hx
      have e3 : word s w [.H (c + 2 * j)] = .Z (a + 1) :: w := by simp only [word]; congr 2; omega
      exact .inl ⟨[.H (c + 2 * j)], x.q + 2 * j, r + 1, c + 2 * j, rfl, by omega, by omega, by omega, by
        rw [e3]; exact (hx.trans z).weaken (Nat.zero_le _)⟩

/-- A single copy of `01` after exactly two zeros before a 1 (W Z2 P1 with W ending in 1 or in a copy of `01`), where a spawn needs eight zeros: the head reaches that 1 in state D, and D1 halts.
Proof written by `bbtools.symtm`, as for `EPhase.lean`. -/
theorem fatal_spawn (q : Nat) (L R : Tape) :
    steps (6 * q + 14) ⟨cons true (cons true (cons false (cons false (cons false (cons true (L)))))), cons true (rep (q) [false, true] (cons true (cons true (R)))), .B⟩ = some ⟨L, cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (rep (q) [false, true] (R)))))))))), .D⟩ := by
  have hn : 0 + ((q) * 2 + (1 + (0 + ((q) * 4 + (13))))) = 6 * q + 14 := by omega
  have h0 : steps 0 ⟨cons true (cons true (cons false (cons false (cons false (cons true (L)))))), cons true (rep (q) [false, true] (cons true (cons true (R)))), .B⟩ = some ⟨cons true (cons true (cons false (cons false (cons false (cons true (L)))))), rep (q) [true, false] (cons true (cons true (cons true (R)))), .B⟩ := by
    simp only [steps_zero, show cons true (rep (q) [false, true] (cons true (cons true (R)))) = rep (q) [true, false] (cons true (cons true (cons true (R)))) from
      rep_rotate (q) [true] [false, true] [true, false] rfl (cons true (cons true (R)))]
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .B⟩ = some ⟨app [] (app [true, false] L), R, .B⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [true, false] R, .B⟩ = some ⟨(rep n [true, false] L), R, .B⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((q) * 2) ⟨cons true (cons true (cons false (cons false (cons false (cons true (L)))))), rep (q) [true, false] (cons true (cons true (cons true (R)))), .B⟩ = some ⟨rep (q) [true, false] (cons true (cons true (cons false (cons false (cons false (cons true (L))))))), cons true (cons true (cons true (R))), .B⟩ :=
    g1 (q) (cons true (cons true (cons false (cons false (cons false (cons true (L))))))) (cons true (cons true (cons true (R))))
  have h2 : steps 1 ⟨rep (q) [true, false] (cons true (cons true (cons false (cons false (cons false (cons true (L))))))), cons true (cons true (cons true (R))), .B⟩ = some ⟨cons false (rep (q) [true, false] (cons true (cons true (cons false (cons false (cons false (cons true (L)))))))), cons true (cons true (R)), .A⟩ := rfl
  have h3 : steps 0 ⟨cons false (rep (q) [true, false] (cons true (cons true (cons false (cons false (cons false (cons true (L)))))))), cons true (cons true (R)), .A⟩ = some ⟨rep (q) [false, true] (cons false (cons true (cons true (cons false (cons false (cons false (cons true (L)))))))), cons true (cons true (R)), .A⟩ := by
    simp only [steps_zero, show cons false (rep (q) [true, false] (cons true (cons true (cons false (cons false (cons false (cons true (L)))))))) = rep (q) [false, true] (cons false (cons true (cons true (cons false (cons false (cons false (cons true (L)))))))) from
      rep_rotate (q) [false] [true, false] [false, true] rfl (cons true (cons true (cons false (cons false (cons false (cons true (L)))))))]
  have c4 : ∀ L R : Tape, steps 4 ⟨app [false, true] L, app [true, true] R, .A⟩ = some ⟨L, app [true, true] (app [false, true] R), .A⟩ := fun _ _ => rfl
  have g4 : ∀ (n : Nat) (L R : Tape), steps (n * 4) ⟨rep n [false, true] L, (cons true (cons true (R))), .A⟩ = some ⟨L, (cons true (cons true (rep n [false, true] R))), .A⟩ := fun n => cross_l trans c4 n
  have h4 : steps ((q) * 4) ⟨rep (q) [false, true] (cons false (cons true (cons true (cons false (cons false (cons false (cons true (L)))))))), cons true (cons true (R)), .A⟩ = some ⟨cons false (cons true (cons true (cons false (cons false (cons false (cons true (L))))))), cons true (cons true (rep (q) [false, true] (R))), .A⟩ :=
    g4 (q) (cons false (cons true (cons true (cons false (cons false (cons false (cons true (L)))))))) (R)
  have h5 : steps 13 ⟨cons false (cons true (cons true (cons false (cons false (cons false (cons true (L))))))), cons true (cons true (rep (q) [false, true] (R))), .A⟩ = some ⟨L, cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true (rep (q) [false, true] (R)))))))))), .D⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (h5))))))

/-- A spawn that finds two zeros instead of eight halts. -/
theorem spawn_two_halts {w : List Blk} {L : Tape} (q r : Nat) (hw : dec w = cons true L) : Halts trans (enc ⟨.P 1 :: .Z 2 :: w, q, r + 3⟩) := by
  refine ⟨6 * q + 14, ⟨L, cons true (cons true (cons true (cons true (cons true (rep (q + 2) [false, true] (rep (r + 1) [true] blank)))))), .D⟩, ?_, rfl⟩
  simpa only [enc, rs, dec, hw, rep_succ, rep_zero, app_cons, app_nil] using fatal_spawn q L (rep (r + 1) [true] blank)

/-- **At every place `c`, a block of `c + 2` zeros halts.** -/
theorem event_halts {x : Sit} {c : Nat} (hx : Life x) (e : event x = some c) {w : List Blk} {L : Tape} (hw : dec w = cons true L) :
    Halts trans (enc ⟨.Z (c + 2) :: w, 1, 0⟩) := by
  have k : Fit (c + 2) x.L → Halts trans (enc ⟨word (c + 2) w x.L, x.q, x.r⟩) → Halts trans (enc ⟨.Z (c + 2) :: w, 1, 0⟩) := by
    intro f h
    obtain ⟨n, -, h'⟩ := hx (c + 2) w f
    obtain ⟨m, d, g, g'⟩ := h
    exact ⟨n + m, d, steps_seq H10442.trans h' g, g'⟩
  unfold event at e
  split at e
  · cases e
    refine k (show c < c + 2 by omega) (Fatal.halts ⟨w, L, ?_, hw, rfl⟩)
    simp only [word, Nat.add_sub_cancel_left]
  · cases e
    refine k (show c < c + 2 by omega) ?_
    simp only [word, Nat.add_sub_cancel_left]
    exact spawn_two_halts _ _ hw
  · cases e

/-! ## T with its list of places -/

/-- T as far as `used` zeros: its state, and the places of the events. -/
structure Cover where
  now : Good
  used : Nat
  places : List Nat
  bot : bottom now.1.L = some used
  all : ∀ s w, 1 ≤ s → s ≤ used → Safe s w ∨ ∃ e ∈ places, e < s ∧ s ≤ e + 8
  halts : ∀ c ∈ places, ∀ w L, dec w = cons true L → Halts trans (enc ⟨.Z (c + 2) :: w, 1, 0⟩)
  below : ∀ c ∈ places, c < used
  nodup : places.Nodup

def Cover.start : Cover where
  now := ⟨⟨[.H 0], 1, 0, 0⟩, fun _ _ _ => Run.refl _⟩
  used := 0
  places := []
  bot := rfl
  all := by omega
  halts := by simp
  below := by simp
  nodup := .nil

theorem event_at {x : Sit} {c d : Nat} (hb : bottom x.L = some c) (h : event x = some d) : d = c := by
  unfold event at h
  split at h
  · cases h; cases hb; rfl
  · cases h; cases hb; rfl
  · cases h

/-- One rule, and the jump of the block of zeros it makes with the log of `T`. -/
def Cover.tick (T : TRun) (C : Cover) : Cover :=
  match h : next C.now.1 with
  | none => C
  | some y =>
    match hb : bottom (jump T y).L with
    | none => C
    | some c =>
      if hc : bottom y.L = some c then
        let now : Good := ⟨jump T y, C.now.2.next ((next_next h).trans (jump_next T y))⟩
        if hu : C.used < c then
          { now, used := c, bot := hb
            places := match event C.now.1 with | some _ => C.used :: C.places | none => C.places
            all := fun s w h1 h2 => by
              rcases Nat.lt_or_ge C.used s with k | k
              · rcases settle C.now.2 h C.bot hc k h2 w with r | ⟨r, r'⟩
                · exact .inl r
                · rw [r]; exact .inr ⟨C.used, List.mem_cons_self, k, r'⟩
              · rcases C.all s w h1 k with r | ⟨e, r, r'⟩
                · exact .inl r
                · refine .inr ⟨e, ?_, r'⟩
                  split
                  · exact List.mem_cons_of_mem _ r
                  · exact r
            halts := fun d hd w L hw => by
              split at hd
              · rename_i _ k
                rcases List.mem_cons.mp hd with rfl | hd
                · have := event_at C.bot k; subst this
                  exact event_halts C.now.2 k hw
                · exact C.halts d hd w L hw
              · exact C.halts d hd w L hw
            below := fun d hd => by
              split at hd
              · rcases List.mem_cons.mp hd with rfl | hd
                · exact hu
                · have := C.below d hd; omega
              · have := C.below d hd; omega
            nodup := by
              split
              · exact List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (C.below _ h), C.nodup⟩
              · exact C.nodup }
        else if hu : c = C.used then { C with now, bot := hu ▸ hb } else C
      else C

/-- T for its log and the cover, side by side. -/
def cover : Nat → TRun × Cover → TRun × Cover
  | 0, p => p
  | n + 1, (T, C) =>
    let C := C.tick T
    cover n (T.tick, C)

/-- The places below `N`. -/
def Cover.upTo (C : Cover) (N : Nat) : List Nat := C.places.filter (· < N)

/-- **Few sizes are dangerous.**  Of the sizes from 1 to `N`, all but at most eight for each place below `N` are safe on every word. -/
theorem Cover.few (C : Cover) {N : Nat} (h : N ≤ C.used) :
    ∃ X : List Nat, X.length = 8 * (C.upTo N).length ∧ ∀ s, 1 ≤ s → s ≤ N → s ∉ X → ∀ w, Safe s w := by
  refine ⟨(C.upTo N).flatMap fun e => (List.range 8).map (e + 1 + ·), ?_, fun s h1 h2 hs w => ?_⟩
  · have : ∀ l : List Nat, (l.flatMap fun e => (List.range 8).map (e + 1 + ·)).length = 8 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
    exact this _
  · rcases C.all s w h1 (by omega) with r | ⟨e, r, a, b⟩
    · exact r
    · exact (hs (List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr ⟨r, by simpa using (by omega : e < N)⟩,
        List.mem_map.mpr ⟨s - e - 1, List.mem_range.mpr (by omega), by omega⟩⟩)).elim

/-- **Some sizes halt**: one for each place, on every word that ends in a 1. -/
theorem Cover.some_halt (C : Cover) (N : Nat) :
    ((C.upTo N).map (· + 2)).Nodup ∧ ∀ s ∈ (C.upTo N).map (· + 2), s ≤ N + 1 ∧
      ∀ w L, dec w = cons true L → Halts trans (enc ⟨.Z s :: w, 1, 0⟩) := by
  refine ⟨(C.nodup.filter _).map _ (fun a b h h' => h (by simpa using h')), fun s hs => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hc, k⟩ := List.mem_filter.mp hc
  exact ⟨by have : c < N := by simpa using k
            omega, C.halts c hc⟩

def run (n : Nat) : Cover := (cover n (.start, .start)).2

/-- The first eleven halting sizes. -/
def halting : List Nat := [2, 28, 74, 114, 288, 622, 715, 772, 1044, 1209, 3391]

theorem run_110 : 4000 ≤ (run 110).used ∧ (run 110).upTo 4000 = (halting.map (· - 2)).reverse := by decide +kernel

/-- **The sizes up to 4000** (kernel).  The eleven sizes of `halting` halt, on every word that ends in a 1. -/
theorem small_halt : ∀ s ∈ halting, ∀ w L, dec w = cons true L → Halts trans (enc ⟨.Z s :: w, 1, 0⟩) := by
  intro s hs
  refine ((run 110).some_halt 4000).2 s ?_ |>.2
  rw [run_110.2]
  revert s; decide

/-- Every size up to 4000 that is not within `h - 1, ..., h + 6` of a halting size `h` is safe, on every word. -/
theorem small_safe {s : Nat} (h1 : 1 ≤ s) (h2 : s ≤ 4000) (h : ∀ e ∈ halting, s < e - 1 ∨ e + 6 < s) (w : List Blk) : Safe s w := by
  rcases (run 110).all s w h1 (Nat.le_trans h2 run_110.1) with r | ⟨e, r, a, b⟩
  · exact r
  · have k : e ∈ (run 110).upTo 4000 := List.mem_filter.mpr ⟨r, by simpa using (by omega : e < 4000)⟩
    rw [run_110.2, List.mem_reverse] at k
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp k
    have : 2 ≤ d := (by decide : ∀ d ∈ halting, 2 ≤ d) d hd
    have := h d hd
    omega

/-- Both bounds for one evaluated run. -/
theorem Cover.count (C : Cover) {N F : Nat} (h : N ≤ C.used ∧ (C.upTo N).length = F) :
    (∃ Y : List Nat, Y.length = F ∧ Y.Nodup ∧ ∀ s ∈ Y, s ≤ N + 1 ∧ ∀ w L, dec w = cons true L → Halts trans (enc ⟨.Z s :: w, 1, 0⟩)) ∧
    ∃ X : List Nat, X.length = 8 * F ∧ ∀ s, 1 ≤ s → s ≤ N → s ∉ X → ∀ w, Safe s w := by
  refine ⟨⟨_, by rw [List.length_map]; exact h.2, C.some_halt N⟩, ?_⟩
  obtain ⟨X, a, b⟩ := C.few h.1
  exact ⟨X, by rw [a, h.2], b⟩

/-- **The sizes up to `10^12`** (kernel).  55 of them halt, on every word that ends in a 1; and all but at most 440 are safe, on every word. -/
theorem sizes_12 :
    (∃ Y : List Nat, Y.length = 55 ∧ Y.Nodup ∧ ∀ s ∈ Y, s ≤ 10 ^ 12 + 1 ∧ ∀ w L, dec w = cons true L → Halts trans (enc ⟨.Z s :: w, 1, 0⟩)) ∧
    ∃ X : List Nat, X.length = 440 ∧ ∀ s, 1 ≤ s → s ≤ 10 ^ 12 → s ∉ X → ∀ w, Safe s w :=
  (run 430).count (F := 55) (by decide +kernel)

#print axioms Cover.few
#print axioms Cover.some_halt
#print axioms small_halt
#print axioms small_safe
#print axioms sizes_12

end H10442
