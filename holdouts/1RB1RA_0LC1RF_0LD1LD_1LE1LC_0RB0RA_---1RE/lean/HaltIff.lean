import Macro

/-!
# 1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE: halts if and only if the block-list orbit fails

`Macro.lean` proves one direction: if the orbit of `[1]` under `sweep` is defined forever, the machine never halts.
This file proves the other: wherever `sweep` is undefined on a list of the orbit, the machine halts from that tape.
So the halting problem of the machine is exactly the question whether the list rule `sweep`, iterated from `[1]`,
ever fails (`halts_iff`).

The places where `sweep` is `none` are of two kinds.  Some are halts of the machine: the head reaches the left end in
C (`scanC []`), the target is an empty block after an empty block (`fill` with `e = 0`), or the cascade meets an odd
block of length 1 (`casc` with `n = 1`).  The others (`casc` meeting a block 0, or a block 2 that is not the last,
`fill` with `e = 1` and blocks behind it) cannot arise inside a sweep: the blocks the cascade crosses are the odd
blocks passed on the way left, and then possibly z, which is even and at least 2 (`Good`).

Written by hand; kernel only.
-/

namespace H41677

open TM

/-- The machine halts from `c`. -/
abbrev H (c : Config) : Prop := TM.Halts trans c

theorem halts_of_steps {c c' : Config} {n : Nat} (h : steps n c = some c') (h' : H c') : H c := by
  obtain ⟨m, d, hm, hd⟩ := h'
  exact ⟨n + m, d, steps_seq trans h hm, hd⟩

theorem halts_of_reach {c c' : Config} (h : Reach c c') (h' : H c') : H c := by
  obtain ⟨n, hn⟩ := h
  exact halts_of_steps hn h'

/-- A run that ends in `none` halts. -/
theorem halts_of_none : ∀ (n : Nat) (c : Config), steps n c = none → H c := by
  intro n
  induction n with
  | zero => intro c h; cases h
  | succ n ih =>
    intro c h
    cases hs : step c with
    | none => exact ⟨0, c, rfl, hs⟩
    | some d =>
      rw [show steps (n + 1) c = steps n d from steps_succ_of_step trans n hs] at h
      exact halts_of_steps (show steps 1 c = some d by simp [steps, TM.steps, hs]) (ih d h)

/-- The blocks still ahead of the cascade: odd blocks, the last of which may instead be z (even, at least 2). -/
def Good : List Nat → Prop
  | [] => True
  | [n] => n % 2 = 1 ∨ 2 ≤ n
  | n :: m :: os => n % 2 = 1 ∧ Good (m :: os)

theorem good_tail (n : Nat) (os : List Nat) (h : Good (n :: os)) : Good os := by
  cases os with
  | nil => trivial
  | cons m os => exact h.2

theorem good_cons_odd (n : Nat) (os : List Nat) (hn : n % 2 = 1) (h : Good os) : Good (n :: os) := by
  cases os with
  | nil => exact Or.inl hn
  | cons m os => exact ⟨hn, h⟩

/-- The cascade fails only on a block of length 1, where the machine halts. -/
theorem casc_halt (os : List Nat) : ∀ (ls : List Nat), ls ≠ [] → Good os → casc ls os = none → H (PA ls os) := by
  induction os with
  | nil =>
    intro ls hl _ h
    cases ls with
    | nil => exact absurd rfl hl
    | cons l ls => simp [casc] at h
  | cons n os ih =>
    intro ls hl hg h
    cases ls with
    | nil => exact absurd rfl hl
    | cons l ls =>
      unfold casc at h
      by_cases h3 : 3 ≤ n
      · simp only [h3, ↓reduceIte] at h
        obtain ⟨b, rfl⟩ : ∃ b, n = b + 3 := ⟨n - 3, by omega⟩
        have hb : b + 3 - 3 = b := by omega
        rw [hb] at h
        refine halts_of_steps (n := b + 3 + 1) ?_ (ih _ (by simp) (good_tail _ _ hg) h)
        show steps (b + 3 + 1) ⟨enc (l :: ls), cons false (ones (b + 3) (cons false (enc os))), .A⟩ =
          some ⟨ones b (cons false (ones (l + 3) (cons false (enc ls)))), cons false (enc os), .A⟩
        have h0 : steps 4 ⟨enc (l :: ls), cons false (ones (b + 3) (cons false (enc os))), .A⟩ =
            some ⟨cons false (ones 3 (enc (l :: ls))), ones b (cons false (enc os)), .A⟩ := rfl
        have h1 := crossA b (cons false (ones 3 (enc (l :: ls)))) (cons false (enc os))
        have e : ones 3 (enc (l :: ls)) = ones (l + 3) (cons false (enc ls)) := by
          rw [enc_cons, ones_add, Nat.add_comm]
        rw [e] at h0 h1
        exact steps_congr trans (by omega) (steps_seq trans h0 h1)
      · -- n < 3: by `Good`, n = 1 (n = 2 only as the last block, where the cascade ends)
        have h1 : n = 1 := by
          cases os with
          | nil =>
            simp only [Good] at hg
            rcases hg with hg | hg
            · omega
            · have : n = 2 := by omega
              subst this
              simp [h3] at h
          | cons m os => simp only [Good] at hg; omega
        subst h1
        refine halts_of_none 3 _ ?_
        show steps 3 ⟨enc (l :: ls), cons false (cons true (cons false (enc os))), .A⟩ = none
        rfl

/-- The turn fails only on an empty target after an empty block, where the machine halts (or in a cascade). -/
theorem fill_halt (ns : List Nat) (e : Nat) (os : List Nat) (hg : Good os) (he : e % 2 = 0 ∨ os = [])
    (h : fill ns e os = none) : H (PD ns e os) := by
  unfold fill at h
  split at h
  · rename_i x ns'
    refine halts_of_steps (n := e + 2 + 1) ?_ (casc_halt os _ (by simp) hg h)
    show steps (e + 2 + 1) ⟨ones (x + 1) (cons false (enc ns')), cons false (ones e (cons false (enc os))), .D⟩ =
      some ⟨ones (e + 1) (cons false (ones x (cons false (enc ns')))), cons false (enc os), .A⟩
    have h0 : steps 2 ⟨ones (x + 1) (cons false (enc ns')), cons false (ones e (cons false (enc os))), .D⟩ =
        some ⟨cons false (ones x (cons false (enc ns'))), ones (e + 1) (cons false (enc os)), .A⟩ := rfl
    have h1 := crossA (e + 1) (cons false (ones x (cons false (enc ns')))) (cons false (enc os))
    exact steps_congr trans (by omega) (steps_seq trans h0 h1)
  · rename_i hx
    have hl : enc ns = cons false (enc ns.tail) := by
      cases ns with
      | nil => exact cons_false_blank.symm
      | cons x ns' =>
        cases x with
        | zero => rfl
        | succ x => exact absurd rfl (hx x ns')
    have hP : PD ns e os = ⟨cons false (enc ns.tail), cons false (enc (e :: os)), .D⟩ := by
      unfold PD; rw [hl]
    rw [hP]
    by_cases he0 : e = 0
    · subst he0
      refine halts_of_none 5 _ ?_
      show steps 5 ⟨cons false (enc ns.tail), cons false (cons false (enc os)), .D⟩ = none
      rfl
    simp only [he0, ↓reduceIte] at h
    by_cases he1 : e = 1
    · subst he1
      have ho : os = [] := by rcases he with he | he <;> simp_all
      simp [ho] at h
    simp only [he1, ↓reduceIte] at h
    obtain ⟨b, rfl⟩ : ∃ b, e = b + 2 := ⟨e - 2, by omega⟩
    have hb : b + 2 - 2 = b := by omega
    rw [hb] at h
    refine halts_of_steps (n := b + 4 + 1) ?_ (casc_halt os _ (by simp) hg h)
    show steps (b + 4 + 1) ⟨cons false (enc ns.tail), cons false (ones (b + 2) (cons false (enc os))), .D⟩ =
      some ⟨ones b (cons false (ones 2 (cons false (enc ns.tail)))), cons false (enc os), .A⟩
    have h0 : steps 5 ⟨cons false (enc ns.tail), cons false (ones (b + 2) (cons false (enc os))), .D⟩ =
        some ⟨cons false (ones 2 (cons false (enc ns.tail))), ones b (cons false (enc os)), .A⟩ := rfl
    have h1 := crossA b (cons false (ones 2 (cons false (enc ns.tail)))) (cons false (enc os))
    exact steps_congr trans (by omega) (steps_seq trans h0 h1)

/-- The sweep to the left fails only at the left end (C on the leftmost separator halts) or in a turn. -/
theorem scan_halt (ns : List Nat) : ∀ (os : List Nat), Good os → scanC ns os = none → H (PC ns os) := by
  induction ns with
  | nil =>
    intro os _ _
    refine halts_of_none 5 _ ?_
    show steps 5 ⟨blank, cons false (enc os), .C⟩ = none
    rfl
  | cons n ns ih =>
    intro os hg h
    unfold scanC at h
    by_cases hn : n % 2 = 1
    · simp only [hn, ↓reduceIte] at h
      refine halts_of_reach ?_ (ih _ (good_cons_odd n os hn hg) h)
      obtain ⟨b, rfl⟩ : ∃ b, n = 2 * b + 1 := ⟨n / 2, by omega⟩
      exact ⟨2 * b + 1, passC_odd b (enc ns) (enc os)⟩
    · simp only [hn, ↓reduceIte] at h
      refine halts_of_reach ?_ (fill_halt ns n os hg (Or.inl (by omega)) h)
      obtain ⟨b, rfl⟩ : ∃ b, n = 2 * b := ⟨n / 2, by omega⟩
      exact passC_even b (enc ns) (enc os)

/-- **Where `sweep` fails, the machine halts**, for every block list. -/
theorem sweep_none_halts (ns : List Nat) (h : sweep ns = none) : H (V ns) := by
  cases ns with
  | nil =>
    refine halts_of_none 6 _ ?_
    show steps 6 ⟨blank, blank, .B⟩ = none
    rfl
  | cons z ns =>
    simp only [sweep] at h
    by_cases hz : z = 0
    · simp only [hz, ↓reduceIte] at h
      subst hz
      refine halts_of_steps (n := 1) ?_ (scan_halt ns [] trivial h)
      have h0 : steps 1 ⟨cons false (enc ns), blank, .B⟩ = some ⟨enc ns, cons false (cons false blank), .C⟩ := rfl
      rw [cons_false_blank] at h0
      exact h0
    simp only [hz, ↓reduceIte] at h
    by_cases he : z % 2 = 0
    · simp only [he, ↓reduceIte] at h
      exact halts_of_reach (start_even z ns hz he) (scan_halt ns [z] (Or.inr (by omega)) h)
    · simp only [he, ↓reduceIte] at h
      exact halts_of_reach (start_odd z ns he) (fill_halt ns z [] trivial (Or.inr rfl) h)

/-- **The machine halts from blank tape if and only if the orbit of `[1]` under `sweep` fails.** -/
theorem halts_iff : HaltsFromBlank ↔ ∃ k, orbit k = none := by
  constructor
  · intro hh
    exact Classical.byContradiction fun hn => nonhalt_of_orbit (fun k hk => hn ⟨k, hk⟩) hh
  · rintro ⟨k, hk⟩
    induction k with
    | zero => simp [orbit] at hk
    | succ k ih =>
      cases hk' : orbit k with
      | none => exact ih hk'
      | some ns =>
        simp only [orbit, hk', Option.bind_some] at hk
        obtain ⟨n, _, hs⟩ := orbit_reach k ns hk'
        exact halts_of_steps hs (sweep_none_halts ns hk)

end H41677
