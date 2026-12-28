import Fast

/-! # Whole periods at once

What the numbers behind the first `k` ones see during a stretch of visits is a list of processes (`ActL`).  The first
numbers come back to where they were after a while, whatever is behind them, so this list is computed once per
period and replayed: `W P as as' L` says that `P` visits take the first numbers from `as` to `as'` and run the list
`L` on everything behind.  `cyc` makes the period of one more number out of a period (the first one is a single visit,
list `[2]`), `feed` replays a list on the rest, which grows into a fresh reservoir.  Written by hand; the same text for
the two machines.  Kernel only. -/

namespace H181043

open TM

def ActL : List Nat → Tape → Tape → Prop
  | [], X, Y => X = Y
  | s :: L, X, Y => ∃ Z, Act (pr s) X Z ∧ ActL L Z Y

theorem ActL_append : ∀ (L M : List Nat) {X Y : Tape}, ActL (L ++ M) X Y → ∃ Z, ActL L X Z ∧ ActL M Z Y
  | [], _, X, _, h => ⟨X, rfl, h⟩
  | _ :: L, M, _, _, ⟨Z, h1, h2⟩ => by
    obtain ⟨Z', h3, h4⟩ := ActL_append L M h2
    exact ⟨Z', ⟨Z, h1, h3⟩, h4⟩

theorem ActL_join : ∀ (L M : List Nat) {X Y Z : Tape}, ActL L X Z → ActL M Z Y → ActL (L ++ M) X Y
  | [], _, _, _, _, rfl, h => h
  | _ :: L, M, _, _, _, ⟨Z', h1, h2⟩, h => ⟨Z', h1, ActL_join L M h2 h⟩

/-- `P` visits take the numbers `as` to `as'` and run `L` on what is behind them. -/
def W (P : Nat) (as as' L : List Nat) : Prop :=
  ∀ X Y, ActL L X Y → ∀ c n, G c n (cons false (cons true (tp as X))) → G c (n + P) (cons false (cons true (tp as' Y)))

theorem W.one : W 1 [] [] [2] := by
  rintro X Y ⟨Z, h, rfl⟩ c n hg
  exact hg.next (first_act h)

theorem W.zero (as : List Nat) : W 0 as as [] := by
  rintro X Y rfl c n hg
  exact hg

theorem W.add {P Q : Nat} {as bs cs L M : List Nat} (h : W P as bs L) (h' : W Q bs cs M) : W (P + Q) as cs (L ++ M) := by
  intro X Y hA c n hg
  obtain ⟨Z, h1, h2⟩ := ActL_append L M hA
  have := h' _ _ h2 c _ (h _ _ h1 c n hg)
  rwa [Nat.add_assoc] at this

/-- The list `L` walks over the number `c`; what it hands on is put in front of `acc`, last first. -/
def thru : List Nat → Nat → List Nat → Option (Nat × List Nat)
  | [], c, acc => some (c, acc)
  | s :: L, c, acc =>
    if c < 1024 then
      let r := look (s * 1024 + c)
      if r < 1024 then thru L r acc else thru L (r % 1024) (r / 1024 :: acc)
    else none

theorem thru_act : ∀ (L : List Nat) (c : Nat) (acc : List Nat) {c' : Nat} {acc' : List Nat}, thru L c acc = some (c', acc') →
    ∃ M, acc'.reverse = acc.reverse ++ M ∧ ∀ X Y, ActL M X Y → ActL L (cells 10 c X) (cells 10 c' Y)
  | [], c, acc, c', acc', h => by
    simp only [thru, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, fun X Y h => by cases h; exact rfl⟩
  | s :: L, c, acc, c', acc', h => by
    simp only [thru] at h
    split at h
    · rename_i hc
      split at h
      · rename_i hr
        obtain ⟨M, h1, h2⟩ := thru_act L _ _ h
        refine ⟨M, h1, fun X Y hA => ⟨_, ?_, h2 X Y hA⟩⟩
        have h0 : look (s * 1024 + c) / 1024 = 0 := by omega
        have := look_act (s := s) hc (X := X) (Y := X) (by rw [h0]; exact rfl)
        rwa [Nat.mod_eq_of_lt hr] at this
      · obtain ⟨M, h1, h2⟩ := thru_act L _ _ h
        refine ⟨look (s * 1024 + c) / 1024 :: M, by simpa using h1, ?_⟩
        rintro X Y ⟨Z, hZ, hA⟩
        exact ⟨_, look_act hc hZ, h2 Z Y hA⟩
    · cases h

/-- Replay the period `L` until the next number is back at `c₀`: the number of replays and what is handed on, last first. -/
def cyc (L : List Nat) (c₀ : Nat) : Nat → Nat → Nat → List Nat → Option (Nat × List Nat)
  | 0, _, _, _ => none
  | f + 1, c, R, acc =>
    match thru L c acc with
    | none => none
    | some (c', acc') => if c' = c₀ then some (R + 1, acc') else cyc L c₀ f c' (R + 1) acc'

theorem tp_snoc (as : List Nat) (c : Nat) (X : Tape) : tp (as ++ [c]) X = tp as (cells 10 c X) := by
  rw [tp_append]; rfl

theorem cyc_sound {P : Nat} {as L : List Nat} (hW : W P as as L) (c₀ : Nat) : ∀ (f c R : Nat) (acc : List Nat)
    {R' : Nat} {acc' : List Nat}, cyc L c₀ f c R acc = some (R', acc') →
    W (R * P) (as ++ [c₀]) (as ++ [c]) acc.reverse → W (R' * P) (as ++ [c₀]) (as ++ [c₀]) acc'.reverse
  | 0, _, _, _, _, _, h, _ => by simp [cyc] at h
  | f + 1, c, R, acc, R', acc', h, hw => by
    simp only [cyc] at h
    split at h
    · cases h
    · rename_i c' acc₁ ht
      obtain ⟨M, h1, h2⟩ := thru_act L c acc ht
      have h3 : W ((R + 1) * P) (as ++ [c₀]) (as ++ [c']) acc₁.reverse := by
        rw [h1, Nat.add_mul, Nat.one_mul]
        refine hw.add fun X Y hA k n hg => ?_
        rw [tp_snoc] at hg ⊢
        exact hW _ _ (h2 X Y hA) k n hg
      split at h
      · rename_i hc
        cases h
        subst hc; exact h3
      · exact cyc_sound hW c₀ f c' (R + 1) acc₁ h h3

/-- The period of the numbers `as ++ bs` out of the period `P, L` of `as`. -/
def period : List Nat → Nat → List Nat → Option (Nat × List Nat)
  | [], P, L => some (P, L)
  | c :: bs, P, L =>
    match cyc L c 1024 c 0 [] with
    | none => none
    | some (R, acc) => period bs (R * P) acc.reverse

theorem period_sound : ∀ (bs as : List Nat) (P : Nat) (L : List Nat) {P' : Nat} {L' : List Nat},
    period bs P L = some (P', L') → W P as as L → W P' (as ++ bs) (as ++ bs) L'
  | [], as, P, L, P', L', h, hw => by
    simp only [period, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa using hw
  | c :: bs, as, P, L, P', L', h, hw => by
    simp only [period] at h
    split at h
    · cases h
    · rename_i R acc hc
      have h1 := cyc_sound hw c 1024 c 0 [] hc (by rw [Nat.zero_mul]; exact W.zero _)
      have h2 := period_sound bs (as ++ [c]) _ _ h h1
      simpa using h2

/-! ## The rest of the region -/

/-- Behind the first numbers: the number `d`, the numbers `ds`, a reservoir of `M` times ten pairs, `T`. -/
def rest (d : Nat) (ds : List Nat) (M : Nat) (T : Tape) : Tape := cells 10 d (tp ds (rep (10 * M) [false, true] T))

theorem grow (ds : List Nat) (M : Nat) (T : Tape) :
    tp (ds ++ [0]) (rep (10 * M) [false, true] T) = tp ds (rep (10 * (M + 1)) [false, true] T) := by
  rw [tp_append, show 10 * (M + 1) = 10 + 10 * M by omega, rep_add]
  simp only [tp, cells_zero]

/-- Run the list on the rest; ten more pairs of the reservoir are taken when a walk reaches the end. -/
def feed : List Nat → Nat → List Nat → Nat → Option (Nat × List Nat × Nat)
  | [], d, ds, M => some (d, ds, M)
  | s :: L, d, ds, M =>
    if d < 1024 then
      let r := look (s * 1024 + d)
      if r < 1024 then feed L r ds M else
      match pass (r / 1024) ds with
      | some ds' => feed L (r % 1024) ds' M
      | none =>
        match M with
        | 0 => none
        | M' + 1 =>
          match pass (r / 1024) (ds ++ [0]) with
          | some ds' => feed L (r % 1024) ds' M'
          | none => none
    else none

theorem feed_act (T : Tape) : ∀ (L : List Nat) (d : Nat) (ds : List Nat) (M : Nat) {d' : Nat} {ds' : List Nat} {M' : Nat},
    feed L d ds M = some (d', ds', M') → ActL L (rest d ds M T) (rest d' ds' M' T)
  | [], _, _, _, _, _, _, h => by
    simp only [feed, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact rfl
  | s :: L, d, ds, M, d', ds', M', h => by
    unfold feed at h
    split at h
    · rename_i hc
      simp only at h
      split at h
      · rename_i hr
        refine ⟨_, ?_, feed_act T L _ _ _ h⟩
        have h0 : look (s * 1024 + d) / 1024 = 0 := by omega
        have := look_act (s := s) hc (X := tp ds (rep (10 * M) [false, true] T)) (by rw [h0]; exact rfl)
        rwa [Nat.mod_eq_of_lt hr] at this
      · split at h
        · rename_i ds₁ hp
          exact ⟨_, look_act hc (pass_act _ _ hp _), feed_act T L _ _ _ h⟩
        · cases M with
          | zero => cases h
          | succ M =>
            simp only at h
            split at h
            · rename_i ds₁ hp
              refine ⟨_, ?_, feed_act T L _ _ _ h⟩
              have := pass_act _ _ hp (rep (10 * M) [false, true] T)
              rw [grow] at this
              exact look_act hc this
            · cases h
    · cases h

/-- `R` periods. -/
def feeds (L : List Nat) : Nat → Nat → List Nat → Nat → Option (Nat × List Nat × Nat)
  | 0, d, ds, M => some (d, ds, M)
  | R + 1, d, ds, M =>
    match feed L d ds M with
    | none => none
    | some (d', ds', M') => feeds L R d' ds' M'

theorem feeds_sound {P : Nat} {as L : List Nat} (hW : W P as as L) (T : Tape) (c : Nat) : ∀ (R d : Nat) (ds : List Nat)
    (M n : Nat) {x : Nat × List Nat × Nat}, feeds L R d ds M = some x →
    G c n (cons false (cons true (tp as (rest d ds M T)))) → ∃ X, G c (n + R * P) X
  | 0, _, _, _, n, _, _, hg => ⟨_, by rw [Nat.zero_mul]; exact hg⟩
  | R + 1, d, ds, M, n, x, h, hg => by
    simp only [feeds] at h
    split at h
    · cases h
    · rename_i d' ds' M' hf
      obtain ⟨X, hX⟩ := feeds_sound hW T c R d' ds' M' (n + P) h (hW _ _ (feed_act T _ _ _ _ hf) c n hg)
      refine ⟨X, ?_⟩
      rwa [show n + (R + 1) * P = n + P + R * P by rw [Nat.add_mul, Nat.one_mul]; omega]

/-! ## After an event -/

/-- `R` periods of the first `k` numbers, starting one visit after an event with a reservoir of `10 (k + 2 + M)` pairs at
least; the number of visits. -/
def after (k R M : Nat) : Option Nat :=
  (pass 2 (List.replicate (k + 2) 0)).bind fun l =>
    (l.drop k).head?.bind fun d =>
      (period (l.take k) 1 [2]).bind fun p =>
        (feeds p.2 R d (l.drop k).tail M).map fun _ => R * p.1

theorem cons_of_head {l : List Nat} {d : Nat} (h : l.head? = some d) : l = d :: l.tail := by
  cases l <;> simp_all

theorem tp_zeros (Y : Tape) : ∀ j : Nat, tp (List.replicate j 0) Y = rep (10 * j) [false, true] Y
  | 0 => rfl
  | j + 1 => by rw [List.replicate_succ, tp, tp_zeros Y j, cells_zero, ← rep_add, show 10 + 10 * j = 10 * (j + 1) by omega]

theorem reservoir (k M u : Nat) (T : Tape) : rep (10 * (k + 2 + M) + u + 1) [false, true] T =
    cons false (cons true (tp (List.replicate (k + 2) 0) (rep (10 * M) [false, true] (rep u [false, true] T)))) := by
  rw [tp_zeros, ← rep_add, ← rep_add, show 10 * (k + 2 + M) + u = 10 * (k + 2) + 10 * M + u by omega, rep_succ]; rfl

theorem after_core {k R M u t c P : Nat} {T : Tape} {l L ds : List Nat} {d : Nat} {x : Nat × List Nat × Nat} (hc : c ≤ t)
    (hp : pass 2 (List.replicate (k + 2) 0) = some l) (hl : l.drop k = d :: ds) (hP : period (l.take k) 1 [2] = some (P, L))
    (hf : feeds L R d ds M = some x)
    (hs : steps t init = some (visit 1 (rep (10 * (k + 2 + M) + u + 1) [false, true] T))) : ∃ X, G c (R * P) X := by
  have hW : W P (l.take k) (l.take k) L := period_sound (l.take k) [] 1 [2] hP W.one
  rw [reservoir k M u T] at hs
  obtain ⟨j, hj⟩ := visit_act_one (first_act (pass_act _ _ hp _))
  have hg : G c 0 (cons false (cons true (tp l (rep (10 * M) [false, true] (rep u [false, true] T))))) :=
    ⟨t + j, by omega, steps_seq trans hs hj⟩
  rw [← List.take_append_drop k l, hl, tp_append] at hg
  obtain ⟨X, hX⟩ := feeds_sound hW (rep u [false, true] T) c R d ds M 0 hf hg
  exact ⟨X, by rwa [Nat.zero_add] at hX⟩

theorem after_sound {k R M m t c v : Nat} {T : Tape} (h : after k R M = some v) (hm : 10 * (k + 2 + M) ≤ m) (hc : c ≤ t)
    (hs : steps t init = some (visit 1 (rep (m + 1) [false, true] T))) : ∃ X, G c v X := by
  obtain ⟨u, rfl⟩ : ∃ u, m = 10 * (k + 2 + M) + u := ⟨m - 10 * (k + 2 + M), by omega⟩
  obtain ⟨l, hp, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨d, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨P, L⟩, hP, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x, hf, rfl⟩ := Option.map_eq_some_iff.1 h
  exact after_core hc hp (cons_of_head hl) hP hf hs

end H181043
