import Block3

/-!
# A block of `0011 0001 0111` digits of any length

The block of the third layer (`Block3.lean`) has four digits; the same digits, lowest first, make up longer blocks further
right. This file proves, for a block `zblk m v X` of any length `m` and any tape `X` behind it, with every visit coming
back in `B` (`AnsB`):

* `zblk_inc`, `zblk_full`, `zcount_all`: a visit in `E` adds 1; `K` visits leave `(v + K) % 3^m` and send
  `(v + K) / 3^m` visits in `E` on into `X`;
* `zpass_all`: a block of zeros lets every look in `C` through to `X` unchanged;
* `grow`: at the end of the tape such a look adds a digit 0 to the block;
* `us_word`: `n` copies of the word `011` in front of a tape turn each visit into the word `dbl` of visits, `n` times over
  (`011 011` doubles every visit; `(011)^6` multiplies by 8).

The digits `0011 0001 0111` are the digits `1001 1000 1011` of `FullBlock.lean` read one cell further right, but the
visits come back in `B` here, not in `C`.
-/

namespace Trio

open TM

theorem z_zero (X : Tape) : AnsB .E (app (zd 0) X) (app (zd 1) X) 5 := fun _ => rfl
theorem z_one (X : Tape) : AnsB .E (app (zd 1) X) (app (zd 2) X) 5 := fun _ => rfl

/-- A digit 2 lets the visit through and becomes 0. -/
theorem z_two {X Y : Tape} {j : Nat} (h : AnsB .E X Y j) : AnsB .E (app (zd 2) X) (app (zd 0) Y) (6 + j + 4) := by
  intro L
  have s1 : steps 6 ⟨L, app (zd 2) X, .E⟩ = some ⟨app (bits [0,1,1,1]) L, X, .E⟩ := rfl
  have s2 : steps 4 (onL (app (bits [0,1,1,1]) L) Y .B) = some (onL L (app (zd 0) Y) .B) := rfl
  exact steps_seq trans (steps_seq trans s1 (h _)) s2

/-- A digit 0 lets a look through and stays 0. -/
theorem z_look {X Y : Tape} {j : Nat} (h : AnsB .C X Y j) : AnsB .C (app (zd 0) X) (app (zd 0) Y) (4 + j + 4) := by
  intro L
  have s1 : steps 4 ⟨L, app (zd 0) X, .C⟩ = some ⟨app (bits [0,1,1,1]) L, X, .C⟩ := rfl
  have s2 : steps 4 (onL (app (bits [0,1,1,1]) L) Y .B) = some (onL L (app (zd 0) Y) .B) := rfl
  exact steps_seq trans (steps_seq trans s1 (h _)) s2

theorem zblk_inc (m : Nat) : ∀ (v : Nat) (X : Tape), v + 1 < 3 ^ m → ∃ j, AnsB .E (zblk m v X) (zblk m (v + 1) X) j := by
  induction m with
  | zero => intro v X h; simp at h
  | succ m ih =>
    intro v X h
    have hp : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    show ∃ j, AnsB .E (app (zd (v % 3)) (zblk m (v / 3) X)) (app (zd ((v + 1) % 3)) (zblk m ((v + 1) / 3) X)) j
    rcases (by omega : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2) with h0 | h0 | h0
    · rw [h0, (by omega : (v + 1) % 3 = 1), (by omega : (v + 1) / 3 = v / 3)]; exact ⟨_, z_zero _⟩
    · rw [h0, (by omega : (v + 1) % 3 = 2), (by omega : (v + 1) / 3 = v / 3)]; exact ⟨_, z_one _⟩
    · rw [h0, (by omega : (v + 1) % 3 = 0), (by omega : (v + 1) / 3 = v / 3 + 1)]
      obtain ⟨j, hj⟩ := ih (v / 3) X (by omega)
      exact ⟨_, z_two hj⟩

theorem zblk_full (m : Nat) : ∀ (v : Nat) {X Y : Tape} {j : Nat}, v + 1 = 3 ^ m → AnsB .E X Y j →
    ∃ j', AnsB .E (zblk m v X) (zblk m 0 Y) j' := by
  induction m with
  | zero => intro v X Y j _ h; exact ⟨j, h⟩
  | succ m ih =>
    intro v X Y j hv h
    have hp : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    show ∃ j', AnsB .E (app (zd (v % 3)) (zblk m (v / 3) X)) (app (zd 0) (zblk m 0 Y)) j'
    rw [(by omega : v % 3 = 2)]
    obtain ⟨j', hj⟩ := ih (v / 3) (by omega) h
    exact ⟨_, z_two hj⟩

/-- **Counting, any length.** -/
theorem zcount_all (m : Nat) (K : Nat) : ∀ (v : Nat) {X Y : Tape}, v < 3 ^ m →
    ZAns (List.replicate ((v + K) / 3 ^ m) .E) X Y →
    ZAns (List.replicate K .E) (zblk m v X) (zblk m ((v + K) % 3 ^ m) Y) := by
  have hM : 0 < 3 ^ m := Nat.pow_pos (by decide)
  induction K with
  | zero =>
    intro v X Y hv h
    rw [Nat.add_zero, Nat.div_eq_of_lt hv] at h
    cases zans_nil h
    rw [Nat.add_zero, Nat.mod_eq_of_lt hv]
    exact .nil _
  | succ K ih =>
    intro v X Y hv h
    rw [List.replicate_succ]
    rcases (by omega : v + 1 < 3 ^ m ∨ v + 1 = 3 ^ m) with hv' | hv'
    · obtain ⟨j, hj⟩ := zblk_inc m v X hv'
      rw [(by omega : v + (K + 1) = v + 1 + K)] at h ⊢
      exact .cons hj (ih (v + 1) hv' h)
    · have e1 : (v + (K + 1)) / 3 ^ m = (0 + K) / 3 ^ m + 1 := by
        rw [(by omega : v + (K + 1) = (0 + K) + 3 ^ m), Nat.add_div_right _ hM]
      have e2 : (v + (K + 1)) % 3 ^ m = (0 + K) % 3 ^ m := by
        rw [(by omega : v + (K + 1) = (0 + K) + 3 ^ m), Nat.add_mod_right]
      rw [e1, List.replicate_succ] at h
      obtain ⟨_, _, h1, h⟩ := zans_cons h
      obtain ⟨j, hj⟩ := zblk_full m v hv' h1
      rw [e2]
      exact .cons hj (ih 0 hM h)

theorem zpass (m : Nat) : ∀ {X Y : Tape} {j : Nat}, AnsB .C X Y j → ∃ j', AnsB .C (zblk m 0 X) (zblk m 0 Y) j' := by
  induction m with
  | zero => intro X Y j h; exact ⟨j, h⟩
  | succ m ih =>
    intro X Y j h
    obtain ⟨j', hj⟩ := ih h
    exact ⟨_, z_look hj⟩

/-- **Looks through a block of zeros, any length.** -/
theorem zpass_all (m n : Nat) : ∀ {X Y : Tape}, ZAns (List.replicate n .C) X Y →
    ZAns (List.replicate n .C) (zblk m 0 X) (zblk m 0 Y) := by
  induction n with
  | zero => intro X Y h; cases zans_nil h; exact .nil _
  | succ n ih =>
    intro X Y h
    rw [List.replicate_succ] at h ⊢
    obtain ⟨_, _, h1, h⟩ := zans_cons h
    obtain ⟨j, hj⟩ := zpass m h1
    exact .cons hj (ih h)

/-! ## The doubling word `011`

Behind the third block stands a word `(011)^6`. One `011` turns a look in `C` into two visits in `E`, and a visit in `E` into
one look; so `011 011` doubles every visit, of either kind, and `(011)^6` multiplies by 8. -/

def U : List Bool := bits [0,1,1]

/-- What a word `011` passes on for each visit. -/
def dbl : List St → List St
  | [] => []
  | .C :: l => .E :: .E :: dbl l
  | _ :: l => .C :: dbl l

theorem u_C {X Y W : Tape} {j j' : Nat} (h : AnsB .E X Y j) (h' : AnsB .E Y W j') :
    AnsB .C (app U X) (app U W) (3 + j + 3 + j' + 3) := by
  intro L
  have s1 : steps 3 ⟨L, app U X, .C⟩ = some ⟨app (bits [0,0,1]) L, X, .E⟩ := rfl
  have s2 : steps 3 (onL (app (bits [0,0,1]) L) Y .B) = some ⟨app (bits [0,1,1]) L, Y, .E⟩ := rfl
  have s3 : steps 3 (onL (app (bits [0,1,1]) L) W .B) = some (onL L (app U W) .B) := rfl
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s1 (h _)) s2) (h' _)) s3

theorem u_E {X Y : Tape} {j : Nat} (h : AnsB .C X Y j) : AnsB .E (app U X) (app U Y) (3 + j + 3) := by
  intro L
  have s1 : steps 3 ⟨L, app U X, .E⟩ = some ⟨app (bits [0,1,1]) L, X, .C⟩ := rfl
  have s2 : steps 3 (onL (app (bits [0,1,1]) L) Y .B) = some (onL L (app U Y) .B) := rfl
  exact steps_seq trans (steps_seq trans s1 (h _)) s2

/-- Only looks and visits in `E` are asked. -/
def CE (l : List St) : Prop := ∀ s ∈ l, s = .C ∨ s = .E

theorem u_word : ∀ (l : List St) {X Y : Tape}, CE l → ZAns (dbl l) X Y → ZAns l (app U X) (app U Y)
  | [], _, _, _, h => by cases zans_nil h; exact .nil _
  | s :: l, X, Y, hl, h => by
    have hl' : CE l := fun t ht => hl t (List.mem_cons_of_mem _ ht)
    rcases hl s (List.mem_cons_self) with rfl | rfl
    · obtain ⟨_, _, h1, h⟩ := zans_cons h
      obtain ⟨_, _, h2, h⟩ := zans_cons h
      exact .cons (u_C h1 h2) (u_word l hl' h)
    · obtain ⟨_, _, h1, h⟩ := zans_cons h
      exact .cons (u_E h1) (u_word l hl' h)

theorem dbl_CE : ∀ l : List St, CE (dbl l)
  | [] => fun _ h => by cases h
  | .C :: l => by
    intro t ht
    simp only [dbl, List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · exact .inr rfl
    · exact .inr rfl
    · exact dbl_CE l t ht
  | .A :: l | .B :: l | .D :: l | .E :: l | .F :: l => by
    intro t ht
    simp only [dbl, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact .inl rfl
    · exact dbl_CE l t ht

/-- `dbl` applied `n` times. -/
def dbls : Nat → List St → List St
  | 0, l => l
  | n + 1, l => dbls n (dbl l)

/-- `(011)^n`, nearest first. -/
def us : Nat → Tape → Tape
  | 0, X => X
  | n + 1, X => app U (us n X)

/-- **The doubling word, any number of copies.** -/
theorem us_word (n : Nat) : ∀ (l : List St) {X Y : Tape}, CE l → ZAns (dbls n l) X Y → ZAns l (us n X) (us n Y) := by
  induction n with
  | zero => intro l X Y _ h; exact h
  | succ n ih =>
    intro l X Y hl h
    exact u_word l hl (ih (dbl l) (dbl_CE l) h)

/-! ## A look at the end of the tape adds a digit -/

theorem look_blank : AnsB .C blank (app (zd 0) blank) 7 := fun _ => rfl

theorem zblk_zero_snoc (m : Nat) (X : Tape) : zblk m 0 (app (zd 0) X) = zblk (m + 1) 0 X := by
  induction m with
  | zero => rfl
  | succ m ih => show app (zd 0) (zblk m 0 (app (zd 0) X)) = app (zd 0) (zblk (m + 1) 0 X); rw [ih]

/-- A look through a block of zeros at the end of the tape makes it one digit longer. -/
theorem grow (m : Nat) : ∃ j, AnsB .C (zblk m 0 blank) (zblk (m + 1) 0 blank) j := by
  obtain ⟨j, hj⟩ := zpass m look_blank
  rw [zblk_zero_snoc] at hj
  exact ⟨j, hj⟩

end Trio
