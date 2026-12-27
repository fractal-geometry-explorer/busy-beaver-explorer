import Atm
import Cross4
/-! How fast blocks can shrink.

`Wide N` says that a state of the arithmetic machine has size `N`: every block behind the first has at least `N + 4`
cells, the first block has at least `N + 1` at a round start and `4 N + 2` at an opening inside a round, and the runs
on the stack are long in proportion.  Moves with the frame on keep `Wide N` (`wide_frame`).  A sweep takes `Wide N`
to `Wide N'` whenever `N ≥ 16 N' + 2` (`wide_sweep`).  Nothing is reset at the end of a round, so the bound runs
through rounds: from a good state of size `size d` (1, 18, 290, ...) no split of a first block of one cell and no
block of 4 occurs before more than `d` further sweeps (`wide_run`), and a halt needs more than `d` sweeps from every
such state of the run (`halt_needs_sweeps`). -/
namespace H97059
open TM

set_option linter.unusedSimpArgs false

/-- The runs under the separator `sp` are long, for the size `N`; the run at the left end counts as one on a seam. -/
def below (N : Nat) : Sep → List (Nat × Sep) → Prop
  | .bot, _ => True
  | _, [] => False
  | .seam, (n, .bot) :: _ => 2 * N + 1 ≤ n
  | .seam, (n, .mark) :: S => 8 * N + 2 ≤ n ∧ below N .mark S
  | .seam, (n, .seam) :: S => 2 * N + 1 ≤ n ∧ below N .seam S
  | .mark, (n, .bot) :: _ => 2 * N + 2 ≤ n
  | .mark, (n, .mark) :: S => 8 * N + 3 ≤ n ∧ below N .mark S
  | .mark, (n, .seam) :: S => 2 * N + 2 ≤ n ∧ below N .seam S

/-- The first block `b` in front of the top run `r` on `sp`. -/
def front (N : Nat) : Sep → Nat → Nat → Prop
  | .bot, r, b => 2 * N + 1 ≤ 2 * b + r
  | .mark, r, b => r % 2 = 0 ∨ 8 * N + 3 ≤ 2 * b + r
  | .seam, r, b => r % 2 = 1 ∨ 2 * N + 2 ≤ 2 * b + r

/-- What the top run `r` on `sp` still adds to the second block before anything else happens to it. -/
def gain : Sep → Nat → Nat
  | .seam, r => 3 * ((r + 1) / 2)
  | _, r => 3 * (r / 2) + 3

/-- The blocks behind the first while the frame is on: at least `K`, a single one counted with what it will gain. -/
def behind (K g : Nat) : List Nat → Prop
  | [] => False
  | [c] => K ≤ c + g
  | c :: d :: B => ∀ x ∈ c :: d :: B, K ≤ x

def Wide (N : Nat) : AState → Prop
  | ⟨(r, sp) :: S, true, b :: B⟩ => below N sp S ∧ front N sp r b ∧ behind (N + 4) (gain sp r) B
  | ⟨[], false, b :: B⟩ => N + 1 ≤ b ∧ ∀ x ∈ B, N + 4 ≤ x
  | ⟨p :: S, false, b :: B⟩ => below N .mark (p :: S) ∧ 4 * N + 2 ≤ b ∧ ∀ x ∈ B, N + 4 ≤ x
  | _ => False

theorem below_mono (N M : Nat) (h : M ≤ N) : ∀ (S : List (Nat × Sep)) (sp : Sep), below N sp S → below M sp S := by
  intro S
  induction S with
  | nil => intro sp h; cases sp <;> simp [below] at h ⊢
  | cons p S ih =>
    intro sp hb
    obtain ⟨n, sp'⟩ := p
    cases sp <;> cases sp' <;> simp only [below] at hb ⊢ <;> first | trivial | omega | exact ⟨by omega, ih _ hb.2⟩

theorem behind_add (K g g' c : Nat) (B : List Nat) (hg : g ≤ g' + 3) (h : behind K g (c :: B)) :
    behind K g' ((c + 3) :: B) := by
  cases B with
  | nil => simp only [behind] at h ⊢; omega
  | cons d B =>
    simp only [behind] at h ⊢
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have := h c (by simp); omega
    · exact h x (by simp [hx])

theorem behind_all (K g c : Nat) (B : List Nat) (hg : g ≤ 3) (h : behind K g (c :: B)) :
    ∀ x ∈ (c + 3) :: B, K ≤ x := by
  have := behind_add K g 0 c B (by omega) h
  cases B with
  | nil => simp only [behind] at this; intro x hx; simp at hx; omega
  | cons d B => exact this

theorem behind_split (K b c g : Nat) (B : List Nat) (hb : K ≤ b) (h : behind K 0 (c :: B)) :
    behind K g (b :: c :: B) := by
  simp only [behind]
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hb
  · cases B with
    | nil => simp only [behind] at h; simp at hx; omega
    | cons d B => exact h x hx

theorem behind_bump (K g : Nat) (rest : List Nat) (hg : K ≤ 3 + g) (h : ∀ x ∈ rest, K ≤ x) : behind K g (bump3 rest) := by
  match rest with
  | [] => simpa [bump3, behind] using hg
  | [d] => have := h d (by simp); simp only [bump3, behind]; omega
  | d :: e :: B =>
    simp only [bump3, behind]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have := h d (by simp); omega
    · exact h x (by simp [hx])

/-- Moves with the frame on keep the size. -/
theorem wide_frame (N : Nat) (hN : 1 ≤ N) (a a' : AState) (hf : a.frame = true) (hg : Good a) (h : Wide N a)
    (hn : next a = some a') : Wide N a' := by
  match a, hf, hg, h, hn with
  | ⟨(r, sp) :: S, true, (b + 1) :: []⟩, _, hg, _, _ => simp [Good, Later] at hg
  | ⟨(r, sp) :: S, true, (b + 1) :: 0 :: B⟩, _, hg, _, _ =>
    have := (later_head _ _ hg.2.2).1; omega
  | ⟨(r + 2, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, _, h, hn =>
    cases hn; simp only [Wide] at h ⊢
    refine ⟨h.1, ?_, behind_add _ _ _ _ _ ?_ h.2.2⟩
    · have h2 := h.2.1
      cases sp <;> simp only [front] at h2 ⊢ <;> omega
    · cases sp <;> simp only [gain] <;> omega
  | ⟨(1, .bot) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, _, h, hn =>
    cases hn; simp only [Wide, front] at h ⊢
    exact ⟨by omega, behind_all _ _ _ _ (by simp [gain]) h.2.2⟩
  | ⟨(0, .bot) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, _, h, hn =>
    cases hn; simp only [Wide, front] at h ⊢
    exact ⟨by omega, behind_all _ _ _ _ (by simp [gain]) h.2.2⟩
  | ⟨(1, .mark) :: [], true, (b + 1) :: (c + 1) :: B⟩, _, _, h, _ => simp [Wide, below] at h
  | ⟨(1, .mark) :: p :: S, true, (b + 1) :: (c + 1) :: B⟩, _, _, h, hn =>
    cases hn; simp only [Wide, front] at h ⊢
    exact ⟨h.1, by omega, behind_all _ _ _ _ (by simp [gain]) h.2.2⟩
  | ⟨(0, .mark) :: [], true, (b + 1) :: (c + 1) :: B⟩, _, _, h, _ => simp [Wide, below] at h
  | ⟨(0, .mark) :: (0, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, hg, _, _ => cases sp <;> simp [Good, okBelow] at hg
  | ⟨(0, .mark) :: (n + 1, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, _, h, hn =>
    cases hn; simp only [Wide] at h ⊢
    refine ⟨?_, ?_, behind_add _ _ _ _ _ (by simp [gain]) h.2.2⟩
    · cases sp <;> simp only [below] at h ⊢ <;> exact h.1.2
    · have h1 := h.1
      cases sp <;> simp only [below, front] at h1 ⊢ <;> omega
  | ⟨(1, .seam) :: [], true, (b + 1) :: (c + 1) :: B⟩, _, _, h, _ => simp [Wide, below] at h
  | ⟨(1, .seam) :: (0, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, _, h, _ =>
    have h1 := h.1
    cases sp <;> simp only [below] at h1 <;> omega
  | ⟨(1, .seam) :: (n + 1, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, _, h, hn =>
    cases hn; simp only [Wide] at h ⊢
    refine ⟨?_, ?_, behind_add _ _ _ _ _ (by simp [gain]) h.2.2⟩
    · cases sp <;> simp only [below] at h ⊢ <;> exact h.1.2
    · have h1 := h.1
      cases sp <;> simp only [below, front] at h1 ⊢ <;> omega
  | ⟨(0, .seam) :: [], true, (b + 1) :: (c + 1) :: B⟩, _, _, h, _ => simp [Wide, below] at h
  | ⟨(0, .seam) :: (0, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, _, h, _ =>
    have h1 := h.1
    cases sp <;> simp only [below] at h1 <;> omega
  | ⟨(0, .seam) :: (1, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, _, h, _ =>
    have h1 := h.1
    cases sp <;> simp only [below] at h1 <;> omega
  | ⟨(0, .seam) :: (n + 2, sp) :: S, true, (b + 1) :: (c + 1) :: B⟩, _, _, h, hn =>
    cases hn; simp only [Wide] at h ⊢
    have h2 := h.2.1
    simp only [front] at h2
    refine ⟨?_, ?_, behind_split _ _ _ _ _ (by omega) (by simpa [gain] using h.2.2)⟩
    · cases sp <;> simp only [below] at h ⊢ <;> exact h.1.2
    · have h1 := h.1
      cases sp <;> simp only [below, front] at h1 ⊢ <;> omega

/-- A sweep over blocks of at least `16 N + 6` cells, from a first block of at least `4 N + 2`, ends with size `N`. -/
theorem sweep_wide (N : Nat) (hN : 1 ≤ N) : ∀ (B : List Nat) (sp : Sep) (X : List (Nat × Sep)) (s : Nat) (a' : AState),
    below N sp X → 4 * N + 2 ≤ s → (sp = .mark → 16 * N + 5 ≤ s) →
    (B = [] → sp = .mark) → (∀ x ∈ B, 16 * N + 6 ≤ x) →
    sweepA 1 sp X s B = some a' → Wide N a' := by
  intro B
  induction B with
  | nil =>
    intro sp X s a' hX _ hm hB _ h
    obtain rfl := hB rfl
    have hm := hm rfl
    unfold sweepA at h
    by_cases ho : s % 2 = 1
    · have h2 : 2 ≤ 1 + s / 2 := by omega
      have h1 : 1 ≤ 1 + s / 2 := by omega
      simp only [ho, h1, h2, ↓reduceIte] at h
      cases h
      exact ⟨hX, by simp only [front]; omega, by simp only [behind, gain]; omega⟩
    · have h4 : 4 ≤ 1 + s / 2 := by omega
      simp only [ho, h4, ↓reduceIte] at h
      cases h
      exact ⟨hX, by simp only [front]; omega, by simp only [behind, gain]; omega⟩
  | cons c rest ih =>
    intro sp X s a' hX hs hm _ hB h
    have hc := hB c (by simp)
    have hr : ∀ x ∈ rest, 16 * N + 6 ≤ x := fun x hx => hB x (by simp [hx])
    unfold sweepA at h
    by_cases ho : s % 2 = 1
    · have hc2 : 2 ≤ c := by omega
      have hc1 : 1 ≤ c := by omega
      simp only [ho, hc1, hc2, ↓reduceIte] at h
      refine ih .mark _ (c - 1) a' ?_ (by omega) (fun _ => by omega) (fun _ => rfl) hr h
      cases sp with
      | bot => simp only [below]; omega
      | seam => simp only [below]; exact ⟨by omega, hX⟩
      | mark => have := hm rfl; simp only [below]; exact ⟨by omega, hX⟩
    · have hc1 : 1 ≤ c := by omega
      have h2 : 2 ≤ 1 + s / 2 := by omega
      simp only [ho, hc1, h2, ↓reduceIte] at h
      cases h
      refine ⟨hX, ?_, behind_bump _ _ _ ?_ (fun x hx => by have := hr x hx; omega)⟩
      · cases sp <;> simp only [front] <;> omega
      · cases sp <;> simp only [gain] <;> omega

/-- A sweep takes size `N` to size `N'` whenever `N ≥ 16 N' + 2`. -/
theorem wide_sweep (N N' : Nat) (hN : 1 ≤ N') (hNN : 16 * N' + 2 ≤ N) (a a' : AState) (hf : a.frame = false)
    (hg : Good a) (h : Wide N a) (hn : next a = some a') : Wide N' a' := by
  match a, hf, hg, h, hn with
  | ⟨[], false, (b + 1) :: B⟩, _, hg, h, hn =>
    rw [next_open_nil] at hn
    simp only [Good] at hg
    simp only [Wide] at h
    exact sweep_wide N' hN B .bot [] (b + 1) a' (by simp [below]) (by omega) (by simp)
      (by intro e; subst e; simp [Later] at hg) (fun x hx => by have := h.2 x hx; omega) hn
  | ⟨(0, sp) :: S, false, (b + 1) :: B⟩, _, hg, _, _ => cases sp <;> simp [Good, okBelow] at hg
  | ⟨(n + 1, sp) :: S, false, (b + 1) :: B⟩, _, hg, h, hn =>
    rw [next_open] at hn
    simp only [Good] at hg
    simp only [Wide] at h
    refine sweep_wide N' hN B .seam _ (b + 1) a' ?_ (by omega) (by simp)
      (by intro e; subst e; simp [Later] at hg) (fun x hx => by have := h.2.2 x hx; omega) hn
    have h1 := h.1
    cases sp with
    | bot => simp only [below] at h1 ⊢; omega
    | mark => simp only [below] at h1 ⊢; exact ⟨by omega, below_mono N N' (by omega) _ _ h1.2⟩
    | seam => simp only [below] at h1 ⊢; exact ⟨by omega, below_mono N N' (by omega) _ _ h1.2⟩

/-- The sizes 1, 18, 290, 4642, ...: `size d` is what `d` sweeps can use up. -/
def size : Nat → Nat
  | 0 => 1
  | d + 1 => 16 * size d + 2

theorem size_pos : ∀ d, 1 ≤ size d := by
  intro d; cases d <;> simp [size] <;> omega

/-- The number of sweeps among the first `k` moves from `a`. -/
def sweeps : Nat → AState → Nat
  | 0, _ => 0
  | k + 1, a =>
    (if a.frame then 0 else 1) + match next a with
      | none => 0
      | some a' => sweeps k a'

theorem wide_cross4 (N : Nat) (hN : 1 ≤ N) (a : AState) (h : Wide N a) : cross4 a = false := by
  obtain ⟨S, f, B⟩ := a
  cases f with
  | true => rfl
  | false =>
    cases B with
    | nil => rfl
    | cons b B =>
      apply sw4_no4 B b
      intro x hx
      cases S with
      | nil => simp only [Wide] at h; have := h.2 x hx; omega
      | cons p S => simp only [Wide] at h; have := h.2.2 x hx; omega

theorem wide_split1 (N : Nat) (hN : 1 ≤ N) (a : AState) (h : Wide N a) : split1 a = false := by
  unfold split1
  split
  · rename_i n sp S b B
    simp only [Wide, front] at h
    have h2 := h.2.1
    simp; omega
  · rfl

/-- **From size `size d` the rules hold, and no first block of one cell is split, until more than `d` sweeps have
been made**, through any number of rounds. -/
theorem wide_run : ∀ (k d : Nat) (a : AState), Good a → Wide (size d) a → sweeps k a ≤ d →
    ∃ a', iterA k a = some a' ∧ Good a' ∧ cross4 a' = false ∧ split1 a' = false := by
  intro k
  induction k with
  | zero =>
    intro d a hg hw _
    exact ⟨a, rfl, hg, wide_cross4 _ (size_pos d) a hw, wide_split1 _ (size_pos d) a hw⟩
  | succ k ih =>
    intro d a hg hw hs
    obtain ⟨a₁, hn, hg₁⟩ := good_next a hg (wide_cross4 _ (size_pos d) a hw)
    simp only [sweeps, hn] at hs
    simp only [iterA, hn]
    cases hf : a.frame with
    | true =>
      simp only [hf, ↓reduceIte] at hs
      exact ih d a₁ hg₁ (wide_frame _ (size_pos d) a a₁ hf hg hw hn) (by omega)
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hs
      cases d with
      | zero => omega
      | succ d => exact ih d a₁ hg₁ (wide_sweep _ _ (size_pos d) (by simp [size]) a a₁ hf hg hw hn) (by omega)

theorem iterA_from' : ∀ (j k : Nat) (a b : AState), iterA j a = some b → iterA (j + k) a = iterA k b := by
  intro j
  induction j with
  | zero => intro k a b h; simp only [iterA, Option.some.injEq] at h; subst h; simp
  | succ j ih =>
    intro k a b h
    rw [show j + 1 + k = (j + k) + 1 by omega]
    simp only [iterA] at h ⊢
    cases e : next a with
    | none => rw [e] at h; cases h
    | some a' => rw [e] at h; exact ih k a' b h

theorem iterA_take' : ∀ (k m : Nat) (a a' : AState), iterA (k + m) a = some a' → ∃ a₁, iterA k a = some a₁ := by
  intro k
  induction k with
  | zero => intro m a a' _; exact ⟨a, rfl⟩
  | succ k ih =>
    intro m a a' h
    rw [show k + 1 + m = (k + m) + 1 by omega] at h
    simp only [iterA] at h ⊢
    cases e : next a with
    | none => rw [e] at h; cases h
    | some b => rw [e] at h; exact ih m b a' h

/-- **A halt needs many sweeps from a wide state.**  If the Turing machine halts from blank tape and the run is at a
good state of size `size d` at move `i`, then more than `d` sweeps follow. -/
theorem halt_needs_sweeps (h : HaltsFromBlank) (i d : Nat) (a : AState) (hi : iterA i start = some a) (hg : Good a)
    (hw : Wide (size d) a) : ∃ k, d < sweeps k a := by
  apply Classical.byContradiction
  intro hn
  apply no_halt_of_atm _ h
  intro k
  obtain ⟨b, hb, _⟩ := wide_run k d a hg hw (by
    apply Classical.byContradiction; intro hk; exact hn ⟨k, by omega⟩)
  have := iterA_from' i k _ _ hi
  rw [hb, Nat.add_comm] at this
  exact iterA_take' k i _ _ this

end H97059
