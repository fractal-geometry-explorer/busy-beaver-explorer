import Machine
import TM.RLE

/-!
# Trips into the tape, by the word

Away from its fronts the tape of this machine is a word over two symbols, `X = 101110` and `W = 1011110`.  A *trip* starts with the head in
state B at a cut of the tape and ends when it goes back over the cut in state F; it leaves `10` or `110` on top, and we say that it *hands back*
X or W (`Trip`).  A word in front of a cut hands back its first symbol and takes over, at its far end, the symbol that the rest hands back
(`trip_word`): every trip shifts it by one place.  So many trips at once through a word are no work at all (`trips_word`).

What is left are the fronts, short pieces of tape between the words.  `Loc` says what one of them does in `n` trips with the word right of it:
which part it uses up, how many of the trips go on to the rest, and which symbols it adds to the word on its left.  Such facts can be put
together and repeated.  `go` finds them for single trips by running the machine.
-/

namespace H23160

open TM

/-- The symbols: `false` is X, `true` is W. -/
def cells : Bool → List Bool
  | false => [true, false, true, true, true, false]
  | true => [true, false, true, true, true, true, false]

/-- What a trip leaves on top when it hands back a symbol. -/
def top : Bool → List Bool
  | false => [true, false]
  | true => [true, true, false]

def cellsW (w : List Bool) : List Bool := w.flatMap cells

def word (w : List Bool) (U : Tape) : Tape := app (cellsW w) U

theorem app2 (u v : List Bool) (T : Tape) : app (u ++ v) T = app u (app v T) := (app_app u v T).symm

theorem app_word (w : List Bool) (U : Tape) : app (cellsW w) U = word w U := rfl
theorem word_nil (U : Tape) : word [] U = U := rfl
theorem word_cons (s : Bool) (w : List Bool) (U : Tape) : word (s :: w) U = app (cells s) (word w U) := by
  simp [word, cellsW, app2]
theorem word_append (v w : List Bool) (U : Tape) : word (v ++ w) U = word v (word w U) := by simp [word, cellsW, app2]

def Trip (U : Tape) (r : Bool) (U' : Tape) : Prop :=
  ∀ L : Tape, ReachGe trans ⟨L, U, .B⟩ ⟨tail L, cons (L 0) (app (top r) U'), .F⟩ 1

/-- Trips one after the other, with the symbols that they hand back. -/
inductive Trips : List Bool → Tape → Tape → Prop
  | nil (U : Tape) : Trips [] U U
  | cons {r : Bool} {rs : List Bool} {U V U' : Tape} (h : Trip U r V) (t : Trips rs V U') : Trips (r :: rs) U U'

theorem Trips.append {r s : List Bool} {U V U' : Tape} (h : Trips r U V) (h' : Trips s V U') : Trips (r ++ s) U U' := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h (ih h')

theorem Trips.split {r s : List Bool} {U U' : Tape} (h : Trips (r ++ s) U U') : ∃ V, Trips r U V ∧ Trips s V U' := by
  induction r generalizing U with
  | nil => exact ⟨U, .nil U, h⟩
  | cons x r ih =>
    cases h with
    | cons h t => obtain ⟨V, h₁, h₂⟩ := ih t; exact ⟨V, .cons h h₁, h₂⟩

/-! ## One trip into a few cells -/

inductive Out where
  | more                              -- the head wants to go on to the right, but not as a trip into the rest
  | rest                              -- a trip into the rest starts, and what that hands back is not given
  | ok (c : List Bool) (d : Bool)     -- back over the cut: the cells, and whether there was a trip into the rest

/-- The head in the cells `l` (left of it, nearest first) and `r`.  `ret`: what a trip into the rest hands back; `d`: there was one.
`left`: these cells are the left end of the tape, and the trip is over when F stands on the blank left of them. -/
def go (left : Bool) (ret : Option Bool) : Nat → List Bool → List Bool → St → Bool → Out
  | 0, _, _, _, _ => .more
  | n + 1, l, [], q, d =>
    if q = .B ∧ d = false then
      match ret, l with
      | none, _ => .rest
      | _, [] => .more
      | some k, c :: l => go left ret n l (c :: top k) .F true
    else .more
  | n + 1, l, v :: r, q, d =>
    match trans q v with
    | none => .more
    | some (w, .R, q) => go left ret n (w :: l) r q d
    | some (w, .L, q) =>
      match l with
      | c :: l => go left ret n l (c :: w :: r) q d
      | [] => if q = .F then .ok (w :: r) d else if left then go left ret n [] (false :: w :: r) q d else .more

theorem tail_blank : tail blank = blank := rfl

theorem go_ok {left : Bool} {ret : Option Bool} {U U' : Tape} (hU : ∀ k, ret = some k → Trip U k U') : ∀ (n : Nat) (l r : List Bool)
    (q : St) (d : Bool) {c : List Bool} {d' : Bool}, go left ret n l r q d = .ok c d' → ∀ L : Tape, (left = true → L = blank) →
    ReachGe trans ⟨app l L, app r (if d then U' else U), q⟩ ⟨tail L, cons (L 0) (app c (if d' then U' else U)), .F⟩ 1 := by
  intro n
  induction n with
  | zero => intro l r q d c d' h; simp [go] at h
  | succ n ih =>
    intro l r q d c d' h L hL
    cases r with
    | nil =>
      simp only [go] at h
      split at h
      · next hq =>
        obtain ⟨rfl, rfl⟩ := hq
        split at h
        · cases h
        · cases h
        · next k x l =>
          have h₁ := hU k rfl (app (x :: l) L)
          have h₂ := ih l (x :: top k) .F true h L hL
          exact (h₁.trans trans h₂).mono trans (by omega)
      · cases h
    | cons v r =>
      simp only [go] at h
      cases ht : trans q v with
      | none => simp [ht] at h
      | some p =>
        obtain ⟨w, e, q'⟩ := p
        cases e with
        | R =>
          simp only [ht] at h
          have e : TM.steps trans 1 ⟨app l L, app (v :: r) (if d then U' else U), q⟩ = some ⟨app (w :: l) L, app r (if d then U' else U), q'⟩ := by
            simp [TM.steps, TM.step, app, ht]
          exact ((ReachGe.of_steps trans e).trans trans (ih _ _ _ _ h L hL)).mono trans (by omega)
        | L =>
          simp only [ht] at h
          cases l with
          | cons x l =>
            have e : TM.steps trans 1 ⟨app (x :: l) L, app (v :: r) (if d then U' else U), q⟩ =
                some ⟨app l L, app (x :: w :: r) (if d then U' else U), q'⟩ := by simp [TM.steps, TM.step, app, ht]
            exact ((ReachGe.of_steps trans e).trans trans (ih _ _ _ _ h L hL)).mono trans (by omega)
          | nil =>
            have e : TM.steps trans 1 ⟨app [] L, app (v :: r) (if d then U' else U), q⟩ =
                some ⟨tail L, cons (L 0) (app (w :: r) (if d then U' else U)), q'⟩ := by simp [TM.steps, TM.step, app, ht]
            simp only at h
            split at h
            · next hq => cases h; subst hq; exact ReachGe.of_steps trans e
            · split at h
              · next hl =>
                have := hL hl; subst this
                have h₂ := ih [] (false :: w :: r) q' d h blank (fun _ => rfl)
                exact ((ReachGe.of_steps trans e).trans trans h₂).mono trans (by omega)
              · cases h

/-- What a trip leaves on top, taken off. -/
def untop : List Bool → Option (Bool × List Bool)
  | true :: false :: c => some (false, c)
  | true :: true :: false :: c => some (true, c)
  | _ => none

theorem untop_ok {c c' : List Bool} {r : Bool} (h : untop c = some (r, c')) : c = top r ++ c' := by
  unfold untop at h
  split at h <;> simp_all [top] <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

/-- The cells `f` after one trip into them: what they hand back and what they are then. -/
def one (f : List Bool) (ret : Option Bool) : Option (Bool × List Bool × Bool) :=
  match go false ret 5000 [] f .B false with
  | .ok c d => (untop c).map fun p => (p.1, p.2, d)
  | _ => none

theorem one_ok {f : List Bool} {ret : Option Bool} {o d : Bool} {c : List Bool} (h : one f ret = some (o, c, d)) {U U' : Tape}
    (hU : ∀ k, ret = some k → Trip U k U') : Trip (app f U) o (app c (if d then U' else U)) := by
  unfold one at h
  split at h
  · next c₀ d₀ hg =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨o', c'⟩, hp, he⟩ := h
    cases he
    intro L
    have := go_ok hU _ _ _ _ _ hg L (by simp)
    rw [untop_ok hp, app2] at this
    exact this
  · cases h

/-! ## Words -/

/-- A symbol hands itself back and becomes the symbol that the rest hands back. -/
theorem trip_sym (s : Bool) {r : Bool} {U U' : Tape} (h : Trip U r U') : Trip (app (cells s) U) s (app (cells r) U') := by
  have : ∀ s r : Bool, one (cells s) (some r) = some (s, cells r, true) := by decide
  have := one_ok (this s r) (U := U) (U' := U') (by intro k hk; cases hk; exact h)
  simpa using this

theorem trip_word (s : Bool) (w : List Bool) {r : Bool} {U U' : Tape} (h : Trip U r U') : Trip (word (s :: w) U) s (word (w ++ [r]) U') := by
  induction w generalizing s with
  | nil => simpa [word_cons, word_nil] using trip_sym s h
  | cons t w ih =>
    have := trip_sym s (ih t)
    rwa [← word_cons, ← word_cons] at this

theorem trips_word {rs : List Bool} {U U' : Tape} (h : Trips rs U U') : ∀ w : List Bool,
    Trips ((w ++ rs).take rs.length) (word w U) (word ((w ++ rs).drop rs.length) U') := by
  induction h with
  | nil U => intro w; simpa using Trips.nil _
  | @cons r rs U V U' h t ih =>
    intro w
    cases w with
    | nil => simpa [word_nil] using Trips.cons h t
    | cons s w =>
      have := ih (w ++ [r])
      rw [List.append_assoc, List.singleton_append] at this
      simpa using Trips.cons (trip_word s w h) this

/-! ## Facts about half lines -/

/-- The configuration at the left end: F on the blank left of everything. -/
def C (T : Tape) : Cfg St := ⟨blank, cons false T, .F⟩

/-- `n` trips into `U`, with a word of at least `g` symbols in front of it: they add the symbols `e` to that word, and `U` becomes `U'`.
(`e` can be shorter than `n` when the cut moves to the left, and longer when it moves to the right.)  For the left end of the tape (`left`) there is no
word in front, and the head makes the `n` trips by itself. -/
def Rel (left : Bool) (g n : Nat) (U : Tape) (e : List Bool) (U' : Tape) : Prop :=
  if left then e = [] ∧ ReachGe trans (C U) (C U') n
  else ∀ w : List Bool, g ≤ w.length → n ≤ w.length + e.length ∧
    Trips ((w ++ e).take n) (word w U) (word ((w ++ e).drop n) U')

theorem Rel.of_trips {S : List Bool} {U U' : Tape} (h : Trips S U U') : Rel false 0 S.length U S U' := by
  simp only [Rel, Bool.false_eq_true, ite_false]
  exact fun w _ => ⟨by omega, trips_word h w⟩

theorem Rel.refl (left : Bool) (U : Tape) : Rel left 0 0 U [] U := by
  cases left
  · exact Rel.of_trips (.nil U)
  · exact ⟨rfl, ReachGe.refl trans _⟩

theorem Rel.seq {left : Bool} {g g₁ g₂ n₁ n₂ : Nat} {U V U' : Tape} {e₁ e₂ : List Bool} (h₁ : Rel left g₁ n₁ U e₁ V) (h₂ : Rel left g₂ n₂ V e₂ U')
    (hg : g₁ ≤ g) (hg' : g₂ + n₁ ≤ g + e₁.length) : Rel left g (n₁ + n₂) U (e₁ ++ e₂) U' := by
  cases left with
  | true =>
    obtain ⟨rfl, a⟩ := h₁; obtain ⟨rfl, b⟩ := h₂
    exact ⟨rfl, a.trans trans b⟩
  | false =>
    simp only [Rel, Bool.false_eq_true, ite_false] at *
    intro w hw
    obtain ⟨a, ha⟩ := h₁ w (by omega)
    have hl : ((w ++ e₁).drop n₁).length = w.length + e₁.length - n₁ := by simp
    obtain ⟨b, hb⟩ := h₂ _ (by rw [hl]; omega)
    rw [hl] at b
    have e : (w ++ e₁).drop n₁ ++ e₂ = (w ++ (e₁ ++ e₂)).drop n₁ := by
      rw [← List.append_assoc w, List.drop_append_of_le_length (l₁ := w ++ e₁) (by simpa using a)]
    rw [e, List.drop_drop] at hb
    refine ⟨by simp; omega, ?_⟩
    have := ha.append hb
    rw [List.take_add]
    have e' : (w ++ e₁).take n₁ = (w ++ (e₁ ++ e₂)).take n₁ := by
      rw [← List.append_assoc w, List.take_append_of_le_length (l₁ := w ++ e₁) (by simpa using a)]
    rwa [e'] at this

theorem Rel.mono {left : Bool} {g g' n : Nat} {U U' : Tape} {e : List Bool} (h : Rel left g n U e U') (hg : g ≤ g') : Rel left g' n U e U' := by
  cases left with
  | true => exact h
  | false =>
    simp only [Rel, Bool.false_eq_true, ite_false] at *
    exact fun w hw => h w (by omega)

/-- Symbols at the near end of what is left count as added. -/
theorem Rel.out {g n : Nat} {U U' : Tape} {e t : List Bool} (h : Rel false g n U e (word t U')) : Rel false g n U (e ++ t) U' := by
  simp only [Rel, Bool.false_eq_true, ite_false] at *
  intro w hw
  obtain ⟨a, ha⟩ := h w hw
  refine ⟨by simp; omega, ?_⟩
  rw [← word_append, ← List.drop_append_of_le_length (l₁ := w ++ e) (by simpa using a), ← List.take_append_of_le_length (l₂ := t) (l₁ := w ++ e) (by simpa using a),
    List.append_assoc] at ha
  exact ha

/-- And the last added symbols can be counted as part of it again, if enough others stay. -/
theorem Rel.pull {g g' n : Nat} {U U' : Tape} {e t : List Bool} (h : Rel false g n U (e ++ t) U') (hg : g ≤ g') (hn : n ≤ g' + e.length) :
    Rel false g' n U e (word t U') := by
  simp only [Rel, Bool.false_eq_true, ite_false] at *
  intro w hw
  obtain ⟨a, ha⟩ := h w (by omega)
  refine ⟨by omega, ?_⟩
  rw [← word_append, ← List.drop_append_of_le_length (l₁ := w ++ e) (by simp; omega), ← List.take_append_of_le_length (l₂ := t) (l₁ := w ++ e) (by simp; omega),
    List.append_assoc]
  exact ha

/-! ## What one front does -/

/-- The front `f` with the word `K` right of it: in `n` trips it adds `e` to the word on its left (which has at least `g` symbols) and sends `d` trips into
the rest `U`; then it is `f'`, with the word `K'` and what the rest hands back. -/
def Loc (left : Bool) (g n : Nat) (f K : List Bool) (d : Nat) (e f' K' : List Bool) : Prop :=
  ∀ (S : List Bool) (U U' : Tape), S.length = d → Trips S U U' → Rel left g n (app f (word K U)) e (app f' (word (K' ++ S) U'))

theorem Loc.refl (left : Bool) (f K : List Bool) : Loc left 0 0 f K 0 [] f K := by
  intro S U U' hS h
  cases h with
  | nil => simpa using Rel.refl left _
  | cons _ _ => simp at hS

/-- More of the word on the right. -/
theorem Loc.frame {left : Bool} {g n d : Nat} {f K e f' K' : List Bool} (h : Loc left g n f K d e f' K') (t : List Bool) :
    Loc left g n f (K ++ t) d e f' (K' ++ t) := by
  intro S U U' hS hT
  subst hS
  have := h _ _ _ (by simp) (trips_word hT t)
  rw [← word_append, ← word_append, List.append_assoc, List.take_append_drop, ← List.append_assoc] at this
  exact this

theorem Loc.seq {left : Bool} {g g₁ g₂ n₁ n₂ d₁ d₂ : Nat} {f f₁ f₂ K K₁ K₂ e₁ e₂ : List Bool} (h₁ : Loc left g₁ n₁ f K d₁ e₁ f₁ K₁)
    (h₂ : Loc left g₂ n₂ f₁ K₁ d₂ e₂ f₂ K₂) (hg : g₁ ≤ g) (hg' : g₂ + n₁ ≤ g + e₁.length) :
    Loc left g (n₁ + n₂) f K (d₁ + d₂) (e₁ ++ e₂) f₂ K₂ := by
  intro S U U' hS hT
  rw [← List.take_append_drop d₁ S] at hT
  obtain ⟨V, a, b⟩ := hT.split
  have r₁ := h₁ _ _ _ (by simp; omega) a
  have r₂ := (h₂.frame (S.take d₁)) _ _ _ (by simp; omega) b
  rw [List.append_assoc, List.take_append_drop] at r₂
  exact r₁.seq r₂ hg hg'

theorem Loc.mono {left : Bool} {g g' n d : Nat} {f K e f' K' : List Bool} (h : Loc left g n f K d e f' K') (hg : g ≤ g') :
    Loc left g' n f K d e f' K' := fun S U U' hS hT => (h S U U' hS hT).mono hg

/-- A word `q` times. -/
def pw (q : Nat) (u : List Bool) : List Bool := (List.replicate q u).flatten

theorem pw_zero (u : List Bool) : pw 0 u = [] := rfl
theorem pw_succ (q : Nat) (u : List Bool) : pw (q + 1) u = u ++ pw q u := by simp [pw, List.replicate_succ]
theorem pw_length (q : Nat) (u : List Bool) : (pw q u).length = q * u.length := by simp [pw]
theorem pw_comm {u v : List Bool} (h : u ++ v = v ++ u) (q : Nat) : pw q u ++ v = v ++ pw q u := by
  induction q with
  | zero => simp [pw_zero]
  | succ q ih => rw [pw_succ, List.append_assoc, ih, ← List.append_assoc, h, List.append_assoc]

/-- **The same thing `q` times**, when the front looks the same after it. -/
theorem Loc.pow {left : Bool} {g n d : Nat} {f u K e : List Bool} (h : Loc left g n f (u ++ K) d e f K) (hc : u ++ K = K ++ u) (q : Nat) :
    Loc left (g + q * (n - e.length)) (q * n) f (pw q u ++ K) (q * d) (pw q e) f K := by
  induction q with
  | zero => simpa [pw_zero] using (Loc.refl left f K).mono (Nat.zero_le g)
  | succ q ih =>
    have a := h.frame (pw q u)
    rw [show u ++ K ++ pw q u = pw (q + 1) u ++ K by rw [pw_succ, List.append_assoc, List.append_assoc, pw_comm hc],
      ← pw_comm hc] at a
    have hm : (q + 1) * (n - e.length) = q * (n - e.length) + (n - e.length) := Nat.succ_mul _ _
    have := a.seq ih (g := g + (q + 1) * (n - e.length)) (by omega) (by omega)
    rw [← pw_succ, Nat.add_comm n, Nat.add_comm d, ← Nat.succ_mul, ← Nat.succ_mul] at this
    exact this

/-- The same with something else in front of the part that is repeated. -/
theorem Loc.powA {left : Bool} {g n d c m : Nat} {f A u e : List Bool} (h : Loc left g n f (A ++ pw (c + m) u) d e f (A ++ pw m u)) (q : Nat) :
    Loc left (g + q * (n - e.length)) (q * n) f (A ++ pw (q * c + m) u) (q * d) (pw q e) f (A ++ pw m u) := by
  have add : ∀ i j : Nat, pw (i + j) u = pw i u ++ pw j u := by
    intro i j
    induction i with
    | zero => simp [pw_zero]
    | succ i ih => rw [Nat.add_right_comm, pw_succ, pw_succ, ih, List.append_assoc]
  induction q with
  | zero => simpa [pw_zero] using (Loc.refl left f _).mono (Nat.zero_le g)
  | succ q ih =>
    have a := h.frame (pw (q * c) u)
    rw [List.append_assoc, List.append_assoc, ← add, ← add, show c + m + q * c = (q + 1) * c + m by rw [Nat.succ_mul]; omega, Nat.add_comm m] at a
    have hm : (q + 1) * (n - e.length) = q * (n - e.length) + (n - e.length) := Nat.succ_mul _ _
    have := a.seq ih (g := g + (q + 1) * (n - e.length)) (by omega) (by omega)
    rw [← pw_succ, Nat.add_comm n, Nat.add_comm d, ← Nat.succ_mul, ← Nat.succ_mul] at this
    exact this

/-- The rest hands back `E` in `d` trips (more or less, see `Rel`), and the word `v` stands between. -/
theorem Loc.join {left : Bool} {g n d g' : Nat} {f K e f' K' v E : List Bool} {U U' : Tape} (h : Loc left g n f K d e f' K')
    (hU : Rel false g' d U E U') (hv : g' ≤ v.length) : Rel left g n (app f (word (K ++ v) U)) e (app f' (word (K' ++ v ++ E) U')) := by
  simp only [Rel, Bool.false_eq_true, ite_false] at hU
  obtain ⟨a, b⟩ := hU v hv
  have := h _ _ _ (by simp; omega) b
  rw [← word_append, ← word_append, List.append_assoc, List.take_append_drop, ← List.append_assoc] at this
  exact this

/-- One trip, found by running the machine: the symbols `K` are known on the right. -/
theorem Loc.of_one {f K c : List Bool} {o : Bool} (h : one (f ++ cellsW K) none = some (o, c, false)) : Loc false 0 1 f K 0 [o] c [] := by
  intro S U U' hS hT
  cases hT with
  | cons _ _ => simp at hS
  | nil =>
    have := one_ok h (U := U) (U' := U) (by simp)
    rw [app2, app_word] at this
    simpa [word_nil] using Rel.of_trips (.cons this (.nil _))

/-- One trip that goes on into the rest. -/
theorem Loc.of_one_rest {f K c : List Bool} {o k : Bool} (h : one (f ++ cellsW K) (some k) = some (o, c, true)) : Loc false 0 1 f (K ++ [k]) 1 [o] c [] := by
  intro S U U' hS hT
  cases hT with
  | nil => simp at hS
  | cons t t' =>
    cases t' with
    | cons _ _ => simp at hS
    | nil =>
      next r =>
      have := one_ok h (U := word [k] U) (U' := word [r] U') (by intro k' hk; cases hk; exact trip_word k [] t)
      rw [app2, app_word] at this
      rw [word_append]
      simpa using Rel.of_trips (.cons this (.nil _))

/-- The same at the left end of the tape. -/
def oneL (f : List Bool) (ret : Option Bool) : Option (List Bool × Bool) :=
  match go true ret 5000 [] (false :: f) .F false with
  | .ok c d => some (c, d)
  | _ => none

theorem oneL_ok {f : List Bool} {ret : Option Bool} {d : Bool} {c : List Bool} (h : oneL f ret = some (c, d)) {U U' : Tape}
    (hU : ∀ k, ret = some k → Trip U k U') : ReachGe trans (C (app f U)) (C (app c (if d then U' else U))) 1 := by
  unfold oneL at h
  split at h
  · next hg => cases h; exact go_ok hU _ _ _ _ _ hg blank (fun _ => rfl)
  · cases h

theorem Loc.of_oneL {f K c : List Bool} (h : oneL (f ++ cellsW K) none = some (c, false)) : Loc true 0 1 f K 0 [] c [] := by
  intro S U U' hS hT
  cases hT with
  | cons _ _ => simp at hS
  | nil =>
    have := oneL_ok h (U := U) (U' := U) (by simp)
    rw [app2, app_word] at this
    exact ⟨rfl, by simpa [word_nil] using this⟩

theorem Loc.of_oneL_rest {f K c : List Bool} {k : Bool} (h : oneL (f ++ cellsW K) (some k) = some (c, true)) : Loc true 0 1 f (K ++ [k]) 1 [] c [] := by
  intro S U U' hS hT
  cases hT with
  | nil => simp at hS
  | cons t t' =>
    cases t' with
    | cons _ _ => simp at hS
    | nil =>
      next r =>
      have := oneL_ok h (U := word [k] U) (U' := word [r] U') (by intro k' hk; cases hk; exact trip_word k [] t)
      rw [app2, app_word] at this
      rw [word_append]
      exact ⟨rfl, by simpa using this⟩

/-- Cells of the front that are symbols: on its left they go to the word there. -/
theorem Loc.out {g n d : Nat} {f K e t f' K' : List Bool} (h : Loc false g n f K d e (cellsW t ++ f') K') : Loc false g n f K d (e ++ t) f' K' := by
  intro S U U' hS hT
  have := h S U U' hS hT
  rw [app2] at this
  exact this.out

theorem Loc.pull {g g' n d : Nat} {f K e t f' K' : List Bool} (h : Loc false g n f K d (e ++ t) f' K') (hg : g ≤ g') (hn : n ≤ g' + e.length) :
    Loc false g' n f K d e (cellsW t ++ f') K' := by
  intro S U U' hS hT
  rw [app2]
  exact (h S U U' hS hT).pull hg hn

/-- On its right they go to the word there. -/
theorem Loc.back {left : Bool} {g n d : Nat} {f K e t f' K' : List Bool} (h : Loc left g n f K d e (f' ++ cellsW t) K') : Loc left g n f K d e f' (t ++ K') := by
  intro S U U' hS hT
  have := h S U U' hS hT
  rw [app2, show app (cellsW t) (word (K' ++ S) U') = word t (word (K' ++ S) U') from rfl, ← word_append, ← List.append_assoc] at this
  exact this

/-! ## The blank end -/

/-- X and then blank tape: hands back W for ever. -/
def E : Tape := app (cells false) blank

theorem app_blanks (n : Nat) : app (List.replicate n false) blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, app_cons, ih, cons_false_blank]

theorem trip_end : Trip E true E := by
  have h : one (cells false ++ List.replicate 9 false) none = some (true, cells false ++ List.replicate 6 false, false) := by decide
  have := one_ok h (U := blank) (U' := blank) (by simp)
  simp only [app2, app_blanks, Bool.false_eq_true, ite_false] at this
  exact this

theorem rel_end (n : Nat) : Rel false 0 n E (List.replicate n true) E := by
  have : Trips (List.replicate n true) E E := by
    induction n with
    | zero => exact .nil _
    | succ n ih => exact .cons trip_end ih
  simpa using Rel.of_trips this

end H23160
