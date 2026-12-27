import Tokens

/-!
# A checked accelerated simulator for the table of 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE

`Tokens.lean` has the rules and the jumps for every size.  Here they are put together to a program that is right whatever
it does: it only makes moves that are proved, and it stops where it has none.

* `ask n s` makes `n` calls of the word `s`.  The answer is the word after them, or the number `v < n` of calls that came back
  in state E and the word after one more call, which comes back in state C or D (`ask_ok`).  The digit `c` in front of `s`
  passes on `2^c` calls for two of its own, so all calls of a word are made in one pass.  When a call of `s` comes back in
  another state, the digit is in the middle of a count; what it does then is run rule by rule (`run1`), with the same
  program for the calls that it still makes;
* `eat_sound`: E in front of a digit goes through a whole stretch of gaps at once, with the calls of the word behind it added
  up to one number;
* `desc_sound`: when the word only answers `T` of the calls a digit asks for, every 1 in the binary digits of `T` leaves one
  gap;
* `go_sound`: `go k f 0 = some t` shows that the machine runs at least `t` steps from `f` without a halt.  One of the `k`
  moves goes from blank tape on the left to blank tape on the left, so a few hundred moves are enough.

`runs_of_reaches` is for three start states: three holdouts have this table (`Starts.lean`).  Hand-written.
-/

namespace H131953

open TM

/-! ## Frames on any tape on the left -/

/-- The frame with the gaps `X` behind its own. -/
def Fr.on (f : Fr) (X : List Nat) : Fr := ⟨f.k, f.L ++ X, f.R⟩

/-- A run from `f` to `g` that does not look behind the gaps of `f`. -/
def Rel (n : Nat) (f g : Fr) : Prop := ∀ X, Reach n (f.on X) (g.on X)

theorem Rel.refl (f : Fr) : Rel 0 f f := fun _ => .refl _

theorem Rel.trans {a b : Nat} {f g h : Fr} (h₁ : Rel a f g) (h₂ : Rel b g h) : Rel (a + b) f h :=
  fun X => (h₁ X).trans (h₂ X)

theorem Rel.mono {a b : Nat} {f g : Fr} (h : Rel a f g) (hb : b ≤ a) : Rel b f g := fun X => (h X).mono hb

/-- A run from state B to another state has a step. -/
theorem Rel.pos {f g : Fr} (h : Rel 0 f g) (hf : f.k = .b) (hg : g.k ≠ .b) : Rel 1 f g := by
  intro X
  obtain ⟨t, _, h1⟩ := h X
  refine ⟨t, ?_, h1⟩
  cases t with
  | zero =>
    exfalso
    have h2 : (f.on X).cfg = (g.on X).cfg := Option.some.inj h1
    obtain ⟨kf, Lf, Rf⟩ := f
    obtain ⟨kg, Lg, Rg⟩ := g
    cases hf
    have h3 := congrArg Cfg.st h2
    cases kg with
    | b => exact hg rfl
    | e => cases h3
    | c => cases h3
    | d => cases h3
  | succ t => omega

/-! ## Long jumps -/

/-- E goes through the gaps `L` in front of the digit `c` with at most `h` calls of the word behind it.  The answer is the
rest of the gaps, the digit and the calls made. -/
def eat : Nat → Nat → List Nat → Nat → Nat → List Nat × Nat × Nat
  | 0, _, L, c, t => (L, c, t)
  | _ + 1, _, [], c, t => ([], c, t)
  | fuel + 1, h, g :: L, c, t =>
    if g = 1 then eat fuel h L (c + 1) t
    else if g = 0 then (g :: L, c, t)
    else
      let m := min (g / 2) ((h - t) >>> c + 1).log2
      let t := t + (1 <<< (c + m) - 1 <<< c)
      if m = g / 2 ∧ g % 2 = 1 then eat fuel h L (c + m + 1) t else ((g - 2 * m) :: L, c + m, t)

theorem eat_sound : ∀ (fuel h : Nat) (L : List Nat) (c t : Nat), ∃ n, (eat fuel h L c t).2.2 = t + n ∧
    ∀ U V, Calls n U V → Rel n (.e L ((2 * c + 1) :: U))
      (.e (eat fuel h L c t).1 ((2 * (eat fuel h L c t).2.1 + 1) :: V)) := by
  have triv : ∀ (L : List Nat) (c t : Nat), ∃ n, t = t + n ∧ ∀ U V, Calls n U V →
      Rel n (.e L ((2 * c + 1) :: U)) (.e L ((2 * c + 1) :: V)) := by
    intro L c t
    refine ⟨0, rfl, fun U V h => ?_⟩
    cases h
    exact .refl _
  intro fuel h
  induction fuel with
  | zero => intro L c t; exact triv L c t
  | succ fuel ih =>
    intro L c t
    cases L with
    | nil => exact triv [] c t
    | cons g L =>
      rw [eat]
      split
      · next hg =>
        subst hg
        obtain ⟨n, h1, h2⟩ := ih L (c + 1) t
        exact ⟨n, h1, fun U V hU X => ((rule_e1 (2 * c + 1) (L ++ X) U).trans (h2 U V hU X)).mono (by omega)⟩
      · split
        · exact triv (g :: L) c t
        · simp only [Nat.shiftLeft_eq, Nat.one_mul]
          generalize hm : min (g / 2) ((h - t) >>> c + 1).log2 = m
          have hmg : 2 * m ≤ g := by omega
          have step : ∀ U V, Calls (2 ^ (c + m) - 2 ^ c) U V → Rel (2 ^ (c + m) - 2 ^ c)
              (.e (g :: L) ((2 * c + 1) :: U)) (.e ((g - 2 * m) :: L) ((2 * (c + m) + 1) :: V)) := by
            intro U V hU X
            have h1 := climb m c (g - 2 * m) (L ++ X) U V hU
            rwa [Nat.sub_add_cancel hmg] at h1
          split
          · next hc =>
            obtain ⟨n, h1, h2⟩ := ih L (c + m + 1) (t + (2 ^ (c + m) - 2 ^ c))
            refine ⟨2 ^ (c + m) - 2 ^ c + n, by omega, fun U V hU X => ?_⟩
            obtain ⟨W, h3, h4⟩ := Calls.split _ hU
            have h5 := step U W h3
            rw [show g - 2 * m = 1 by omega] at h5
            exact (((h5 X).trans (rule_e1 _ (L ++ X) W)).trans (h2 W V h4 X)).mono (by omega)
          · exact ⟨_, rfl, step⟩

/-- The gaps and the digit after `T` calls: one new gap for every 1 in the binary digits of `T`. -/
def desc : Nat → Nat → List Nat → Nat → Option (List Nat × Nat)
  | 0, _, _, _ => none
  | fuel + 1, T, L, c =>
    if T = 0 then some (L, c) else
      let m := T.log2
      if m < c then desc fuel (T - 1 <<< m) ((2 * (c - m) - 1) :: L) m else none

theorem desc_sound : ∀ (fuel T : Nat) (L : List Nat) (c : Nat) (L' : List Nat) (c' : Nat), desc fuel T L c = some (L', c') →
    ∀ U V, Calls T U V → Rel T (.b (0 :: (2 * c + 2) :: L) U) (.b (0 :: (2 * c' + 2) :: L') V)
  | 0, _, _, _, _, _, h => by cases h
  | fuel + 1, T, L, c, L', c', h => by
    intro U V hU
    rw [desc] at h
    split at h
    · next h0 => cases h; subst h0; cases hU; exact .refl _
    · next h0 =>
      simp only [Nat.shiftLeft_eq, Nat.one_mul] at h
      split at h
      · next hm =>
        have hle := Nat.log2_self_le h0
        obtain ⟨W, h1, h2⟩ := Calls.split (2 ^ T.log2) (n := T - 2 ^ T.log2) (hU.cast (by omega))
        exact fun X => ((desc_one hm (L ++ X) U W h1).trans (desc_sound fuel _ _ _ _ _ h W V h2 X)).mono (by omega)
      · cases h

/-! ## The rules as a program -/

/-- One rule at a B frame. -/
def ruleB (L R : List Nat) : Fr :=
  match R with
  | [] => .c L []
  | 0 :: R => .c L R
  | 1 :: R => .b (0 :: (hd R + 1) :: L) R.tail
  | (b + 2) :: R => .e L (1 :: b :: R)

/-- One rule at an E frame. -/
def ruleE (L R : List Nat) : Option Fr :=
  match L with
  | [] => none
  | 0 :: L => some (.c L R)
  | 1 :: L => some (.e L ((hd R + 2) :: R.tail))
  | (g + 2) :: L => some (.b (0 :: (hd R + 1) :: g :: L) R.tail)

theorem ruleB_sound (L R : List Nat) : Rel 0 (.b L R) (ruleB L R) := by
  intro X
  unfold ruleB
  split
  · exact (rule_b_nil _).mono (by omega)
  · exact (rule_b0 _ _).mono (by omega)
  · exact (rule_b1 _ _).mono (by omega)
  · exact (rule_free _ _ _).mono (by omega)

theorem ruleE_sound {L R : List Nat} {g : Fr} (h : ruleE L R = some g) : Rel 0 (.e L R) g := by
  intro X
  unfold ruleE at h
  split at h <;> cases h
  · exact (rule_e0 _ _).mono (by omega)
  · cases R with
    | nil => exact (rule_e1_nil _).mono (by omega)
    | cons b R => exact (rule_e1 _ _ _).mono (by omega)
  · exact (rule_e _ _ _).mono (by omega)

/-! ## Calls of a word, as many as it answers -/

/-- The answer of a word: it is `s` after all the calls; or `v` calls came back in state E, the next one in state `k`, and
then the word is `s`; or the program gave up. -/
inductive Ans where
  | done (s : List Nat)
  | fail (v : Nat) (k : K) (s : List Nat)
  | stop

def AnsOk (n : Nat) (s : List Nat) : Ans → Prop
  | .done s' => Calls n s s'
  | .fail v k s' => k ≠ .b ∧ v < n ∧ ∃ w, Calls v s w ∧ Rel 1 (.b [] w) ⟨k, [], s'⟩
  | .stop => True

/-- Fuel that does not run out. -/
abbrev lots : Nat := 10 ^ 15

/-- The calls that E in front of the digit `c` and the gaps `L` asks for. -/
def wants : List Nat → Nat → Nat → Nat
  | [], _, t => t
  | g :: L, c, t =>
    if g = 0 then t
    else
      let t := if g = 1 then t else t + (1 <<< (c + g / 2) - 1 <<< c)
      if g % 2 = 1 then wants L (c + g / 2 + 1) t else t

section
variable (ask : Nat → List Nat → Ans)

/-- B behind the gap `2 c + 2`, which asks for `2^c` calls of `R`. -/
def needB (L : List Nat) (c : Nat) (R : List Nat) : Option Fr :=
  match ask (1 <<< c) R with
  | .done s => some (.e L ((2 * c + 3) :: s))
  | .fail v k s =>
    match desc lots v L c with
    | some (L', c') => some ⟨k, 0 :: (2 * c' + 2) :: L', s⟩
    | none => none
  | .stop => none

/-- E in front of the digit `c` and the gaps `L`. -/
def needE (L : List Nat) (c : Nat) (U : List Nat) : Option Fr :=
  let T := wants L c 0
  match ask T U with
  | .done s =>
    let r := eat lots T L c 0
    if r.2.2 = T then some (.e r.1 ((2 * r.2.1 + 1) :: s)) else none
  | .fail v k s =>
    let r := eat lots v L c 0
    if r.2.2 ≤ v then
      match r.1 with
      | (g + 2) :: M =>
        match desc lots (v - r.2.2) (g :: M) r.2.1 with
        | some (L', c') => some ⟨k, 0 :: (2 * c' + 2) :: L', s⟩
        | none => none
      | _ => none
    else none
  | .stop => none

/-- A move that does not look behind the gaps of the frame. -/
def move (f : Fr) : Option Fr :=
  match f.k, f.L with
  | .c, 0 :: L => some (.d L f.R)
  | .c, (g + 1) :: L => some (.e (g :: L) (1 :: f.R))
  | .d, (g + 1) :: L => some (.e (g :: L) (0 :: 1 :: f.R))
  | .b, 0 :: (g + 2) :: M =>
    match if g % 2 = 0 then needB ask M (g / 2) f.R else none with
    | some h => some h
    | none => some (ruleB f.L f.R)
  | .b, _ => some (ruleB f.L f.R)
  | .e, (g + 1) :: M =>
    match f.R with
    | b :: U =>
      match if b % 2 = 1 then needE ask ((g + 1) :: M) (b / 2) U else none with
      | some h => some h
      | none => ruleE f.L f.R
    | [] => ruleE f.L f.R
  | .e, L => ruleE L f.R
  | _, _ => none

/-- Moves until the gaps of the frame are used up. -/
def run1 : Nat → Fr → Option Fr
  | 0, _ => none
  | n + 1, f =>
    if f.L.isEmpty ∧ f.k ≠ .b then some f
    else match move ask f with
      | some g => run1 n g
      | none => none

variable {ask}
variable (hask : ∀ n s, AnsOk n s (ask n s))
include hask

theorem needB_sound {L R : List Nat} {c : Nat} {g : Fr} (h : needB ask L c R = some g) :
    Rel 0 (.b (0 :: (2 * c + 2) :: L) R) g := by
  unfold needB at h
  have ha := hask (1 <<< c) R
  split at h
  · next s hs =>
    cases h
    rw [hs, Nat.shiftLeft_eq, Nat.one_mul] at ha
    exact fun X => (exit c (L ++ X) R s ha).mono (Nat.zero_le _)
  · next v k s hs =>
    rw [hs] at ha
    obtain ⟨_, _, w, h1, h2⟩ := ha
    split at h
    · next L' c' hd' =>
      cases h
      exact fun X => ((desc_sound _ _ _ _ _ _ hd' R w h1 X).trans (h2 (0 :: (2 * c' + 2) :: L' ++ X))).mono (by omega)
    · cases h
  · cases h

theorem needE_sound {L U : List Nat} {c : Nat} {g : Fr} (h : needE ask L c U = some g) :
    Rel 0 (.e L ((2 * c + 1) :: U)) g := by
  unfold needE at h
  dsimp only at h
  generalize wants L c 0 = T at h
  have ha := hask T U
  split at h
  · next s hs =>
    rw [hs] at ha
    obtain ⟨n, h1, h2⟩ := eat_sound lots T L c 0
    split at h
    · next ht =>
      cases h
      exact (h2 U s (Calls.cast ha (by omega))).mono (by omega)
    · cases h
  · next v k s hs =>
    rw [hs] at ha
    obtain ⟨_, _, w, h3, h4⟩ := ha
    obtain ⟨n, h1, h2⟩ := eat_sound lots v L c 0
    generalize eat lots v L c 0 = r at h h1 h2
    obtain ⟨L1, c1, t1⟩ := r
    dsimp only at h h1 h2
    split at h
    · next hv =>
      split at h
      · next g' M =>
        split at h
        · next L' c' hd' =>
          cases h
          obtain ⟨W, h5, h6⟩ := Calls.split n (n := v - t1) (h3.cast (by omega))
          exact fun X => ((((h2 U W h5 X).trans (rule_e g' (M ++ X) _)).trans
            (desc_sound _ _ _ _ _ _ hd' W w h6 X)).trans (h4 (0 :: (2 * c' + 2) :: L' ++ X))).mono (by omega)
        · cases h
      · cases h
    · cases h
  · cases h

theorem move_sound {f g : Fr} (h : move ask f = some g) : Rel 0 f g := by
  obtain ⟨k, L, R⟩ := f
  unfold move at h
  dsimp only at h
  split at h
  · cases h; exact fun X => (rule_c0 _ R).mono (by omega)
  · cases h; exact fun X => (rule_c_gap _ _ R).mono (by omega)
  · cases h; exact fun X => (rule_d_gap _ _ R).mono (by omega)
  · next g' M =>
    split at h
    · next h' hj =>
      cases h
      split at hj
      · have := needB_sound hask hj
        rwa [show 2 * (g' / 2) + 2 = g' + 2 by omega] at this
      · cases hj
    · cases h; exact ruleB_sound _ R
  · cases h; exact ruleB_sound _ R
  · next g' M =>
    split at h
    · next b U =>
      split at h
      · next h' hj =>
        cases h
        split at hj
        · have := needE_sound hask hj
          rwa [show 2 * (b / 2) + 1 = b by omega] at this
        · cases hj
      · exact ruleE_sound h
    · exact ruleE_sound h
  · exact ruleE_sound h
  · cases h

theorem run1_sound : ∀ (n : Nat) {f g : Fr}, run1 ask n f = some g → Rel 0 f g ∧ g.L = [] ∧ g.k ≠ .b
  | 0, _, _, h => by cases h
  | n + 1, f, g, h => by
    unfold run1 at h
    split at h
    · next hc => cases h; exact ⟨.refl f, List.isEmpty_iff.mp hc.1, hc.2⟩
    · split at h
      · next f' hm =>
        obtain ⟨h1, h2⟩ := run1_sound n h
        exact ⟨(move_sound hask hm).trans h1, h2⟩
      · cases h

end

/-- `j` more calls before an answer. -/
def Ans.after (j : Nat) : Ans → Ans
  | .done s => .done s
  | .fail v k s => .fail (j + v) k s
  | .stop => .stop

theorem AnsOk.after {j n : Nat} {s w : List Nat} {a : Ans} (h : Calls j s w) (ha : AnsOk n w a) : AnsOk (j + n) s (a.after j) := by
  cases a with
  | done s' => exact h.add ha
  | fail v k s' =>
    obtain ⟨hk, hv, u, h1, h2⟩ := ha
    exact ⟨hk, by omega, u, h.add h1, h2⟩
  | stop => trivial

/-- What comes after `j` calls that came back and one that ended in the frame `f`. -/
def goOn (ask : Nat → List Nat → Ans) (n j : Nat) : Option Fr → Ans
  | some ⟨.e, _, s⟩ => (ask (n - (j + 1)) s).after (j + 1)
  | some f => .fail j f.k f.R
  | none => .stop

/-- `n` calls of a word; the first argument is fuel. -/
def ask : Nat → Nat → List Nat → Ans
  | 0, _, _ => .stop
  | fuel + 1, n, s =>
    if n = 0 then .done s else
      match s with
      | [] => .fail 0 .c []
      | 0 :: s => .fail 0 .c s
      | (b + 2) :: s => (ask fuel (n - 1) (1 :: b :: s)).after 1
      | [1] => goOn (ask fuel) n 0 (run1 (ask fuel) lots (.b [] [1]))
      | 1 :: b :: s =>
        if b % 2 = 1 then
          let c := b / 2
          match ask fuel (((n + 1) / 2) <<< c) s with
          | .done s => if n % 2 = 1 then .done ((b + 2) :: s) else .done (1 :: b :: s)
          | .fail v k s =>
            let q := v >>> c
            match desc lots (v - q <<< c) [] c with
            | some (L, c') => goOn (ask fuel) n (2 * q) (run1 (ask fuel) lots ⟨k, 0 :: (2 * c' + 2) :: L, s⟩)
            | none => .stop
          | .stop => .stop
        else goOn (ask fuel) n 0 (run1 (ask fuel) lots (.b [] (1 :: b :: s)))

theorem goOn_ok {ask : Nat → List Nat → Ans} (hask : ∀ n s, AnsOk n s (ask n s)) {n j : Nat} {s w : List Nat} (hj : j < n)
    (h : Calls j s w) {o : Option Fr} (ho : ∀ f, o = some f → Rel 1 (.b [] w) f ∧ f.L = [] ∧ f.k ≠ .b) :
    AnsOk n s (goOn ask n j o) := by
  cases o with
  | none => trivial
  | some f =>
    obtain ⟨h1, h2, h3⟩ := ho f rfl
    obtain ⟨k, L, R⟩ := f
    cases h2
    cases k with
    | b => exact absurd rfl h3
    | e =>
      have h4 : Calls (j + 1) s R := h.add (.succ (fun X => h1 X) (.zero _))
      have h5 := AnsOk.after h4 (hask (n - (j + 1)) R)
      rwa [show j + 1 + (n - (j + 1)) = n by omega] at h5
    | c => exact ⟨h3, hj, w, h, h1⟩
    | d => exact ⟨h3, hj, w, h, h1⟩

theorem ask_ok : ∀ (fuel n : Nat) (s : List Nat), AnsOk n s (ask fuel n s) := by
  intro fuel
  induction fuel with
  | zero => intro n s; trivial
  | succ fuel ih =>
    intro n s
    have plain : ∀ s, n ≠ 0 → AnsOk n s (goOn (ask fuel) n 0 (run1 (ask fuel) lots (.b [] s))) := fun s h0 =>
      goOn_ok ih (by omega) (.zero s) fun f hf => by
        obtain ⟨h1, h2, h3⟩ := run1_sound ih _ hf
        exact ⟨h1.pos rfl h3, h2, h3⟩
    rw [ask.eq_def]
    dsimp only
    split
    · next h0 => subst h0; exact .zero s
    · next h0 =>
      split
      · exact ⟨by decide, by omega, _, .zero _, fun X => rule_b_nil _⟩
      · exact ⟨by decide, by omega, _, .zero _, fun X => rule_b0 _ _⟩
      · next b s =>
        have h1 := AnsOk.after (.succ (call_free b s) (.zero _)) (ih (n - 1) (1 :: b :: s))
        rwa [show 0 + 1 + (n - 1) = n by omega] at h1
      · exact plain _ h0
      · next b s =>
        split
        · next hb =>
          have eb : b = 2 * (b / 2) + 1 := by omega
          have ha := ih (((n + 1) / 2) <<< (b / 2)) s
          simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at ha ⊢
          split
          · next s' hs =>
            rw [hs] at ha
            split
            · next hn =>
              obtain ⟨w, h1, h2⟩ := Calls.split _ (Calls.cast ha (show _ = n / 2 * 2 ^ (b / 2) + 2 ^ (b / 2) by
                rw [show (n + 1) / 2 = n / 2 + 1 by omega, Nat.succ_mul]))
              have h3 := calls_pass (b / 2) (n / 2) s w h1
              have h4 := call_digit (b / 2) w s' h2
              rw [show 2 * (b / 2) + 3 = b + 2 by omega] at h4
              rw [← eb] at h3 h4
              exact (h3.add (.succ h4 (.zero _))).cast (by omega)
            · next hn =>
              have h1 := calls_pass (b / 2) ((n + 1) / 2) s s' ha
              rw [← eb] at h1
              exact h1.cast (by omega)
          · next v k s' hs =>
            rw [hs] at ha
            obtain ⟨hk, hv, w, h1, h2⟩ := ha
            have hq : v / 2 ^ (b / 2) < (n + 1) / 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hv
            have hle := Nat.div_mul_le_self v (2 ^ (b / 2))
            split
            · next L c' hd' =>
              obtain ⟨u, h3, h4⟩ := Calls.split _ (h1.cast (show v = v / 2 ^ (b / 2) * 2 ^ (b / 2) +
                (v - v / 2 ^ (b / 2) * 2 ^ (b / 2)) by omega))
              have h5 := calls_pass (b / 2) _ s u h3
              rw [← eb] at h5
              refine goOn_ok ih (by omega) h5 fun f hf => ?_
              obtain ⟨h6, h7, h8⟩ := run1_sound ih _ hf
              refine ⟨fun X => ?_, h7, h8⟩
              have h9 := rule_b1 X (b :: u)
              have h10 := desc_sound _ _ _ _ _ _ hd' u w h4 X
              rw [show 2 * (b / 2) + 2 = b + 1 by omega] at h10
              exact (((h9.trans h10).trans (h2 (0 :: (2 * c' + 2) :: L ++ X))).trans (h6 X)).mono (by omega)
            · trivial
          · trivial
        · exact plain _ h0

/-! ## The run from blank tape -/

/-- E in front of the digit `c` on blank tape: it goes up as long as the word behind it answers. -/
def up (c : Nat) (U : List Nat) : Option (Fr × Nat) :=
  let m := c + 4096
  let T := 1 <<< (c + m) - 1 <<< c
  match ask lots T U with
  | .done s => some (.e [] ((2 * (c + m) + 1) :: s), T)
  | .fail v k s =>
    let m := (v >>> c + 1).log2
    let t := 1 <<< (c + m) - 1 <<< c
    if t ≤ v then
      match desc lots (v - t) [] (c + m) with
      | some (L, c') => some (⟨k, 0 :: (2 * c' + 2) :: L, s⟩, v)
      | none => none
    else none
  | .stop => none

/-- From blank tape on the left to blank tape on the left. -/
def lap (f : Fr) : Option (Fr × Nat) :=
  match run1 (ask lots) lots f with
  | some ⟨.c, _, R⟩ => some (.e [] (1 :: R), 0)
  | some ⟨.d, _, R⟩ => some (.e [] (0 :: 1 :: R), 0)
  | some ⟨.e, _, b :: U⟩ => if b % 2 = 1 then up (b / 2) U else some (.b [0, b + 1] U, 0)
  | some ⟨.e, _, []⟩ => some (.b [0, 1] [], 0)
  | _ => none

theorem up_sound {c n : Nat} {U : List Nat} {g : Fr} (h : up c U = some (g, n)) : Reach n (.e [] ((2 * c + 1) :: U)) g := by
  unfold up at h
  simp only [Nat.shiftLeft_eq, Nat.one_mul] at h
  have ha := ask_ok lots (2 ^ (c + (c + 4096)) - 2 ^ c) U
  split at h
  · next s hs =>
    cases h
    rw [hs] at ha
    exact climb_inf _ _ _ _ ha
  · next v k s hs =>
    rw [hs] at ha
    obtain ⟨_, _, w, h1, h2⟩ := ha
    split at h
    · next hv =>
      split at h
      · next L c' hd' =>
        cases h
        obtain ⟨W, h3, h4⟩ := Calls.split _ (h1.cast (Nat.add_sub_cancel' hv).symm)
        have h5 := desc_sound _ _ _ _ _ _ hd' W w h4 []
        have h6 := h2 (0 :: (2 * c' + 2) :: L)
        simp only [Fr.on, List.append_nil, List.nil_append] at h5 h6
        exact (((climb_inf _ _ _ _ h3).trans (rule_e_nil _)).trans (h5.trans h6)).mono (by omega)
      · cases h
    · cases h
  · cases h

theorem lap_sound {f g : Fr} {n : Nat} (h : lap f = some (g, n)) : Reach n f g := by
  have base : ∀ {f' : Fr}, run1 (ask lots) lots f = some f' → Reach 0 f f' ∧ f'.L = [] := by
    intro f' hr
    obtain ⟨h1, h2, _⟩ := run1_sound (ask_ok lots) _ hr
    have h3 := h1 []
    simp only [Fr.on, List.append_nil] at h3
    exact ⟨h3, h2⟩
  unfold lap at h
  split at h
  · next hr => cases h; obtain ⟨h1, rfl⟩ := base hr; exact (h1.trans (rule_c_nil _)).mono (by omega)
  · next hr => cases h; obtain ⟨h1, rfl⟩ := base hr; exact (h1.trans (rule_d_nil _)).mono (by omega)
  · next b U hr =>
    obtain ⟨h1, rfl⟩ := base hr
    split at h
    · have h2 := up_sound h
      rw [show 2 * (b / 2) + 1 = b by omega] at h2
      exact (h1.trans h2).mono (by omega)
    · cases h; exact (h1.trans (rule_e_nil _)).mono (by omega)
  · next hr => cases h; obtain ⟨h1, rfl⟩ := base hr; exact (h1.trans (rule_e_nil _)).mono (by omega)
  · cases h

/-- `k` laps; `t` counts machine steps from below. -/
def go : Nat → Fr → Nat → Option Nat
  | 0, _, t => some t
  | k + 1, f, t =>
    match lap f with
    | some (g, n) => go k g (t + n)
    | none => none

theorem go_sound : ∀ (k : Nat) (f : Fr) (t t' : Nat), go k f t = some t' → ∃ g n, t' = t + n ∧ Reach n f g
  | 0, f, t, t', h => by cases h; exact ⟨f, 0, rfl, .refl _⟩
  | k + 1, f, t, t', h => by
    unfold go at h
    split at h
    · next g n hj =>
      obtain ⟨g', n', h1, h2⟩ := go_sound k g _ _ h
      exact ⟨g', n + n', by omega, (lap_sound hj).trans h2⟩
    · cases h

/-- The first frame from blank tape in state A, C or E. -/
def first : St → Fr
  | .A => .b [0] []
  | .C => .e [] [1]
  | _ => .b [0, 1] []

theorem first_ok {q : St} (h : q = .A ∨ q = .C ∨ q = .E) : ∃ n, steps n (blankCfg q) = some (first q).cfg := by
  rcases h with rfl | rfl | rfl
  · exact ⟨1, rfl⟩
  · refine ⟨1, ?_⟩
    show steps 1 ⟨blank, blank, .C⟩ = some ⟨TM.tail blank, cons false (cons true (cons false blank)), .E⟩
    rw [cons_false_blank]
    conv => lhs; rw [← cons_false_blank]
    rfl
  · refine ⟨4, ?_⟩
    show steps 4 ⟨blank, blank, .E⟩ = some (⟨cons true (cons false (cons true (TM.tail blank))), blank, .B⟩ : Config)
    have hb : (⟨blank, blank, .E⟩ : Config) = ⟨cons false blank, cons false (cons false blank), .E⟩ := by
      simp only [cons_false_blank]
    rw [hb]
    rfl

/-- `k` laps from blank tape in state `q` count at least `2^T` steps. -/
def reaches (q : St) (k T : Nat) : Bool :=
  match go k (first q) 0 with
  | some t => decide (T ≤ t.log2 ∧ t ≠ 0)
  | none => false

theorem runs_of_reaches {q : St} {k T : Nat} (hq : q = .A ∨ q = .C ∨ q = .E) (h : reaches q k T = true) :
    ∃ c, steps (2 ^ T) (blankCfg q) = some c := by
  unfold reaches at h
  split at h
  · next t ht =>
    obtain ⟨hT, h0⟩ := of_decide_eq_true h
    obtain ⟨g, n, h1, m, h2, h3⟩ := go_sound k (first q) 0 t ht
    obtain ⟨a, h4⟩ := first_ok hq
    have h5 : 2 ^ T ≤ t := Nat.le_trans (Nat.pow_le_pow_right (by omega) hT) (Nat.log2_self_le h0)
    have h6 := steps_seq trans h4 h3
    rw [show a + m = 2 ^ T + (a + m - 2 ^ T) by omega] at h6
    exact steps_le trans h6
  · cases h

end H131953
