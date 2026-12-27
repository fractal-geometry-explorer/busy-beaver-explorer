import Deep

/-!
# The end of a stock, for every block: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written; the lists of carries `progA`, `progC` and the strings are read off an exact run (Lean checks them: `progA_ok`,
`progC_ok`, `front_ok`, `rest_ok`).

When 9 words of a stock are left, the next 71 carries that reach it are always the same.  They make three new levels, and carry 65
turns the block `u^n` left of the stock into a new stock (`conv_run`).  Whatever is left of the block, there are only twelve cases
(`ends_ok`).  `stock_end` is this rule for every tape Y on the left that answers the packets it gets (`RespP`, `ConvT`, `Resp`).

* `Resp as b Y Y'`: Y gives a words u and takes a packet, for each a in `as`, then gives b words u; Y' is left.
* `runS`: a packet at a finite string over such a tape, computed by the window run `lrun`.
* `Row l f`: f puts a row of l levels, with inert strings between them, in front of a tape.
* `stock_end_counter`: the rule computed for the counters of Nested.lean on the left (`endN`); `conv_count`: the new stock has
  two thirds as many words as the block had.
* `exec`: a list of carries, with the levels and inert strings that are finished taken off after each; `exec_sound`.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 20000

deriving instance DecidableEq for TM.MR.LR

/-! ## The tape on the left as a partner that gives words and answers packets -/

def Take (a : Nat) (Y Y' : Tape) : Prop := ∃ Z, Y = rep a uL Z ∧ V Z Y'

def Resp : List Nat → Nat → Tape → Tape → Prop
  | [], b, Y, Y' => Y = rep b uL Y'
  | a :: l, b, Y, Y' => ∃ Y1, Take a Y Y1 ∧ Resp l b Y1 Y'

/-- a words u as a list. -/
def U : Nat → List Bool
  | 0 => []
  | n + 1 => uL ++ U n

theorem app_U (n : Nat) (T : Tape) : app (U n) T = rep n uL T := by
  induction n with
  | zero => rfl
  | succ n ih => show app (uL ++ U n) T = app uL (rep n uL T); rw [← app_app, ih]

/-- What stands right of the head one step after a packet has started: `0 000111110`. -/
def pk1 : List Bool := [false, false, false, false, true, true, true, true, true, false]

/-- One step into the packet. -/
theorem V.lcfg {Z Y' : Tape} (h : V Z Y') (R : Tape) : ∃ s, steps s (lcfg Z (app pk1 R) .E) = some ⟨Y', R, .D⟩ := by
  obtain ⟨s, h⟩ := h R
  match s, h with
  | 0, h =>
    have := congrArg (fun o => o.map (·.st)) h
    simp at this
  | s + 1, h => exact ⟨s, h⟩

def splitPre : List Bool → List Bool → Option (List Bool)
  | [], l => some l
  | _ :: _, [] => none
  | a :: p, b :: l => if a = b then splitPre p l else none

theorem splitPre_sound : ∀ (p l r : List Bool), splitPre p l = some r → l = p ++ r
  | [], l, r, h => by simp [splitPre] at h; simp [h]
  | _ :: _, [], r, h => by simp [splitPre] at h
  | a :: p, b :: l, r, h => by
    simp only [splitPre] at h
    split at h
    · rename_i e; subst e; rw [splitPre_sound p l r h]; rfl
    · cases h

/-- The window run of a carry: at every exit to the left a packet leaves; at the end the head leaves to the right in D. -/
def runS (b : Nat) : List Nat → List Bool → List Bool → St → Option (List Bool)
  | [], l, r, q =>
    match lrun trans 20000 0 (l ++ U b) r q with
    | some (.exR _ l' .D) => some l'
    | _ => none
  | a :: as, l, r, q =>
    match lrun trans 20000 0 (l ++ U a) r q with
    | some (.exL _ r' .E) => (splitPre pk1 r').bind (fun r1 => runS b as [] r1 .D)
    | _ => none

theorem runS_sound (b : Nat) : ∀ (as : List Nat) (l r : List Bool) (q : St) (l' : List Bool), runS b as l r q = some l' →
    ∀ {Y Y' : Tape}, Resp as b Y Y' → ∀ R, ∃ s, steps s ⟨app l Y, app r R, q⟩ = some ⟨app l' Y', R, .D⟩
  | [], l, r, q, l', h, Y, Y', hy, R => by
    unfold runS at h
    split at h
    · rename_i n l2 e
      simp only [Option.some.injEq] at h; subst h
      have hs := lrun_sound trans 20000 0 _ r q _ e Y' R
      rw [← app_app, app_U] at hs
      have hy : Y = rep b uL Y' := hy
      rw [hy]; exact ⟨_, hs⟩
    · cases h
  | a :: as, l, r, q, l', h, Y, Y', ⟨Y1, ⟨Z, hz, hv⟩, hy⟩, R => by
    unfold runS at h
    split at h
    · rename_i n r2 e
      obtain ⟨r1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      have hs := lrun_sound trans 20000 0 _ r q _ e Z R
      rw [← app_app, app_U, ← hz, splitPre_sound _ _ _ h1, ← app_app] at hs
      obtain ⟨s2, h3⟩ := hv.lcfg (app r1 R)
      obtain ⟨s3, h4⟩ := runS_sound b as [] r1 .D l' h2 hy R
      exact ⟨_, steps_seq trans (steps_seq trans hs h3) h4⟩
    · cases h

/-- A carry that arrives at a finite string s over Y. -/
theorem carry {b : Nat} {as : List Nat} {s l' : List Bool} (h : runS b as s pk .E = some l') {Y Y' : Tape} (hy : Resp as b Y Y') :
    V (app s Y) (app l' Y') := fun R => runS_sound b as s pk .E l' h hy R

/-! ## Rows of levels and inert strings -/

/-- A marker: its strings at the digits 0 to 3. -/
structure Mark where
  (m0 m1 m2 m3 : List Bool)
  deriving DecidableEq

def turnB (a : List Bool) (g : Nat) (b : List Bool) : Bool :=
  runS 0 [] a pk .E == some (U g ++ b)

def Mark.ok (M : Mark) : Bool :=
  turnB M.m0 1 M.m1 && turnB M.m1 2 M.m2 && turnB M.m2 1 M.m3 && (runS 0 [1] M.m3 pk .E == some (U 2 ++ M.m0))

def inkOk (I : List Bool) : Bool := runS 0 [1] I pk .E == some (uL ++ I)

theorem V.blk {X X' : Tape} (n : Nat) (h : V X X') : V (rep n uL X) (rep n uL X') := by
  intro R
  obtain ⟨s, h⟩ := h (rep n vR R)
  exact ⟨_, steps_seq trans (steps_seq trans (sweep_row n X R) h) (back_v n X' R)⟩

theorem turn_V {a b : List Bool} {g : Nat} (h : turnB a g b = true) (n : Nat) (X : Tape) :
    V (rep n uL (app a X)) (rep (n + g) uL (app b X)) := by
  have h1 := V.blk n (carry (eq_of_beq h) (Y := X) (Y' := X) rfl)
  rwa [← app_app, app_U, ← rep_add] at h1

theorem pass_V {a c : List Bool} {g : Nat} (h : (runS 0 [1] a pk .E == some (U g ++ c)) = true) (n : Nat) {X X' : Tape}
    (hw : W X X') : V (rep n uL (app a X)) (rep (n + g) uL (app c X')) := by
  obtain ⟨X1, rfl, hv⟩ := hw
  have h1 := V.blk n (carry (eq_of_beq h) (Y := app uL X1) (Y' := X') ⟨X', ⟨X1, rfl, hv⟩, rfl⟩)
  rwa [← app_app, app_U, ← rep_add] at h1

/-- A level of a marker at digit 0 sends on one packet of four. -/
theorem Mark.level {M : Mark} (hM : M.ok = true) : ∀ {j : Nat} (n : Nat) {X X' : Tape}, Trips j X X' →
    ∃ n', Trips (4 * j) (rep (n + 1) uL (app M.m0 X)) (rep (n' + 1) uL (app M.m0 X'))
  | 0, n, X, X', h => by cases h; exact ⟨n, rfl⟩
  | j + 1, n, X, X', ⟨Y, hw, h⟩ => by
    simp only [Mark.ok, Bool.and_eq_true] at hM
    obtain ⟨n', h2⟩ := Mark.level (M := M) (by simp only [Mark.ok, Bool.and_eq_true]; exact hM) (n + 2) h
    obtain ⟨⟨⟨h0, h1⟩, h3⟩, h4⟩ := hM
    refine ⟨n', ?_⟩
    rw [show 4 * (j + 1) = 4 + 4 * j by omega]
    refine Trips.add ?_ h2
    exact ⟨_, ⟨_, rfl, turn_V h0 n X⟩, _, ⟨_, rfl, turn_V h1 n X⟩, _, ⟨_, rfl, turn_V h3 (n + 1) X⟩, _, ⟨_, rfl, pass_V h4 (n + 1) hw⟩, rfl⟩

theorem Trips.ink {I : List Bool} (hI : inkOk I = true) (n : Nat) : ∀ {j : Nat} {X X' : Tape}, Trips j X X' →
    Trips j (rep (n + 1) uL (app I X)) (rep (n + 1) uL (app I X'))
  | 0, _, _, h => by cases h; rfl
  | _ + 1, _, _, ⟨_, hw, h⟩ => ⟨_, ⟨_, rfl, pass_V (g := 1) hI n hw⟩, Trips.ink hI n h⟩

/-- f puts l levels at digit 0, and inert strings, in front of a tape. -/
inductive Row : Nat → (Tape → Tape) → Prop
  | nil : Row 0 id
  | lev {l : Nat} {f : Tape → Tape} (M : Mark) (hM : M.ok = true) (n : Nat) (h : Row l f) :
      Row (l + 1) (fun X => rep (n + 1) uL (app M.m0 (f X)))
  | ink {l : Nat} {f : Tape → Tape} (I : List Bool) (hI : inkOk I = true) (n : Nat) (h : Row l f) :
      Row l (fun X => rep (n + 1) uL (app I (f X)))

/-- **A row of l levels sends on one packet of 4^l.** -/
theorem Row.trips {l : Nat} {f : Tape → Tape} (h : Row l f) : ∀ {j : Nat} {X X' : Tape}, Trips j X X' →
    ∃ f', Row l f' ∧ Trips (4 ^ l * j) (f X) (f' X') := by
  induction h with
  | nil => intro j X X' h; exact ⟨id, .nil, by simpa using h⟩
  | lev M hM n _ ih =>
    intro j X X' h
    obtain ⟨f', h1, h2⟩ := ih h
    obtain ⟨n', h3⟩ := M.level hM n h2
    refine ⟨_, .lev M hM n' h1, ?_⟩
    rw [Nat.pow_succ, Nat.mul_comm _ 4, Nat.mul_assoc]; exact h3
  | ink I hI n _ ih =>
    intro j X X' h
    obtain ⟨f', h1, h2⟩ := ih h
    exact ⟨_, .ink I hI n h1, Trips.ink hI n h2⟩

theorem Row.comp {a b : Nat} {f g : Tape → Tape} (hf : Row a f) (hg : Row b g) : Row (a + b) (f ∘ g) := by
  induction hf with
  | nil => rw [Nat.zero_add]; exact hg
  | lev M hM n _ ih => rw [Nat.succ_add]; exact .lev M hM n ih
  | ink I hI n _ ih => exact .ink I hI n ih

/-! ## Lists of carries -/

inductive Op where
  | go (as : List Nat) (b : Nat)
  | lev (k : Nat) (M : Mark)
  | ink (k : Nat) (I : List Bool)

def exec : List Op → List Bool → Option (List Bool)
  | [], s => some s
  | .go as b :: p, s => (splitPre uL s).bind fun s1 => (runS b as s1 pk .E).bind (exec p)
  | .lev k M :: p, s => if k ≠ 0 ∧ M.ok = true then (splitPre (U k ++ M.m0) s).bind (exec p) else none
  | .ink k I :: p, s => if k ≠ 0 ∧ inkOk I = true then (splitPre (U k ++ I) s).bind (exec p) else none

def levs : List Op → Nat
  | [] => 0
  | .lev _ _ :: p => levs p + 1
  | _ :: p => levs p

/-- The tape on the left answers all carries of the list. -/
def RespP : List Op → Tape → Tape → Prop
  | [], Y, Y' => Y = Y'
  | .go as b :: p, Y, Y' => ∃ Y1, Resp as b Y Y1 ∧ RespP p Y1 Y'
  | _ :: p, Y, Y' => RespP p Y Y'

theorem exec_sound : ∀ (p : List Op) (s s' : List Bool), exec p s = some s' → ∀ {Y Y' : Tape}, RespP p Y Y' →
    ∃ t f, Row (levs p) f ∧ Trips t (app s Y) (f (app s' Y'))
  | [], s, s', h, Y, Y', hy => by
    simp only [exec, Option.some.injEq] at h; subst h
    have hy : Y = Y' := hy
    subst hy; exact ⟨0, id, .nil, rfl⟩
  | .go as b :: p, s, s', h, Y, Y', ⟨Y1, h1, hy⟩ => by
    obtain ⟨s1, e1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s2, e2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, f, hf, ht⟩ := exec_sound p s2 s' h hy
    refine ⟨t + 1, f, hf, _, ⟨app s1 Y, ?_, carry e2 h1⟩, ht⟩
    rw [splitPre_sound _ _ _ e1, app_app]
  | .lev k M :: p, s, s', h, Y, Y', hy => by
    simp only [exec] at h
    split at h
    · rename_i hk
      obtain ⟨s1, e1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨t, f, hf, ht⟩ := exec_sound p s1 s' h hy
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.1
      obtain ⟨n', h2⟩ := M.level hk.2 n ht
      refine ⟨4 * t, _, .lev M hk.2 n' hf, ?_⟩
      rw [splitPre_sound _ _ _ e1, ← app_app, ← app_app, app_U]; exact h2
    · cases h
  | .ink k I :: p, s, s', h, Y, Y', hy => by
    simp only [exec] at h
    split at h
    · rename_i hk
      obtain ⟨s1, e1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨t, f, hf, ht⟩ := exec_sound p s1 s' h hy
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.1
      refine ⟨t, _, .ink I hk.2 n hf, ?_⟩
      rw [splitPre_sound _ _ _ e1, ← app_app, ← app_app, app_U]; exact Trips.ink hk.2 n ht
    · cases h

/-! ## The program of the end -/

def markA : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true],
  [true, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true],
  [false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true],
  [true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true]⟩
def markB : Mark := ⟨[false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true],
  [true, true, true, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true,
    false, true],
  [false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true],
  [true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true]⟩
def progA : List Op :=
  [.go [1] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false,
    true, false, true, false, true, false, true, false, true, false, true],
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true],
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true],
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .lev 5 markA,
   .lev 1 markA,
   .go [1] 0,
   .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true],
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [1, 2] 2,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [1] 3,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .lev 19 markB,
   .go [] 0,
   .go [] 1,
   .go [] 0,
   .go [] 0,
   .go [] 0]
def progC : List Op :=
  [.go [] 0,
   .ink 1 [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true],
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .go [] 0,
   .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true,
    true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true],
   .go [] 0]
def restF : List Bool := [true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true,
    true, false, false, false, false, false, false, false, true, true, true, true, true, false]
def strA : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true,
    true]
def strC : List Bool := [true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, false, true]
def frontN : Nat := 163
def restN : Nat := 162

/-- The nine words that are left. -/
def w9 : List Bool := wL ++ wL ++ wL ++ wL ++ wL ++ wL ++ wL ++ wL ++ wL

theorem progA_ok : exec progA (BL 0 ++ w9 ++ XL 0) = some (uL ++ strA) := by decide +kernel
theorem levsA : levs progA = 3 := rfl
theorem levsC : levs progC = 0 := rfl

/-- The conversion: J steps, each taking three words u of the block and sending one packet to the left. -/
def ConvT : Nat → Tape → Tape → Prop
  | 0, Y, Y' => Y = Y'
  | j + 1, Y, Y' => ∃ Y1, Take 3 Y Y1 ∧ ConvT j Y1 Y'

theorem ConvT.run : ∀ {j : Nat} {Y Y' : Tape}, ConvT j Y Y' → ∀ R,
    ∃ s, steps s ⟨Y, app Z12 R, .D⟩ = some ⟨Y', app Z12 (rep j cw R), .D⟩
  | 0, _, _, h, R => by cases h; exact ⟨0, rfl⟩
  | j + 1, _, _, ⟨Y1, ⟨Z, rfl, hv⟩, h⟩, R => by
    have h1 : steps 154 ⟨app uL (app uL (app uL Z)), app Z12 R, .D⟩ = some ⟨Z, app pk (app Z12 (app cw R)), .E⟩ := conv_step Z R
    obtain ⟨s2, h2⟩ := hv (app Z12 (app cw R))
    obtain ⟨s3, h3⟩ := ConvT.run h (app cw R)
    rw [rep_app_comm] at h3
    exact ⟨_, steps_seq trans (steps_seq trans h1 h2) h3⟩

/-- The carry that starts the conversion reaches the front. -/
theorem front_ok : lrun trans 20000 0 (strA ++ U 1) pk .E = some (.exL frontN (pk1 ++ (Z12 ++ restF)) .E) := by decide +kernel

theorem cross_cw (j : Nat) (L R : Tape) : ∃ s, steps s ⟨L, rep j cw R, .D⟩ = some ⟨rep j wL L, R, .D⟩ := by
  induction j generalizing L with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    have h1 : steps 8 ⟨L, app cw (rep j cw R), .D⟩ = some ⟨app wL L, rep j cw R, .D⟩ := rfl
    obtain ⟨s, h2⟩ := ih (app wL L)
    rw [rep_app_comm] at h2
    exact ⟨_, steps_seq trans h1 h2⟩

theorem rest_ok : ∃ s, ∀ L R : Tape, steps s ⟨app wL L, app restF R, .D⟩ = some ⟨app strC L, R, .D⟩ := by
  have h : lrun trans 20000 0 wL restF .D = some (.exR restN strC .D) := by decide +kernel
  exact ⟨_, fun L R => lrun_sound trans 20000 0 _ _ _ _ h L R⟩

/-- Carry 65: the block becomes a new stock.  `lit` is what the conversion leaves of the block, with its marker. -/
theorem conv_carry65 {j : Nat} {Y Y1 Y3 Y4 : Tape} {lit e : List Bool} {as : List Nat} {b : Nat}
    (h1 : Take 1 Y Y1) (h2 : ConvT (j + 1) Y1 (app lit Y3)) (h3 : runS b as lit Z12 .D = some e) (h4 : Resp as b Y3 Y4) :
    V (app strA Y) (app strC (rep j wL (app e Y4))) := by
  intro R
  obtain ⟨Z, rfl, hv⟩ := h1
  have s1 := lrun_sound trans 20000 0 _ _ _ _ front_ok Z R
  rw [← app_app, app_U, ← app_app, ← app_app] at s1
  obtain ⟨n2, s2⟩ := hv.lcfg (app Z12 (app restF R))
  obtain ⟨n3, s3⟩ := h2.run (app restF R)
  obtain ⟨n4, s4⟩ := runS_sound b as lit Z12 .D e h3 h4 (rep (j + 1) cw (app restF R))
  obtain ⟨n5, s5⟩ := cross_cw (j + 1) (app e Y4) (app restF R)
  obtain ⟨n6, s6⟩ := rest_ok
  exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s1 s2) s3) s4) s5) (s6 _ R)⟩

def w6 : List Bool := wL ++ wL ++ wL ++ wL ++ wL ++ wL

theorem progC_ok : exec progC (strC ++ w6) = some (BL 0) := by decide +kernel

theorem respC (Y : Tape) : RespP progC Y Y := by
  simp only [progC, RespP, Resp, rep, exists_eq_left']

theorem app_w9 (T : Tape) : app w9 T = rep 9 wL T := by simp only [w9, ← app_app]; rfl
theorem app_w6 (m : Nat) (T : Tape) : rep (m + 6) wL T = app w6 (rep m wL T) := by simp only [w6, ← app_app]; rfl

/-- **The end of a stock.**  The bottom is at move 0 with 9 words left, over any tape Y that answers the packets.  After some
trips there are three more levels, the bottom is at move 0 again, and the stock has m words: the conversion took m + 7 steps.
Left of it is the string e, which depends only on what was left of the block (`lit`). -/
theorem stock_end {m : Nat} {Y Y1 Y2 Y3 Y4 : Tape} {lit e : List Bool} {as : List Nat} {b : Nat}
    (h0 : RespP progA Y Y1) (h1 : Take 1 Y1 Y2) (h2 : ConvT (m + 7) Y2 (app lit Y3))
    (h3 : runS b as lit Z12 .D = some e) (h4 : Resp as b Y3 Y4) :
    ∃ t f, 1 ≤ t ∧ Row 3 f ∧ Trips t (app (BL 0) (rep 9 wL (app (XL 0) Y))) (f (app (BL 0) (rep m wL (app e Y4)))) := by
  obtain ⟨t1, f1, r1, k1⟩ := exec_sound _ _ _ progA_ok h0
  obtain ⟨t2, f2, r2, k2⟩ := exec_sound _ _ _ progC_ok (respC (rep m wL (app e Y4)))
  have c := conv_carry65 (j := m + 6) h1 h2 h3 h4
  rw [app_w6, app_app] at c
  have k3 : Trips (1 + t2) (app (uL ++ strA) Y1) (f2 (app (BL 0) (rep m wL (app e Y4)))) :=
    Trips.add (Trips.one ⟨_, (app_app _ _ _).symm, c⟩) k2
  obtain ⟨f3, r3, k4⟩ := r1.trips k3
  refine ⟨t1 + 4 ^ levs progA * (1 + t2), _, ?_, r3.comp r2, ?_⟩
  · have := Nat.mul_le_mul (Nat.one_le_pow (levs progA) 4 (by omega)) (Nat.le_add_right 1 t2)
    omega
  · have e0 : app (BL 0) (rep 9 wL (app (XL 0) Y)) = app (BL 0 ++ w9 ++ XL 0) Y := by rw [← app_app, ← app_app, app_w9]
    rw [e0]; exact Trips.add k1 k4

/-- **The twelve ends of a block**: n1 = 0, 1, 2 words are left and the marker is at digit d.  The packets the next level gets,
and the string that becomes the left end of the new stock. -/
def ends : List (Nat × Nat × List Nat × Nat × List Bool) :=
  [(0, 0, [1], 0, [true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false,
    true, false, true, false, true]),
   (0, 1, [], 0, [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true,
    false, true, true, true, true, true, true, true, false, true, false, true]),
   (0, 2, [1], 0, [true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true,
    true, true, true, true, true, false, true]),
   (0, 3, [2], 2, [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
    true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true,
    false, true, false, true, true, true, true, true, true, true]),
   (1, 0, [], 0, [true, true, false, true, false, true, false, true, true, true, false, true, false, true, true, true, true,
    true, true, true, false, true, false, true, false, true, true, true, true, true, true, true]),
   (1, 1, [1], 0, [true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true]),
   (1, 2, [2], 2, [true, true, false, true, false, true, false, true, true, true, false, true, false, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, true, true, true, true, true, true]),
   (1, 3, [1], 0, [true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true]),
   (2, 0, [], 0, [true, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false,
    true]),
   (2, 1, [2], 2, [true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true,
    true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true]),
   (2, 2, [2], 2, [true, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true, false, true, true, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true]),
   (2, 3, [1], 0, [true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true,
    true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, true, true,
    true, true, true, true])]

theorem ends_ok : ends.all (fun (n1, d, as, b, e) => runS b as (U n1 ++ SL d) Z12 .D == some e) = true := by decide +kernel

/-! ## Counters on the left -/

/-- A counter gives a words u and takes a packet. -/
def takeN (a : Nat) : List It → Option (List It)
  | It.lev d n :: r => if a ≤ n then nxtN (It.lev d (n - a) :: r) else none
  | _ => none

def giveN (b : Nat) : List It → Option (List It)
  | It.lev d n :: r => if b ≤ n then some (It.lev d (n - b) :: r) else none
  | r => if b = 0 then some r else none

def respN (as : List Nat) (b : Nat) (l : List It) : Option (List It) :=
  match as with
  | [] => giveN b l
  | a :: as => (takeN a l).bind (respN as b)

theorem lev_split {a n : Nat} (h : a ≤ n) (d : Nat) (r : List It) (L : Tape) :
    encN (It.lev d n :: r) L = rep a uL (encN (It.lev d (n - a) :: r) L) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [encN, Nat.add_sub_cancel_left, rep_add]

theorem takeN_sound {a : Nat} {l o : List It} (h : takeN a l = some o) (L : Tape) : Take a (encN l L) (encN o L) := by
  unfold takeN at h
  split at h
  · split at h
    · rename_i d n r hn
      exact ⟨_, lev_split hn d r L, fun R => nested_step _ _ h L R⟩
    · cases h
  · cases h

theorem respN_sound {b : Nat} : ∀ {as : List Nat} {l o : List It}, respN as b l = some o → ∀ L, Resp as b (encN l L) (encN o L)
  | [], l, o, h, L => by
    simp only [respN] at h
    unfold giveN at h
    split at h
    · split at h
      · rename_i d n r hn
        simp only [Option.some.injEq] at h; subst h
        exact lev_split hn d r L
      · cases h
    · split at h
      · rename_i hb
        simp only [Option.some.injEq] at h; subst h; subst hb; rfl
      · cases h
  | a :: as, l, o, h, L => by
    obtain ⟨m, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨_, takeN_sound h1 L, respN_sound h2 L⟩

def respPN : List Op → List It → Option (List It)
  | [], l => some l
  | .go as b :: p, l => (respN as b l).bind (respPN p)
  | _ :: p, l => respPN p l

theorem respPN_sound : ∀ (p : List Op) {l o : List It}, respPN p l = some o → ∀ L, RespP p (encN l L) (encN o L)
  | [], l, o, h, L => by simp only [respPN, Option.some.injEq] at h; subst h; rfl
  | .go as b :: p, l, o, h, L => by
    obtain ⟨m, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨_, respN_sound h1 L, respPN_sound p h2 L⟩
  | .lev _ _ :: p, l, o, h, L => respPN_sound p (l := l) h L
  | .ink _ _ :: p, l, o, h, L => respPN_sound p (l := l) h L

theorem convN_sound : ∀ {j : Nat} {l o : List It}, convN j l = some o → ∀ L, ConvT j (encN l L) (encN o L)
  | 0, l, o, h, L => by simp only [convN, Option.some.injEq] at h; subst h; rfl
  | j + 1, It.lev d (n + 3) :: r, o, h, L => by
    obtain ⟨m, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨_, takeN_sound (l := It.lev d (n + 3) :: r) (by simpa [takeN] using h1) L, convN_sound h2 L⟩
  | _ + 1, [], _, h, _ => by simp [convN] at h
  | _ + 1, It.lev _ 0 :: _, _, h, _ => by simp [convN] at h
  | _ + 1, It.lev _ 1 :: _, _, h, _ => by simp [convN] at h
  | _ + 1, It.lev _ 2 :: _, _, h, _ => by simp [convN] at h
  | _ + 1, It.ink _ :: _, _, h, _ => by simp [convN] at h
  | _ + 1, It.zone _ _ _ :: _, _, h, _ => by simp [convN] at h

/-- What the last window of the conversion reads: the rest of the block, its marker, and an inert string next to it. -/
def litOf : List It → List Bool × List It
  | It.lev d n :: It.ink k :: r => (U n ++ SL d ++ uL ++ IL k, r)
  | It.lev d n :: r => (U n ++ SL d, r)
  | r => ([], r)

theorem litOf_sound (l : List It) (L : Tape) : encN l L = app (litOf l).1 (encN (litOf l).2 L) := by
  unfold litOf
  split <;> simp only [encN, ← app_app, app_U]
  rfl

/-- **The end of a stock over a counter l, computed**: the conversion makes m + 7 steps and its last window takes the words `as`, b.
Returns the string left of the new stock and the counter after it. -/
def endN (m : Nat) (as : List Nat) (b : Nat) (l : List It) : Option (List Bool × List It) :=
  (respPN progA l).bind fun l1 => (takeN 1 l1).bind fun l2 => (convN (m + 7) l2).bind fun l3 =>
    (runS b as (litOf l3).1 Z12 .D).bind fun e => (respN as b (litOf l3).2).map fun l4 => (e, l4)

/-- **The end of a stock**, for every counter on the left. -/
theorem stock_end_counter {m : Nat} {as : List Nat} {b : Nat} {l l' : List It} {e : List Bool} (h : endN m as b l = some (e, l'))
    (L : Tape) : ∃ t f, 1 ≤ t ∧ Row 3 f ∧
      Trips t (app (BL 0) (stk 9 (encN l L))) (f (app (BL 0) (rep m wL (app e (encN l' L))))) := by
  unfold endN at h
  obtain ⟨l1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l2, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l3, h3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e1, h4, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l4, h5, h⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have c := convN_sound h3 L
  rw [litOf_sound l3 L] at c
  exact stock_end (respPN_sound progA h1 L) (takeN_sound h2 L) c h4 (respN_sound h5 L)

/-- **How long the new stock is**: 2 n + (d mod 2) falls by exactly 3 with every step of the conversion. -/
theorem conv_count : ∀ {j d n d' n' : Nat} {r r' : List It}, d < 4 → convN j (It.lev d n :: r) = some (It.lev d' n' :: r') →
    3 * j + (2 * n' + d' % 2) = 2 * n + d % 2
  | 0, d, n, d', n', r, r', _, h => by
    simp only [convN, Option.some.injEq, List.cons.injEq, It.lev.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, -⟩ := h; omega
  | j + 1, d, n + 3, d', n', r, r', hd, h => by
    obtain ⟨m, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d1, n1, r1, rfl, hd1, hn⟩ : ∃ d1 n1 r1, m = It.lev d1 n1 :: r1 ∧ d1 < 4 ∧ 2 * n1 + d1 % 2 + 3 = 2 * (n + 3) + d % 2 := by
      unfold nxtN at h1
      split at h1 <;> simp only [reduceCtorEq, Option.map_eq_some_iff, Option.some.injEq, Option.ite_none_right_eq_some] at h1
      all_goals first
        | (obtain ⟨-, z, -, rfl⟩ := h1; rename_i e; obtain ⟨⟨rfl, rfl⟩, -⟩ := e; exact ⟨_, _, _, rfl, by omega, by omega⟩)
        | (obtain ⟨z, -, rfl⟩ := h1; rename_i e; obtain ⟨⟨rfl, rfl⟩, -⟩ := e; exact ⟨_, _, _, rfl, by omega, by omega⟩)
        | (subst h1; rename_i e; obtain ⟨⟨rfl, rfl⟩, -⟩ := e; exact ⟨_, _, _, rfl, by omega, by omega⟩)
        | skip
    have := conv_count hd1 h2
    omega
  | _ + 1, _, 0, _, _, _, _, _, h => by simp [convN] at h
  | _ + 1, _, 1, _, _, _, _, _, h => by simp [convN] at h
  | _ + 1, _, 2, _, _, _, _, _, h => by simp [convN] at h

end H60438

#print axioms H60438.stock_end
#print axioms H60438.stock_end_counter
