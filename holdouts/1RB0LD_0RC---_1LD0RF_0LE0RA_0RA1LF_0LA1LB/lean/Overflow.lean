import TM
import D1Variants

/-! A halt can only follow an overflow of the stack counter (written by hand; the token rules come from
`D1Variants.lean`, namespace `D1_0RA`).

`cap s` is the number of calls the stack `s` takes before one reaches its bottom: digit L0 gives `2c+1`, L1 gives
`2c`, L2 gives `c/3`.  `call` proves that this number is all that matters: a call on a stack with room only lowers it
by one and leaves the stream as it was; a call on a stack without room ends in an overflow.  So between two overflows
the machine is a number and a stream, and `halts_iff` says that it halts from blank tape exactly when, after some
overflow, that number system (`Dies`) reads `10111` before the number runs out. -/

namespace D1_0RA
open TM

inductive Dig | d0 | d1 | d2

/-- The stack as tape cells, nearest cell first; the empty stack is a 1 and then blank tape. -/
def enc : List Dig → Tape
  | [] => cons true blank
  | .d0 :: s => cons false (cons false (cons true (cons false (enc s))))
  | .d1 :: s => cons true (cons false (cons true (cons false (enc s))))
  | .d2 :: s => cons true (cons true (cons false (enc s)))

/-- How many calls the stack takes. -/
def cap : List Dig → Nat
  | [] => 0
  | .d0 :: s => 2 * cap s + 1
  | .d1 :: s => 2 * cap s
  | .d2 :: s => cap s / 3

/-- State A on the first cell of the stream `W`. -/
def Rd (s : List Dig) (W : Tape) : Config := ⟨tail W, cons (W 0) (cons false (cons true (cons false (enc s)))), .A⟩
/-- State C on the first cell of the stack: a call. -/
def Cl (s : List Dig) (W : Tape) : Config := ⟨cons false (cons true (cons false W)), enc s, .C⟩

/-- `b` is reached from `a` in at least one step. -/
def Reach (a b : Config) : Prop := ∃ n, steps (n + 1) a = some b

theorem Reach.trans {a b c : Config} : Reach a b → Reach b c → Reach a c := by
  rintro ⟨m, hm⟩ ⟨n, hn⟩
  exact ⟨m + 1 + n, by have := steps_seq D1_0RA.trans hm hn; simpa [Nat.add_assoc] using this⟩

theorem eta (W : Tape) : W = cons (W 0) (tail W) := by funext n; cases n <;> rfl

theorem rd0 (s W) : Reach (Rd s (cons false W)) (Cl s (cons true W)) := ⟨5, r_0 (enc s) W⟩
theorem rd11 (s W) : Reach (Rd s (cons true (cons true W))) (Rd s (cons false (cons false W))) := ⟨1, r_11 (enc s) W⟩
theorem rd100 (s W) : Reach (Rd s (cons true (cons false (cons false W)))) (Rd (.d2 :: s) W) := ⟨8, r_100 (enc s) W⟩
theorem rd1010 (s W) : Reach (Rd s (cons true (cons false (cons true (cons false W))))) (Rd (.d0 :: s) W) :=
  ⟨3, r_1010 (enc s) W⟩
theorem rd10110 (s W) : Reach (Rd s (cons true (cons false (cons true (cons true (cons false W))))))
    (Rd (.d1 :: s) (cons false W)) := ⟨15, r_10110 (enc s) W⟩
theorem cl0 (s W) : Reach (Cl (.d0 :: s) W) (Rd (.d1 :: s) W) := ⟨3, l_L0 (enc s) W⟩
theorem cl1 (s W) : Reach (Cl (.d1 :: s) W) (Rd s (cons false (cons false (cons true (cons false W))))) :=
  ⟨1, l_L1 (enc s) W⟩
theorem cl2 (s W) : Reach (Cl (.d2 :: s) W) (Cl s (cons false (cons true (cons false W)))) := ⟨6, l_L2 (enc s) W⟩
theorem clnil (W) : Reach (Cl [] W) (Rd [] (cons true (cons false W))) := ⟨7, l_nil W⟩

/-- One call.  With room it lowers the capacity by one and leaves the stream alone; without room it overflows. -/
theorem call (s : List Dig) : ∀ W,
    (∃ s', s'.length = s.length ∧ cap s = cap s' + 1 ∧ Reach (Cl s W) (Rd s' W)) ∨
    (cap s = 0 ∧ (s = [] ∨ ∃ X, Reach (Cl s W) (Cl [] X))) := by
  generalize hn : s.length = n
  induction n generalizing s with
  | zero => intro W; right; cases s <;> simp_all [cap]
  | succ n ih =>
    intro W
    have over : ∀ t U, t.length = n → Reach (Cl s W) (Cl t U) → (t = [] ∨ ∃ X, Reach (Cl t U) (Cl [] X)) →
        ∃ X, Reach (Cl s W) (Cl [] X) := by
      intro t U _ h1 h2
      rcases h2 with rfl | ⟨X, h2⟩
      · exact ⟨U, h1⟩
      · exact ⟨X, h1.trans h2⟩
    match s, hn with
    | .d0 :: s, hn => exact .inl ⟨.d1 :: s, by simpa using hn, by simp [cap], cl0 s W⟩
    | .d1 :: s, hn =>
      have hl : s.length = n := by simpa using hn
      have a := (cl1 s W).trans (rd0 s _)
      rcases ih s hl (cons true (cons false (cons true (cons false W)))) with ⟨s', h', hc, h⟩ | ⟨hc, h⟩
      · exact .inl ⟨.d0 :: s', by simp [h'], by simp only [cap]; omega, (a.trans h).trans (rd1010 s' W)⟩
      · exact .inr ⟨by simp [cap, hc], .inr (over _ _ hl a h)⟩
    | .d2 :: s, hn =>
      have hl : s.length = n := by simpa using hn
      have a := cl2 s W
      rcases ih s hl (cons false (cons true (cons false W))) with ⟨s1, l1, c1, h1⟩ | ⟨hc, h⟩
      · have a := (a.trans h1).trans (rd0 s1 _)
        rcases ih s1 l1 (cons true (cons true (cons false W))) with ⟨s2, l2, c2, h2⟩ | ⟨hc, h⟩
        · have a := ((a.trans h2).trans (rd11 s2 _)).trans (rd0 s2 _)
          rcases ih s2 l2 (cons true (cons false (cons false W))) with ⟨s3, l3, c3, h3⟩ | ⟨hc, h⟩
          · exact .inl ⟨.d2 :: s3, by simp [l3], by simp only [cap]; omega, (a.trans h3).trans (rd100 s3 W)⟩
          · exact .inr ⟨by simp only [cap]; omega, .inr (over _ _ l2 a h)⟩
        · exact .inr ⟨by simp only [cap]; omega, .inr (over _ _ l1 a h)⟩
      · exact .inr ⟨by simp only [cap]; omega, .inr (over _ _ hl a h)⟩

/-- The machine between two overflows: a number `c` (the capacity) and the stream.  `Dies c W`: reading `W` with
room `c` meets `10111` before a call finds no room. -/
inductive Dies : Nat → Tape → Prop
  | halt (c W) : Dies c (cons true (cons false (cons true (cons true (cons true W)))))
  | zero (c W) : Dies c (cons true W) → Dies (c + 1) (cons false W)
  | ones (c W) : Dies c (cons true (cons false W)) → Dies (c + 1) (cons true (cons true W))
  | two (c W) : Dies (c / 3) W → Dies c (cons true (cons false (cons false W)))
  | dbl (c W) : Dies (2 * c + 1) W → Dies c (cons true (cons false (cons true (cons false W))))
  | dblcall (c W) : Dies (2 * c + 1) (cons true W) →
      Dies (c + 1) (cons true (cons false (cons true (cons true (cons false W)))))

theorem halts_of_reach {a b : Config} (h : Reach a b) (hb : Halts trans b) : Halts trans a := by
  obtain ⟨m, hm⟩ := h; obtain ⟨n, c, hn, hc⟩ := hb
  exact ⟨m + 1 + n, c, steps_seq trans hm hn, hc⟩

theorem call_room {s W c} (h : cap s = c + 1) : ∃ s', cap s' = c ∧ Reach (Cl s W) (Rd s' W) := by
  rcases call s W with ⟨s', _, hc, hr⟩ | ⟨hc, _⟩
  · exact ⟨s', by omega, hr⟩
  · omega

/-- The number system is faithful: if it dies, the machine halts. -/
theorem halts_of_dies {c W} (h : Dies c W) : ∀ s, cap s = c → Halts trans (Rd s W) := by
  induction h with
  | halt c W => intro s _; obtain ⟨e, h1, h2⟩ := r_10111 (enc s) W; exact ⟨4, e, h1, h2⟩
  | zero c W _ ih =>
    intro s hs; obtain ⟨s', hc, hr⟩ := call_room (W := cons true W) hs
    exact halts_of_reach ((rd0 s W).trans hr) (ih s' hc)
  | ones c W _ ih =>
    intro s hs; obtain ⟨s', hc, hr⟩ := call_room (W := cons true (cons false W)) hs
    exact halts_of_reach (((rd11 s W).trans (rd0 s _)).trans hr) (ih s' hc)
  | two c W _ ih => intro s hs; exact halts_of_reach (rd100 s W) (ih _ (by simp [cap, hs]))
  | dbl c W _ ih => intro s hs; exact halts_of_reach (rd1010 s W) (ih _ (by simp [cap, hs]))
  | dblcall c W _ ih =>
    intro s hs
    obtain ⟨s', hc, hr⟩ := call_room (s := .d1 :: s) (W := cons true W) (c := 2 * c + 1) (by simp only [cap]; omega)
    exact halts_of_reach (((rd10110 s W).trans (rd0 _ W)).trans hr) (ih s' hc)

theorem call_next (s W) : (∃ s', cap s = cap s' + 1 ∧ Reach (Cl s W) (Rd s' W)) ∨
    ∃ X, Cl s W = Cl [] X ∨ Reach (Cl s W) (Cl [] X) := by
  rcases call s W with ⟨s', _, hc, hr⟩ | ⟨_, rfl | ⟨X, h⟩⟩
  · exact .inl ⟨s', hc, hr⟩
  · exact .inr ⟨W, .inl rfl⟩
  · exact .inr ⟨X, .inr h⟩

theorem to_over {a : Config} {s W} (h : Reach a (Cl s W)) {X} (hx : Cl s W = Cl [] X ∨ Reach (Cl s W) (Cl [] X)) :
    Reach a (Cl [] X) := by
  rcases hx with e | hx
  · exact e ▸ h
  · exact h.trans hx

/-- From a read that does not die, the machine reaches another read that does not die, or an overflow. -/
theorem next {s W} (h : ¬ Dies (cap s) W) :
    (∃ s' W', ¬ Dies (cap s') W' ∧ Reach (Rd s W) (Rd s' W')) ∨ ∃ X, Reach (Rd s W) (Cl [] X) := by
  obtain ⟨a, A, rfl⟩ : ∃ a A, W = cons a A := ⟨_, _, eta W⟩
  cases a with
  | false =>
    rcases call_next s (cons true A) with ⟨s', hc, hr⟩ | ⟨X, hx⟩
    · exact .inl ⟨s', _, fun d => h (hc ▸ .zero _ _ d), (rd0 s A).trans hr⟩
    · exact .inr ⟨X, to_over (rd0 s A) hx⟩
  | true =>
  obtain ⟨b, B, rfl⟩ : ∃ a B, A = cons a B := ⟨_, _, eta A⟩
  cases b with
  | true =>
    have r := (rd11 s B).trans (rd0 s _)
    rcases call_next s (cons true (cons false B)) with ⟨s', hc, hr⟩ | ⟨X, hx⟩
    · exact .inl ⟨s', _, fun d => h (hc ▸ .ones _ _ d), r.trans hr⟩
    · exact .inr ⟨X, to_over r hx⟩
  | false =>
  obtain ⟨c, C, rfl⟩ : ∃ a C, B = cons a C := ⟨_, _, eta B⟩
  cases c with
  | false => exact .inl ⟨.d2 :: s, C, fun d => h (.two _ _ d), rd100 s C⟩
  | true =>
  obtain ⟨e, E, rfl⟩ : ∃ a E, C = cons a E := ⟨_, _, eta C⟩
  cases e with
  | false => exact .inl ⟨.d0 :: s, E, fun d => h (.dbl _ _ d), rd1010 s E⟩
  | true =>
  obtain ⟨f, F, rfl⟩ : ∃ a F, E = cons a F := ⟨_, _, eta E⟩
  cases f with
  | true => exact absurd (.halt _ F) h
  | false =>
    have r := (rd10110 s F).trans (rd0 _ F)
    rcases call_next (.d1 :: s) (cons true F) with ⟨s', hc, hr⟩ | ⟨X, hx⟩
    · refine .inl ⟨s', _, fun d => h ?_, r.trans hr⟩
      simp only [cap] at hc
      obtain ⟨k, hk⟩ : ∃ k, cap s = k + 1 := ⟨cap s - 1, by omega⟩
      rw [hk]; exact .dblcall _ _ (by rwa [show 2 * k + 1 = cap s' by omega])
    · exact .inr ⟨X, to_over r hx⟩

/-- Six steps from blank tape: state A, empty stack, blank stream. -/
theorem start : steps 6 init = some (Rd [] blank) := by
  have h : steps 6 init = some ⟨tail blank, cons (blank 0) (cons false (cons true (cons false (cons true blank)))), .A⟩ := by
    first
      | rfl
      | (simp [TM.steps, TM.step, trans, init, TM.blankCfg, TM.cons_false_blank, TM.tail_blank]; done)
  exact h

/-- **A halt can only follow an overflow.**  The machine halts from blank tape exactly when it passes an overflow
after which the number system, started with no room on the stream `10X`, reads `10111` before the room runs out. -/
theorem halts_iff : HaltsFromBlank ↔
    ∃ n X, steps n init = some (Cl [] X) ∧ Dies 0 (cons true (cons false X)) := by
  constructor
  · intro hh
    apply Classical.byContradiction; intro hno
    have safe : ∀ n X, steps n init = some (Cl [] X) → ¬ Dies 0 (cons true (cons false X)) :=
      fun n X h d => hno ⟨n, X, h, d⟩
    have inv : ∀ N, ∃ n s W, N ≤ n ∧ steps n init = some (Rd s W) ∧ ¬ Dies (cap s) W := by
      intro N; induction N with
      | zero =>
        refine ⟨6, [], blank, by omega, start, ?_⟩
        intro d
        have e : blank = cons false blank := cons_false_blank.symm
        rw [e] at d
        generalize hc : cap [] = c at d
        generalize hw : cons false blank = w at d
        cases d <;> first
          | (have := congrFun hw 0; simp at this; done)
          | simp [cap] at hc
      | succ N ih =>
        obtain ⟨n, s, W, hN, hn, hd⟩ := ih
        rcases next hd with ⟨s', W', hd', k, hk⟩ | ⟨X, k, hk⟩
        · exact ⟨n + (k + 1), s', W', by omega, steps_seq trans hn hk, hd'⟩
        · have h1 := steps_seq trans hn hk
          obtain ⟨j, hj⟩ := clnil X
          exact ⟨_, [], _, by omega, steps_seq trans h1 hj, safe _ X h1⟩
    refine not_halts_of_forall trans ?_ hh
    exact forall_of_unbounded trans (c := init) (fun m => ∃ c', steps m init = some c')
      (fun N => by obtain ⟨n, s, W, h, hn, _⟩ := inv N; exact ⟨n, h, _, hn⟩) (fun _ h => h)
  · rintro ⟨n, X, hn, hd⟩
    have h1 : Halts trans (Cl [] X) := halts_of_reach (clnil X) (halts_of_dies hd [] rfl)
    obtain ⟨m, e, hm, he⟩ := h1
    exact ⟨n + m, e, steps_seq trans hn hm, he⟩

end D1_0RA
