import ManyRules
import Rules

/-! # 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---: the reservoir left at a direct merge is 5 (z - 3 z') - 41

Snapshots have the head in E on the blank right of the tape.  A marker is born next to a run of z' t, crosses the frozen
runs y₁, y₂, …, yₘ (m ≥ 1) and stops inside the next run as `t^b 1 t^a` when the reservoir is empty.  That birth makes a
marker next to a run of z = 5 y₁ - 14 t, which crosses the other runs (now 5 yᵢ - 14) and reaches the wall
`t^b 1 t^a` of the first marker, showing `1 1` there.  `direct_merge` proves this run for all lengths and every tape
further left, and that the reservoir then holds exactly e t with e + 15 z' + 41 = 5 z.  Hence e is 4 mod 5
(`direct_merge_residue`).  Kernel only. -/

namespace H162730

open TM

/-- `c` leads to `c'` in some number of steps. -/
def Reach (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem Reach.refl (c : Config) : Reach c c := ⟨0, rfl⟩

theorem Reach.trans {a b c : Config} (h : Reach a b) (h' : Reach b c) : Reach a c := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  exact ⟨_, steps_seq H162730.trans hn hm⟩

/-- The snapshot `G D t^(w₁+2) D … D t^e E> 0^∞`. -/
def Snap (e : Nat) (ws : List Nat) (G : Tape) : Config := ⟨rep e tL (Mid ws G), blank, .E⟩

/-- The snapshot just after a birth: `X t^z 0 t^2 E> 0^∞`. -/
def Born (z : Nat) (X : Tape) : Config := ⟨rep 2 tL (cons false (rep z tL X)), blank, .E⟩

theorem rep_one_more (n : Nat) (w : List Bool) (s : Tape) : rep n w (app w s) = rep (n + 1) w s := rep_app_comm n w s

/-! ## One round -/

/-- `right_mid`, stopped one step before its end, where the head is in E. -/
theorem right_mid_E : ∀ (ws : List Nat) (L : Tape),
    Reach ⟨app [false] L, MidI ws (rep 2 tI blank), .D⟩ ⟨Mid ws (rep 2 tL L), blank, .E⟩
  | [], L => by
    have h : steps 44 ⟨app [false] L, app DI (rep 2 tI blank), .D⟩ =
        some ⟨app DL (rep 2 tL L), cons false blank, .E⟩ := rfl
    rw [cons_false_blank] at h
    exact ⟨44, h⟩
  | w :: ws, L => by
    show Reach ⟨app [false] L, MidI ws (rep (w + 2) tI (app DI (rep 2 tI blank))), .D⟩
      ⟨app DL (rep (w + 2) tL (Mid ws (rep 2 tL L))), blank, .E⟩
    rw [rep_two_add, rep_two_add w tL]
    have h1 := right_mid ws L (rep w tI (app DI (rep 2 tI blank)))
    have h2 := cross_r trans t_right w (Mid ws (rep 2 tL L)) (app DI (rep 2 tI blank))
    have h3 : steps 44 ⟨app [false] (rep w tL (Mid ws (rep 2 tL L))), app DI (rep 2 tI blank), .D⟩ =
        some ⟨app DL (rep 2 tL (rep w tL (Mid ws (rep 2 tL L)))), cons false blank, .E⟩ := rfl
    rw [cons_false_blank] at h3
    exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-- One round takes one t from the reservoir, also when it is the last one. -/
theorem round_any {g : Nat} {G G' : Tape} (hG : Gadget g G G') (ws : List Nat) :
    ∀ c, Reach (Snap (c + 1) ws G) (Snap c ws (rep 2 tL G'))
  | c + 1 => ⟨_, round_lift hG ws c⟩
  | 0 => by
    have e0 : app [false, true, false] (app [false, true] blank) = rep 2 tI blank := by
      show _ = app [false, true, false] (app [false, true] (cons false blank))
      rw [cons_false_blank]
    have h0 : steps 6 ⟨rep 1 tL (Mid ws G), blank, .E⟩ =
        some ⟨rep 1 tL (Mid ws G), app [true] (app [false, true] blank), .D⟩ := rfl
    have h1 : steps 3 ⟨rep 1 tL (Mid ws G), app [true] (app [false, true] blank), .D⟩ =
        some ⟨Mid ws G, app [true] (app [false, true, false] (app [false, true] blank)), .D⟩ := rfl
    rw [e0] at h1
    have h2 := left_mid ws G (rep 2 tI blank)
    have h3 := hG (MidI ws (rep 2 tI blank))
    exact Reach.trans ⟨_, steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 h3))⟩ (right_mid_E ws G')

/-- One round with no active defect: the run at the right end grows by one t. -/
theorem round_nod {g : Nat} {G G' : Tape} (hG : Gadget g (app tL G) G') :
    Reach ⟨app tL G, blank, .E⟩ ⟨app tL G', blank, .E⟩ := by
  have h0 : steps 6 ⟨app tL G, blank, .E⟩ = some ⟨app tL G, app [true] (app [false, true] blank), .D⟩ := rfl
  have h1 := hG (app [false, true] blank)
  have h2 : steps 4 ⟨app [false] G', app [false, true] blank, .D⟩ = some ⟨app tL G', blank, .E⟩ := rfl
  exact ⟨_, steps_seq trans h0 (steps_seq trans h1 h2)⟩

/-! ## The marker's two gadgets, for every tape on its left -/

theorem gad_one (b : Nat) (X : Tape) :
    Gadget (b * 3 + (3 + b * 5)) (rep b tL (cons true X)) (rep b tL (cons false X)) := fun R => by
  have h0 := cross_l trans t_left b (cons true X) R
  have h1 : steps 3 ⟨cons true X, app [true] (rep b tI R), .D⟩ = some ⟨cons false (cons false X), rep b tI R, .D⟩ := rfl
  have h2 := cross_r trans t_right b (cons false X) R
  exact steps_seq trans h0 (steps_seq trans h1 h2)

theorem gad_zero (b : Nat) (X : Tape) :
    Gadget (b * 3 + (5 + b * 5)) (rep b tL (cons false (app tL X))) (rep (b + 1) tL (cons true X)) := fun R => by
  have h0 := cross_l trans t_left b (cons false (app tL X)) R
  have h1 : steps 5 ⟨cons false (app tL X), app [true] (rep b tI R), .D⟩ =
      some ⟨cons false (app tL (cons true X)), rep b tI R, .D⟩ := rfl
  have h2 := cross_r trans t_right b (app tL (cons true X)) R
  rw [rep_one_more] at h2
  exact steps_seq trans h0 (steps_seq trans h1 h2)

theorem two_more (b : Nat) (s : Tape) : rep 2 tL (rep b tL s) = rep (b + 2) tL s := (rep_two_add b tL s).symm

theorem step_one (c b : Nat) (ws : List Nat) (X : Tape) :
    Reach (Snap (c + 1) ws (rep b tL (cons true X))) (Snap c ws (rep (b + 2) tL (cons false X))) := by
  have h := round_any (gad_one b X) ws c
  rwa [two_more] at h

theorem step_zero (c b : Nat) (ws : List Nat) (X : Tape) :
    Reach (Snap (c + 1) ws (rep b tL (cons false (app tL X)))) (Snap c ws (rep (b + 3) tL (cons true X))) := by
  have h := round_any (gad_zero b X) ws c
  rwa [two_more] at h

/-- The marker eats k t in 2 k rounds. -/
theorem drift : ∀ (k c b : Nat) (ws : List Nat) (X : Tape),
    Reach (Snap (c + 2 * k) ws (rep b tL (cons false (rep k tL X)))) (Snap c ws (rep (b + 5 * k) tL (cons false X)))
  | 0, _, _, _, _ => Reach.refl _
  | k + 1, c, b, ws, X => by
    have h1 := step_zero (c + 2 * k + 1) b ws (rep k tL X)
    have h2 := step_one (c + 2 * k) (b + 3) ws (rep k tL X)
    have h3 := drift k c (b + 5) ws X
    rw [show b + 5 + 5 * k = b + 5 * (k + 1) by omega] at h3
    exact h1.trans (h2.trans h3)

/-- The same with no active defect: the run at the right end grows by 3 for every t. -/
theorem drift_nod : ∀ (k b : Nat) (X : Tape),
    Reach ⟨rep (b + 1) tL (cons false (rep k tL X)), blank, .E⟩ ⟨rep (b + 1 + 3 * k) tL (cons false X), blank, .E⟩
  | 0, _, _ => Reach.refl _
  | k + 1, b, X => by
    have h1 : Reach ⟨rep (b + 1) tL (cons false (rep (k + 1) tL X)), blank, .E⟩
        ⟨rep (b + 3) tL (cons true (rep k tL X)), blank, .E⟩ := round_nod (gad_zero (b + 1) (rep k tL X))
    have h2 : Reach ⟨rep (b + 3) tL (cons true (rep k tL X)), blank, .E⟩
        ⟨rep (b + 4) tL (cons false (rep k tL X)), blank, .E⟩ := round_nod (gad_one (b + 3) (rep k tL X))
    have h3 := drift_nod k (b + 3) X
    rw [show b + 3 + 1 + 3 * k = b + 1 + 3 * (k + 1) by omega] at h3
    exact h1.trans (h2.trans h3)

/-! ## Crossing a frozen D -/

/-- Nine rounds, for every reservoir of at least nine t. -/
theorem pass (b y c : Nat) (ws : List Nat) (L : Tape) :
    Reach (Snap (c + 9) ws (rep (b + 10) tL (cons false (app DL (rep (y + 8) tL L)))))
      (Snap c ws (rep (b + 18) tL (app DL (rep 18 tL (cons false (rep y tL L)))))) := by
  have r0 := round_any (g_passage_0 b y L) ws (c + 8)
  have r1 := round_any (g_passage_1 b y L) ws (c + 7)
  have r2 := round_any (g_passage_2 b y L) ws (c + 6)
  have r3 := round_any (g_passage_3 b y L) ws (c + 5)
  have r4 := round_any (g_passage_4 b y L) ws (c + 4)
  have r5 := round_any (g_passage_5 b y L) ws (c + 3)
  have r6 := round_any (g_passage_6 b y L) ws (c + 2)
  have r7 := round_any (g_passage_7 b y L) ws (c + 1)
  have r8 := round_any (G' := rep 2 tL (rep 2 tL (rep 2 tL (rep 2 tL (rep 2 tL (rep 2 tL (rep 2 tL (rep 2 tL
    (rep b tL (app DL (rep 18 tL (cons false (rep y tL L)))))))))))))
    (g_passage_8 b y L) ws c
  have e : rep 2 tL (rep 2 tL (rep 2 tL (rep 2 tL (rep 2 tL (rep 2 tL (rep 2 tL (rep 2 tL (rep 2 tL
    (rep b tL (app DL (rep 18 tL (cons false (rep y tL L))))))))))))) =
      rep (b + 18) tL (app DL (rep 18 tL (cons false (rep y tL L)))) := by
    simp only [two_more]
  rw [e] at r8
  exact r0.trans (r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans (r7.trans r8)))))))

/-- The first D: the run on its right becomes the reservoir. -/
theorem pass_nod (b y : Nat) (L : Tape) :
    Reach ⟨rep (b + 10) tL (cons false (app DL (rep (y + 8) tL L))), blank, .E⟩
      (Snap (b + 9) [] (rep 18 tL (cons false (rep y tL L)))) := by
  have h := passage_nod b y L
  have e : rep 9 tL (rep b tL (app DL (rep 18 tL (cons false (rep y tL L))))) =
      rep (b + 9) tL (app DL (rep 18 tL (cons false (rep y tL L)))) := by rw [Nat.add_comm b 9, rep_add]
  show Reach _ ⟨rep (b + 9) tL (app DL (rep 18 tL (cons false (rep y tL L)))), blank, .E⟩
  rw [← e]
  exact ⟨_, h⟩

theorem mid_snoc (w : Nat) (G : Tape) : ∀ ws : List Nat,
    Mid (ws ++ [w]) G = Mid ws (rep (w + 2) tL (app DL G))
  | [] => rfl
  | v :: ws => by
    show app DL (rep (v + 2) tL (Mid (ws ++ [w]) G)) = app DL (rep (v + 2) tL (Mid ws (rep (w + 2) tL (app DL G))))
    rw [mid_snoc w G ws]

/-- The marker eats the v t left of its run and crosses the next D: 2 v + 9 rounds. -/
theorem cross (v y c : Nat) (ws : List Nat) (L : Tape) :
    Reach (Snap (c + (2 * v + 9)) ws (rep 18 tL (cons false (rep v tL (app DL (rep (y + 8) tL L))))))
      (Snap c (ws ++ [5 * v + 24]) (rep 18 tL (cons false (rep y tL L)))) := by
  have h1 := drift v (c + 9) 18 ws (app DL (rep (y + 8) tL L))
  have h2 := pass (5 * v + 8) y c ws L
  rw [show c + 9 + 2 * v = c + (2 * v + 9) by omega, show 18 + 5 * v = 5 * v + 8 + 10 by omega] at h1
  rw [show 5 * v + 8 + 18 = 5 * v + 24 + 2 by omega] at h2
  unfold Snap at h1 h2 ⊢
  rw [mid_snoc]
  exact h1.trans h2

/-! ## The way through all frozen runs

The frozen runs are given by `vs`: the i-th one has vᵢ + 8 t, in the order in which the marker meets them. -/

/-- Rounds for crossing the runs of `vs`: 2 v + 9 = 2 y - 7 for a run of y = v + 8. -/
def cost : List Nat → Nat
  | [] => 0
  | v :: vs => (2 * v + 9) + cost vs

/-- The tape left of a marker that has just entered the first run of `vs`, or the wall run Y + 8 if there is none. -/
def Inside : List Nat → Nat → Tape → Tape
  | [], Y, L => rep Y tL L
  | v :: vs, Y, L => rep v tL (Mid (vs.map (· + 6)) (rep (Y + 8) tL L))

/-- The first frozen run, seen from the D on its right. -/
theorem mid_inside (vs : List Nat) (Y : Nat) (L : Tape) : ∃ y X,
    Mid (vs.map (· + 6)) (rep (Y + 8) tL L) = app DL (rep (y + 8) tL X) ∧ Inside vs Y L = rep y tL X := by
  cases vs with
  | nil => exact ⟨Y, L, rfl, rfl⟩
  | cons v vs => exact ⟨v, _, rfl, rfl⟩

theorem cross_all : ∀ (vs : List Nat) (Y c : Nat) (ws : List Nat) (L : Tape),
    Reach (Snap (c + cost vs) ws (rep 18 tL (cons false (Inside vs Y L))))
      (Snap c (ws ++ vs.map (fun v => 5 * v + 24)) (rep 18 tL (cons false (rep Y tL L))))
  | [], Y, c, ws, L => by
    rw [List.map_nil, List.append_nil]
    exact Reach.refl _
  | v :: vs, Y, c, ws, L => by
    obtain ⟨y, X, h1, h2⟩ := mid_inside vs Y L
    have a := cross v y (c + cost vs) ws X
    have b := cross_all vs Y c (ws ++ [5 * v + 24]) L
    rw [← h1, ← h2] at a
    rw [List.append_assoc] at b
    rw [show c + cost (v :: vs) = c + cost vs + (2 * v + 9) by simp only [cost]; omega]
    exact a.trans b

/-- From a birth next to a run of z t to the entrance of the wall run: the reservoir starts as 3 z + 1. -/
theorem life (z Y c : Nat) (vs : List Nat) (L : Tape) (hz : 3 ≤ z) (hc : 3 * z + 1 = c + cost vs) :
    Reach (Born z (Mid (vs.map (· + 6)) (rep (Y + 8) tL L)))
      (Snap c (vs.map (fun v => 5 * v + 24)) (rep 18 tL (cons false (rep Y tL L)))) := by
  obtain ⟨y, X, h1, h2⟩ := mid_inside vs Y L
  obtain ⟨b, rfl⟩ : ∃ b, z = b + 3 := ⟨z - 3, by omega⟩
  have a := drift_nod (b + 3) 1 (Mid (vs.map (· + 6)) (rep (Y + 8) tL L))
  have p := pass_nod (3 * b + 1) y X
  rw [← h1, ← h2] at p
  rw [show 1 + 1 + 3 * (b + 3) = 3 * b + 1 + 10 by omega] at a
  rw [show 3 * b + 1 + 9 = c + cost vs by omega] at p
  exact a.trans (p.trans (cross_all vs Y c [] L))

/-! ## The law -/

theorem cost_scaled : ∀ vs : List Nat, cost (vs.map (fun v => 5 * v + 18)) = 5 * cost vs
  | [] => rfl
  | v :: vs => by
    have h := cost_scaled vs
    simp only [List.map_cons, cost, h]
    omega

/-- The reservoir runs out inside the wall run, and the birth freezes the marker there as `t^(5k+26) 1 t^a`. -/
theorem freeze (v k a : Nat) (ws : List Nat) (L : Tape) :
    Reach (Snap (2 * k + 1) ((5 * v + 24) :: ws) (rep 18 tL (cons false (rep (a + k + 2) tL L))))
      (Born (5 * v + 26) (Mid ws (rep (5 * k + 26) tL (cons true (rep a tL L))))) := by
  have e : rep (a + k + 2) tL L = rep k tL (rep (a + 2) tL L) := by
    rw [show a + k + 2 = k + (a + 2) by omega, rep_add]
  have h1 := drift k 1 18 ((5 * v + 24) :: ws) (rep (a + 2) tL L)
  rw [show 1 + 2 * k = 2 * k + 1 by omega, ← e] at h1
  have h2 := step_zero 0 (18 + 5 * k) ((5 * v + 24) :: ws) (rep (a + 1) tL L)
  have h3 := birth_one_many a (5 * k + 21) (5 * v + 22) ws L
  rw [show 18 + 5 * k + 3 = 5 * k + 21 by omega] at h2
  exact h1.trans (h2.trans ⟨_, h3⟩)

/-- **Direct merges.**  A marker born next to z' t crosses the frozen runs v + 8 and v₂ + 8, … (`vs`) and stops as a
frozen `1` in the run after them (`hstop`: its 3 z' + 1 rounds are used up there).  The next marker, born
next to z = 5 (v + 8) - 14 = 5 v + 26 t, reaches that wall if its reservoir suffices, and shows `1 1` there with exactly
e = 5 z - 15 z' - 41 t left, whatever `vs`, k, a and the tape L further left are. -/
theorem direct_merge (z' v k a e : Nat) (vs : List Nat) (L : Tape) (hz : 3 ≤ z')
    (hstop : 3 * z' + 1 = (2 * k + 1) + cost (v :: vs)) (he : e + 15 * z' + 41 = 5 * (5 * v + 26)) :
    let wall := rep (5 * k + 26) tL (cons true (rep a tL L))
    let older := Mid ((v :: vs).map (· + 6)) (rep (a + k + 10) tL L)
    let next := Born (5 * v + 26) (Mid (vs.map (fun u => 5 * u + 24)) wall)
    Reach (Born z' older) next ∧
      ∃ ws b, Reach next (Snap e ws (rep b tL (cons true (cons true (rep a tL L))))) := by
  intro wall older next
  refine ⟨(life z' (a + k + 2) (2 * k + 1) (v :: vs) L hz hstop).trans (freeze v k a _ L),
    (vs.map (fun u => 5 * u + 18)).map (fun u => 5 * u + 24), 18 + 5 * (5 * k + 17) + 3, ?_⟩
  have hm : (vs.map (fun u => 5 * u + 18)).map (· + 6) = vs.map (fun u => 5 * u + 24) := by
    rw [List.map_map]; rfl
  have hcost := cost_scaled vs
  simp only [cost] at hstop
  have h1 := life (5 * v + 26) (5 * k + 18) (e + 1 + 2 * (5 * k + 17)) (vs.map (fun u => 5 * u + 18))
    (cons true (rep a tL L)) (by omega) (by omega)
  rw [hm] at h1
  have h2 := drift (5 * k + 17) (e + 1) 18 ((vs.map (fun u => 5 * u + 18)).map (fun u => 5 * u + 24))
    (app tL (cons true (rep a tL L)))
  rw [rep_one_more] at h2
  exact h1.trans (h2.trans (step_zero e _ _ _))

/-- The reservoir left at a direct merge is 4 mod 5.  In the simulations a birth leaves `1 1` standing only if the merge
would come at reservoir -2, which is 3 mod 5. -/
theorem direct_merge_residue {z z' e : Nat} (he : e + 15 * z' + 41 = 5 * z) : e % 5 = 4 := by omega

/-- The hypotheses can be met: from `110^25 D 110^23 D 110^21 0 110^2` the second marker shows `1 1` with 149 t left. -/
example : ∃ ws b, Reach (Born 21 (Mid [21] (rep 25 tL blank))) (Snap 149 ws (rep b tL (cons true (cons true (rep 3 tL blank))))) := by
  obtain ⟨h1, ws, b, h2⟩ := direct_merge 21 15 12 3 149 [] blank (by decide) (by decide) (by decide)
  exact ⟨ws, b, h1.trans h2⟩

end H162730
