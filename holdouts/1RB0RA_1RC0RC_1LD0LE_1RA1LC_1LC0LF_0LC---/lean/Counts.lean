import Tokens

/-! The count rules of the round map (`py/roundmap.py`), for every number of calls, from the one-call rules of
`Tokens.lean`.  `Seg ins outs w w'`: whatever the left side, if it answers the calls `outs` then the token `w`
in front of it answers the calls `ins` and becomes `w'` (the form of busycoq PR 48), with at least one step more
for each call of `ins`.  `pw n cs` is `cs` repeated
`n` times.  Tokens are read from the head outwards: V = 1100, K = 00, Q = 10; Vp = 0110, Kp = 01, W = 0001,
Wp = 0101 are the forms they take during a round. -/

namespace H130046

open TM

def Seg (ins outs : List Call) (w w' : List Bool) : Prop :=
  ∀ n L L', Side outs n L L' → Side ins (n + ins.length) (app w L) (app w' L')

/-- `cs` repeated `n` times. -/
def pw : Nat → List Call → List Call
  | 0, _ => []
  | n + 1, cs => cs ++ pw n cs

theorem pw_add (a b : Nat) (cs : List Call) : pw (a + b) cs = pw a cs ++ pw b cs := by
  induction a with
  | zero => simp [pw]
  | succ a ih => rw [Nat.add_right_comm, pw, pw, ih, List.append_assoc]

theorem pw_mul (a b : Nat) (cs : List Call) : pw (a * b) cs = pw a (pw b cs) := by
  induction a with
  | zero => simp [pw]
  | succ a ih => rw [Nat.succ_mul, Nat.add_comm, pw_add, ih, pw]

theorem pw_two (m : Nat) (c : Call) : pw (2 * m) [c] = pw m [c, c] := by
  rw [Nat.mul_comm, pw_mul]; rfl

theorem pw_succ_right (m : Nat) (cs : List Call) : pw (m + 1) cs = pw m cs ++ cs := by
  rw [pw_add]; simp [pw]

theorem Seg.nil (w : List Bool) : Seg [] [] w w := by
  rintro n L L' ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

theorem Seg.comp {i₁ o₁ i₂ o₂ : List Call} {w₁ w₂ w₃ : List Bool} (h₁ : Seg i₁ o₁ w₁ w₂) (h₂ : Seg i₂ o₂ w₂ w₃) :
    Seg (i₁ ++ i₂) (o₁ ++ o₂) w₁ w₃ := by
  intro n L L'' h
  obtain ⟨a, b, L', rfl, ha, hb⟩ := Side.split h
  rw [List.length_append, show a + b + (i₁.length + i₂.length) = a + i₁.length + (b + i₂.length) by omega]
  exact Side.append (h₁ a L L' ha) (h₂ b L' L'' hb)

theorem Seg.pow {i o : List Call} {w : List Bool} (h : Seg i o w w) (n : Nat) : Seg (pw n i) (pw n o) w w := by
  induction n with
  | zero => exact Seg.nil w
  | succ n ih => exact Seg.comp h ih

theorem Seg.congr {i o i' o' : List Call} {w w' : List Bool} (hi : i = i') (ho : o = o') (h : Seg i o w w') :
    Seg i' o' w w' := hi ▸ ho ▸ h

/-! One call. -/

theorem segC {t : St} {c : Call} (hc : ∀ n l l', c.holds n l l' ↔ CallC n t l l') {o : List Call} {w w' : List Bool}
    (h : ∀ n L0 M, Side o n L0 M → CallC (n + 1) t (app w L0) (app w' M)) : Seg [c] o w w' := by
  intro n L L' hs
  exact ⟨n + 1, 0, rfl, app w' L', (hc _ _ _).2 (h n L L' hs), rfl, rfl⟩

theorem segD {o : List Call} {w w' : List Bool}
    (h : ∀ n L0 M, Side o n L0 M → CallD (n + 1) (app w L0) (app w' M)) : Seg [.d] o w w' := by
  intro n L L' hs
  exact ⟨n + 1, 0, rfl, app w' L', h n L L' hs, rfl, rfl⟩

theorem hA : ∀ n l l', Call.ca.holds n l l' ↔ CallC n .A l l' := fun _ _ _ => Iff.rfl
theorem hB : ∀ n l l', Call.cb.holds n l l' ↔ CallC n .B l l' := fun _ _ _ => Iff.rfl

theorem seg_K_c : Seg [.ca] [] [false, false] [false, true] :=
  segC hA (fun _ _ _ h => by obtain ⟨rfl, rfl⟩ := h; exact tok_K_c _)
theorem seg_W_c : Seg [.ca] [] [false, false, false, true] [false, true, false, true] :=
  segC hA (fun _ _ _ h => by obtain ⟨rfl, rfl⟩ := h; exact tok_W_c _)
theorem seg_Kp_cA : Seg [.ca] [.ca] [false, true] [false, false] := segC hA (fun _ => tok_Kp_cA)
theorem seg_Kp_cB : Seg [.ca] [.cb, .cb] [false, true] [false, true] := segC hA (fun _ => tok_Kp_cB)
theorem seg_Q_cA : Seg [.cb] [.ca] [true, false] [true, false] := segC hB (fun _ => tok_Q_cA)
theorem seg_Q_cB : Seg [.ca] [.cb] [true, false] [false, true] := segC hA (fun _ => tok_Q_cB)
theorem seg_V_cA : Seg [.ca] [.d, .ca, .ca] [true, true, false, false] [false, true, true, false] := segC hA (fun _ => tok_V_cA)
theorem seg_V_cB : Seg [.ca] [.d, .cb] [true, true, false, false] [false, false, false, true] := segC hA (fun _ => tok_V_cB)
theorem seg_Vp_cA : Seg [.ca] [.ca, .ca] [false, true, true, false] [false, true, true, false] := segC hA (fun _ => tok_Vp_cA)
theorem seg_Wp_cB : Seg [.ca] [.cb, .cb] [false, true, false, true] [false, false, false, true] := segC hA (fun _ => tok_Wp_cB)
theorem seg_K_d : Seg [.d] [] [false, false] [true, false] :=
  segD (fun _ _ _ h => by obtain ⟨rfl, rfl⟩ := h; exact tok_K_d _)
theorem seg_Q_d : Seg [.d] [.d] [true, false] [false, false] := segD (fun _ => tok_Q_d)
theorem seg_V_d : Seg [.d] [.d, .d] [true, true, false, false] [true, true, false, false] := segD (fun _ => tok_V_d)

/-! D-units: V doubles them, K and Q are a binary digit they are added to (K = 0, Q = 1). -/

/-- V: x D-units in, 2x out. -/
theorem V_D (x : Nat) : Seg (pw x [.d]) (pw (2 * x) [.d]) [true, true, false, false] [true, true, false, false] :=
  Seg.congr rfl (by rw [pw_two]) (Seg.pow seg_V_d x)

/-- K with 2q D-units: q out, K again. -/
theorem K_D_even (q : Nat) : Seg (pw (2 * q) [.d]) (pw q [.d]) [false, false] [false, false] :=
  Seg.congr (by rw [pw_two]; rfl) rfl (Seg.pow (Seg.comp seg_K_d seg_Q_d) q)

/-- K with 2q+1 D-units: q out, now Q. -/
theorem K_D_odd (q : Nat) : Seg (pw (2 * q + 1) [.d]) (pw q [.d]) [false, false] [true, false] :=
  Seg.congr (by rw [pw_succ_right]) (by simp) (Seg.comp (K_D_even q) seg_K_d)

/-- Q with 2q D-units: q out, Q again. -/
theorem Q_D_even (q : Nat) : Seg (pw (2 * q) [.d]) (pw q [.d]) [true, false] [true, false] :=
  Seg.congr (by rw [pw_two]; rfl) (by simp) (Seg.pow (Seg.comp seg_Q_d seg_K_d) q)

/-- Q with 2q+1 D-units: q+1 out, now K. -/
theorem Q_D_odd (q : Nat) : Seg (pw (2 * q + 1) [.d]) (pw (q + 1) [.d]) [true, false] [false, false] :=
  Seg.congr (by rw [pw_succ_right]) (by rw [pw_succ_right]) (Seg.comp (Q_D_even q) seg_Q_d)

/-! C-calls, by the answer of the left side (its mode). -/

/-- V, left side answers A: n+1 C-calls in; one D-unit, then 2(n+1) C-calls out; V becomes Vp. -/
theorem V_C_A (n : Nat) :
    Seg (pw (n + 1) [.ca]) (.d :: pw (2 * (n + 1)) [.ca]) [true, true, false, false] [false, true, true, false] :=
  Seg.congr rfl (by rw [pw_two]; rfl) (Seg.comp seg_V_cA (Seg.pow seg_Vp_cA n))

/-- V, left side answers B, 2q+1 C-calls: one D-unit and 2q+1 C-calls out; V becomes W. -/
theorem V_C_B_odd (q : Nat) :
    Seg (pw (2 * q + 1) [.ca]) (.d :: pw (2 * q + 1) [.cb]) [true, true, false, false] [false, false, false, true] :=
  Seg.congr (by show _ = [.ca] ++ pw (2 * q) [.ca]; rw [pw_two]; rfl)
    (by show _ = .d :: ([.cb] ++ pw (2 * q) [.cb]); rw [pw_two]; rfl)
    (Seg.comp seg_V_cB (Seg.pow (Seg.comp seg_W_c seg_Wp_cB) q))

/-- V, left side answers B, 2q+2 C-calls: one D-unit and 2q+1 C-calls out; V becomes Wp. -/
theorem V_C_B_even (q : Nat) :
    Seg (pw (2 * q + 2) [.ca]) (.d :: pw (2 * q + 1) [.cb]) [true, true, false, false] [false, true, false, true] :=
  Seg.congr (by rw [pw_succ_right (2 * q + 1)]) (by simp) (Seg.comp (V_C_B_odd q) seg_W_c)

/-- K, left side answers A, 2q C-calls: q out, K again. -/
theorem K_C_A_even (q : Nat) : Seg (pw (2 * q) [.ca]) (pw q [.ca]) [false, false] [false, false] :=
  Seg.congr (by rw [pw_two]; rfl) rfl (Seg.pow (Seg.comp seg_K_c seg_Kp_cA) q)

/-- K, left side answers A, 2q+1 C-calls: q out, now Kp. -/
theorem K_C_A_odd (q : Nat) : Seg (pw (2 * q + 1) [.ca]) (pw q [.ca]) [false, false] [false, true] :=
  Seg.congr (by rw [pw_succ_right]) (by simp) (Seg.comp (K_C_A_even q) seg_K_c)

/-- K, left side answers B, n+1 C-calls: 2n out, now Kp. -/
theorem K_C_B (n : Nat) : Seg (pw (n + 1) [.ca]) (pw (2 * n) [.cb]) [false, false] [false, true] :=
  Seg.congr rfl (by rw [pw_two]; rfl) (Seg.comp seg_K_c (Seg.pow seg_Kp_cB n))

/-- Q, left side answers A: n C-calls, each answered B; n out, Q again. -/
theorem Q_C_A (n : Nat) : Seg (pw n [.cb]) (pw n [.ca]) [true, false] [true, false] := Seg.pow seg_Q_cA n

/-- Q, left side answers B, n+1 C-calls: 2n+1 out, now Kp. -/
theorem Q_C_B (n : Nat) : Seg (pw (n + 1) [.ca]) (pw (2 * n + 1) [.cb]) [true, false] [false, true] :=
  Seg.congr rfl (by show _ = [.cb] ++ pw (2 * n) [.cb]; rw [pw_two])
    (Seg.comp seg_Q_cB (Seg.pow seg_Kp_cB n))

end H130046
