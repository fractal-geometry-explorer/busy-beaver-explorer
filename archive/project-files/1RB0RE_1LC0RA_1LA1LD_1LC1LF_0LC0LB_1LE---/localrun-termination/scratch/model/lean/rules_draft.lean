/-- A,1,l+2 -> A,3,[l] -/
theorem evA1 (l : Nat) (L R : Tape) :
    steps (4) ⟨cons false (cons true (L)), cons true (cons true (rep (l) [true] (cons false (R)))), .A⟩ = some ⟨L, cons true (cons true (cons true (cons false (rep (l) [true] (cons false (R)))))), .A⟩ := by
  have hn : 4 = 4 := by omega
  have h0 : steps 4 ⟨cons false (cons true (L)), cons true (cons true (rep (l) [true] (cons false (R)))), .A⟩ = some ⟨L, cons true (cons true (cons true (cons false (rep (l) [true] (cons false (R)))))), .A⟩ := rfl
  exact steps_congr trans hn (h0)


/-- A,2,1 -> A,3,[0] -/
theorem evA2one (L R : Tape) :
    steps (7) ⟨cons true (cons false (cons true (L))), cons true (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (cons true (cons false (cons false (R))))), .A⟩ := by
  have hn : 7 = 7 := by omega
  have h0 : steps 7 ⟨cons true (cons false (cons true (L))), cons true (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (cons true (cons false (cons false (R))))), .A⟩ := rfl
  exact steps_congr trans hn (h0)


/-- A,2,l+2 -> C,4,[l] -/
theorem evA2 (l : Nat) (L R : Tape) :
    steps (5) ⟨cons true (cons false (cons true (L))), cons true (cons true (rep (l) [true] (cons false (R)))), .A⟩ = some ⟨L, cons true (cons true (cons true (cons true (cons false (rep (l) [true] (cons false (R))))))), .C⟩ := by
  have hn : 5 = 5 := by omega
  have h0 : steps 5 ⟨cons true (cons false (cons true (L))), cons true (cons true (rep (l) [true] (cons false (R)))), .A⟩ = some ⟨L, cons true (cons true (cons true (cons true (cons false (rep (l) [true] (cons false (R))))))), .C⟩ := rfl
  exact steps_congr trans hn (h0)


/-- B,1,l+6 -> D,3,[1,1,l] -/
theorem evB1 (l : Nat) (L R : Tape) :
    steps (26) ⟨cons false (cons true (L)), cons true (cons true (cons true (cons true (cons true (cons true (rep (l) [true] (cons false (R)))))))), .B⟩ = some ⟨L, cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (rep (l) [true] (cons false (R)))))))))), .D⟩ := by
  have hn : 26 = 26 := by omega
  have h0 : steps 26 ⟨cons false (cons true (L)), cons true (cons true (cons true (cons true (cons true (cons true (rep (l) [true] (cons false (R)))))))), .B⟩ = some ⟨L, cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (rep (l) [true] (cons false (R)))))))))), .D⟩ := rfl
  exact steps_congr trans hn (h0)


/-- B,2,l+3 -> A,3,[1,l] -/
theorem evB2 (l : Nat) (L R : Tape) :
    steps (9) ⟨cons true (cons false (cons true (L))), cons true (cons true (cons true (rep (l) [true] (cons false (R))))), .B⟩ = some ⟨L, cons true (cons true (cons true (cons false (cons true (cons false (rep (l) [true] (cons false (R)))))))), .A⟩ := by
  have hn : 9 = 9 := by omega
  have h0 : steps 9 ⟨cons true (cons false (cons true (L))), cons true (cons true (cons true (rep (l) [true] (cons false (R))))), .B⟩ = some ⟨L, cons true (cons true (cons true (cons false (cons true (cons false (rep (l) [true] (cons false (R)))))))), .A⟩ := rfl
  exact steps_congr trans hn (h0)


/-- C,1,l+1 -> C,l+3 -/
theorem evC1 (l : Nat) (L R : Tape) :
    steps (2) ⟨cons false (cons true (L)), cons true (rep (l) [true] (cons false (R))), .C⟩ = some ⟨L, cons true (cons true (cons true (rep (l) [true] (cons false (R))))), .C⟩ := by
  have hn : 2 = 2 := by omega
  have h0 : steps 2 ⟨cons false (cons true (L)), cons true (rep (l) [true] (cons false (R))), .C⟩ = some ⟨L, cons true (cons true (cons true (rep (l) [true] (cons false (R))))), .C⟩ := rfl
  exact steps_congr trans hn (h0)


/-- C,2,l+1 -> E,l+4 -/
theorem evC2 (l : Nat) (L R : Tape) :
    steps (3) ⟨cons true (cons false (cons true (L))), cons true (rep (l) [true] (cons false (R))), .C⟩ = some ⟨L, cons true (cons true (cons true (cons true (rep (l) [true] (cons false (R)))))), .E⟩ := by
  have hn : 3 = 3 := by omega
  have h0 : steps 3 ⟨cons true (cons false (cons true (L))), cons true (rep (l) [true] (cons false (R))), .C⟩ = some ⟨L, cons true (cons true (cons true (cons true (rep (l) [true] (cons false (R)))))), .E⟩ := rfl
  exact steps_congr trans hn (h0)


/-- D,1,l+1 -> E,l+3 -/
theorem evD1 (l : Nat) (L R : Tape) :
    steps (2) ⟨cons false (cons true (L)), cons true (rep (l) [true] (cons false (R))), .D⟩ = some ⟨L, cons true (cons true (cons true (rep (l) [true] (cons false (R))))), .E⟩ := by
  have hn : 2 = 2 := by omega
  have h0 : steps 2 ⟨cons false (cons true (L)), cons true (rep (l) [true] (cons false (R))), .D⟩ = some ⟨L, cons true (cons true (cons true (rep (l) [true] (cons false (R))))), .E⟩ := rfl
  exact steps_congr trans hn (h0)


/-- E,1,l+1 -> C,2,[l] -/
theorem evE1 (l : Nat) (L R : Tape) :
    steps (2) ⟨cons false (cons true (L)), cons true (rep (l) [true] (cons false (R))), .E⟩ = some ⟨L, cons true (cons true (cons false (rep (l) [true] (cons false (R))))), .C⟩ := by
  have hn : 2 = 2 := by omega
  have h0 : steps 2 ⟨cons false (cons true (L)), cons true (rep (l) [true] (cons false (R))), .E⟩ = some ⟨L, cons true (cons true (cons false (rep (l) [true] (cons false (R))))), .C⟩ := rfl
  exact steps_congr trans hn (h0)


/-- E,2,l+7 -> D,3,[1,1,1,l] -/
theorem evE2 (l : Nat) (L R : Tape) :
    steps (39) ⟨cons true (cons false (cons true (L))), cons true (cons true (cons true (cons true (cons true (cons true (cons true (rep (l) [true] (cons false (R))))))))), .E⟩ = some ⟨L, cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (l) [true] (cons false (R)))))))))))), .D⟩ := by
  have hn : 39 = 39 := by omega
  have h0 : steps 39 ⟨cons true (cons false (cons true (L))), cons true (cons true (cons true (cons true (cons true (cons true (cons true (rep (l) [true] (cons false (R))))))))), .E⟩ = some ⟨L, cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (l) [true] (cons false (R)))))))))))), .D⟩ := rfl
  exact steps_congr trans hn (h0)


/-- B,2,0 -> C,4+Y0,Y[1:] -/
theorem evB20 (L R : Tape) :
    steps (3) ⟨cons true (cons false (cons true (L))), cons false (R), .B⟩ = some ⟨L, cons true (cons true (cons true (cons true (R)))), .C⟩ := by
  have hn : 3 = 3 := by omega
  have h0 : steps 3 ⟨cons true (cons false (cons true (L))), cons false (R), .B⟩ = some ⟨L, cons true (cons true (cons true (cons true (R)))), .C⟩ := rfl
  exact steps_congr trans hn (h0)


/-- B,2,2: to the inner event B,2,Y0 -/
theorem glueB22 (L R : Tape) :
    steps (7) ⟨cons true (cons false (cons true (L))), cons true (cons true (cons false (R))), .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (L)))))), R, .B⟩ := by
  have hn : 7 = 7 := by omega
  have h0 : steps 7 ⟨cons true (cons false (cons true (L))), cons true (cons true (cons false (R))), .B⟩ = some ⟨cons true (cons false (cons true (cons true (cons false (cons true (L)))))), R, .B⟩ := rfl
  exact steps_congr trans hn (h0)


/-- B,2,1: to the inner event B,2,Y0 -/
theorem glueB21 (L R : Tape) :
    steps (2) ⟨cons true (cons false (cons true (L))), cons true (cons false (R)), .B⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (L))))), R, .B⟩ := by
  have hn : 2 = 2 := by omega
  have h0 : steps 2 ⟨cons true (cons false (cons true (L))), cons true (cons false (R)), .B⟩ = some ⟨cons true (cons false (cons true (cons false (cons true (L))))), R, .B⟩ := rfl
  exact steps_congr trans hn (h0)


/-- A,1,1: to the inner event B,2,Y0 -/
theorem glueA11 (L R : Tape) :
    steps (6) ⟨cons false (cons true (L)), cons true (cons false (R)), .A⟩ = some ⟨cons true (cons false (cons true (cons true (L)))), R, .B⟩ := by
  have hn : 6 = 6 := by omega
  have h0 : steps 6 ⟨cons false (cons true (L)), cons true (cons false (R)), .A⟩ = some ⟨cons true (cons false (cons true (cons true (L)))), R, .B⟩ := rfl
  exact steps_congr trans hn (h0)


/-- E,2,5: to the inner event A,1,1 on [1,1]+Y -/
theorem glueE25 (L R : Tape) :
    steps (14) ⟨cons true (cons false (cons true (L))), cons true (cons true (cons true (cons true (cons true (cons false (R)))))), .E⟩ = some ⟨cons false (cons true (cons true (L))), cons true (cons false (cons true (cons false (cons true (cons false (R)))))), .A⟩ := by
  have hn : 14 = 14 := by omega
  have h0 : steps 14 ⟨cons true (cons false (cons true (L))), cons true (cons true (cons true (cons true (cons true (cons false (R)))))), .E⟩ = some ⟨cons false (cons true (cons true (L))), cons true (cons false (cons true (cons false (cons true (cons false (R)))))), .A⟩ := rfl
  exact steps_congr trans hn (h0)


/-- glue: C -> D, l+1 -/
theorem gC (L R : Tape) :
    steps (1) ⟨cons true (L), cons true (R), .C⟩ = some ⟨L, cons true (cons true (R)), .D⟩ := by
  have hn : 1 = 1 := by omega
  have h0 : steps 1 ⟨cons true (L), cons true (R), .C⟩ = some ⟨L, cons true (cons true (R)), .D⟩ := rfl
  exact steps_congr trans hn (h0)


/-- glue: D -> F, l+1 -/
theorem gD (L R : Tape) :
    steps (1) ⟨cons true (L), cons true (R), .D⟩ = some ⟨L, cons true (cons true (R)), .F⟩ := by
  have hn : 1 = 1 := by omega
  have h0 : steps 1 ⟨cons true (L), cons true (R), .D⟩ = some ⟨L, cons true (cons true (R)), .F⟩ := rfl
  exact steps_congr trans hn (h0)


/-- glueA: E -> B,1,[l] -/
theorem gE (l : Nat) (L R : Tape) :
    steps (1) ⟨cons true (L), cons true (rep (l) [true] (cons false (R))), .E⟩ = some ⟨L, cons true (cons false (rep (l) [true] (cons false (R)))), .B⟩ := by
  have hn : 1 = 1 := by omega
  have h0 : steps 1 ⟨cons true (L), cons true (rep (l) [true] (cons false (R))), .E⟩ = some ⟨L, cons true (cons false (rep (l) [true] (cons false (R)))), .B⟩ := rfl
  exact steps_congr trans hn (h0)


/-- glueA: A,l+2 -> C,2,[l] -/
theorem gA2 (l : Nat) (L R : Tape) :
    steps (3) ⟨cons true (L), cons true (cons true (rep (l) [true] (cons false (R)))), .A⟩ = some ⟨L, cons true (cons true (cons false (rep (l) [true] (cons false (R))))), .C⟩ := by
  have hn : 3 = 3 := by omega
  have h0 : steps 3 ⟨cons true (L), cons true (cons true (rep (l) [true] (cons false (R)))), .A⟩ = some ⟨L, cons true (cons true (cons false (rep (l) [true] (cons false (R))))), .C⟩ := rfl
  exact steps_congr trans hn (h0)


/-- glueA: A,1 -> A,2 -/
theorem gA1 (L R : Tape) :
    steps (3) ⟨cons true (L), cons true (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (cons false (R))), .A⟩ := by
  have hn : 3 = 3 := by omega
  have h0 : steps 3 ⟨cons true (L), cons true (cons false (R)), .A⟩ = some ⟨L, cons true (cons true (cons false (R))), .A⟩ := rfl
  exact steps_congr trans hn (h0)
