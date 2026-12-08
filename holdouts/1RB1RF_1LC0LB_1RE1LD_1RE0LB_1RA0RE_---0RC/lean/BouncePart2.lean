import BouncePart1

/-! Part 2 of 3 of `Bounce.lean` (split by `py/lean_split.py` to keep files under 1 MB). -/

set_option maxRecDepth 100000

namespace H154101

open TM

theorem bounce2057 : ∀ c c', Sends [] c c' → RB .A (app win2057 c) (app win2058 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw38 (app iw0 c0))) (app gw71 (app tw38 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce2058 : ∀ c c', Sends [] c c' → RB .A (app win2058 c) (app win2059 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw38 (app iw0 c0))) (app gw18 (app tw38 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce2059 : ∀ c c', Sends [] c c' → RB .A (app win2059 c) (app win2060 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw38 (app iw0 c0))) (app gw129 (app tw38 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce2060 : ∀ c c', Sends [] c c' → RB .A (app win2060 c) (app win2061 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw38 (app iw0 c0))) (app gw55 (app tw38 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce2061 : ∀ c c', Sends [] c c' → RB .A (app win2061 c) (app win2062 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw38 (app iw0 c0))) (app gw6 (app tw38 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce2062 : ∀ c c', Sends [] c c' → RB .A (app win2062 c) (app win2063 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw38 (app iw0 c0))) (app gw117 (app tw38 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce2063 : ∀ c c', Sends [] c c' → RB .A (app win2063 c) (app win2064 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw38 (app iw0 c0))) (app gw67 (app tw38 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce2064 : ∀ c c', Sends [] c c' → RB .A (app win2064 c) (app win2065 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw38 (app iw0 c0))) (app gw14 (app tw38 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce2065 : ∀ c c', Sends [] c c' → RB .A (app win2065 c) (app win2066 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw38 (app iw0 c0))) (app gw125 (app tw38 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce2066 : ∀ c c', Sends [] c c' → RB .A (app win2066 c) (app win2067 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw38 (app iw0 c0))) (app gw76 (app tw38 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce2067 : ∀ c c', Sends [] c c' → RB .A (app win2067 c) (app win2068 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw38 (app iw0 c0))) (app gw23 (app tw38 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce2068 : ∀ c c', Sends [] c c' → RB .A (app win2068 c) (app win2069 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw38 (app iw0 c0))) (app gw134 (app tw38 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce2069 : ∀ c c', Sends [] c c' → RB .A (app win2069 c) (app win2070 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw38 (app iw0 c0))) (app gw51 (app tw38 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce2070 : ∀ c c', Sends [] c c' → RB .A (app win2070 c) (app win2071 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw38 (app iw0 c0))) (app gw2 (app tw38 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce2071 : ∀ c c', Sends [] c c' → RB .A (app win2071 c) (app win2072 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw38 (app iw0 c0))) (app gw113 (app tw38 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce2072 : ∀ c c', Sends [] c c' → RB .A (app win2072 c) (app win2073 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw38 (app iw0 c0))) (app gw70 (app tw38 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce2073 : ∀ c c', Sends [] c c' → RB .A (app win2073 c) (app win2074 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw38 (app iw0 c0))) (app gw17 (app tw38 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce2074 : ∀ c c', Sends [] c c' → RB .A (app win2074 c) (app win2075 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw38 (app iw0 c0))) (app gw128 (app tw38 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce2075 : ∀ c c', Sends [] c c' → RB .A (app win2075 c) (app win2076 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw38 (app iw0 c0))) (app gw79 (app tw38 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce2076 : ∀ c c', Sends [] c c' → RB .A (app win2076 c) (app win2077 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw38 (app iw0 c0))) (app gw26 (app tw38 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce2077 : ∀ c c', Sends [] c c' → RB .A (app win2077 c) (app win2078 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw38 (app iw0 c0))) (app gw137 (app tw38 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce2078 : ∀ c c', Sends [] c c' → RB .A (app win2078 c) (app win2079 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw38 (app iw0 c0))) (app gw53 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t33 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce2079 : ∀ c c', Sends [] c c' → RB .A (app win2079 c) (app win2080 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw11 (app iw0 c0))) (app gw4 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce2080 : ∀ c c', Sends [] c c' → RB .A (app win2080 c) (app win2081 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw11 (app iw0 c0))) (app gw115 (app tw11 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce2081 : ∀ c c', Sends [] c c' → RB .A (app win2081 c) (app win2082 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw11 (app iw0 c0))) (app gw62 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce2082 : ∀ c c', Sends [] c c' → RB .A (app win2082 c) (app win2083 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw11 (app iw0 c0))) (app gw10 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce2083 : ∀ c c', Sends [] c c' → RB .A (app win2083 c) (app win2084 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw11 (app iw0 c0))) (app gw121 (app tw11 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce2084 : ∀ c c', Sends [] c c' → RB .A (app win2084 c) (app win2085 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw11 (app iw0 c0))) (app gw72 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce2085 : ∀ c c', Sends [] c c' → RB .A (app win2085 c) (app win2086 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw11 (app iw0 c0))) (app gw19 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce2086 : ∀ c c', Sends [] c c' → RB .A (app win2086 c) (app win2087 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw11 (app iw0 c0))) (app gw130 (app tw11 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce2087 : ∀ c c', Sends [] c c' → RB .A (app win2087 c) (app win2088 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw11 (app iw0 c0))) (app gw56 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce2088 : ∀ c c', Sends [] c c' → RB .A (app win2088 c) (app win2089 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw11 (app iw0 c0))) (app gw7 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce2089 : ∀ c c', Sends [] c c' → RB .A (app win2089 c) (app win2090 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw11 (app iw0 c0))) (app gw118 (app tw11 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce2090 : ∀ c c', Sends [] c c' → RB .A (app win2090 c) (app win2091 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw11 (app iw0 c0))) (app gw65 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce2091 : ∀ c c', Sends [] c c' → RB .A (app win2091 c) (app win2092 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw11 (app iw0 c0))) (app gw12 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce2092 : ∀ c c', Sends [] c c' → RB .A (app win2092 c) (app win2093 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw11 (app iw0 c0))) (app gw123 (app tw11 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce2093 : ∀ c c', Sends [] c c' → RB .A (app win2093 c) (app win2094 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw11 (app iw0 c0))) (app gw74 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce2094 : ∀ c c', Sends [] c c' → RB .A (app win2094 c) (app win2095 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw11 (app iw0 c0))) (app gw21 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce2095 : ∀ c c', Sends [] c c' → RB .A (app win2095 c) (app win2096 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw11 (app iw0 c0))) (app gw132 (app tw11 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce2096 : ∀ c c', Sends [] c c' → RB .A (app win2096 c) (app win2097 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw11 (app iw0 c0))) (app gw49 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce2097 : ∀ c c', Sends [] c c' → RB .A (app win2097 c) (app win2098 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw11 (app iw0 c0))) (app gw0 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce2098 : ∀ c c', Sends [] c c' → RB .A (app win2098 c) (app win2099 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw11 (app iw0 c0))) (app gw111 (app tw11 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce2099 : ∀ c c', Sends [] c c' → RB .A (app win2099 c) (app win2100 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw11 (app iw0 c0))) (app gw68 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce2100 : ∀ c c', Sends [] c c' → RB .A (app win2100 c) (app win2101 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw11 (app iw0 c0))) (app gw15 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce2101 : ∀ c c', Sends [] c c' → RB .A (app win2101 c) (app win2102 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw11 (app iw0 c0))) (app gw126 (app tw11 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce2102 : ∀ c c', Sends [] c c' → RB .A (app win2102 c) (app win2103 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw11 (app iw0 c0))) (app gw77 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce2103 : ∀ c c', Sends [] c c' → RB .A (app win2103 c) (app win2104 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw11 (app iw0 c0))) (app gw24 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce2104 : ∀ c c', Sends [] c c' → RB .A (app win2104 c) (app win2105 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw11 (app iw0 c0))) (app gw135 (app tw11 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce2105 : ∀ c c', Sends [] c c' → RB .A (app win2105 c) (app win2106 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw11 (app iw0 c0))) (app gw54 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce2106 : ∀ c c', Sends [] c c' → RB .A (app win2106 c) (app win2107 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw11 (app iw0 c0))) (app gw5 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce2107 : ∀ c c', Sends [] c c' → RB .A (app win2107 c) (app win2108 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw11 (app iw0 c0))) (app gw116 (app tw11 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce2108 : ∀ c c', Sends [] c c' → RB .A (app win2108 c) (app win2109 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw11 (app iw0 c0))) (app gw63 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce2109 : ∀ c c', Sends [] c c' → RB .A (app win2109 c) (app win2110 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw11 (app iw0 c0))) (app gw11 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce2110 : ∀ c c', Sends [] c c' → RB .A (app win2110 c) (app win2111 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw11 (app iw0 c0))) (app gw122 (app tw11 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce2111 : ∀ c c', Sends [] c c' → RB .A (app win2111 c) (app win2112 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw11 (app iw0 c0))) (app gw73 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce2112 : ∀ c c', Sends [] c c' → RB .A (app win2112 c) (app win2113 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw11 (app iw0 c0))) (app gw20 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce2113 : ∀ c c', Sends [] c c' → RB .A (app win2113 c) (app win2114 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw11 (app iw0 c0))) (app gw131 (app tw11 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce2114 : ∀ c c', Sends [] c c' → RB .A (app win2114 c) (app win2115 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw11 (app iw0 c0))) (app gw57 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce2115 : ∀ c c', Sends [] c c' → RB .A (app win2115 c) (app win2116 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw11 (app iw0 c0))) (app gw8 (app tw11 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce2116 : ∀ c c', Sends [] c c' → RB .A (app win2116 c) (app win2117 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw11 (app iw0 c0))) (app gw119 (app tw11 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce2117 : ∀ c c', Sends [] c c' → RB .A (app win2117 c) (app win2118 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw11 (app iw0 c0))) (app gw66 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t21 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce2118 : ∀ c c', Sends [] c c' → RB .A (app win2118 c) (app win2119 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw78 (app iw0 c0))) (app gw13 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce2119 : ∀ c c', Sends [] c c' → RB .A (app win2119 c) (app win2120 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw78 (app iw0 c0))) (app gw124 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce2120 : ∀ c c', Sends [] c c' → RB .A (app win2120 c) (app win2121 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw78 (app iw0 c0))) (app gw75 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce2121 : ∀ c c', Sends [] c c' → RB .A (app win2121 c) (app win2122 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw78 (app iw0 c0))) (app gw22 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce2122 : ∀ c c', Sends [] c c' → RB .A (app win2122 c) (app win2123 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw78 (app iw0 c0))) (app gw133 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce2123 : ∀ c c', Sends [] c c' → RB .A (app win2123 c) (app win2124 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw78 (app iw0 c0))) (app gw50 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce2124 : ∀ c c', Sends [] c c' → RB .A (app win2124 c) (app win2125 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw78 (app iw0 c0))) (app gw1 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce2125 : ∀ c c', Sends [] c c' → RB .A (app win2125 c) (app win2126 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw78 (app iw0 c0))) (app gw112 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce2126 : ∀ c c', Sends [] c c' → RB .A (app win2126 c) (app win2127 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw78 (app iw0 c0))) (app gw69 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce2127 : ∀ c c', Sends [] c c' → RB .A (app win2127 c) (app win2128 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw78 (app iw0 c0))) (app gw16 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce2128 : ∀ c c', Sends [] c c' → RB .A (app win2128 c) (app win2129 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw78 (app iw0 c0))) (app gw127 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce2129 : ∀ c c', Sends [] c c' → RB .A (app win2129 c) (app win2130 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw78 (app iw0 c0))) (app gw78 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce2130 : ∀ c c', Sends [] c c' → RB .A (app win2130 c) (app win2131 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw78 (app iw0 c0))) (app gw25 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce2131 : ∀ c c', Sends [] c c' → RB .A (app win2131 c) (app win2132 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw78 (app iw0 c0))) (app gw136 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce2132 : ∀ c c', Sends [] c c' → RB .A (app win2132 c) (app win2133 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw78 (app iw0 c0))) (app gw52 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce2133 : ∀ c c', Sends [] c c' → RB .A (app win2133 c) (app win2134 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw78 (app iw0 c0))) (app gw3 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce2134 : ∀ c c', Sends [] c c' → RB .A (app win2134 c) (app win2135 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw78 (app iw0 c0))) (app gw114 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce2135 : ∀ c c', Sends [] c c' → RB .A (app win2135 c) (app win2136 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw78 (app iw0 c0))) (app gw61 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce2136 : ∀ c c', Sends [] c c' → RB .A (app win2136 c) (app win2137 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw78 (app iw0 c0))) (app gw9 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce2137 : ∀ c c', Sends [] c c' → RB .A (app win2137 c) (app win2138 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw78 (app iw0 c0))) (app gw120 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce2138 : ∀ c c', Sends [] c c' → RB .A (app win2138 c) (app win2139 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw78 (app iw0 c0))) (app gw71 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce2139 : ∀ c c', Sends [] c c' → RB .A (app win2139 c) (app win2140 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw78 (app iw0 c0))) (app gw18 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce2140 : ∀ c c', Sends [] c c' → RB .A (app win2140 c) (app win2141 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw78 (app iw0 c0))) (app gw129 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce2141 : ∀ c c', Sends [] c c' → RB .A (app win2141 c) (app win2142 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw78 (app iw0 c0))) (app gw55 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce2142 : ∀ c c', Sends [] c c' → RB .A (app win2142 c) (app win2143 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw78 (app iw0 c0))) (app gw6 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce2143 : ∀ c c', Sends [] c c' → RB .A (app win2143 c) (app win2144 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw78 (app iw0 c0))) (app gw117 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce2144 : ∀ c c', Sends [] c c' → RB .A (app win2144 c) (app win2145 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw78 (app iw0 c0))) (app gw67 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce2145 : ∀ c c', Sends [] c c' → RB .A (app win2145 c) (app win2146 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw78 (app iw0 c0))) (app gw14 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce2146 : ∀ c c', Sends [] c c' → RB .A (app win2146 c) (app win2147 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw78 (app iw0 c0))) (app gw125 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce2147 : ∀ c c', Sends [] c c' → RB .A (app win2147 c) (app win2148 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw78 (app iw0 c0))) (app gw76 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce2148 : ∀ c c', Sends [] c c' → RB .A (app win2148 c) (app win2149 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw78 (app iw0 c0))) (app gw23 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce2149 : ∀ c c', Sends [] c c' → RB .A (app win2149 c) (app win2150 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw78 (app iw0 c0))) (app gw134 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce2150 : ∀ c c', Sends [] c c' → RB .A (app win2150 c) (app win2151 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw78 (app iw0 c0))) (app gw51 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce2151 : ∀ c c', Sends [] c c' → RB .A (app win2151 c) (app win2152 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw78 (app iw0 c0))) (app gw2 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce2152 : ∀ c c', Sends [] c c' → RB .A (app win2152 c) (app win2153 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw78 (app iw0 c0))) (app gw113 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce2153 : ∀ c c', Sends [] c c' → RB .A (app win2153 c) (app win2154 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw78 (app iw0 c0))) (app gw70 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce2154 : ∀ c c', Sends [] c c' → RB .A (app win2154 c) (app win2155 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw78 (app iw0 c0))) (app gw17 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce2155 : ∀ c c', Sends [] c c' → RB .A (app win2155 c) (app win2156 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw78 (app iw0 c0))) (app gw128 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce2156 : ∀ c c', Sends [] c c' → RB .A (app win2156 c) (app win2157 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw78 (app iw0 c0))) (app gw79 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce2157 : ∀ c c', Sends [] c c' → RB .A (app win2157 c) (app win2158 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw78 (app iw0 c0))) (app gw26 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce2158 : ∀ c c', Sends [] c c' → RB .A (app win2158 c) (app win2159 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw78 (app iw0 c0))) (app gw137 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce2159 : ∀ c c', Sends [.A, .A, .A, .A, .A, .A, .A, .A] c c' → RB .A (app win2159 c) (app win975 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  have e : c8 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw78 (app iw0 c0))) (app gw53 (app tw64 (app iw0 c8)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t73 _ _) <|
    R_st (i1 _ _) <|
    R_snd h0 fun q hq => R_st (i6 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i7 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i8 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i9 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i12 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i13 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i15 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t0 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce2160 : ∀ c c', Sends [] c c' → RB .A (app win2160 c) (app win2161 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw48 (app iw0 c0))) (app gw13 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce2161 : ∀ c c', Sends [] c c' → RB .A (app win2161 c) (app win2162 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw48 (app iw0 c0))) (app gw124 (app tw48 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce2162 : ∀ c c', Sends [] c c' → RB .A (app win2162 c) (app win2163 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw48 (app iw0 c0))) (app gw75 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce2163 : ∀ c c', Sends [] c c' → RB .A (app win2163 c) (app win2164 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw48 (app iw0 c0))) (app gw22 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce2164 : ∀ c c', Sends [] c c' → RB .A (app win2164 c) (app win2165 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw48 (app iw0 c0))) (app gw133 (app tw48 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce2165 : ∀ c c', Sends [] c c' → RB .A (app win2165 c) (app win2166 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw48 (app iw0 c0))) (app gw50 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce2166 : ∀ c c', Sends [] c c' → RB .A (app win2166 c) (app win2167 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw48 (app iw0 c0))) (app gw1 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce2167 : ∀ c c', Sends [] c c' → RB .A (app win2167 c) (app win2168 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw48 (app iw0 c0))) (app gw112 (app tw48 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce2168 : ∀ c c', Sends [] c c' → RB .A (app win2168 c) (app win2169 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw48 (app iw0 c0))) (app gw69 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce2169 : ∀ c c', Sends [] c c' → RB .A (app win2169 c) (app win2170 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw48 (app iw0 c0))) (app gw16 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce2170 : ∀ c c', Sends [] c c' → RB .A (app win2170 c) (app win2171 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw48 (app iw0 c0))) (app gw127 (app tw48 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce2171 : ∀ c c', Sends [] c c' → RB .A (app win2171 c) (app win2172 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw48 (app iw0 c0))) (app gw78 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce2172 : ∀ c c', Sends [] c c' → RB .A (app win2172 c) (app win2173 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw48 (app iw0 c0))) (app gw25 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce2173 : ∀ c c', Sends [] c c' → RB .A (app win2173 c) (app win2174 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw48 (app iw0 c0))) (app gw136 (app tw48 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce2174 : ∀ c c', Sends [] c c' → RB .A (app win2174 c) (app win2175 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw48 (app iw0 c0))) (app gw52 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce2175 : ∀ c c', Sends [] c c' → RB .A (app win2175 c) (app win2176 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw48 (app iw0 c0))) (app gw3 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce2176 : ∀ c c', Sends [] c c' → RB .A (app win2176 c) (app win2177 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw48 (app iw0 c0))) (app gw114 (app tw48 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce2177 : ∀ c c', Sends [] c c' → RB .A (app win2177 c) (app win2178 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw48 (app iw0 c0))) (app gw61 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce2178 : ∀ c c', Sends [] c c' → RB .A (app win2178 c) (app win2179 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw48 (app iw0 c0))) (app gw9 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce2179 : ∀ c c', Sends [] c c' → RB .A (app win2179 c) (app win2180 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw48 (app iw0 c0))) (app gw120 (app tw48 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce2180 : ∀ c c', Sends [] c c' → RB .A (app win2180 c) (app win2181 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw48 (app iw0 c0))) (app gw71 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce2181 : ∀ c c', Sends [] c c' → RB .A (app win2181 c) (app win2182 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw48 (app iw0 c0))) (app gw18 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce2182 : ∀ c c', Sends [] c c' → RB .A (app win2182 c) (app win2183 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw48 (app iw0 c0))) (app gw129 (app tw48 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce2183 : ∀ c c', Sends [] c c' → RB .A (app win2183 c) (app win2184 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw48 (app iw0 c0))) (app gw55 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce2184 : ∀ c c', Sends [] c c' → RB .A (app win2184 c) (app win2185 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw48 (app iw0 c0))) (app gw6 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce2185 : ∀ c c', Sends [] c c' → RB .A (app win2185 c) (app win2186 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw48 (app iw0 c0))) (app gw117 (app tw48 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce2186 : ∀ c c', Sends [] c c' → RB .A (app win2186 c) (app win2187 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw48 (app iw0 c0))) (app gw67 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce2187 : ∀ c c', Sends [] c c' → RB .A (app win2187 c) (app win2188 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw48 (app iw0 c0))) (app gw14 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce2188 : ∀ c c', Sends [] c c' → RB .A (app win2188 c) (app win2189 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw48 (app iw0 c0))) (app gw125 (app tw48 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce2189 : ∀ c c', Sends [] c c' → RB .A (app win2189 c) (app win2190 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw48 (app iw0 c0))) (app gw76 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce2190 : ∀ c c', Sends [] c c' → RB .A (app win2190 c) (app win2191 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw48 (app iw0 c0))) (app gw23 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce2191 : ∀ c c', Sends [] c c' → RB .A (app win2191 c) (app win2192 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw48 (app iw0 c0))) (app gw134 (app tw48 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce2192 : ∀ c c', Sends [] c c' → RB .A (app win2192 c) (app win2193 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw48 (app iw0 c0))) (app gw51 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce2193 : ∀ c c', Sends [] c c' → RB .A (app win2193 c) (app win2194 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw48 (app iw0 c0))) (app gw2 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce2194 : ∀ c c', Sends [] c c' → RB .A (app win2194 c) (app win2195 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw48 (app iw0 c0))) (app gw113 (app tw48 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce2195 : ∀ c c', Sends [] c c' → RB .A (app win2195 c) (app win2196 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw48 (app iw0 c0))) (app gw70 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce2196 : ∀ c c', Sends [] c c' → RB .A (app win2196 c) (app win2197 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw48 (app iw0 c0))) (app gw17 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce2197 : ∀ c c', Sends [] c c' → RB .A (app win2197 c) (app win2198 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw48 (app iw0 c0))) (app gw128 (app tw48 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce2198 : ∀ c c', Sends [] c c' → RB .A (app win2198 c) (app win2199 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw48 (app iw0 c0))) (app gw79 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce2199 : ∀ c c', Sends [] c c' → RB .A (app win2199 c) (app win2200 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw48 (app iw0 c0))) (app gw26 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce2200 : ∀ c c', Sends [] c c' → RB .A (app win2200 c) (app win2201 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw48 (app iw0 c0))) (app gw137 (app tw48 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce2201 : ∀ c c', Sends [] c c' → RB .A (app win2201 c) (app win2202 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw48 (app iw0 c0))) (app gw53 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t43 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce2202 : ∀ c c', Sends [] c c' → RB .A (app win2202 c) (app win2203 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw39 (app iw0 c0))) (app gw4 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce2203 : ∀ c c', Sends [] c c' → RB .A (app win2203 c) (app win2204 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw39 (app iw0 c0))) (app gw115 (app tw39 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce2204 : ∀ c c', Sends [] c c' → RB .A (app win2204 c) (app win2205 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw39 (app iw0 c0))) (app gw62 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce2205 : ∀ c c', Sends [] c c' → RB .A (app win2205 c) (app win2206 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw39 (app iw0 c0))) (app gw10 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce2206 : ∀ c c', Sends [] c c' → RB .A (app win2206 c) (app win2207 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw39 (app iw0 c0))) (app gw121 (app tw39 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce2207 : ∀ c c', Sends [] c c' → RB .A (app win2207 c) (app win2208 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw39 (app iw0 c0))) (app gw72 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce2208 : ∀ c c', Sends [] c c' → RB .A (app win2208 c) (app win2209 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw39 (app iw0 c0))) (app gw19 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce2209 : ∀ c c', Sends [] c c' → RB .A (app win2209 c) (app win2210 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw39 (app iw0 c0))) (app gw130 (app tw39 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce2210 : ∀ c c', Sends [] c c' → RB .A (app win2210 c) (app win2211 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw39 (app iw0 c0))) (app gw56 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce2211 : ∀ c c', Sends [] c c' → RB .A (app win2211 c) (app win2212 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw39 (app iw0 c0))) (app gw7 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce2212 : ∀ c c', Sends [] c c' → RB .A (app win2212 c) (app win2213 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw39 (app iw0 c0))) (app gw118 (app tw39 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce2213 : ∀ c c', Sends [] c c' → RB .A (app win2213 c) (app win2214 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw39 (app iw0 c0))) (app gw65 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce2214 : ∀ c c', Sends [] c c' → RB .A (app win2214 c) (app win2215 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw39 (app iw0 c0))) (app gw12 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce2215 : ∀ c c', Sends [] c c' → RB .A (app win2215 c) (app win2216 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw39 (app iw0 c0))) (app gw123 (app tw39 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce2216 : ∀ c c', Sends [] c c' → RB .A (app win2216 c) (app win2217 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw39 (app iw0 c0))) (app gw74 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce2217 : ∀ c c', Sends [] c c' → RB .A (app win2217 c) (app win2218 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw39 (app iw0 c0))) (app gw21 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce2218 : ∀ c c', Sends [] c c' → RB .A (app win2218 c) (app win2219 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw39 (app iw0 c0))) (app gw132 (app tw39 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce2219 : ∀ c c', Sends [] c c' → RB .A (app win2219 c) (app win2220 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw39 (app iw0 c0))) (app gw49 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce2220 : ∀ c c', Sends [] c c' → RB .A (app win2220 c) (app win2221 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw39 (app iw0 c0))) (app gw0 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce2221 : ∀ c c', Sends [] c c' → RB .A (app win2221 c) (app win2222 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw39 (app iw0 c0))) (app gw111 (app tw39 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce2222 : ∀ c c', Sends [] c c' → RB .A (app win2222 c) (app win2223 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw39 (app iw0 c0))) (app gw68 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce2223 : ∀ c c', Sends [] c c' → RB .A (app win2223 c) (app win2224 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw39 (app iw0 c0))) (app gw15 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce2224 : ∀ c c', Sends [] c c' → RB .A (app win2224 c) (app win2225 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw39 (app iw0 c0))) (app gw126 (app tw39 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce2225 : ∀ c c', Sends [] c c' → RB .A (app win2225 c) (app win2226 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw39 (app iw0 c0))) (app gw77 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce2226 : ∀ c c', Sends [] c c' → RB .A (app win2226 c) (app win2227 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw39 (app iw0 c0))) (app gw24 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce2227 : ∀ c c', Sends [] c c' → RB .A (app win2227 c) (app win2228 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw39 (app iw0 c0))) (app gw135 (app tw39 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce2228 : ∀ c c', Sends [] c c' → RB .A (app win2228 c) (app win2229 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw39 (app iw0 c0))) (app gw54 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce2229 : ∀ c c', Sends [] c c' → RB .A (app win2229 c) (app win2230 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw39 (app iw0 c0))) (app gw5 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce2230 : ∀ c c', Sends [] c c' → RB .A (app win2230 c) (app win2231 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw39 (app iw0 c0))) (app gw116 (app tw39 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce2231 : ∀ c c', Sends [] c c' → RB .A (app win2231 c) (app win2232 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw39 (app iw0 c0))) (app gw63 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce2232 : ∀ c c', Sends [] c c' → RB .A (app win2232 c) (app win2233 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw39 (app iw0 c0))) (app gw11 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce2233 : ∀ c c', Sends [] c c' → RB .A (app win2233 c) (app win2234 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw39 (app iw0 c0))) (app gw122 (app tw39 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce2234 : ∀ c c', Sends [] c c' → RB .A (app win2234 c) (app win2235 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw39 (app iw0 c0))) (app gw73 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce2235 : ∀ c c', Sends [] c c' → RB .A (app win2235 c) (app win2236 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw39 (app iw0 c0))) (app gw20 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce2236 : ∀ c c', Sends [] c c' → RB .A (app win2236 c) (app win2237 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw39 (app iw0 c0))) (app gw131 (app tw39 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce2237 : ∀ c c', Sends [] c c' → RB .A (app win2237 c) (app win2238 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw39 (app iw0 c0))) (app gw57 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce2238 : ∀ c c', Sends [] c c' → RB .A (app win2238 c) (app win2239 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw39 (app iw0 c0))) (app gw8 (app tw39 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce2239 : ∀ c c', Sends [] c c' → RB .A (app win2239 c) (app win2240 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw39 (app iw0 c0))) (app gw119 (app tw39 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce2240 : ∀ c c', Sends [] c c' → RB .A (app win2240 c) (app win2241 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw39 (app iw0 c0))) (app gw66 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t34 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce2241 : ∀ c c', Sends [] c c' → RB .A (app win2241 c) (app win2242 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw60 (app iw0 c0))) (app gw13 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce2242 : ∀ c c', Sends [] c c' → RB .A (app win2242 c) (app win2243 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw60 (app iw0 c0))) (app gw124 (app tw60 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce2243 : ∀ c c', Sends [] c c' → RB .A (app win2243 c) (app win2244 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw60 (app iw0 c0))) (app gw75 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce2244 : ∀ c c', Sends [] c c' → RB .A (app win2244 c) (app win2245 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw60 (app iw0 c0))) (app gw22 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce2245 : ∀ c c', Sends [] c c' → RB .A (app win2245 c) (app win2246 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw60 (app iw0 c0))) (app gw133 (app tw60 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce2246 : ∀ c c', Sends [] c c' → RB .A (app win2246 c) (app win2247 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw60 (app iw0 c0))) (app gw50 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce2247 : ∀ c c', Sends [] c c' → RB .A (app win2247 c) (app win2248 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw60 (app iw0 c0))) (app gw1 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce2248 : ∀ c c', Sends [] c c' → RB .A (app win2248 c) (app win2249 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw60 (app iw0 c0))) (app gw112 (app tw60 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce2249 : ∀ c c', Sends [] c c' → RB .A (app win2249 c) (app win2250 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw60 (app iw0 c0))) (app gw69 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce2250 : ∀ c c', Sends [] c c' → RB .A (app win2250 c) (app win2251 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw60 (app iw0 c0))) (app gw16 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce2251 : ∀ c c', Sends [] c c' → RB .A (app win2251 c) (app win2252 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw60 (app iw0 c0))) (app gw127 (app tw60 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce2252 : ∀ c c', Sends [] c c' → RB .A (app win2252 c) (app win2253 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw60 (app iw0 c0))) (app gw78 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce2253 : ∀ c c', Sends [] c c' → RB .A (app win2253 c) (app win2254 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw60 (app iw0 c0))) (app gw25 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce2254 : ∀ c c', Sends [] c c' → RB .A (app win2254 c) (app win2255 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw60 (app iw0 c0))) (app gw136 (app tw60 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce2255 : ∀ c c', Sends [] c c' → RB .A (app win2255 c) (app win2256 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw60 (app iw0 c0))) (app gw52 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce2256 : ∀ c c', Sends [] c c' → RB .A (app win2256 c) (app win2257 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw60 (app iw0 c0))) (app gw3 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce2257 : ∀ c c', Sends [] c c' → RB .A (app win2257 c) (app win2258 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw60 (app iw0 c0))) (app gw114 (app tw60 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce2258 : ∀ c c', Sends [] c c' → RB .A (app win2258 c) (app win2259 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw60 (app iw0 c0))) (app gw61 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce2259 : ∀ c c', Sends [] c c' → RB .A (app win2259 c) (app win2260 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw60 (app iw0 c0))) (app gw9 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce2260 : ∀ c c', Sends [] c c' → RB .A (app win2260 c) (app win2261 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw60 (app iw0 c0))) (app gw120 (app tw60 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce2261 : ∀ c c', Sends [] c c' → RB .A (app win2261 c) (app win2262 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw60 (app iw0 c0))) (app gw71 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce2262 : ∀ c c', Sends [] c c' → RB .A (app win2262 c) (app win2263 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw60 (app iw0 c0))) (app gw18 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce2263 : ∀ c c', Sends [] c c' → RB .A (app win2263 c) (app win2264 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw60 (app iw0 c0))) (app gw129 (app tw60 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce2264 : ∀ c c', Sends [] c c' → RB .A (app win2264 c) (app win2265 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw60 (app iw0 c0))) (app gw55 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce2265 : ∀ c c', Sends [] c c' → RB .A (app win2265 c) (app win2266 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw60 (app iw0 c0))) (app gw6 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce2266 : ∀ c c', Sends [] c c' → RB .A (app win2266 c) (app win2267 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw60 (app iw0 c0))) (app gw117 (app tw60 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce2267 : ∀ c c', Sends [] c c' → RB .A (app win2267 c) (app win2268 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw60 (app iw0 c0))) (app gw67 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce2268 : ∀ c c', Sends [] c c' → RB .A (app win2268 c) (app win2269 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw60 (app iw0 c0))) (app gw14 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce2269 : ∀ c c', Sends [] c c' → RB .A (app win2269 c) (app win2270 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw60 (app iw0 c0))) (app gw125 (app tw60 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce2270 : ∀ c c', Sends [] c c' → RB .A (app win2270 c) (app win2271 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw60 (app iw0 c0))) (app gw76 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce2271 : ∀ c c', Sends [] c c' → RB .A (app win2271 c) (app win2272 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw60 (app iw0 c0))) (app gw23 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce2272 : ∀ c c', Sends [] c c' → RB .A (app win2272 c) (app win2273 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw60 (app iw0 c0))) (app gw134 (app tw60 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce2273 : ∀ c c', Sends [] c c' → RB .A (app win2273 c) (app win2274 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw60 (app iw0 c0))) (app gw51 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce2274 : ∀ c c', Sends [] c c' → RB .A (app win2274 c) (app win2275 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw60 (app iw0 c0))) (app gw2 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce2275 : ∀ c c', Sends [] c c' → RB .A (app win2275 c) (app win2276 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw60 (app iw0 c0))) (app gw113 (app tw60 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce2276 : ∀ c c', Sends [] c c' → RB .A (app win2276 c) (app win2277 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw60 (app iw0 c0))) (app gw70 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce2277 : ∀ c c', Sends [] c c' → RB .A (app win2277 c) (app win2278 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw60 (app iw0 c0))) (app gw17 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce2278 : ∀ c c', Sends [] c c' → RB .A (app win2278 c) (app win2279 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw60 (app iw0 c0))) (app gw128 (app tw60 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce2279 : ∀ c c', Sends [] c c' → RB .A (app win2279 c) (app win2280 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw60 (app iw0 c0))) (app gw79 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce2280 : ∀ c c', Sends [] c c' → RB .A (app win2280 c) (app win2281 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw60 (app iw0 c0))) (app gw26 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce2281 : ∀ c c', Sends [] c c' → RB .A (app win2281 c) (app win2282 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw60 (app iw0 c0))) (app gw137 (app tw60 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce2282 : ∀ c c', Sends [] c c' → RB .A (app win2282 c) (app win2283 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw60 (app iw0 c0))) (app gw53 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t55 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce2283 : ∀ c c', Sends [] c c' → RB .A (app win2283 c) (app win2284 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw57 (app iw0 c0))) (app gw4 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce2284 : ∀ c c', Sends [] c c' → RB .A (app win2284 c) (app win2285 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw57 (app iw0 c0))) (app gw115 (app tw57 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce2285 : ∀ c c', Sends [] c c' → RB .A (app win2285 c) (app win2286 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw57 (app iw0 c0))) (app gw62 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce2286 : ∀ c c', Sends [] c c' → RB .A (app win2286 c) (app win2287 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw57 (app iw0 c0))) (app gw10 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce2287 : ∀ c c', Sends [] c c' → RB .A (app win2287 c) (app win2288 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw57 (app iw0 c0))) (app gw121 (app tw57 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce2288 : ∀ c c', Sends [] c c' → RB .A (app win2288 c) (app win2289 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw57 (app iw0 c0))) (app gw72 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce2289 : ∀ c c', Sends [] c c' → RB .A (app win2289 c) (app win2290 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw57 (app iw0 c0))) (app gw19 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce2290 : ∀ c c', Sends [] c c' → RB .A (app win2290 c) (app win2291 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw57 (app iw0 c0))) (app gw130 (app tw57 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce2291 : ∀ c c', Sends [] c c' → RB .A (app win2291 c) (app win2292 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw57 (app iw0 c0))) (app gw56 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce2292 : ∀ c c', Sends [] c c' → RB .A (app win2292 c) (app win2293 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw57 (app iw0 c0))) (app gw7 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce2293 : ∀ c c', Sends [] c c' → RB .A (app win2293 c) (app win2294 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw57 (app iw0 c0))) (app gw118 (app tw57 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce2294 : ∀ c c', Sends [] c c' → RB .A (app win2294 c) (app win2295 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw57 (app iw0 c0))) (app gw65 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce2295 : ∀ c c', Sends [] c c' → RB .A (app win2295 c) (app win2296 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw57 (app iw0 c0))) (app gw12 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce2296 : ∀ c c', Sends [] c c' → RB .A (app win2296 c) (app win2297 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw57 (app iw0 c0))) (app gw123 (app tw57 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce2297 : ∀ c c', Sends [] c c' → RB .A (app win2297 c) (app win2298 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw57 (app iw0 c0))) (app gw74 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce2298 : ∀ c c', Sends [] c c' → RB .A (app win2298 c) (app win2299 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw57 (app iw0 c0))) (app gw21 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce2299 : ∀ c c', Sends [] c c' → RB .A (app win2299 c) (app win2300 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw57 (app iw0 c0))) (app gw132 (app tw57 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce2300 : ∀ c c', Sends [] c c' → RB .A (app win2300 c) (app win2301 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw57 (app iw0 c0))) (app gw49 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce2301 : ∀ c c', Sends [] c c' → RB .A (app win2301 c) (app win2302 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw57 (app iw0 c0))) (app gw0 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce2302 : ∀ c c', Sends [] c c' → RB .A (app win2302 c) (app win2303 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw57 (app iw0 c0))) (app gw111 (app tw57 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce2303 : ∀ c c', Sends [] c c' → RB .A (app win2303 c) (app win2304 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw57 (app iw0 c0))) (app gw68 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce2304 : ∀ c c', Sends [] c c' → RB .A (app win2304 c) (app win2305 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw57 (app iw0 c0))) (app gw15 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce2305 : ∀ c c', Sends [] c c' → RB .A (app win2305 c) (app win2306 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw57 (app iw0 c0))) (app gw126 (app tw57 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce2306 : ∀ c c', Sends [] c c' → RB .A (app win2306 c) (app win2307 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw57 (app iw0 c0))) (app gw77 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce2307 : ∀ c c', Sends [] c c' → RB .A (app win2307 c) (app win2308 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw57 (app iw0 c0))) (app gw24 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce2308 : ∀ c c', Sends [] c c' → RB .A (app win2308 c) (app win2309 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw57 (app iw0 c0))) (app gw135 (app tw57 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce2309 : ∀ c c', Sends [] c c' → RB .A (app win2309 c) (app win2310 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw57 (app iw0 c0))) (app gw54 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce2310 : ∀ c c', Sends [] c c' → RB .A (app win2310 c) (app win2311 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw57 (app iw0 c0))) (app gw5 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce2311 : ∀ c c', Sends [] c c' → RB .A (app win2311 c) (app win2312 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw57 (app iw0 c0))) (app gw116 (app tw57 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce2312 : ∀ c c', Sends [] c c' → RB .A (app win2312 c) (app win2313 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw57 (app iw0 c0))) (app gw63 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce2313 : ∀ c c', Sends [] c c' → RB .A (app win2313 c) (app win2314 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw57 (app iw0 c0))) (app gw11 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce2314 : ∀ c c', Sends [] c c' → RB .A (app win2314 c) (app win2315 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw57 (app iw0 c0))) (app gw122 (app tw57 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce2315 : ∀ c c', Sends [] c c' → RB .A (app win2315 c) (app win2316 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw57 (app iw0 c0))) (app gw73 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce2316 : ∀ c c', Sends [] c c' → RB .A (app win2316 c) (app win2317 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw57 (app iw0 c0))) (app gw20 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce2317 : ∀ c c', Sends [] c c' → RB .A (app win2317 c) (app win2318 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw57 (app iw0 c0))) (app gw131 (app tw57 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce2318 : ∀ c c', Sends [] c c' → RB .A (app win2318 c) (app win2319 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw57 (app iw0 c0))) (app gw57 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce2319 : ∀ c c', Sends [] c c' → RB .A (app win2319 c) (app win2320 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw57 (app iw0 c0))) (app gw8 (app tw57 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce2320 : ∀ c c', Sends [] c c' → RB .A (app win2320 c) (app win2321 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw57 (app iw0 c0))) (app gw119 (app tw57 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce2321 : ∀ c c', Sends [] c c' → RB .A (app win2321 c) (app win162 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw57 (app iw0 c0))) (app gw66 (app tw64 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t52 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce2322 : ∀ c c', Sends [] c c' → RB .A (app win2322 c) (app win2323 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw49 (app iw0 c0))) (app gw13 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce2323 : ∀ c c', Sends [] c c' → RB .A (app win2323 c) (app win2324 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw49 (app iw0 c0))) (app gw124 (app tw49 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce2324 : ∀ c c', Sends [] c c' → RB .A (app win2324 c) (app win2325 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw49 (app iw0 c0))) (app gw75 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce2325 : ∀ c c', Sends [] c c' → RB .A (app win2325 c) (app win2326 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw49 (app iw0 c0))) (app gw22 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce2326 : ∀ c c', Sends [] c c' → RB .A (app win2326 c) (app win2327 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw49 (app iw0 c0))) (app gw133 (app tw49 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce2327 : ∀ c c', Sends [] c c' → RB .A (app win2327 c) (app win2328 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw49 (app iw0 c0))) (app gw50 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce2328 : ∀ c c', Sends [] c c' → RB .A (app win2328 c) (app win2329 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw49 (app iw0 c0))) (app gw1 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce2329 : ∀ c c', Sends [] c c' → RB .A (app win2329 c) (app win2330 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw49 (app iw0 c0))) (app gw112 (app tw49 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce2330 : ∀ c c', Sends [] c c' → RB .A (app win2330 c) (app win2331 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw49 (app iw0 c0))) (app gw69 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce2331 : ∀ c c', Sends [] c c' → RB .A (app win2331 c) (app win2332 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw49 (app iw0 c0))) (app gw16 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce2332 : ∀ c c', Sends [] c c' → RB .A (app win2332 c) (app win2333 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw49 (app iw0 c0))) (app gw127 (app tw49 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce2333 : ∀ c c', Sends [] c c' → RB .A (app win2333 c) (app win2334 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw49 (app iw0 c0))) (app gw78 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce2334 : ∀ c c', Sends [] c c' → RB .A (app win2334 c) (app win2335 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw49 (app iw0 c0))) (app gw25 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce2335 : ∀ c c', Sends [] c c' → RB .A (app win2335 c) (app win2336 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw49 (app iw0 c0))) (app gw136 (app tw49 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce2336 : ∀ c c', Sends [] c c' → RB .A (app win2336 c) (app win2337 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw49 (app iw0 c0))) (app gw52 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce2337 : ∀ c c', Sends [] c c' → RB .A (app win2337 c) (app win2338 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw49 (app iw0 c0))) (app gw3 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce2338 : ∀ c c', Sends [] c c' → RB .A (app win2338 c) (app win2339 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw49 (app iw0 c0))) (app gw114 (app tw49 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce2339 : ∀ c c', Sends [] c c' → RB .A (app win2339 c) (app win2340 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw49 (app iw0 c0))) (app gw61 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce2340 : ∀ c c', Sends [] c c' → RB .A (app win2340 c) (app win2341 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw49 (app iw0 c0))) (app gw9 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce2341 : ∀ c c', Sends [] c c' → RB .A (app win2341 c) (app win2342 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw49 (app iw0 c0))) (app gw120 (app tw49 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce2342 : ∀ c c', Sends [] c c' → RB .A (app win2342 c) (app win2343 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw49 (app iw0 c0))) (app gw71 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce2343 : ∀ c c', Sends [] c c' → RB .A (app win2343 c) (app win2344 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw49 (app iw0 c0))) (app gw18 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce2344 : ∀ c c', Sends [] c c' → RB .A (app win2344 c) (app win2345 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw49 (app iw0 c0))) (app gw129 (app tw49 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce2345 : ∀ c c', Sends [] c c' → RB .A (app win2345 c) (app win2346 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw49 (app iw0 c0))) (app gw55 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce2346 : ∀ c c', Sends [] c c' → RB .A (app win2346 c) (app win2347 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw49 (app iw0 c0))) (app gw6 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce2347 : ∀ c c', Sends [] c c' → RB .A (app win2347 c) (app win2348 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw49 (app iw0 c0))) (app gw117 (app tw49 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce2348 : ∀ c c', Sends [] c c' → RB .A (app win2348 c) (app win2349 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw49 (app iw0 c0))) (app gw67 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce2349 : ∀ c c', Sends [] c c' → RB .A (app win2349 c) (app win2350 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw49 (app iw0 c0))) (app gw14 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce2350 : ∀ c c', Sends [] c c' → RB .A (app win2350 c) (app win2351 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw49 (app iw0 c0))) (app gw125 (app tw49 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce2351 : ∀ c c', Sends [] c c' → RB .A (app win2351 c) (app win2352 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw49 (app iw0 c0))) (app gw76 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce2352 : ∀ c c', Sends [] c c' → RB .A (app win2352 c) (app win2353 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw49 (app iw0 c0))) (app gw23 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce2353 : ∀ c c', Sends [] c c' → RB .A (app win2353 c) (app win2354 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw49 (app iw0 c0))) (app gw134 (app tw49 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce2354 : ∀ c c', Sends [] c c' → RB .A (app win2354 c) (app win2355 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw49 (app iw0 c0))) (app gw51 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce2355 : ∀ c c', Sends [] c c' → RB .A (app win2355 c) (app win2356 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw49 (app iw0 c0))) (app gw2 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce2356 : ∀ c c', Sends [] c c' → RB .A (app win2356 c) (app win2357 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw49 (app iw0 c0))) (app gw113 (app tw49 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce2357 : ∀ c c', Sends [] c c' → RB .A (app win2357 c) (app win2358 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw49 (app iw0 c0))) (app gw70 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce2358 : ∀ c c', Sends [] c c' → RB .A (app win2358 c) (app win2359 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw49 (app iw0 c0))) (app gw17 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce2359 : ∀ c c', Sends [] c c' → RB .A (app win2359 c) (app win2360 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw49 (app iw0 c0))) (app gw128 (app tw49 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce2360 : ∀ c c', Sends [] c c' → RB .A (app win2360 c) (app win2361 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw49 (app iw0 c0))) (app gw79 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce2361 : ∀ c c', Sends [] c c' → RB .A (app win2361 c) (app win2362 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw49 (app iw0 c0))) (app gw26 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce2362 : ∀ c c', Sends [] c c' → RB .A (app win2362 c) (app win2363 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw49 (app iw0 c0))) (app gw137 (app tw49 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce2363 : ∀ c c', Sends [] c c' → RB .A (app win2363 c) (app win2364 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw49 (app iw0 c0))) (app gw53 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t44 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce2364 : ∀ c c', Sends [] c c' → RB .A (app win2364 c) (app win2365 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw40 (app iw0 c0))) (app gw4 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce2365 : ∀ c c', Sends [] c c' → RB .A (app win2365 c) (app win2366 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw40 (app iw0 c0))) (app gw115 (app tw40 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce2366 : ∀ c c', Sends [] c c' → RB .A (app win2366 c) (app win2367 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw40 (app iw0 c0))) (app gw62 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce2367 : ∀ c c', Sends [] c c' → RB .A (app win2367 c) (app win2368 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw40 (app iw0 c0))) (app gw10 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce2368 : ∀ c c', Sends [] c c' → RB .A (app win2368 c) (app win2369 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw40 (app iw0 c0))) (app gw121 (app tw40 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce2369 : ∀ c c', Sends [] c c' → RB .A (app win2369 c) (app win2370 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw40 (app iw0 c0))) (app gw72 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce2370 : ∀ c c', Sends [] c c' → RB .A (app win2370 c) (app win2371 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw40 (app iw0 c0))) (app gw19 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce2371 : ∀ c c', Sends [] c c' → RB .A (app win2371 c) (app win2372 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw40 (app iw0 c0))) (app gw130 (app tw40 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce2372 : ∀ c c', Sends [] c c' → RB .A (app win2372 c) (app win2373 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw40 (app iw0 c0))) (app gw56 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce2373 : ∀ c c', Sends [] c c' → RB .A (app win2373 c) (app win2374 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw40 (app iw0 c0))) (app gw7 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce2374 : ∀ c c', Sends [] c c' → RB .A (app win2374 c) (app win2375 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw40 (app iw0 c0))) (app gw118 (app tw40 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce2375 : ∀ c c', Sends [] c c' → RB .A (app win2375 c) (app win2376 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw40 (app iw0 c0))) (app gw65 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce2376 : ∀ c c', Sends [] c c' → RB .A (app win2376 c) (app win2377 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw40 (app iw0 c0))) (app gw12 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce2377 : ∀ c c', Sends [] c c' → RB .A (app win2377 c) (app win2378 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw40 (app iw0 c0))) (app gw123 (app tw40 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce2378 : ∀ c c', Sends [] c c' → RB .A (app win2378 c) (app win2379 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw40 (app iw0 c0))) (app gw74 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce2379 : ∀ c c', Sends [] c c' → RB .A (app win2379 c) (app win2380 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw40 (app iw0 c0))) (app gw21 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce2380 : ∀ c c', Sends [] c c' → RB .A (app win2380 c) (app win2381 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw40 (app iw0 c0))) (app gw132 (app tw40 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce2381 : ∀ c c', Sends [] c c' → RB .A (app win2381 c) (app win2382 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw40 (app iw0 c0))) (app gw49 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce2382 : ∀ c c', Sends [] c c' → RB .A (app win2382 c) (app win2383 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw40 (app iw0 c0))) (app gw0 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce2383 : ∀ c c', Sends [] c c' → RB .A (app win2383 c) (app win2384 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw40 (app iw0 c0))) (app gw111 (app tw40 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce2384 : ∀ c c', Sends [] c c' → RB .A (app win2384 c) (app win2385 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw40 (app iw0 c0))) (app gw68 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce2385 : ∀ c c', Sends [] c c' → RB .A (app win2385 c) (app win2386 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw40 (app iw0 c0))) (app gw15 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce2386 : ∀ c c', Sends [] c c' → RB .A (app win2386 c) (app win2387 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw40 (app iw0 c0))) (app gw126 (app tw40 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce2387 : ∀ c c', Sends [] c c' → RB .A (app win2387 c) (app win2388 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw40 (app iw0 c0))) (app gw77 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce2388 : ∀ c c', Sends [] c c' → RB .A (app win2388 c) (app win2389 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw40 (app iw0 c0))) (app gw24 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce2389 : ∀ c c', Sends [] c c' → RB .A (app win2389 c) (app win2390 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw40 (app iw0 c0))) (app gw135 (app tw40 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce2390 : ∀ c c', Sends [] c c' → RB .A (app win2390 c) (app win2391 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw40 (app iw0 c0))) (app gw54 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce2391 : ∀ c c', Sends [] c c' → RB .A (app win2391 c) (app win2392 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw40 (app iw0 c0))) (app gw5 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce2392 : ∀ c c', Sends [] c c' → RB .A (app win2392 c) (app win2393 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw40 (app iw0 c0))) (app gw116 (app tw40 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce2393 : ∀ c c', Sends [] c c' → RB .A (app win2393 c) (app win2394 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw40 (app iw0 c0))) (app gw63 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce2394 : ∀ c c', Sends [] c c' → RB .A (app win2394 c) (app win2395 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw40 (app iw0 c0))) (app gw11 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce2395 : ∀ c c', Sends [] c c' → RB .A (app win2395 c) (app win2396 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw40 (app iw0 c0))) (app gw122 (app tw40 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce2396 : ∀ c c', Sends [] c c' → RB .A (app win2396 c) (app win2397 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw40 (app iw0 c0))) (app gw73 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce2397 : ∀ c c', Sends [] c c' → RB .A (app win2397 c) (app win2398 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw40 (app iw0 c0))) (app gw20 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce2398 : ∀ c c', Sends [] c c' → RB .A (app win2398 c) (app win2399 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw40 (app iw0 c0))) (app gw131 (app tw40 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce2399 : ∀ c c', Sends [] c c' → RB .A (app win2399 c) (app win2400 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw40 (app iw0 c0))) (app gw57 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce2400 : ∀ c c', Sends [] c c' → RB .A (app win2400 c) (app win2401 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw40 (app iw0 c0))) (app gw8 (app tw40 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce2401 : ∀ c c', Sends [] c c' → RB .A (app win2401 c) (app win2402 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw40 (app iw0 c0))) (app gw119 (app tw40 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce2402 : ∀ c c', Sends [] c c' → RB .A (app win2402 c) (app win2403 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw40 (app iw0 c0))) (app gw66 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t35 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce2403 : ∀ c c', Sends [] c c' → RB .A (app win2403 c) (app win2404 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw61 (app iw0 c0))) (app gw13 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce2404 : ∀ c c', Sends [] c c' → RB .A (app win2404 c) (app win2405 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw61 (app iw0 c0))) (app gw124 (app tw61 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce2405 : ∀ c c', Sends [] c c' → RB .A (app win2405 c) (app win2406 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw61 (app iw0 c0))) (app gw75 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce2406 : ∀ c c', Sends [] c c' → RB .A (app win2406 c) (app win2407 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw61 (app iw0 c0))) (app gw22 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce2407 : ∀ c c', Sends [] c c' → RB .A (app win2407 c) (app win2408 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw61 (app iw0 c0))) (app gw133 (app tw61 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce2408 : ∀ c c', Sends [] c c' → RB .A (app win2408 c) (app win2409 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw61 (app iw0 c0))) (app gw50 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce2409 : ∀ c c', Sends [] c c' → RB .A (app win2409 c) (app win2410 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw61 (app iw0 c0))) (app gw1 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce2410 : ∀ c c', Sends [] c c' → RB .A (app win2410 c) (app win2411 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw61 (app iw0 c0))) (app gw112 (app tw61 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce2411 : ∀ c c', Sends [] c c' → RB .A (app win2411 c) (app win2412 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw61 (app iw0 c0))) (app gw69 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce2412 : ∀ c c', Sends [] c c' → RB .A (app win2412 c) (app win2413 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw61 (app iw0 c0))) (app gw16 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce2413 : ∀ c c', Sends [] c c' → RB .A (app win2413 c) (app win2414 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw61 (app iw0 c0))) (app gw127 (app tw61 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce2414 : ∀ c c', Sends [] c c' → RB .A (app win2414 c) (app win2415 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw61 (app iw0 c0))) (app gw78 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce2415 : ∀ c c', Sends [] c c' → RB .A (app win2415 c) (app win2416 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw61 (app iw0 c0))) (app gw25 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce2416 : ∀ c c', Sends [] c c' → RB .A (app win2416 c) (app win2417 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw61 (app iw0 c0))) (app gw136 (app tw61 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce2417 : ∀ c c', Sends [] c c' → RB .A (app win2417 c) (app win2418 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw61 (app iw0 c0))) (app gw52 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce2418 : ∀ c c', Sends [] c c' → RB .A (app win2418 c) (app win2419 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw61 (app iw0 c0))) (app gw3 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce2419 : ∀ c c', Sends [] c c' → RB .A (app win2419 c) (app win2420 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw61 (app iw0 c0))) (app gw114 (app tw61 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce2420 : ∀ c c', Sends [] c c' → RB .A (app win2420 c) (app win2421 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw61 (app iw0 c0))) (app gw61 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce2421 : ∀ c c', Sends [] c c' → RB .A (app win2421 c) (app win2422 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw61 (app iw0 c0))) (app gw9 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce2422 : ∀ c c', Sends [] c c' → RB .A (app win2422 c) (app win2423 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw61 (app iw0 c0))) (app gw120 (app tw61 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce2423 : ∀ c c', Sends [] c c' → RB .A (app win2423 c) (app win2424 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw61 (app iw0 c0))) (app gw71 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce2424 : ∀ c c', Sends [] c c' → RB .A (app win2424 c) (app win2425 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw61 (app iw0 c0))) (app gw18 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce2425 : ∀ c c', Sends [] c c' → RB .A (app win2425 c) (app win2426 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw61 (app iw0 c0))) (app gw129 (app tw61 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce2426 : ∀ c c', Sends [] c c' → RB .A (app win2426 c) (app win2427 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw61 (app iw0 c0))) (app gw55 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce2427 : ∀ c c', Sends [] c c' → RB .A (app win2427 c) (app win2428 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw61 (app iw0 c0))) (app gw6 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce2428 : ∀ c c', Sends [] c c' → RB .A (app win2428 c) (app win2429 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw61 (app iw0 c0))) (app gw117 (app tw61 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce2429 : ∀ c c', Sends [] c c' → RB .A (app win2429 c) (app win2430 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw61 (app iw0 c0))) (app gw67 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce2430 : ∀ c c', Sends [] c c' → RB .A (app win2430 c) (app win2431 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw61 (app iw0 c0))) (app gw14 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce2431 : ∀ c c', Sends [] c c' → RB .A (app win2431 c) (app win2432 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw61 (app iw0 c0))) (app gw125 (app tw61 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce2432 : ∀ c c', Sends [] c c' → RB .A (app win2432 c) (app win2433 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw61 (app iw0 c0))) (app gw76 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce2433 : ∀ c c', Sends [] c c' → RB .A (app win2433 c) (app win2434 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw61 (app iw0 c0))) (app gw23 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce2434 : ∀ c c', Sends [] c c' → RB .A (app win2434 c) (app win2435 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw61 (app iw0 c0))) (app gw134 (app tw61 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce2435 : ∀ c c', Sends [] c c' → RB .A (app win2435 c) (app win2436 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw61 (app iw0 c0))) (app gw51 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce2436 : ∀ c c', Sends [] c c' → RB .A (app win2436 c) (app win2437 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw61 (app iw0 c0))) (app gw2 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce2437 : ∀ c c', Sends [] c c' → RB .A (app win2437 c) (app win2438 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw61 (app iw0 c0))) (app gw113 (app tw61 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce2438 : ∀ c c', Sends [] c c' → RB .A (app win2438 c) (app win2439 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw61 (app iw0 c0))) (app gw70 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce2439 : ∀ c c', Sends [] c c' → RB .A (app win2439 c) (app win2440 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw61 (app iw0 c0))) (app gw17 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce2440 : ∀ c c', Sends [] c c' → RB .A (app win2440 c) (app win2441 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw61 (app iw0 c0))) (app gw128 (app tw61 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce2441 : ∀ c c', Sends [] c c' → RB .A (app win2441 c) (app win2442 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw61 (app iw0 c0))) (app gw79 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce2442 : ∀ c c', Sends [] c c' → RB .A (app win2442 c) (app win2443 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw61 (app iw0 c0))) (app gw26 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce2443 : ∀ c c', Sends [] c c' → RB .A (app win2443 c) (app win2444 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw61 (app iw0 c0))) (app gw137 (app tw61 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce2444 : ∀ c c', Sends [] c c' → RB .A (app win2444 c) (app win2445 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw61 (app iw0 c0))) (app gw53 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t56 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce2445 : ∀ c c', Sends [] c c' → RB .A (app win2445 c) (app win2446 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw58 (app iw0 c0))) (app gw4 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce2446 : ∀ c c', Sends [] c c' → RB .A (app win2446 c) (app win2447 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw58 (app iw0 c0))) (app gw115 (app tw58 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce2447 : ∀ c c', Sends [] c c' → RB .A (app win2447 c) (app win2448 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw58 (app iw0 c0))) (app gw62 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce2448 : ∀ c c', Sends [] c c' → RB .A (app win2448 c) (app win2449 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw58 (app iw0 c0))) (app gw10 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce2449 : ∀ c c', Sends [] c c' → RB .A (app win2449 c) (app win2450 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw58 (app iw0 c0))) (app gw121 (app tw58 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce2450 : ∀ c c', Sends [] c c' → RB .A (app win2450 c) (app win2451 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw58 (app iw0 c0))) (app gw72 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce2451 : ∀ c c', Sends [] c c' → RB .A (app win2451 c) (app win2452 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw58 (app iw0 c0))) (app gw19 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce2452 : ∀ c c', Sends [] c c' → RB .A (app win2452 c) (app win2453 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw58 (app iw0 c0))) (app gw130 (app tw58 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce2453 : ∀ c c', Sends [] c c' → RB .A (app win2453 c) (app win2454 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw58 (app iw0 c0))) (app gw56 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce2454 : ∀ c c', Sends [] c c' → RB .A (app win2454 c) (app win2455 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw58 (app iw0 c0))) (app gw7 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce2455 : ∀ c c', Sends [] c c' → RB .A (app win2455 c) (app win2456 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw58 (app iw0 c0))) (app gw118 (app tw58 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce2456 : ∀ c c', Sends [] c c' → RB .A (app win2456 c) (app win2457 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw58 (app iw0 c0))) (app gw65 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce2457 : ∀ c c', Sends [] c c' → RB .A (app win2457 c) (app win2458 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw58 (app iw0 c0))) (app gw12 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce2458 : ∀ c c', Sends [] c c' → RB .A (app win2458 c) (app win2459 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw58 (app iw0 c0))) (app gw123 (app tw58 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce2459 : ∀ c c', Sends [] c c' → RB .A (app win2459 c) (app win2460 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw58 (app iw0 c0))) (app gw74 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce2460 : ∀ c c', Sends [] c c' → RB .A (app win2460 c) (app win2461 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw58 (app iw0 c0))) (app gw21 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce2461 : ∀ c c', Sends [] c c' → RB .A (app win2461 c) (app win2462 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw58 (app iw0 c0))) (app gw132 (app tw58 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce2462 : ∀ c c', Sends [] c c' → RB .A (app win2462 c) (app win2463 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw58 (app iw0 c0))) (app gw49 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce2463 : ∀ c c', Sends [] c c' → RB .A (app win2463 c) (app win2464 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw58 (app iw0 c0))) (app gw0 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce2464 : ∀ c c', Sends [] c c' → RB .A (app win2464 c) (app win2465 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw58 (app iw0 c0))) (app gw111 (app tw58 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce2465 : ∀ c c', Sends [] c c' → RB .A (app win2465 c) (app win2466 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw58 (app iw0 c0))) (app gw68 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce2466 : ∀ c c', Sends [] c c' → RB .A (app win2466 c) (app win2467 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw58 (app iw0 c0))) (app gw15 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce2467 : ∀ c c', Sends [] c c' → RB .A (app win2467 c) (app win2468 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw58 (app iw0 c0))) (app gw126 (app tw58 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce2468 : ∀ c c', Sends [] c c' → RB .A (app win2468 c) (app win2469 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw58 (app iw0 c0))) (app gw77 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce2469 : ∀ c c', Sends [] c c' → RB .A (app win2469 c) (app win2470 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw58 (app iw0 c0))) (app gw24 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce2470 : ∀ c c', Sends [] c c' → RB .A (app win2470 c) (app win2471 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw58 (app iw0 c0))) (app gw135 (app tw58 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce2471 : ∀ c c', Sends [] c c' → RB .A (app win2471 c) (app win2472 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw58 (app iw0 c0))) (app gw54 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce2472 : ∀ c c', Sends [] c c' → RB .A (app win2472 c) (app win2473 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw58 (app iw0 c0))) (app gw5 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce2473 : ∀ c c', Sends [] c c' → RB .A (app win2473 c) (app win2474 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw58 (app iw0 c0))) (app gw116 (app tw58 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce2474 : ∀ c c', Sends [] c c' → RB .A (app win2474 c) (app win2475 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw58 (app iw0 c0))) (app gw63 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce2475 : ∀ c c', Sends [] c c' → RB .A (app win2475 c) (app win2476 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw58 (app iw0 c0))) (app gw11 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce2476 : ∀ c c', Sends [] c c' → RB .A (app win2476 c) (app win2477 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw58 (app iw0 c0))) (app gw122 (app tw58 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce2477 : ∀ c c', Sends [] c c' → RB .A (app win2477 c) (app win2478 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw58 (app iw0 c0))) (app gw73 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce2478 : ∀ c c', Sends [] c c' → RB .A (app win2478 c) (app win2479 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw58 (app iw0 c0))) (app gw20 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce2479 : ∀ c c', Sends [] c c' → RB .A (app win2479 c) (app win2480 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw58 (app iw0 c0))) (app gw131 (app tw58 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce2480 : ∀ c c', Sends [] c c' → RB .A (app win2480 c) (app win2481 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw58 (app iw0 c0))) (app gw57 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce2481 : ∀ c c', Sends [] c c' → RB .A (app win2481 c) (app win2482 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw58 (app iw0 c0))) (app gw8 (app tw58 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce2482 : ∀ c c', Sends [] c c' → RB .A (app win2482 c) (app win2483 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw58 (app iw0 c0))) (app gw119 (app tw58 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce2483 : ∀ c c', Sends [] c c' → RB .A (app win2483 c) (app win243 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw58 (app iw0 c0))) (app gw66 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t53 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce2484 : ∀ c c', Sends [] c c' → RB .A (app win2484 c) (app win2485 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw50 (app iw0 c0))) (app gw13 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce2485 : ∀ c c', Sends [] c c' → RB .A (app win2485 c) (app win2486 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw50 (app iw0 c0))) (app gw124 (app tw50 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce2486 : ∀ c c', Sends [] c c' → RB .A (app win2486 c) (app win2487 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw50 (app iw0 c0))) (app gw75 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce2487 : ∀ c c', Sends [] c c' → RB .A (app win2487 c) (app win2488 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw50 (app iw0 c0))) (app gw22 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce2488 : ∀ c c', Sends [] c c' → RB .A (app win2488 c) (app win2489 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw50 (app iw0 c0))) (app gw133 (app tw50 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce2489 : ∀ c c', Sends [] c c' → RB .A (app win2489 c) (app win2490 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw50 (app iw0 c0))) (app gw50 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce2490 : ∀ c c', Sends [] c c' → RB .A (app win2490 c) (app win2491 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw50 (app iw0 c0))) (app gw1 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce2491 : ∀ c c', Sends [] c c' → RB .A (app win2491 c) (app win2492 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw50 (app iw0 c0))) (app gw112 (app tw50 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce2492 : ∀ c c', Sends [] c c' → RB .A (app win2492 c) (app win2493 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw50 (app iw0 c0))) (app gw69 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce2493 : ∀ c c', Sends [] c c' → RB .A (app win2493 c) (app win2494 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw50 (app iw0 c0))) (app gw16 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce2494 : ∀ c c', Sends [] c c' → RB .A (app win2494 c) (app win2495 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw50 (app iw0 c0))) (app gw127 (app tw50 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce2495 : ∀ c c', Sends [] c c' → RB .A (app win2495 c) (app win2496 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw50 (app iw0 c0))) (app gw78 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce2496 : ∀ c c', Sends [] c c' → RB .A (app win2496 c) (app win2497 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw50 (app iw0 c0))) (app gw25 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce2497 : ∀ c c', Sends [] c c' → RB .A (app win2497 c) (app win2498 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw50 (app iw0 c0))) (app gw136 (app tw50 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce2498 : ∀ c c', Sends [] c c' → RB .A (app win2498 c) (app win2499 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw50 (app iw0 c0))) (app gw52 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce2499 : ∀ c c', Sends [] c c' → RB .A (app win2499 c) (app win2500 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw50 (app iw0 c0))) (app gw3 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce2500 : ∀ c c', Sends [] c c' → RB .A (app win2500 c) (app win2501 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw50 (app iw0 c0))) (app gw114 (app tw50 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce2501 : ∀ c c', Sends [] c c' → RB .A (app win2501 c) (app win2502 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw50 (app iw0 c0))) (app gw61 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce2502 : ∀ c c', Sends [] c c' → RB .A (app win2502 c) (app win2503 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw50 (app iw0 c0))) (app gw9 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce2503 : ∀ c c', Sends [] c c' → RB .A (app win2503 c) (app win2504 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw50 (app iw0 c0))) (app gw120 (app tw50 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce2504 : ∀ c c', Sends [] c c' → RB .A (app win2504 c) (app win2505 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw50 (app iw0 c0))) (app gw71 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce2505 : ∀ c c', Sends [] c c' → RB .A (app win2505 c) (app win2506 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw50 (app iw0 c0))) (app gw18 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce2506 : ∀ c c', Sends [] c c' → RB .A (app win2506 c) (app win2507 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw50 (app iw0 c0))) (app gw129 (app tw50 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce2507 : ∀ c c', Sends [] c c' → RB .A (app win2507 c) (app win2508 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw50 (app iw0 c0))) (app gw55 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce2508 : ∀ c c', Sends [] c c' → RB .A (app win2508 c) (app win2509 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw50 (app iw0 c0))) (app gw6 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce2509 : ∀ c c', Sends [] c c' → RB .A (app win2509 c) (app win2510 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw50 (app iw0 c0))) (app gw117 (app tw50 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce2510 : ∀ c c', Sends [] c c' → RB .A (app win2510 c) (app win2511 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw50 (app iw0 c0))) (app gw67 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce2511 : ∀ c c', Sends [] c c' → RB .A (app win2511 c) (app win2512 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw50 (app iw0 c0))) (app gw14 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce2512 : ∀ c c', Sends [] c c' → RB .A (app win2512 c) (app win2513 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw50 (app iw0 c0))) (app gw125 (app tw50 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce2513 : ∀ c c', Sends [] c c' → RB .A (app win2513 c) (app win2514 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw50 (app iw0 c0))) (app gw76 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce2514 : ∀ c c', Sends [] c c' → RB .A (app win2514 c) (app win2515 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw50 (app iw0 c0))) (app gw23 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce2515 : ∀ c c', Sends [] c c' → RB .A (app win2515 c) (app win2516 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw50 (app iw0 c0))) (app gw134 (app tw50 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce2516 : ∀ c c', Sends [] c c' → RB .A (app win2516 c) (app win2517 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw50 (app iw0 c0))) (app gw51 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce2517 : ∀ c c', Sends [] c c' → RB .A (app win2517 c) (app win2518 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw50 (app iw0 c0))) (app gw2 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce2518 : ∀ c c', Sends [] c c' → RB .A (app win2518 c) (app win2519 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw50 (app iw0 c0))) (app gw113 (app tw50 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce2519 : ∀ c c', Sends [] c c' → RB .A (app win2519 c) (app win2520 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw50 (app iw0 c0))) (app gw70 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce2520 : ∀ c c', Sends [] c c' → RB .A (app win2520 c) (app win2521 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw50 (app iw0 c0))) (app gw17 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce2521 : ∀ c c', Sends [] c c' → RB .A (app win2521 c) (app win2522 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw50 (app iw0 c0))) (app gw128 (app tw50 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce2522 : ∀ c c', Sends [] c c' → RB .A (app win2522 c) (app win2523 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw50 (app iw0 c0))) (app gw79 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce2523 : ∀ c c', Sends [] c c' → RB .A (app win2523 c) (app win2524 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw50 (app iw0 c0))) (app gw26 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce2524 : ∀ c c', Sends [] c c' → RB .A (app win2524 c) (app win2525 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw50 (app iw0 c0))) (app gw137 (app tw50 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce2525 : ∀ c c', Sends [] c c' → RB .A (app win2525 c) (app win2526 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw50 (app iw0 c0))) (app gw53 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t45 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce2526 : ∀ c c', Sends [] c c' → RB .A (app win2526 c) (app win2527 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw41 (app iw0 c0))) (app gw4 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce2527 : ∀ c c', Sends [] c c' → RB .A (app win2527 c) (app win2528 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw41 (app iw0 c0))) (app gw115 (app tw41 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce2528 : ∀ c c', Sends [] c c' → RB .A (app win2528 c) (app win2529 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw41 (app iw0 c0))) (app gw62 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce2529 : ∀ c c', Sends [] c c' → RB .A (app win2529 c) (app win2530 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw41 (app iw0 c0))) (app gw10 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce2530 : ∀ c c', Sends [] c c' → RB .A (app win2530 c) (app win2531 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw41 (app iw0 c0))) (app gw121 (app tw41 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce2531 : ∀ c c', Sends [] c c' → RB .A (app win2531 c) (app win2532 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw41 (app iw0 c0))) (app gw72 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce2532 : ∀ c c', Sends [] c c' → RB .A (app win2532 c) (app win2533 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw41 (app iw0 c0))) (app gw19 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce2533 : ∀ c c', Sends [] c c' → RB .A (app win2533 c) (app win2534 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw41 (app iw0 c0))) (app gw130 (app tw41 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce2534 : ∀ c c', Sends [] c c' → RB .A (app win2534 c) (app win2535 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw41 (app iw0 c0))) (app gw56 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce2535 : ∀ c c', Sends [] c c' → RB .A (app win2535 c) (app win2536 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw41 (app iw0 c0))) (app gw7 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce2536 : ∀ c c', Sends [] c c' → RB .A (app win2536 c) (app win2537 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw41 (app iw0 c0))) (app gw118 (app tw41 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce2537 : ∀ c c', Sends [] c c' → RB .A (app win2537 c) (app win2538 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw41 (app iw0 c0))) (app gw65 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce2538 : ∀ c c', Sends [] c c' → RB .A (app win2538 c) (app win2539 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw41 (app iw0 c0))) (app gw12 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce2539 : ∀ c c', Sends [] c c' → RB .A (app win2539 c) (app win2540 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw41 (app iw0 c0))) (app gw123 (app tw41 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce2540 : ∀ c c', Sends [] c c' → RB .A (app win2540 c) (app win2541 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw41 (app iw0 c0))) (app gw74 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce2541 : ∀ c c', Sends [] c c' → RB .A (app win2541 c) (app win2542 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw41 (app iw0 c0))) (app gw21 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce2542 : ∀ c c', Sends [] c c' → RB .A (app win2542 c) (app win2543 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw41 (app iw0 c0))) (app gw132 (app tw41 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce2543 : ∀ c c', Sends [] c c' → RB .A (app win2543 c) (app win2544 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw41 (app iw0 c0))) (app gw49 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce2544 : ∀ c c', Sends [] c c' → RB .A (app win2544 c) (app win2545 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw41 (app iw0 c0))) (app gw0 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce2545 : ∀ c c', Sends [] c c' → RB .A (app win2545 c) (app win2546 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw41 (app iw0 c0))) (app gw111 (app tw41 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce2546 : ∀ c c', Sends [] c c' → RB .A (app win2546 c) (app win2547 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw41 (app iw0 c0))) (app gw68 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce2547 : ∀ c c', Sends [] c c' → RB .A (app win2547 c) (app win2548 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw41 (app iw0 c0))) (app gw15 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce2548 : ∀ c c', Sends [] c c' → RB .A (app win2548 c) (app win2549 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw41 (app iw0 c0))) (app gw126 (app tw41 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce2549 : ∀ c c', Sends [] c c' → RB .A (app win2549 c) (app win2550 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw41 (app iw0 c0))) (app gw77 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce2550 : ∀ c c', Sends [] c c' → RB .A (app win2550 c) (app win2551 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw41 (app iw0 c0))) (app gw24 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce2551 : ∀ c c', Sends [] c c' → RB .A (app win2551 c) (app win2552 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw41 (app iw0 c0))) (app gw135 (app tw41 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce2552 : ∀ c c', Sends [] c c' → RB .A (app win2552 c) (app win2553 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw41 (app iw0 c0))) (app gw54 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce2553 : ∀ c c', Sends [] c c' → RB .A (app win2553 c) (app win2554 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw41 (app iw0 c0))) (app gw5 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce2554 : ∀ c c', Sends [] c c' → RB .A (app win2554 c) (app win2555 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw41 (app iw0 c0))) (app gw116 (app tw41 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce2555 : ∀ c c', Sends [] c c' → RB .A (app win2555 c) (app win2556 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw41 (app iw0 c0))) (app gw63 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce2556 : ∀ c c', Sends [] c c' → RB .A (app win2556 c) (app win2557 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw41 (app iw0 c0))) (app gw11 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce2557 : ∀ c c', Sends [] c c' → RB .A (app win2557 c) (app win2558 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw41 (app iw0 c0))) (app gw122 (app tw41 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce2558 : ∀ c c', Sends [] c c' → RB .A (app win2558 c) (app win2559 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw41 (app iw0 c0))) (app gw73 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce2559 : ∀ c c', Sends [] c c' → RB .A (app win2559 c) (app win2560 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw41 (app iw0 c0))) (app gw20 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce2560 : ∀ c c', Sends [] c c' → RB .A (app win2560 c) (app win2561 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw41 (app iw0 c0))) (app gw131 (app tw41 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce2561 : ∀ c c', Sends [] c c' → RB .A (app win2561 c) (app win2562 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw41 (app iw0 c0))) (app gw57 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce2562 : ∀ c c', Sends [] c c' → RB .A (app win2562 c) (app win2563 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw41 (app iw0 c0))) (app gw8 (app tw41 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce2563 : ∀ c c', Sends [] c c' → RB .A (app win2563 c) (app win2564 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw41 (app iw0 c0))) (app gw119 (app tw41 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce2564 : ∀ c c', Sends [] c c' → RB .A (app win2564 c) (app win2565 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw41 (app iw0 c0))) (app gw66 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t36 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce2565 : ∀ c c', Sends [] c c' → RB .A (app win2565 c) (app win2566 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw62 (app iw0 c0))) (app gw13 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce2566 : ∀ c c', Sends [] c c' → RB .A (app win2566 c) (app win2567 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw62 (app iw0 c0))) (app gw124 (app tw62 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce2567 : ∀ c c', Sends [] c c' → RB .A (app win2567 c) (app win2568 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw62 (app iw0 c0))) (app gw75 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce2568 : ∀ c c', Sends [] c c' → RB .A (app win2568 c) (app win2569 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw62 (app iw0 c0))) (app gw22 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce2569 : ∀ c c', Sends [] c c' → RB .A (app win2569 c) (app win2570 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw62 (app iw0 c0))) (app gw133 (app tw62 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce2570 : ∀ c c', Sends [] c c' → RB .A (app win2570 c) (app win2571 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw62 (app iw0 c0))) (app gw50 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce2571 : ∀ c c', Sends [] c c' → RB .A (app win2571 c) (app win2572 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw62 (app iw0 c0))) (app gw1 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce2572 : ∀ c c', Sends [] c c' → RB .A (app win2572 c) (app win2573 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw62 (app iw0 c0))) (app gw112 (app tw62 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce2573 : ∀ c c', Sends [] c c' → RB .A (app win2573 c) (app win2574 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw62 (app iw0 c0))) (app gw69 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce2574 : ∀ c c', Sends [] c c' → RB .A (app win2574 c) (app win2575 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw62 (app iw0 c0))) (app gw16 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce2575 : ∀ c c', Sends [] c c' → RB .A (app win2575 c) (app win2576 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw62 (app iw0 c0))) (app gw127 (app tw62 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce2576 : ∀ c c', Sends [] c c' → RB .A (app win2576 c) (app win2577 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw62 (app iw0 c0))) (app gw78 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce2577 : ∀ c c', Sends [] c c' → RB .A (app win2577 c) (app win2578 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw62 (app iw0 c0))) (app gw25 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce2578 : ∀ c c', Sends [] c c' → RB .A (app win2578 c) (app win2579 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw62 (app iw0 c0))) (app gw136 (app tw62 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce2579 : ∀ c c', Sends [] c c' → RB .A (app win2579 c) (app win2580 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw62 (app iw0 c0))) (app gw52 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce2580 : ∀ c c', Sends [] c c' → RB .A (app win2580 c) (app win2581 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw62 (app iw0 c0))) (app gw3 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce2581 : ∀ c c', Sends [] c c' → RB .A (app win2581 c) (app win2582 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw62 (app iw0 c0))) (app gw114 (app tw62 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce2582 : ∀ c c', Sends [] c c' → RB .A (app win2582 c) (app win2583 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw62 (app iw0 c0))) (app gw61 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce2583 : ∀ c c', Sends [] c c' → RB .A (app win2583 c) (app win2584 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw62 (app iw0 c0))) (app gw9 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce2584 : ∀ c c', Sends [] c c' → RB .A (app win2584 c) (app win2585 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw62 (app iw0 c0))) (app gw120 (app tw62 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce2585 : ∀ c c', Sends [] c c' → RB .A (app win2585 c) (app win2586 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw62 (app iw0 c0))) (app gw71 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce2586 : ∀ c c', Sends [] c c' → RB .A (app win2586 c) (app win2587 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw62 (app iw0 c0))) (app gw18 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce2587 : ∀ c c', Sends [] c c' → RB .A (app win2587 c) (app win2588 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw62 (app iw0 c0))) (app gw129 (app tw62 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce2588 : ∀ c c', Sends [] c c' → RB .A (app win2588 c) (app win2589 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw62 (app iw0 c0))) (app gw55 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce2589 : ∀ c c', Sends [] c c' → RB .A (app win2589 c) (app win2590 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw62 (app iw0 c0))) (app gw6 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce2590 : ∀ c c', Sends [] c c' → RB .A (app win2590 c) (app win2591 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw62 (app iw0 c0))) (app gw117 (app tw62 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce2591 : ∀ c c', Sends [] c c' → RB .A (app win2591 c) (app win2592 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw62 (app iw0 c0))) (app gw67 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce2592 : ∀ c c', Sends [] c c' → RB .A (app win2592 c) (app win2593 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw62 (app iw0 c0))) (app gw14 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce2593 : ∀ c c', Sends [] c c' → RB .A (app win2593 c) (app win2594 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw62 (app iw0 c0))) (app gw125 (app tw62 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce2594 : ∀ c c', Sends [] c c' → RB .A (app win2594 c) (app win2595 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw62 (app iw0 c0))) (app gw76 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce2595 : ∀ c c', Sends [] c c' → RB .A (app win2595 c) (app win2596 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw62 (app iw0 c0))) (app gw23 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce2596 : ∀ c c', Sends [] c c' → RB .A (app win2596 c) (app win2597 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw62 (app iw0 c0))) (app gw134 (app tw62 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce2597 : ∀ c c', Sends [] c c' → RB .A (app win2597 c) (app win2598 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw62 (app iw0 c0))) (app gw51 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce2598 : ∀ c c', Sends [] c c' → RB .A (app win2598 c) (app win2599 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw62 (app iw0 c0))) (app gw2 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce2599 : ∀ c c', Sends [] c c' → RB .A (app win2599 c) (app win2600 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw62 (app iw0 c0))) (app gw113 (app tw62 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce2600 : ∀ c c', Sends [] c c' → RB .A (app win2600 c) (app win2601 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw62 (app iw0 c0))) (app gw70 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce2601 : ∀ c c', Sends [] c c' → RB .A (app win2601 c) (app win2602 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw62 (app iw0 c0))) (app gw17 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce2602 : ∀ c c', Sends [] c c' → RB .A (app win2602 c) (app win2603 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw62 (app iw0 c0))) (app gw128 (app tw62 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce2603 : ∀ c c', Sends [] c c' → RB .A (app win2603 c) (app win2604 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw62 (app iw0 c0))) (app gw79 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce2604 : ∀ c c', Sends [] c c' → RB .A (app win2604 c) (app win2605 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw62 (app iw0 c0))) (app gw26 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce2605 : ∀ c c', Sends [] c c' → RB .A (app win2605 c) (app win2606 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw62 (app iw0 c0))) (app gw137 (app tw62 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce2606 : ∀ c c', Sends [] c c' → RB .A (app win2606 c) (app win2607 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw62 (app iw0 c0))) (app gw53 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t57 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce2607 : ∀ c c', Sends [] c c' → RB .A (app win2607 c) (app win2608 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw59 (app iw0 c0))) (app gw4 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce2608 : ∀ c c', Sends [] c c' → RB .A (app win2608 c) (app win2609 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw59 (app iw0 c0))) (app gw115 (app tw59 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce2609 : ∀ c c', Sends [] c c' → RB .A (app win2609 c) (app win2610 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw59 (app iw0 c0))) (app gw62 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce2610 : ∀ c c', Sends [] c c' → RB .A (app win2610 c) (app win2611 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw59 (app iw0 c0))) (app gw10 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce2611 : ∀ c c', Sends [] c c' → RB .A (app win2611 c) (app win2612 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw59 (app iw0 c0))) (app gw121 (app tw59 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce2612 : ∀ c c', Sends [] c c' → RB .A (app win2612 c) (app win2613 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw59 (app iw0 c0))) (app gw72 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce2613 : ∀ c c', Sends [] c c' → RB .A (app win2613 c) (app win2614 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw59 (app iw0 c0))) (app gw19 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce2614 : ∀ c c', Sends [] c c' → RB .A (app win2614 c) (app win2615 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw59 (app iw0 c0))) (app gw130 (app tw59 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce2615 : ∀ c c', Sends [] c c' → RB .A (app win2615 c) (app win2616 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw59 (app iw0 c0))) (app gw56 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce2616 : ∀ c c', Sends [] c c' → RB .A (app win2616 c) (app win2617 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw59 (app iw0 c0))) (app gw7 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce2617 : ∀ c c', Sends [] c c' → RB .A (app win2617 c) (app win2618 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw59 (app iw0 c0))) (app gw118 (app tw59 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce2618 : ∀ c c', Sends [] c c' → RB .A (app win2618 c) (app win2619 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw59 (app iw0 c0))) (app gw65 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce2619 : ∀ c c', Sends [] c c' → RB .A (app win2619 c) (app win2620 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw59 (app iw0 c0))) (app gw12 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce2620 : ∀ c c', Sends [] c c' → RB .A (app win2620 c) (app win2621 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw59 (app iw0 c0))) (app gw123 (app tw59 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce2621 : ∀ c c', Sends [] c c' → RB .A (app win2621 c) (app win2622 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw59 (app iw0 c0))) (app gw74 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce2622 : ∀ c c', Sends [] c c' → RB .A (app win2622 c) (app win2623 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw59 (app iw0 c0))) (app gw21 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce2623 : ∀ c c', Sends [] c c' → RB .A (app win2623 c) (app win2624 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw59 (app iw0 c0))) (app gw132 (app tw59 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce2624 : ∀ c c', Sends [] c c' → RB .A (app win2624 c) (app win2625 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw59 (app iw0 c0))) (app gw49 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce2625 : ∀ c c', Sends [] c c' → RB .A (app win2625 c) (app win2626 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw59 (app iw0 c0))) (app gw0 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce2626 : ∀ c c', Sends [] c c' → RB .A (app win2626 c) (app win2627 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw59 (app iw0 c0))) (app gw111 (app tw59 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce2627 : ∀ c c', Sends [] c c' → RB .A (app win2627 c) (app win2628 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw59 (app iw0 c0))) (app gw68 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce2628 : ∀ c c', Sends [] c c' → RB .A (app win2628 c) (app win2629 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw59 (app iw0 c0))) (app gw15 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce2629 : ∀ c c', Sends [] c c' → RB .A (app win2629 c) (app win2630 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw59 (app iw0 c0))) (app gw126 (app tw59 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce2630 : ∀ c c', Sends [] c c' → RB .A (app win2630 c) (app win2631 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw59 (app iw0 c0))) (app gw77 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce2631 : ∀ c c', Sends [] c c' → RB .A (app win2631 c) (app win2632 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw59 (app iw0 c0))) (app gw24 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce2632 : ∀ c c', Sends [] c c' → RB .A (app win2632 c) (app win2633 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw59 (app iw0 c0))) (app gw135 (app tw59 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce2633 : ∀ c c', Sends [] c c' → RB .A (app win2633 c) (app win2634 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw59 (app iw0 c0))) (app gw54 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce2634 : ∀ c c', Sends [] c c' → RB .A (app win2634 c) (app win2635 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw59 (app iw0 c0))) (app gw5 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce2635 : ∀ c c', Sends [] c c' → RB .A (app win2635 c) (app win2636 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw59 (app iw0 c0))) (app gw116 (app tw59 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce2636 : ∀ c c', Sends [] c c' → RB .A (app win2636 c) (app win2637 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw59 (app iw0 c0))) (app gw63 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce2637 : ∀ c c', Sends [] c c' → RB .A (app win2637 c) (app win2638 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw59 (app iw0 c0))) (app gw11 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce2638 : ∀ c c', Sends [] c c' → RB .A (app win2638 c) (app win2639 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw59 (app iw0 c0))) (app gw122 (app tw59 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce2639 : ∀ c c', Sends [] c c' → RB .A (app win2639 c) (app win2640 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw59 (app iw0 c0))) (app gw73 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce2640 : ∀ c c', Sends [] c c' → RB .A (app win2640 c) (app win2641 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw59 (app iw0 c0))) (app gw20 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce2641 : ∀ c c', Sends [] c c' → RB .A (app win2641 c) (app win2642 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw59 (app iw0 c0))) (app gw131 (app tw59 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce2642 : ∀ c c', Sends [] c c' → RB .A (app win2642 c) (app win2643 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw59 (app iw0 c0))) (app gw57 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce2643 : ∀ c c', Sends [] c c' → RB .A (app win2643 c) (app win2644 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw59 (app iw0 c0))) (app gw8 (app tw59 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce2644 : ∀ c c', Sends [] c c' → RB .A (app win2644 c) (app win2645 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw59 (app iw0 c0))) (app gw119 (app tw59 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce2645 : ∀ c c', Sends [] c c' → RB .A (app win2645 c) (app win648 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw59 (app iw0 c0))) (app gw66 (app tw66 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t54 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce2646 : ∀ c c', Sends [] c c' → RB .A (app win2646 c) (app win2647 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw54 (app iw0 c0))) (app gw13 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce2647 : ∀ c c', Sends [] c c' → RB .A (app win2647 c) (app win2648 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw54 (app iw0 c0))) (app gw124 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce2648 : ∀ c c', Sends [] c c' → RB .A (app win2648 c) (app win2649 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw54 (app iw0 c0))) (app gw75 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce2649 : ∀ c c', Sends [] c c' → RB .A (app win2649 c) (app win2650 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw54 (app iw0 c0))) (app gw22 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce2650 : ∀ c c', Sends [] c c' → RB .A (app win2650 c) (app win2651 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw54 (app iw0 c0))) (app gw133 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce2651 : ∀ c c', Sends [] c c' → RB .A (app win2651 c) (app win2652 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw54 (app iw0 c0))) (app gw50 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce2652 : ∀ c c', Sends [] c c' → RB .A (app win2652 c) (app win2653 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw54 (app iw0 c0))) (app gw1 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce2653 : ∀ c c', Sends [] c c' → RB .A (app win2653 c) (app win2654 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw54 (app iw0 c0))) (app gw112 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce2654 : ∀ c c', Sends [] c c' → RB .A (app win2654 c) (app win2655 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw54 (app iw0 c0))) (app gw69 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce2655 : ∀ c c', Sends [] c c' → RB .A (app win2655 c) (app win2656 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw54 (app iw0 c0))) (app gw16 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce2656 : ∀ c c', Sends [] c c' → RB .A (app win2656 c) (app win2657 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw54 (app iw0 c0))) (app gw127 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce2657 : ∀ c c', Sends [] c c' → RB .A (app win2657 c) (app win2658 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw54 (app iw0 c0))) (app gw78 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce2658 : ∀ c c', Sends [] c c' → RB .A (app win2658 c) (app win2659 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw54 (app iw0 c0))) (app gw25 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce2659 : ∀ c c', Sends [] c c' → RB .A (app win2659 c) (app win2660 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw54 (app iw0 c0))) (app gw136 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce2660 : ∀ c c', Sends [] c c' → RB .A (app win2660 c) (app win2661 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw54 (app iw0 c0))) (app gw52 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce2661 : ∀ c c', Sends [] c c' → RB .A (app win2661 c) (app win2662 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw54 (app iw0 c0))) (app gw3 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce2662 : ∀ c c', Sends [] c c' → RB .A (app win2662 c) (app win2663 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw54 (app iw0 c0))) (app gw114 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce2663 : ∀ c c', Sends [] c c' → RB .A (app win2663 c) (app win2664 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw54 (app iw0 c0))) (app gw61 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce2664 : ∀ c c', Sends [] c c' → RB .A (app win2664 c) (app win2665 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw54 (app iw0 c0))) (app gw9 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce2665 : ∀ c c', Sends [] c c' → RB .A (app win2665 c) (app win2666 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw54 (app iw0 c0))) (app gw120 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce2666 : ∀ c c', Sends [] c c' → RB .A (app win2666 c) (app win2667 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw54 (app iw0 c0))) (app gw71 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce2667 : ∀ c c', Sends [] c c' → RB .A (app win2667 c) (app win2668 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw54 (app iw0 c0))) (app gw18 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce2668 : ∀ c c', Sends [] c c' → RB .A (app win2668 c) (app win2669 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw54 (app iw0 c0))) (app gw129 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce2669 : ∀ c c', Sends [] c c' → RB .A (app win2669 c) (app win2670 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw54 (app iw0 c0))) (app gw55 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce2670 : ∀ c c', Sends [] c c' → RB .A (app win2670 c) (app win2671 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw54 (app iw0 c0))) (app gw6 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce2671 : ∀ c c', Sends [] c c' → RB .A (app win2671 c) (app win2672 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw54 (app iw0 c0))) (app gw117 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce2672 : ∀ c c', Sends [] c c' → RB .A (app win2672 c) (app win2673 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw54 (app iw0 c0))) (app gw67 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce2673 : ∀ c c', Sends [] c c' → RB .A (app win2673 c) (app win2674 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw54 (app iw0 c0))) (app gw14 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce2674 : ∀ c c', Sends [] c c' → RB .A (app win2674 c) (app win2675 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw54 (app iw0 c0))) (app gw125 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce2675 : ∀ c c', Sends [] c c' → RB .A (app win2675 c) (app win2676 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw54 (app iw0 c0))) (app gw76 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce2676 : ∀ c c', Sends [] c c' → RB .A (app win2676 c) (app win2677 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw54 (app iw0 c0))) (app gw23 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce2677 : ∀ c c', Sends [] c c' → RB .A (app win2677 c) (app win2678 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw54 (app iw0 c0))) (app gw134 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce2678 : ∀ c c', Sends [] c c' → RB .A (app win2678 c) (app win2679 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw54 (app iw0 c0))) (app gw51 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce2679 : ∀ c c', Sends [] c c' → RB .A (app win2679 c) (app win2680 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw54 (app iw0 c0))) (app gw2 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce2680 : ∀ c c', Sends [] c c' → RB .A (app win2680 c) (app win2681 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw54 (app iw0 c0))) (app gw113 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce2681 : ∀ c c', Sends [] c c' → RB .A (app win2681 c) (app win2682 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw54 (app iw0 c0))) (app gw70 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce2682 : ∀ c c', Sends [] c c' → RB .A (app win2682 c) (app win2683 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw54 (app iw0 c0))) (app gw17 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce2683 : ∀ c c', Sends [] c c' → RB .A (app win2683 c) (app win2684 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw54 (app iw0 c0))) (app gw128 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce2684 : ∀ c c', Sends [] c c' → RB .A (app win2684 c) (app win2685 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw54 (app iw0 c0))) (app gw79 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce2685 : ∀ c c', Sends [] c c' → RB .A (app win2685 c) (app win2686 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw54 (app iw0 c0))) (app gw26 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce2686 : ∀ c c', Sends [] c c' → RB .A (app win2686 c) (app win2687 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw54 (app iw0 c0))) (app gw137 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce2687 : ∀ c c', Sends [] c c' → RB .A (app win2687 c) (app win2688 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw54 (app iw0 c0))) (app gw53 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t49 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce2688 : ∀ c c', Sends [] c c' → RB .A (app win2688 c) (app win2689 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw45 (app iw0 c0))) (app gw4 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce2689 : ∀ c c', Sends [] c c' → RB .A (app win2689 c) (app win2690 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw45 (app iw0 c0))) (app gw115 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce2690 : ∀ c c', Sends [] c c' → RB .A (app win2690 c) (app win2691 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw45 (app iw0 c0))) (app gw62 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce2691 : ∀ c c', Sends [] c c' → RB .A (app win2691 c) (app win2692 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw45 (app iw0 c0))) (app gw10 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce2692 : ∀ c c', Sends [] c c' → RB .A (app win2692 c) (app win2693 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw45 (app iw0 c0))) (app gw121 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce2693 : ∀ c c', Sends [] c c' → RB .A (app win2693 c) (app win2694 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw45 (app iw0 c0))) (app gw72 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce2694 : ∀ c c', Sends [] c c' → RB .A (app win2694 c) (app win2695 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw45 (app iw0 c0))) (app gw19 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce2695 : ∀ c c', Sends [] c c' → RB .A (app win2695 c) (app win2696 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw45 (app iw0 c0))) (app gw130 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce2696 : ∀ c c', Sends [] c c' → RB .A (app win2696 c) (app win2697 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw45 (app iw0 c0))) (app gw56 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce2697 : ∀ c c', Sends [] c c' → RB .A (app win2697 c) (app win2698 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw45 (app iw0 c0))) (app gw7 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce2698 : ∀ c c', Sends [] c c' → RB .A (app win2698 c) (app win2699 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw45 (app iw0 c0))) (app gw118 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce2699 : ∀ c c', Sends [] c c' → RB .A (app win2699 c) (app win2700 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw45 (app iw0 c0))) (app gw65 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce2700 : ∀ c c', Sends [] c c' → RB .A (app win2700 c) (app win2701 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw45 (app iw0 c0))) (app gw12 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce2701 : ∀ c c', Sends [] c c' → RB .A (app win2701 c) (app win2702 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw45 (app iw0 c0))) (app gw123 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce2702 : ∀ c c', Sends [] c c' → RB .A (app win2702 c) (app win2703 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw45 (app iw0 c0))) (app gw74 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce2703 : ∀ c c', Sends [] c c' → RB .A (app win2703 c) (app win2704 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw45 (app iw0 c0))) (app gw21 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce2704 : ∀ c c', Sends [] c c' → RB .A (app win2704 c) (app win2705 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw45 (app iw0 c0))) (app gw132 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce2705 : ∀ c c', Sends [] c c' → RB .A (app win2705 c) (app win2706 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw45 (app iw0 c0))) (app gw49 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce2706 : ∀ c c', Sends [] c c' → RB .A (app win2706 c) (app win2707 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw45 (app iw0 c0))) (app gw0 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce2707 : ∀ c c', Sends [] c c' → RB .A (app win2707 c) (app win2708 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw45 (app iw0 c0))) (app gw111 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce2708 : ∀ c c', Sends [] c c' → RB .A (app win2708 c) (app win2709 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw45 (app iw0 c0))) (app gw68 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce2709 : ∀ c c', Sends [] c c' → RB .A (app win2709 c) (app win2710 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw45 (app iw0 c0))) (app gw15 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce2710 : ∀ c c', Sends [] c c' → RB .A (app win2710 c) (app win2711 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw45 (app iw0 c0))) (app gw126 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce2711 : ∀ c c', Sends [] c c' → RB .A (app win2711 c) (app win2712 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw45 (app iw0 c0))) (app gw77 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce2712 : ∀ c c', Sends [] c c' → RB .A (app win2712 c) (app win2713 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw45 (app iw0 c0))) (app gw24 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce2713 : ∀ c c', Sends [] c c' → RB .A (app win2713 c) (app win2714 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw45 (app iw0 c0))) (app gw135 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce2714 : ∀ c c', Sends [] c c' → RB .A (app win2714 c) (app win2715 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw45 (app iw0 c0))) (app gw54 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce2715 : ∀ c c', Sends [] c c' → RB .A (app win2715 c) (app win2716 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw45 (app iw0 c0))) (app gw5 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce2716 : ∀ c c', Sends [] c c' → RB .A (app win2716 c) (app win2717 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw45 (app iw0 c0))) (app gw116 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce2717 : ∀ c c', Sends [] c c' → RB .A (app win2717 c) (app win2718 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw45 (app iw0 c0))) (app gw63 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce2718 : ∀ c c', Sends [] c c' → RB .A (app win2718 c) (app win2719 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw45 (app iw0 c0))) (app gw11 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce2719 : ∀ c c', Sends [] c c' → RB .A (app win2719 c) (app win2720 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw45 (app iw0 c0))) (app gw122 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce2720 : ∀ c c', Sends [] c c' → RB .A (app win2720 c) (app win2721 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw45 (app iw0 c0))) (app gw73 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce2721 : ∀ c c', Sends [] c c' → RB .A (app win2721 c) (app win2722 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw45 (app iw0 c0))) (app gw20 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce2722 : ∀ c c', Sends [] c c' → RB .A (app win2722 c) (app win2723 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw45 (app iw0 c0))) (app gw131 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce2723 : ∀ c c', Sends [] c c' → RB .A (app win2723 c) (app win2724 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw45 (app iw0 c0))) (app gw57 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce2724 : ∀ c c', Sends [] c c' → RB .A (app win2724 c) (app win2725 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw45 (app iw0 c0))) (app gw8 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce2725 : ∀ c c', Sends [] c c' → RB .A (app win2725 c) (app win2726 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw45 (app iw0 c0))) (app gw119 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce2726 : ∀ c c', Sends [] c c' → RB .A (app win2726 c) (app win771 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw45 (app iw0 c0))) (app gw66 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t40 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce2727 : ∀ c c', Sends [] c c' → RB .A (app win2727 c) (app win2728 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw55 (app iw0 c0))) (app gw13 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce2728 : ∀ c c', Sends [] c c' → RB .A (app win2728 c) (app win2729 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw55 (app iw0 c0))) (app gw124 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce2729 : ∀ c c', Sends [] c c' → RB .A (app win2729 c) (app win2730 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw55 (app iw0 c0))) (app gw75 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce2730 : ∀ c c', Sends [] c c' → RB .A (app win2730 c) (app win2731 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw55 (app iw0 c0))) (app gw22 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce2731 : ∀ c c', Sends [] c c' → RB .A (app win2731 c) (app win2732 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw55 (app iw0 c0))) (app gw133 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce2732 : ∀ c c', Sends [] c c' → RB .A (app win2732 c) (app win2733 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw55 (app iw0 c0))) (app gw50 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce2733 : ∀ c c', Sends [] c c' → RB .A (app win2733 c) (app win2734 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw55 (app iw0 c0))) (app gw1 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce2734 : ∀ c c', Sends [] c c' → RB .A (app win2734 c) (app win2735 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw55 (app iw0 c0))) (app gw112 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce2735 : ∀ c c', Sends [] c c' → RB .A (app win2735 c) (app win2736 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw55 (app iw0 c0))) (app gw69 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce2736 : ∀ c c', Sends [] c c' → RB .A (app win2736 c) (app win2737 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw55 (app iw0 c0))) (app gw16 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce2737 : ∀ c c', Sends [] c c' → RB .A (app win2737 c) (app win2738 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw55 (app iw0 c0))) (app gw127 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce2738 : ∀ c c', Sends [] c c' → RB .A (app win2738 c) (app win2739 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw55 (app iw0 c0))) (app gw78 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce2739 : ∀ c c', Sends [] c c' → RB .A (app win2739 c) (app win2740 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw55 (app iw0 c0))) (app gw25 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce2740 : ∀ c c', Sends [] c c' → RB .A (app win2740 c) (app win2741 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw55 (app iw0 c0))) (app gw136 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce2741 : ∀ c c', Sends [] c c' → RB .A (app win2741 c) (app win2742 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw55 (app iw0 c0))) (app gw52 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce2742 : ∀ c c', Sends [] c c' → RB .A (app win2742 c) (app win2743 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw55 (app iw0 c0))) (app gw3 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce2743 : ∀ c c', Sends [] c c' → RB .A (app win2743 c) (app win2744 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw55 (app iw0 c0))) (app gw114 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce2744 : ∀ c c', Sends [] c c' → RB .A (app win2744 c) (app win2745 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw55 (app iw0 c0))) (app gw61 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce2745 : ∀ c c', Sends [] c c' → RB .A (app win2745 c) (app win2746 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw55 (app iw0 c0))) (app gw9 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce2746 : ∀ c c', Sends [] c c' → RB .A (app win2746 c) (app win2747 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw55 (app iw0 c0))) (app gw120 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce2747 : ∀ c c', Sends [] c c' → RB .A (app win2747 c) (app win2748 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw55 (app iw0 c0))) (app gw71 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce2748 : ∀ c c', Sends [] c c' → RB .A (app win2748 c) (app win2749 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw55 (app iw0 c0))) (app gw18 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce2749 : ∀ c c', Sends [] c c' → RB .A (app win2749 c) (app win2750 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw55 (app iw0 c0))) (app gw129 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce2750 : ∀ c c', Sends [] c c' → RB .A (app win2750 c) (app win2751 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw55 (app iw0 c0))) (app gw55 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce2751 : ∀ c c', Sends [] c c' → RB .A (app win2751 c) (app win2752 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw55 (app iw0 c0))) (app gw6 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce2752 : ∀ c c', Sends [] c c' → RB .A (app win2752 c) (app win2753 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw55 (app iw0 c0))) (app gw117 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce2753 : ∀ c c', Sends [] c c' → RB .A (app win2753 c) (app win2754 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw55 (app iw0 c0))) (app gw67 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce2754 : ∀ c c', Sends [] c c' → RB .A (app win2754 c) (app win2755 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw55 (app iw0 c0))) (app gw14 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce2755 : ∀ c c', Sends [] c c' → RB .A (app win2755 c) (app win2756 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw55 (app iw0 c0))) (app gw125 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce2756 : ∀ c c', Sends [] c c' → RB .A (app win2756 c) (app win2757 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw55 (app iw0 c0))) (app gw76 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce2757 : ∀ c c', Sends [] c c' → RB .A (app win2757 c) (app win2758 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw55 (app iw0 c0))) (app gw23 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce2758 : ∀ c c', Sends [] c c' → RB .A (app win2758 c) (app win2759 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw55 (app iw0 c0))) (app gw134 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce2759 : ∀ c c', Sends [] c c' → RB .A (app win2759 c) (app win2760 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw55 (app iw0 c0))) (app gw51 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce2760 : ∀ c c', Sends [] c c' → RB .A (app win2760 c) (app win2761 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw55 (app iw0 c0))) (app gw2 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce2761 : ∀ c c', Sends [] c c' → RB .A (app win2761 c) (app win2762 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw55 (app iw0 c0))) (app gw113 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce2762 : ∀ c c', Sends [] c c' → RB .A (app win2762 c) (app win2763 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw55 (app iw0 c0))) (app gw70 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce2763 : ∀ c c', Sends [] c c' → RB .A (app win2763 c) (app win2764 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw55 (app iw0 c0))) (app gw17 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce2764 : ∀ c c', Sends [] c c' → RB .A (app win2764 c) (app win2765 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw55 (app iw0 c0))) (app gw128 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce2765 : ∀ c c', Sends [] c c' → RB .A (app win2765 c) (app win2766 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw55 (app iw0 c0))) (app gw79 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce2766 : ∀ c c', Sends [] c c' → RB .A (app win2766 c) (app win2767 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw55 (app iw0 c0))) (app gw26 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce2767 : ∀ c c', Sends [] c c' → RB .A (app win2767 c) (app win2768 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw55 (app iw0 c0))) (app gw137 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce2768 : ∀ c c', Sends [] c c' → RB .A (app win2768 c) (app win2769 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw55 (app iw0 c0))) (app gw53 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t50 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce2769 : ∀ c c', Sends [] c c' → RB .A (app win2769 c) (app win2770 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw46 (app iw0 c0))) (app gw4 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce2770 : ∀ c c', Sends [] c c' → RB .A (app win2770 c) (app win2771 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw46 (app iw0 c0))) (app gw115 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce2771 : ∀ c c', Sends [] c c' → RB .A (app win2771 c) (app win2772 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw46 (app iw0 c0))) (app gw62 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce2772 : ∀ c c', Sends [] c c' → RB .A (app win2772 c) (app win2773 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw46 (app iw0 c0))) (app gw10 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce2773 : ∀ c c', Sends [] c c' → RB .A (app win2773 c) (app win2774 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw46 (app iw0 c0))) (app gw121 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce2774 : ∀ c c', Sends [] c c' → RB .A (app win2774 c) (app win2775 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw46 (app iw0 c0))) (app gw72 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce2775 : ∀ c c', Sends [] c c' → RB .A (app win2775 c) (app win2776 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw46 (app iw0 c0))) (app gw19 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce2776 : ∀ c c', Sends [] c c' → RB .A (app win2776 c) (app win2777 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw46 (app iw0 c0))) (app gw130 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce2777 : ∀ c c', Sends [] c c' → RB .A (app win2777 c) (app win2778 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw46 (app iw0 c0))) (app gw56 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce2778 : ∀ c c', Sends [] c c' → RB .A (app win2778 c) (app win2779 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw46 (app iw0 c0))) (app gw7 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce2779 : ∀ c c', Sends [] c c' → RB .A (app win2779 c) (app win2780 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw46 (app iw0 c0))) (app gw118 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce2780 : ∀ c c', Sends [] c c' → RB .A (app win2780 c) (app win2781 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw46 (app iw0 c0))) (app gw65 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce2781 : ∀ c c', Sends [] c c' → RB .A (app win2781 c) (app win2782 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw46 (app iw0 c0))) (app gw12 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce2782 : ∀ c c', Sends [] c c' → RB .A (app win2782 c) (app win2783 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw46 (app iw0 c0))) (app gw123 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce2783 : ∀ c c', Sends [] c c' → RB .A (app win2783 c) (app win2784 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw46 (app iw0 c0))) (app gw74 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce2784 : ∀ c c', Sends [] c c' → RB .A (app win2784 c) (app win2785 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw46 (app iw0 c0))) (app gw21 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce2785 : ∀ c c', Sends [] c c' → RB .A (app win2785 c) (app win2786 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw46 (app iw0 c0))) (app gw132 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce2786 : ∀ c c', Sends [] c c' → RB .A (app win2786 c) (app win2787 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw46 (app iw0 c0))) (app gw49 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce2787 : ∀ c c', Sends [] c c' → RB .A (app win2787 c) (app win2788 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw46 (app iw0 c0))) (app gw0 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce2788 : ∀ c c', Sends [] c c' → RB .A (app win2788 c) (app win2789 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw46 (app iw0 c0))) (app gw111 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce2789 : ∀ c c', Sends [] c c' → RB .A (app win2789 c) (app win2790 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw46 (app iw0 c0))) (app gw68 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce2790 : ∀ c c', Sends [] c c' → RB .A (app win2790 c) (app win2791 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw46 (app iw0 c0))) (app gw15 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce2791 : ∀ c c', Sends [] c c' → RB .A (app win2791 c) (app win2792 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw46 (app iw0 c0))) (app gw126 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce2792 : ∀ c c', Sends [] c c' → RB .A (app win2792 c) (app win2793 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw46 (app iw0 c0))) (app gw77 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce2793 : ∀ c c', Sends [] c c' → RB .A (app win2793 c) (app win2794 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw46 (app iw0 c0))) (app gw24 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce2794 : ∀ c c', Sends [] c c' → RB .A (app win2794 c) (app win2795 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw46 (app iw0 c0))) (app gw135 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce2795 : ∀ c c', Sends [] c c' → RB .A (app win2795 c) (app win2796 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw46 (app iw0 c0))) (app gw54 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce2796 : ∀ c c', Sends [] c c' → RB .A (app win2796 c) (app win2797 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw46 (app iw0 c0))) (app gw5 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce2797 : ∀ c c', Sends [] c c' → RB .A (app win2797 c) (app win2798 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw46 (app iw0 c0))) (app gw116 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce2798 : ∀ c c', Sends [] c c' → RB .A (app win2798 c) (app win2799 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw46 (app iw0 c0))) (app gw63 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce2799 : ∀ c c', Sends [] c c' → RB .A (app win2799 c) (app win2800 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw46 (app iw0 c0))) (app gw11 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce2800 : ∀ c c', Sends [] c c' → RB .A (app win2800 c) (app win2801 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw46 (app iw0 c0))) (app gw122 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce2801 : ∀ c c', Sends [] c c' → RB .A (app win2801 c) (app win2802 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw46 (app iw0 c0))) (app gw73 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce2802 : ∀ c c', Sends [] c c' → RB .A (app win2802 c) (app win2803 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw46 (app iw0 c0))) (app gw20 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce2803 : ∀ c c', Sends [] c c' → RB .A (app win2803 c) (app win2804 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw46 (app iw0 c0))) (app gw131 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce2804 : ∀ c c', Sends [] c c' → RB .A (app win2804 c) (app win2805 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw46 (app iw0 c0))) (app gw57 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce2805 : ∀ c c', Sends [] c c' → RB .A (app win2805 c) (app win2806 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw46 (app iw0 c0))) (app gw8 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce2806 : ∀ c c', Sends [] c c' → RB .A (app win2806 c) (app win2807 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw46 (app iw0 c0))) (app gw119 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce2807 : ∀ c c', Sends [] c c' → RB .A (app win2807 c) (app win933 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw46 (app iw0 c0))) (app gw66 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t41 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce2808 : ∀ c c', Sends [] c c' → RB .A (app win2808 c) (app win2809 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw56 (app iw0 c0))) (app gw13 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce2809 : ∀ c c', Sends [] c c' → RB .A (app win2809 c) (app win2810 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw56 (app iw0 c0))) (app gw124 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce2810 : ∀ c c', Sends [] c c' → RB .A (app win2810 c) (app win2811 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw56 (app iw0 c0))) (app gw75 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce2811 : ∀ c c', Sends [] c c' → RB .A (app win2811 c) (app win2812 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw56 (app iw0 c0))) (app gw22 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce2812 : ∀ c c', Sends [] c c' → RB .A (app win2812 c) (app win2813 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw56 (app iw0 c0))) (app gw133 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce2813 : ∀ c c', Sends [] c c' → RB .A (app win2813 c) (app win2814 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw56 (app iw0 c0))) (app gw50 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce2814 : ∀ c c', Sends [] c c' → RB .A (app win2814 c) (app win2815 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw56 (app iw0 c0))) (app gw1 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce2815 : ∀ c c', Sends [] c c' → RB .A (app win2815 c) (app win2816 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw56 (app iw0 c0))) (app gw112 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce2816 : ∀ c c', Sends [] c c' → RB .A (app win2816 c) (app win2817 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw56 (app iw0 c0))) (app gw69 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce2817 : ∀ c c', Sends [] c c' → RB .A (app win2817 c) (app win2818 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw56 (app iw0 c0))) (app gw16 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce2818 : ∀ c c', Sends [] c c' → RB .A (app win2818 c) (app win2819 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw56 (app iw0 c0))) (app gw127 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce2819 : ∀ c c', Sends [] c c' → RB .A (app win2819 c) (app win2820 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw56 (app iw0 c0))) (app gw78 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce2820 : ∀ c c', Sends [] c c' → RB .A (app win2820 c) (app win2821 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw56 (app iw0 c0))) (app gw25 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce2821 : ∀ c c', Sends [] c c' → RB .A (app win2821 c) (app win2822 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw56 (app iw0 c0))) (app gw136 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce2822 : ∀ c c', Sends [] c c' → RB .A (app win2822 c) (app win2823 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw56 (app iw0 c0))) (app gw52 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce2823 : ∀ c c', Sends [] c c' → RB .A (app win2823 c) (app win2824 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw56 (app iw0 c0))) (app gw3 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce2824 : ∀ c c', Sends [] c c' → RB .A (app win2824 c) (app win2825 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw56 (app iw0 c0))) (app gw114 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce2825 : ∀ c c', Sends [] c c' → RB .A (app win2825 c) (app win2826 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw56 (app iw0 c0))) (app gw61 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce2826 : ∀ c c', Sends [] c c' → RB .A (app win2826 c) (app win2827 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw56 (app iw0 c0))) (app gw9 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce2827 : ∀ c c', Sends [] c c' → RB .A (app win2827 c) (app win2828 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw56 (app iw0 c0))) (app gw120 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce2828 : ∀ c c', Sends [] c c' → RB .A (app win2828 c) (app win2829 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw56 (app iw0 c0))) (app gw71 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce2829 : ∀ c c', Sends [] c c' → RB .A (app win2829 c) (app win2830 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw56 (app iw0 c0))) (app gw18 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce2830 : ∀ c c', Sends [] c c' → RB .A (app win2830 c) (app win2831 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw56 (app iw0 c0))) (app gw129 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce2831 : ∀ c c', Sends [] c c' → RB .A (app win2831 c) (app win2832 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw56 (app iw0 c0))) (app gw55 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce2832 : ∀ c c', Sends [] c c' → RB .A (app win2832 c) (app win2833 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw56 (app iw0 c0))) (app gw6 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce2833 : ∀ c c', Sends [] c c' → RB .A (app win2833 c) (app win2834 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw56 (app iw0 c0))) (app gw117 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce2834 : ∀ c c', Sends [] c c' → RB .A (app win2834 c) (app win2835 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw56 (app iw0 c0))) (app gw67 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce2835 : ∀ c c', Sends [] c c' → RB .A (app win2835 c) (app win2836 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw56 (app iw0 c0))) (app gw14 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce2836 : ∀ c c', Sends [] c c' → RB .A (app win2836 c) (app win2837 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw56 (app iw0 c0))) (app gw125 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce2837 : ∀ c c', Sends [] c c' → RB .A (app win2837 c) (app win2838 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw56 (app iw0 c0))) (app gw76 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce2838 : ∀ c c', Sends [] c c' → RB .A (app win2838 c) (app win2839 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw56 (app iw0 c0))) (app gw23 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce2839 : ∀ c c', Sends [] c c' → RB .A (app win2839 c) (app win2840 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw56 (app iw0 c0))) (app gw134 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce2840 : ∀ c c', Sends [] c c' → RB .A (app win2840 c) (app win2841 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw56 (app iw0 c0))) (app gw51 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce2841 : ∀ c c', Sends [] c c' → RB .A (app win2841 c) (app win2842 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw56 (app iw0 c0))) (app gw2 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce2842 : ∀ c c', Sends [] c c' → RB .A (app win2842 c) (app win2843 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw56 (app iw0 c0))) (app gw113 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce2843 : ∀ c c', Sends [] c c' → RB .A (app win2843 c) (app win2844 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw56 (app iw0 c0))) (app gw70 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce2844 : ∀ c c', Sends [] c c' → RB .A (app win2844 c) (app win2845 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw56 (app iw0 c0))) (app gw17 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce2845 : ∀ c c', Sends [] c c' → RB .A (app win2845 c) (app win2846 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw56 (app iw0 c0))) (app gw128 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce2846 : ∀ c c', Sends [] c c' → RB .A (app win2846 c) (app win2847 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw56 (app iw0 c0))) (app gw79 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce2847 : ∀ c c', Sends [] c c' → RB .A (app win2847 c) (app win2848 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw56 (app iw0 c0))) (app gw26 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce2848 : ∀ c c', Sends [] c c' → RB .A (app win2848 c) (app win2849 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw56 (app iw0 c0))) (app gw137 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce2849 : ∀ c c', Sends [] c c' → RB .A (app win2849 c) (app win2850 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw56 (app iw0 c0))) (app gw53 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t51 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce2850 : ∀ c c', Sends [] c c' → RB .A (app win2850 c) (app win2851 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw47 (app iw0 c0))) (app gw4 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce2851 : ∀ c c', Sends [] c c' → RB .A (app win2851 c) (app win2852 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw47 (app iw0 c0))) (app gw115 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce2852 : ∀ c c', Sends [] c c' → RB .A (app win2852 c) (app win2853 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw47 (app iw0 c0))) (app gw62 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce2853 : ∀ c c', Sends [] c c' → RB .A (app win2853 c) (app win2854 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw47 (app iw0 c0))) (app gw10 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce2854 : ∀ c c', Sends [] c c' → RB .A (app win2854 c) (app win2855 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw47 (app iw0 c0))) (app gw121 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce2855 : ∀ c c', Sends [] c c' → RB .A (app win2855 c) (app win2856 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw47 (app iw0 c0))) (app gw72 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce2856 : ∀ c c', Sends [] c c' → RB .A (app win2856 c) (app win2857 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw47 (app iw0 c0))) (app gw19 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce2857 : ∀ c c', Sends [] c c' → RB .A (app win2857 c) (app win2858 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw47 (app iw0 c0))) (app gw130 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce2858 : ∀ c c', Sends [] c c' → RB .A (app win2858 c) (app win2859 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw47 (app iw0 c0))) (app gw56 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce2859 : ∀ c c', Sends [] c c' → RB .A (app win2859 c) (app win2860 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw47 (app iw0 c0))) (app gw7 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce2860 : ∀ c c', Sends [] c c' → RB .A (app win2860 c) (app win2861 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw47 (app iw0 c0))) (app gw118 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce2861 : ∀ c c', Sends [] c c' → RB .A (app win2861 c) (app win2862 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw47 (app iw0 c0))) (app gw65 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce2862 : ∀ c c', Sends [] c c' → RB .A (app win2862 c) (app win2863 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw47 (app iw0 c0))) (app gw12 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce2863 : ∀ c c', Sends [] c c' → RB .A (app win2863 c) (app win2864 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw47 (app iw0 c0))) (app gw123 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce2864 : ∀ c c', Sends [] c c' → RB .A (app win2864 c) (app win2865 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw47 (app iw0 c0))) (app gw74 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce2865 : ∀ c c', Sends [] c c' → RB .A (app win2865 c) (app win2866 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw47 (app iw0 c0))) (app gw21 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce2866 : ∀ c c', Sends [] c c' → RB .A (app win2866 c) (app win2867 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw47 (app iw0 c0))) (app gw132 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce2867 : ∀ c c', Sends [] c c' → RB .A (app win2867 c) (app win2868 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw47 (app iw0 c0))) (app gw49 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce2868 : ∀ c c', Sends [] c c' → RB .A (app win2868 c) (app win2869 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw47 (app iw0 c0))) (app gw0 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce2869 : ∀ c c', Sends [] c c' → RB .A (app win2869 c) (app win2870 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw47 (app iw0 c0))) (app gw111 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce2870 : ∀ c c', Sends [] c c' → RB .A (app win2870 c) (app win2871 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw47 (app iw0 c0))) (app gw68 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce2871 : ∀ c c', Sends [] c c' → RB .A (app win2871 c) (app win2872 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw47 (app iw0 c0))) (app gw15 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce2872 : ∀ c c', Sends [] c c' → RB .A (app win2872 c) (app win2873 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw47 (app iw0 c0))) (app gw126 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce2873 : ∀ c c', Sends [] c c' → RB .A (app win2873 c) (app win2874 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw47 (app iw0 c0))) (app gw77 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce2874 : ∀ c c', Sends [] c c' → RB .A (app win2874 c) (app win2875 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw47 (app iw0 c0))) (app gw24 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce2875 : ∀ c c', Sends [] c c' → RB .A (app win2875 c) (app win2876 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw47 (app iw0 c0))) (app gw135 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce2876 : ∀ c c', Sends [] c c' → RB .A (app win2876 c) (app win2877 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw47 (app iw0 c0))) (app gw54 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce2877 : ∀ c c', Sends [] c c' → RB .A (app win2877 c) (app win2878 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw47 (app iw0 c0))) (app gw5 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce2878 : ∀ c c', Sends [] c c' → RB .A (app win2878 c) (app win2879 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw47 (app iw0 c0))) (app gw116 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce2879 : ∀ c c', Sends [] c c' → RB .A (app win2879 c) (app win2880 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw47 (app iw0 c0))) (app gw63 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce2880 : ∀ c c', Sends [] c c' → RB .A (app win2880 c) (app win2881 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw47 (app iw0 c0))) (app gw11 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce2881 : ∀ c c', Sends [] c c' → RB .A (app win2881 c) (app win2882 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw47 (app iw0 c0))) (app gw122 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce2882 : ∀ c c', Sends [] c c' → RB .A (app win2882 c) (app win2883 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw47 (app iw0 c0))) (app gw73 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce2883 : ∀ c c', Sends [] c c' → RB .A (app win2883 c) (app win2884 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw47 (app iw0 c0))) (app gw20 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce2884 : ∀ c c', Sends [] c c' → RB .A (app win2884 c) (app win2885 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw47 (app iw0 c0))) (app gw131 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce2885 : ∀ c c', Sends [] c c' → RB .A (app win2885 c) (app win2886 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw47 (app iw0 c0))) (app gw57 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce2886 : ∀ c c', Sends [] c c' → RB .A (app win2886 c) (app win2887 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw47 (app iw0 c0))) (app gw8 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce2887 : ∀ c c', Sends [] c c' → RB .A (app win2887 c) (app win2888 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw47 (app iw0 c0))) (app gw119 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce2888 : ∀ c c', Sends [] c c' → RB .A (app win2888 c) (app win1137 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw47 (app iw0 c0))) (app gw66 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t42 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce2889 : ∀ c c', Sends [] c c' → RB .A (app win2889 c) (app win2890 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw79 (app iw0 c0))) (app gw13 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce2890 : ∀ c c', Sends [] c c' → RB .A (app win2890 c) (app win2891 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw79 (app iw0 c0))) (app gw124 (app tw79 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce2891 : ∀ c c', Sends [] c c' → RB .A (app win2891 c) (app win2892 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw79 (app iw0 c0))) (app gw75 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce2892 : ∀ c c', Sends [] c c' → RB .A (app win2892 c) (app win2893 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw79 (app iw0 c0))) (app gw22 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce2893 : ∀ c c', Sends [] c c' → RB .A (app win2893 c) (app win2894 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw79 (app iw0 c0))) (app gw133 (app tw79 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce2894 : ∀ c c', Sends [] c c' → RB .A (app win2894 c) (app win2895 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw79 (app iw0 c0))) (app gw50 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce2895 : ∀ c c', Sends [] c c' → RB .A (app win2895 c) (app win2896 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw79 (app iw0 c0))) (app gw1 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce2896 : ∀ c c', Sends [] c c' → RB .A (app win2896 c) (app win2897 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw79 (app iw0 c0))) (app gw112 (app tw79 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce2897 : ∀ c c', Sends [] c c' → RB .A (app win2897 c) (app win2898 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw79 (app iw0 c0))) (app gw69 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce2898 : ∀ c c', Sends [] c c' → RB .A (app win2898 c) (app win2899 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw79 (app iw0 c0))) (app gw16 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce2899 : ∀ c c', Sends [] c c' → RB .A (app win2899 c) (app win2900 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw79 (app iw0 c0))) (app gw127 (app tw79 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce2900 : ∀ c c', Sends [] c c' → RB .A (app win2900 c) (app win2901 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw79 (app iw0 c0))) (app gw78 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce2901 : ∀ c c', Sends [] c c' → RB .A (app win2901 c) (app win2902 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw79 (app iw0 c0))) (app gw25 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce2902 : ∀ c c', Sends [] c c' → RB .A (app win2902 c) (app win2903 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw79 (app iw0 c0))) (app gw136 (app tw79 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce2903 : ∀ c c', Sends [] c c' → RB .A (app win2903 c) (app win2904 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw79 (app iw0 c0))) (app gw52 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce2904 : ∀ c c', Sends [] c c' → RB .A (app win2904 c) (app win2905 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw79 (app iw0 c0))) (app gw3 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce2905 : ∀ c c', Sends [] c c' → RB .A (app win2905 c) (app win2906 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw79 (app iw0 c0))) (app gw114 (app tw79 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce2906 : ∀ c c', Sends [] c c' → RB .A (app win2906 c) (app win2907 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw79 (app iw0 c0))) (app gw61 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce2907 : ∀ c c', Sends [] c c' → RB .A (app win2907 c) (app win2908 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw79 (app iw0 c0))) (app gw9 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce2908 : ∀ c c', Sends [] c c' → RB .A (app win2908 c) (app win2909 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw79 (app iw0 c0))) (app gw120 (app tw79 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce2909 : ∀ c c', Sends [] c c' → RB .A (app win2909 c) (app win2910 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw79 (app iw0 c0))) (app gw71 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce2910 : ∀ c c', Sends [] c c' → RB .A (app win2910 c) (app win2911 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw79 (app iw0 c0))) (app gw18 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce2911 : ∀ c c', Sends [] c c' → RB .A (app win2911 c) (app win2912 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw79 (app iw0 c0))) (app gw129 (app tw79 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce2912 : ∀ c c', Sends [] c c' → RB .A (app win2912 c) (app win2913 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw79 (app iw0 c0))) (app gw55 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce2913 : ∀ c c', Sends [] c c' → RB .A (app win2913 c) (app win2914 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw79 (app iw0 c0))) (app gw6 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce2914 : ∀ c c', Sends [] c c' → RB .A (app win2914 c) (app win2915 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw79 (app iw0 c0))) (app gw117 (app tw79 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce2915 : ∀ c c', Sends [] c c' → RB .A (app win2915 c) (app win2916 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw79 (app iw0 c0))) (app gw67 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce2916 : ∀ c c', Sends [] c c' → RB .A (app win2916 c) (app win2917 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw79 (app iw0 c0))) (app gw14 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce2917 : ∀ c c', Sends [] c c' → RB .A (app win2917 c) (app win2918 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw79 (app iw0 c0))) (app gw125 (app tw79 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce2918 : ∀ c c', Sends [] c c' → RB .A (app win2918 c) (app win2919 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw79 (app iw0 c0))) (app gw76 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce2919 : ∀ c c', Sends [] c c' → RB .A (app win2919 c) (app win2920 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw79 (app iw0 c0))) (app gw23 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce2920 : ∀ c c', Sends [] c c' → RB .A (app win2920 c) (app win2921 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw79 (app iw0 c0))) (app gw134 (app tw79 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce2921 : ∀ c c', Sends [] c c' → RB .A (app win2921 c) (app win2922 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw79 (app iw0 c0))) (app gw51 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce2922 : ∀ c c', Sends [] c c' → RB .A (app win2922 c) (app win2923 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw79 (app iw0 c0))) (app gw2 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce2923 : ∀ c c', Sends [] c c' → RB .A (app win2923 c) (app win2924 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw79 (app iw0 c0))) (app gw113 (app tw79 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce2924 : ∀ c c', Sends [] c c' → RB .A (app win2924 c) (app win2925 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw79 (app iw0 c0))) (app gw70 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce2925 : ∀ c c', Sends [] c c' → RB .A (app win2925 c) (app win2926 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw79 (app iw0 c0))) (app gw17 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce2926 : ∀ c c', Sends [] c c' → RB .A (app win2926 c) (app win2927 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw79 (app iw0 c0))) (app gw128 (app tw79 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce2927 : ∀ c c', Sends [] c c' → RB .A (app win2927 c) (app win2928 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw79 (app iw0 c0))) (app gw79 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce2928 : ∀ c c', Sends [] c c' → RB .A (app win2928 c) (app win2929 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw79 (app iw0 c0))) (app gw26 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce2929 : ∀ c c', Sends [] c c' → RB .A (app win2929 c) (app win2930 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw79 (app iw0 c0))) (app gw137 (app tw79 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce2930 : ∀ c c', Sends [] c c' → RB .A (app win2930 c) (app win2931 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw79 (app iw0 c0))) (app gw53 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t74 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce2931 : ∀ c c', Sends [] c c' → RB .A (app win2931 c) (app win2932 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw76 (app iw0 c0))) (app gw4 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce2932 : ∀ c c', Sends [] c c' → RB .A (app win2932 c) (app win2933 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw76 (app iw0 c0))) (app gw115 (app tw76 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce2933 : ∀ c c', Sends [] c c' → RB .A (app win2933 c) (app win2934 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw76 (app iw0 c0))) (app gw62 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce2934 : ∀ c c', Sends [] c c' → RB .A (app win2934 c) (app win2935 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw76 (app iw0 c0))) (app gw10 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce2935 : ∀ c c', Sends [] c c' → RB .A (app win2935 c) (app win2936 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw76 (app iw0 c0))) (app gw121 (app tw76 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce2936 : ∀ c c', Sends [] c c' → RB .A (app win2936 c) (app win2937 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw76 (app iw0 c0))) (app gw72 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce2937 : ∀ c c', Sends [] c c' → RB .A (app win2937 c) (app win2938 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw76 (app iw0 c0))) (app gw19 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce2938 : ∀ c c', Sends [] c c' → RB .A (app win2938 c) (app win2939 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw76 (app iw0 c0))) (app gw130 (app tw76 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce2939 : ∀ c c', Sends [] c c' → RB .A (app win2939 c) (app win2940 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw76 (app iw0 c0))) (app gw56 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce2940 : ∀ c c', Sends [] c c' → RB .A (app win2940 c) (app win2941 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw76 (app iw0 c0))) (app gw7 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce2941 : ∀ c c', Sends [] c c' → RB .A (app win2941 c) (app win2942 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw76 (app iw0 c0))) (app gw118 (app tw76 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce2942 : ∀ c c', Sends [] c c' → RB .A (app win2942 c) (app win2943 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw76 (app iw0 c0))) (app gw65 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce2943 : ∀ c c', Sends [] c c' → RB .A (app win2943 c) (app win2944 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw76 (app iw0 c0))) (app gw12 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce2944 : ∀ c c', Sends [] c c' → RB .A (app win2944 c) (app win2945 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw76 (app iw0 c0))) (app gw123 (app tw76 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce2945 : ∀ c c', Sends [] c c' → RB .A (app win2945 c) (app win2946 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw76 (app iw0 c0))) (app gw74 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce2946 : ∀ c c', Sends [] c c' → RB .A (app win2946 c) (app win2947 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw76 (app iw0 c0))) (app gw21 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce2947 : ∀ c c', Sends [] c c' → RB .A (app win2947 c) (app win2948 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw76 (app iw0 c0))) (app gw132 (app tw76 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce2948 : ∀ c c', Sends [] c c' → RB .A (app win2948 c) (app win2949 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw76 (app iw0 c0))) (app gw49 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce2949 : ∀ c c', Sends [] c c' → RB .A (app win2949 c) (app win2950 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw76 (app iw0 c0))) (app gw0 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce2950 : ∀ c c', Sends [] c c' → RB .A (app win2950 c) (app win2951 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw76 (app iw0 c0))) (app gw111 (app tw76 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce2951 : ∀ c c', Sends [] c c' → RB .A (app win2951 c) (app win2952 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw76 (app iw0 c0))) (app gw68 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce2952 : ∀ c c', Sends [] c c' → RB .A (app win2952 c) (app win2953 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw76 (app iw0 c0))) (app gw15 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce2953 : ∀ c c', Sends [] c c' → RB .A (app win2953 c) (app win2954 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw76 (app iw0 c0))) (app gw126 (app tw76 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce2954 : ∀ c c', Sends [] c c' → RB .A (app win2954 c) (app win2955 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw76 (app iw0 c0))) (app gw77 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce2955 : ∀ c c', Sends [] c c' → RB .A (app win2955 c) (app win2956 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw76 (app iw0 c0))) (app gw24 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce2956 : ∀ c c', Sends [] c c' → RB .A (app win2956 c) (app win2957 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw76 (app iw0 c0))) (app gw135 (app tw76 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce2957 : ∀ c c', Sends [] c c' → RB .A (app win2957 c) (app win2958 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw76 (app iw0 c0))) (app gw54 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce2958 : ∀ c c', Sends [] c c' → RB .A (app win2958 c) (app win2959 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw76 (app iw0 c0))) (app gw5 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce2959 : ∀ c c', Sends [] c c' → RB .A (app win2959 c) (app win2960 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw76 (app iw0 c0))) (app gw116 (app tw76 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce2960 : ∀ c c', Sends [] c c' → RB .A (app win2960 c) (app win2961 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw76 (app iw0 c0))) (app gw63 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce2961 : ∀ c c', Sends [] c c' → RB .A (app win2961 c) (app win2962 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw76 (app iw0 c0))) (app gw11 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce2962 : ∀ c c', Sends [] c c' → RB .A (app win2962 c) (app win2963 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw76 (app iw0 c0))) (app gw122 (app tw76 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce2963 : ∀ c c', Sends [] c c' → RB .A (app win2963 c) (app win2964 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw76 (app iw0 c0))) (app gw73 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce2964 : ∀ c c', Sends [] c c' → RB .A (app win2964 c) (app win2965 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw76 (app iw0 c0))) (app gw20 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce2965 : ∀ c c', Sends [] c c' → RB .A (app win2965 c) (app win2966 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw76 (app iw0 c0))) (app gw131 (app tw76 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce2966 : ∀ c c', Sends [] c c' → RB .A (app win2966 c) (app win2967 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw76 (app iw0 c0))) (app gw57 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce2967 : ∀ c c', Sends [] c c' → RB .A (app win2967 c) (app win2968 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw76 (app iw0 c0))) (app gw8 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce2968 : ∀ c c', Sends [] c c' → RB .A (app win2968 c) (app win2969 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw76 (app iw0 c0))) (app gw119 (app tw76 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce2969 : ∀ c c', Sends [.A, .A, .A, .A, .A, .A, .A, .A] c c' → RB .A (app win2969 c) (app win243 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  have e : c8 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw76 (app iw0 c0))) (app gw66 (app tw65 (app iw0 c8)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t71 _ _) <|
    R_st (i1 _ _) <|
    R_snd h0 fun q hq => R_st (i6 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i7 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i8 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i9 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i12 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i13 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i15 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce2970 : ∀ c c', Sends [] c c' → RB .A (app win2970 c) (app win2971 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw80 (app iw0 c0))) (app gw13 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce2971 : ∀ c c', Sends [] c c' → RB .A (app win2971 c) (app win2972 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw80 (app iw0 c0))) (app gw124 (app tw80 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce2972 : ∀ c c', Sends [] c c' → RB .A (app win2972 c) (app win2973 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw80 (app iw0 c0))) (app gw75 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce2973 : ∀ c c', Sends [] c c' → RB .A (app win2973 c) (app win2974 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw80 (app iw0 c0))) (app gw22 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce2974 : ∀ c c', Sends [] c c' → RB .A (app win2974 c) (app win2975 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw80 (app iw0 c0))) (app gw133 (app tw80 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce2975 : ∀ c c', Sends [] c c' → RB .A (app win2975 c) (app win2976 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw80 (app iw0 c0))) (app gw50 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce2976 : ∀ c c', Sends [] c c' → RB .A (app win2976 c) (app win2977 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw80 (app iw0 c0))) (app gw1 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce2977 : ∀ c c', Sends [] c c' → RB .A (app win2977 c) (app win2978 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw80 (app iw0 c0))) (app gw112 (app tw80 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce2978 : ∀ c c', Sends [] c c' → RB .A (app win2978 c) (app win2979 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw80 (app iw0 c0))) (app gw69 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce2979 : ∀ c c', Sends [] c c' → RB .A (app win2979 c) (app win2980 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw80 (app iw0 c0))) (app gw16 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce2980 : ∀ c c', Sends [] c c' → RB .A (app win2980 c) (app win2981 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw80 (app iw0 c0))) (app gw127 (app tw80 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce2981 : ∀ c c', Sends [] c c' → RB .A (app win2981 c) (app win2982 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw80 (app iw0 c0))) (app gw78 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce2982 : ∀ c c', Sends [] c c' → RB .A (app win2982 c) (app win2983 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw80 (app iw0 c0))) (app gw25 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce2983 : ∀ c c', Sends [] c c' → RB .A (app win2983 c) (app win2984 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw80 (app iw0 c0))) (app gw136 (app tw80 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce2984 : ∀ c c', Sends [] c c' → RB .A (app win2984 c) (app win2985 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw80 (app iw0 c0))) (app gw52 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce2985 : ∀ c c', Sends [] c c' → RB .A (app win2985 c) (app win2986 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw80 (app iw0 c0))) (app gw3 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce2986 : ∀ c c', Sends [] c c' → RB .A (app win2986 c) (app win2987 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw80 (app iw0 c0))) (app gw114 (app tw80 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce2987 : ∀ c c', Sends [] c c' → RB .A (app win2987 c) (app win2988 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw80 (app iw0 c0))) (app gw61 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce2988 : ∀ c c', Sends [] c c' → RB .A (app win2988 c) (app win2989 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw80 (app iw0 c0))) (app gw9 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce2989 : ∀ c c', Sends [] c c' → RB .A (app win2989 c) (app win2990 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw80 (app iw0 c0))) (app gw120 (app tw80 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce2990 : ∀ c c', Sends [] c c' → RB .A (app win2990 c) (app win2991 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw80 (app iw0 c0))) (app gw71 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce2991 : ∀ c c', Sends [] c c' → RB .A (app win2991 c) (app win2992 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw80 (app iw0 c0))) (app gw18 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce2992 : ∀ c c', Sends [] c c' → RB .A (app win2992 c) (app win2993 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw80 (app iw0 c0))) (app gw129 (app tw80 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce2993 : ∀ c c', Sends [] c c' → RB .A (app win2993 c) (app win2994 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw80 (app iw0 c0))) (app gw55 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce2994 : ∀ c c', Sends [] c c' → RB .A (app win2994 c) (app win2995 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw80 (app iw0 c0))) (app gw6 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce2995 : ∀ c c', Sends [] c c' → RB .A (app win2995 c) (app win2996 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw80 (app iw0 c0))) (app gw117 (app tw80 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce2996 : ∀ c c', Sends [] c c' → RB .A (app win2996 c) (app win2997 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw80 (app iw0 c0))) (app gw67 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce2997 : ∀ c c', Sends [] c c' → RB .A (app win2997 c) (app win2998 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw80 (app iw0 c0))) (app gw14 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce2998 : ∀ c c', Sends [] c c' → RB .A (app win2998 c) (app win2999 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw80 (app iw0 c0))) (app gw125 (app tw80 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce2999 : ∀ c c', Sends [] c c' → RB .A (app win2999 c) (app win3000 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw80 (app iw0 c0))) (app gw76 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce3000 : ∀ c c', Sends [] c c' → RB .A (app win3000 c) (app win3001 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw80 (app iw0 c0))) (app gw23 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce3001 : ∀ c c', Sends [] c c' → RB .A (app win3001 c) (app win3002 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw80 (app iw0 c0))) (app gw134 (app tw80 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce3002 : ∀ c c', Sends [] c c' → RB .A (app win3002 c) (app win3003 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw80 (app iw0 c0))) (app gw51 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce3003 : ∀ c c', Sends [] c c' → RB .A (app win3003 c) (app win3004 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw80 (app iw0 c0))) (app gw2 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce3004 : ∀ c c', Sends [] c c' → RB .A (app win3004 c) (app win3005 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw80 (app iw0 c0))) (app gw113 (app tw80 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce3005 : ∀ c c', Sends [] c c' → RB .A (app win3005 c) (app win3006 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw80 (app iw0 c0))) (app gw70 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce3006 : ∀ c c', Sends [] c c' → RB .A (app win3006 c) (app win3007 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw80 (app iw0 c0))) (app gw17 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce3007 : ∀ c c', Sends [] c c' → RB .A (app win3007 c) (app win3008 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw80 (app iw0 c0))) (app gw128 (app tw80 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce3008 : ∀ c c', Sends [] c c' → RB .A (app win3008 c) (app win3009 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw80 (app iw0 c0))) (app gw79 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce3009 : ∀ c c', Sends [] c c' → RB .A (app win3009 c) (app win3010 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw80 (app iw0 c0))) (app gw26 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce3010 : ∀ c c', Sends [] c c' → RB .A (app win3010 c) (app win3011 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw80 (app iw0 c0))) (app gw137 (app tw80 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce3011 : ∀ c c', Sends [] c c' → RB .A (app win3011 c) (app win3012 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw80 (app iw0 c0))) (app gw53 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t75 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce3012 : ∀ c c', Sends [] c c' → RB .A (app win3012 c) (app win3013 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw77 (app iw0 c0))) (app gw4 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce3013 : ∀ c c', Sends [] c c' → RB .A (app win3013 c) (app win3014 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw77 (app iw0 c0))) (app gw115 (app tw77 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce3014 : ∀ c c', Sends [] c c' → RB .A (app win3014 c) (app win3015 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw77 (app iw0 c0))) (app gw62 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce3015 : ∀ c c', Sends [] c c' → RB .A (app win3015 c) (app win3016 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw77 (app iw0 c0))) (app gw10 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce3016 : ∀ c c', Sends [] c c' → RB .A (app win3016 c) (app win3017 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw77 (app iw0 c0))) (app gw121 (app tw77 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce3017 : ∀ c c', Sends [] c c' → RB .A (app win3017 c) (app win3018 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw77 (app iw0 c0))) (app gw72 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce3018 : ∀ c c', Sends [] c c' → RB .A (app win3018 c) (app win3019 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw77 (app iw0 c0))) (app gw19 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce3019 : ∀ c c', Sends [] c c' → RB .A (app win3019 c) (app win3020 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw77 (app iw0 c0))) (app gw130 (app tw77 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce3020 : ∀ c c', Sends [] c c' → RB .A (app win3020 c) (app win3021 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw77 (app iw0 c0))) (app gw56 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce3021 : ∀ c c', Sends [] c c' → RB .A (app win3021 c) (app win3022 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw77 (app iw0 c0))) (app gw7 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce3022 : ∀ c c', Sends [] c c' → RB .A (app win3022 c) (app win3023 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw77 (app iw0 c0))) (app gw118 (app tw77 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce3023 : ∀ c c', Sends [] c c' → RB .A (app win3023 c) (app win3024 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw77 (app iw0 c0))) (app gw65 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce3024 : ∀ c c', Sends [] c c' → RB .A (app win3024 c) (app win3025 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw77 (app iw0 c0))) (app gw12 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce3025 : ∀ c c', Sends [] c c' → RB .A (app win3025 c) (app win3026 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw77 (app iw0 c0))) (app gw123 (app tw77 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce3026 : ∀ c c', Sends [] c c' → RB .A (app win3026 c) (app win3027 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw77 (app iw0 c0))) (app gw74 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce3027 : ∀ c c', Sends [] c c' → RB .A (app win3027 c) (app win3028 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw77 (app iw0 c0))) (app gw21 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce3028 : ∀ c c', Sends [] c c' → RB .A (app win3028 c) (app win3029 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw77 (app iw0 c0))) (app gw132 (app tw77 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce3029 : ∀ c c', Sends [] c c' → RB .A (app win3029 c) (app win3030 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw77 (app iw0 c0))) (app gw49 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce3030 : ∀ c c', Sends [] c c' → RB .A (app win3030 c) (app win3031 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw77 (app iw0 c0))) (app gw0 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce3031 : ∀ c c', Sends [] c c' → RB .A (app win3031 c) (app win3032 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw77 (app iw0 c0))) (app gw111 (app tw77 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce3032 : ∀ c c', Sends [] c c' → RB .A (app win3032 c) (app win3033 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw77 (app iw0 c0))) (app gw68 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce3033 : ∀ c c', Sends [] c c' → RB .A (app win3033 c) (app win3034 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw77 (app iw0 c0))) (app gw15 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce3034 : ∀ c c', Sends [] c c' → RB .A (app win3034 c) (app win3035 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw77 (app iw0 c0))) (app gw126 (app tw77 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce3035 : ∀ c c', Sends [] c c' → RB .A (app win3035 c) (app win3036 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw77 (app iw0 c0))) (app gw77 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce3036 : ∀ c c', Sends [] c c' → RB .A (app win3036 c) (app win3037 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw77 (app iw0 c0))) (app gw24 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce3037 : ∀ c c', Sends [] c c' → RB .A (app win3037 c) (app win3038 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw77 (app iw0 c0))) (app gw135 (app tw77 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce3038 : ∀ c c', Sends [] c c' → RB .A (app win3038 c) (app win3039 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw77 (app iw0 c0))) (app gw54 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce3039 : ∀ c c', Sends [] c c' → RB .A (app win3039 c) (app win3040 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw77 (app iw0 c0))) (app gw5 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce3040 : ∀ c c', Sends [] c c' → RB .A (app win3040 c) (app win3041 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw77 (app iw0 c0))) (app gw116 (app tw77 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce3041 : ∀ c c', Sends [] c c' → RB .A (app win3041 c) (app win3042 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw77 (app iw0 c0))) (app gw63 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce3042 : ∀ c c', Sends [] c c' → RB .A (app win3042 c) (app win3043 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw77 (app iw0 c0))) (app gw11 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce3043 : ∀ c c', Sends [] c c' → RB .A (app win3043 c) (app win3044 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw77 (app iw0 c0))) (app gw122 (app tw77 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce3044 : ∀ c c', Sends [] c c' → RB .A (app win3044 c) (app win3045 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw77 (app iw0 c0))) (app gw73 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce3045 : ∀ c c', Sends [] c c' → RB .A (app win3045 c) (app win3046 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw77 (app iw0 c0))) (app gw20 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce3046 : ∀ c c', Sends [] c c' → RB .A (app win3046 c) (app win3047 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw77 (app iw0 c0))) (app gw131 (app tw77 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce3047 : ∀ c c', Sends [] c c' → RB .A (app win3047 c) (app win3048 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw77 (app iw0 c0))) (app gw57 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce3048 : ∀ c c', Sends [] c c' → RB .A (app win3048 c) (app win3049 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw77 (app iw0 c0))) (app gw8 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce3049 : ∀ c c', Sends [] c c' → RB .A (app win3049 c) (app win3050 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw77 (app iw0 c0))) (app gw119 (app tw77 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce3050 : ∀ c c', Sends [] c c' → RB .A (app win3050 c) (app win648 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw77 (app iw0 c0))) (app gw66 (app tw66 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t72 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce3051 : ∀ c c', Sends [] c c' → RB .A (app win3051 c) (app win3052 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw81 (app iw0 c0))) (app gw13 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce3052 : ∀ c c', Sends [] c c' → RB .A (app win3052 c) (app win3053 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw81 (app iw0 c0))) (app gw124 (app tw81 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce3053 : ∀ c c', Sends [] c c' → RB .A (app win3053 c) (app win3054 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw81 (app iw0 c0))) (app gw75 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce3054 : ∀ c c', Sends [] c c' → RB .A (app win3054 c) (app win3055 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw81 (app iw0 c0))) (app gw22 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce3055 : ∀ c c', Sends [] c c' → RB .A (app win3055 c) (app win3056 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw81 (app iw0 c0))) (app gw133 (app tw81 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce3056 : ∀ c c', Sends [] c c' → RB .A (app win3056 c) (app win3057 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw81 (app iw0 c0))) (app gw50 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce3057 : ∀ c c', Sends [] c c' → RB .A (app win3057 c) (app win3058 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw81 (app iw0 c0))) (app gw1 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce3058 : ∀ c c', Sends [] c c' → RB .A (app win3058 c) (app win3059 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw81 (app iw0 c0))) (app gw112 (app tw81 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce3059 : ∀ c c', Sends [] c c' → RB .A (app win3059 c) (app win3060 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw81 (app iw0 c0))) (app gw69 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce3060 : ∀ c c', Sends [] c c' → RB .A (app win3060 c) (app win3061 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw81 (app iw0 c0))) (app gw16 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce3061 : ∀ c c', Sends [] c c' → RB .A (app win3061 c) (app win3062 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw81 (app iw0 c0))) (app gw127 (app tw81 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce3062 : ∀ c c', Sends [] c c' → RB .A (app win3062 c) (app win3063 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw81 (app iw0 c0))) (app gw78 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce3063 : ∀ c c', Sends [] c c' → RB .A (app win3063 c) (app win3064 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw81 (app iw0 c0))) (app gw25 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce3064 : ∀ c c', Sends [] c c' → RB .A (app win3064 c) (app win3065 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw81 (app iw0 c0))) (app gw136 (app tw81 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce3065 : ∀ c c', Sends [] c c' → RB .A (app win3065 c) (app win3066 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw81 (app iw0 c0))) (app gw52 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce3066 : ∀ c c', Sends [] c c' → RB .A (app win3066 c) (app win3067 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw81 (app iw0 c0))) (app gw3 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce3067 : ∀ c c', Sends [] c c' → RB .A (app win3067 c) (app win3068 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw81 (app iw0 c0))) (app gw114 (app tw81 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce3068 : ∀ c c', Sends [] c c' → RB .A (app win3068 c) (app win3069 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw81 (app iw0 c0))) (app gw61 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce3069 : ∀ c c', Sends [] c c' → RB .A (app win3069 c) (app win3070 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw81 (app iw0 c0))) (app gw9 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce3070 : ∀ c c', Sends [] c c' → RB .A (app win3070 c) (app win3071 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw81 (app iw0 c0))) (app gw120 (app tw81 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce3071 : ∀ c c', Sends [] c c' → RB .A (app win3071 c) (app win3072 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw81 (app iw0 c0))) (app gw71 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce3072 : ∀ c c', Sends [] c c' → RB .A (app win3072 c) (app win3073 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw81 (app iw0 c0))) (app gw18 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce3073 : ∀ c c', Sends [] c c' → RB .A (app win3073 c) (app win3074 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw81 (app iw0 c0))) (app gw129 (app tw81 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce3074 : ∀ c c', Sends [] c c' → RB .A (app win3074 c) (app win3075 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw81 (app iw0 c0))) (app gw55 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce3075 : ∀ c c', Sends [] c c' → RB .A (app win3075 c) (app win3076 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw81 (app iw0 c0))) (app gw6 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce3076 : ∀ c c', Sends [] c c' → RB .A (app win3076 c) (app win3077 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw81 (app iw0 c0))) (app gw117 (app tw81 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce3077 : ∀ c c', Sends [] c c' → RB .A (app win3077 c) (app win3078 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw81 (app iw0 c0))) (app gw67 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce3078 : ∀ c c', Sends [] c c' → RB .A (app win3078 c) (app win3079 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw81 (app iw0 c0))) (app gw14 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce3079 : ∀ c c', Sends [] c c' → RB .A (app win3079 c) (app win3080 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw81 (app iw0 c0))) (app gw125 (app tw81 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce3080 : ∀ c c', Sends [] c c' → RB .A (app win3080 c) (app win3081 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw81 (app iw0 c0))) (app gw76 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce3081 : ∀ c c', Sends [] c c' → RB .A (app win3081 c) (app win3082 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw81 (app iw0 c0))) (app gw23 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce3082 : ∀ c c', Sends [] c c' → RB .A (app win3082 c) (app win3083 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw81 (app iw0 c0))) (app gw134 (app tw81 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce3083 : ∀ c c', Sends [] c c' → RB .A (app win3083 c) (app win3084 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw81 (app iw0 c0))) (app gw51 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce3084 : ∀ c c', Sends [] c c' → RB .A (app win3084 c) (app win3085 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw81 (app iw0 c0))) (app gw2 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce3085 : ∀ c c', Sends [] c c' → RB .A (app win3085 c) (app win3086 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw81 (app iw0 c0))) (app gw113 (app tw81 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce3086 : ∀ c c', Sends [] c c' → RB .A (app win3086 c) (app win3087 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw81 (app iw0 c0))) (app gw70 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce3087 : ∀ c c', Sends [] c c' → RB .A (app win3087 c) (app win3088 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw81 (app iw0 c0))) (app gw17 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce3088 : ∀ c c', Sends [] c c' → RB .A (app win3088 c) (app win3089 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw81 (app iw0 c0))) (app gw128 (app tw81 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce3089 : ∀ c c', Sends [] c c' → RB .A (app win3089 c) (app win3090 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw81 (app iw0 c0))) (app gw79 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce3090 : ∀ c c', Sends [] c c' → RB .A (app win3090 c) (app win3091 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw81 (app iw0 c0))) (app gw26 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce3091 : ∀ c c', Sends [] c c' → RB .A (app win3091 c) (app win3092 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw81 (app iw0 c0))) (app gw137 (app tw81 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce3092 : ∀ c c', Sends [] c c' → RB .A (app win3092 c) (app win3093 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw81 (app iw0 c0))) (app gw53 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t76 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce3093 : ∀ c c', Sends [] c c' → RB .A (app win3093 c) (app win3094 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw78 (app iw0 c0))) (app gw4 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce3094 : ∀ c c', Sends [] c c' → RB .A (app win3094 c) (app win3095 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw78 (app iw0 c0))) (app gw115 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce3095 : ∀ c c', Sends [] c c' → RB .A (app win3095 c) (app win3096 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw78 (app iw0 c0))) (app gw62 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce3096 : ∀ c c', Sends [] c c' → RB .A (app win3096 c) (app win3097 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw78 (app iw0 c0))) (app gw10 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce3097 : ∀ c c', Sends [] c c' → RB .A (app win3097 c) (app win3098 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw78 (app iw0 c0))) (app gw121 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce3098 : ∀ c c', Sends [] c c' → RB .A (app win3098 c) (app win3099 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw78 (app iw0 c0))) (app gw72 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce3099 : ∀ c c', Sends [] c c' → RB .A (app win3099 c) (app win3100 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw78 (app iw0 c0))) (app gw19 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce3100 : ∀ c c', Sends [] c c' → RB .A (app win3100 c) (app win3101 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw78 (app iw0 c0))) (app gw130 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce3101 : ∀ c c', Sends [] c c' → RB .A (app win3101 c) (app win3102 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw78 (app iw0 c0))) (app gw56 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce3102 : ∀ c c', Sends [] c c' → RB .A (app win3102 c) (app win3103 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw78 (app iw0 c0))) (app gw7 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce3103 : ∀ c c', Sends [] c c' → RB .A (app win3103 c) (app win3104 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw78 (app iw0 c0))) (app gw118 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce3104 : ∀ c c', Sends [] c c' → RB .A (app win3104 c) (app win3105 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw78 (app iw0 c0))) (app gw65 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce3105 : ∀ c c', Sends [] c c' → RB .A (app win3105 c) (app win3106 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw78 (app iw0 c0))) (app gw12 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce3106 : ∀ c c', Sends [] c c' → RB .A (app win3106 c) (app win3107 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw78 (app iw0 c0))) (app gw123 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce3107 : ∀ c c', Sends [] c c' → RB .A (app win3107 c) (app win3108 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw78 (app iw0 c0))) (app gw74 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce3108 : ∀ c c', Sends [] c c' → RB .A (app win3108 c) (app win3109 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw78 (app iw0 c0))) (app gw21 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce3109 : ∀ c c', Sends [] c c' → RB .A (app win3109 c) (app win3110 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw78 (app iw0 c0))) (app gw132 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce3110 : ∀ c c', Sends [] c c' → RB .A (app win3110 c) (app win3111 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw78 (app iw0 c0))) (app gw49 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce3111 : ∀ c c', Sends [] c c' → RB .A (app win3111 c) (app win3112 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw78 (app iw0 c0))) (app gw0 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce3112 : ∀ c c', Sends [] c c' → RB .A (app win3112 c) (app win3113 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw78 (app iw0 c0))) (app gw111 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce3113 : ∀ c c', Sends [] c c' → RB .A (app win3113 c) (app win3114 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw78 (app iw0 c0))) (app gw68 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce3114 : ∀ c c', Sends [] c c' → RB .A (app win3114 c) (app win3115 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw78 (app iw0 c0))) (app gw15 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce3115 : ∀ c c', Sends [] c c' → RB .A (app win3115 c) (app win3116 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw78 (app iw0 c0))) (app gw126 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce3116 : ∀ c c', Sends [] c c' → RB .A (app win3116 c) (app win3117 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw78 (app iw0 c0))) (app gw77 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce3117 : ∀ c c', Sends [] c c' → RB .A (app win3117 c) (app win3118 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw78 (app iw0 c0))) (app gw24 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce3118 : ∀ c c', Sends [] c c' → RB .A (app win3118 c) (app win3119 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw78 (app iw0 c0))) (app gw135 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce3119 : ∀ c c', Sends [] c c' → RB .A (app win3119 c) (app win3120 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw78 (app iw0 c0))) (app gw54 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce3120 : ∀ c c', Sends [] c c' → RB .A (app win3120 c) (app win3121 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw78 (app iw0 c0))) (app gw5 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce3121 : ∀ c c', Sends [] c c' → RB .A (app win3121 c) (app win3122 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw78 (app iw0 c0))) (app gw116 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce3122 : ∀ c c', Sends [] c c' → RB .A (app win3122 c) (app win3123 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw78 (app iw0 c0))) (app gw63 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce3123 : ∀ c c', Sends [] c c' → RB .A (app win3123 c) (app win3124 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw78 (app iw0 c0))) (app gw11 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce3124 : ∀ c c', Sends [] c c' → RB .A (app win3124 c) (app win3125 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw78 (app iw0 c0))) (app gw122 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce3125 : ∀ c c', Sends [] c c' → RB .A (app win3125 c) (app win3126 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw78 (app iw0 c0))) (app gw73 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce3126 : ∀ c c', Sends [] c c' → RB .A (app win3126 c) (app win3127 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw78 (app iw0 c0))) (app gw20 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce3127 : ∀ c c', Sends [] c c' → RB .A (app win3127 c) (app win3128 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw78 (app iw0 c0))) (app gw131 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce3128 : ∀ c c', Sends [] c c' → RB .A (app win3128 c) (app win3129 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw78 (app iw0 c0))) (app gw57 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce3129 : ∀ c c', Sends [] c c' → RB .A (app win3129 c) (app win3130 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw78 (app iw0 c0))) (app gw8 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce3130 : ∀ c c', Sends [] c c' → RB .A (app win3130 c) (app win3131 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw78 (app iw0 c0))) (app gw119 (app tw78 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce3131 : ∀ c c', Sends [.A, .A, .A, .A, .A, .A, .A, .A] c c' → RB .A (app win3131 c) (app win162 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  have e : c8 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw78 (app iw0 c0))) (app gw66 (app tw64 (app iw0 c8)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t73 _ _) <|
    R_st (i1 _ _) <|
    R_snd h0 fun q hq => R_st (i6 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i7 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i8 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i9 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i12 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i13 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i15 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t0 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce3132 : ∀ c c', Sends [] c c' → RB .A (app win3132 c) (app win3133 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw82 (app iw0 c0))) (app gw13 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce3133 : ∀ c c', Sends [] c c' → RB .A (app win3133 c) (app win3134 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw82 (app iw0 c0))) (app gw124 (app tw82 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce3134 : ∀ c c', Sends [] c c' → RB .A (app win3134 c) (app win3135 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw82 (app iw0 c0))) (app gw75 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce3135 : ∀ c c', Sends [] c c' → RB .A (app win3135 c) (app win3136 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw82 (app iw0 c0))) (app gw22 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce3136 : ∀ c c', Sends [] c c' → RB .A (app win3136 c) (app win3137 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw82 (app iw0 c0))) (app gw133 (app tw82 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce3137 : ∀ c c', Sends [] c c' → RB .A (app win3137 c) (app win3138 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw82 (app iw0 c0))) (app gw50 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce3138 : ∀ c c', Sends [] c c' → RB .A (app win3138 c) (app win3139 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw82 (app iw0 c0))) (app gw1 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce3139 : ∀ c c', Sends [] c c' → RB .A (app win3139 c) (app win3140 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw82 (app iw0 c0))) (app gw112 (app tw82 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce3140 : ∀ c c', Sends [] c c' → RB .A (app win3140 c) (app win3141 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw82 (app iw0 c0))) (app gw69 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce3141 : ∀ c c', Sends [] c c' → RB .A (app win3141 c) (app win3142 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw82 (app iw0 c0))) (app gw16 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce3142 : ∀ c c', Sends [] c c' → RB .A (app win3142 c) (app win3143 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw82 (app iw0 c0))) (app gw127 (app tw82 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce3143 : ∀ c c', Sends [] c c' → RB .A (app win3143 c) (app win3144 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw82 (app iw0 c0))) (app gw78 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce3144 : ∀ c c', Sends [] c c' → RB .A (app win3144 c) (app win3145 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw82 (app iw0 c0))) (app gw25 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce3145 : ∀ c c', Sends [] c c' → RB .A (app win3145 c) (app win3146 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw82 (app iw0 c0))) (app gw136 (app tw82 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce3146 : ∀ c c', Sends [] c c' → RB .A (app win3146 c) (app win3147 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw82 (app iw0 c0))) (app gw52 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce3147 : ∀ c c', Sends [] c c' → RB .A (app win3147 c) (app win3148 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw82 (app iw0 c0))) (app gw3 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce3148 : ∀ c c', Sends [] c c' → RB .A (app win3148 c) (app win3149 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw82 (app iw0 c0))) (app gw114 (app tw82 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce3149 : ∀ c c', Sends [] c c' → RB .A (app win3149 c) (app win3150 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw82 (app iw0 c0))) (app gw61 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce3150 : ∀ c c', Sends [] c c' → RB .A (app win3150 c) (app win3151 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw82 (app iw0 c0))) (app gw9 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce3151 : ∀ c c', Sends [] c c' → RB .A (app win3151 c) (app win3152 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw82 (app iw0 c0))) (app gw120 (app tw82 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce3152 : ∀ c c', Sends [] c c' → RB .A (app win3152 c) (app win3153 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw82 (app iw0 c0))) (app gw71 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce3153 : ∀ c c', Sends [] c c' → RB .A (app win3153 c) (app win3154 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw82 (app iw0 c0))) (app gw18 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce3154 : ∀ c c', Sends [] c c' → RB .A (app win3154 c) (app win3155 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw82 (app iw0 c0))) (app gw129 (app tw82 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce3155 : ∀ c c', Sends [] c c' → RB .A (app win3155 c) (app win3156 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw82 (app iw0 c0))) (app gw55 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce3156 : ∀ c c', Sends [] c c' → RB .A (app win3156 c) (app win3157 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw82 (app iw0 c0))) (app gw6 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce3157 : ∀ c c', Sends [] c c' → RB .A (app win3157 c) (app win3158 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw82 (app iw0 c0))) (app gw117 (app tw82 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce3158 : ∀ c c', Sends [] c c' → RB .A (app win3158 c) (app win3159 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw82 (app iw0 c0))) (app gw67 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce3159 : ∀ c c', Sends [] c c' → RB .A (app win3159 c) (app win3160 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw82 (app iw0 c0))) (app gw14 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce3160 : ∀ c c', Sends [] c c' → RB .A (app win3160 c) (app win3161 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw82 (app iw0 c0))) (app gw125 (app tw82 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce3161 : ∀ c c', Sends [] c c' → RB .A (app win3161 c) (app win3162 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw82 (app iw0 c0))) (app gw76 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce3162 : ∀ c c', Sends [] c c' → RB .A (app win3162 c) (app win3163 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw82 (app iw0 c0))) (app gw23 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce3163 : ∀ c c', Sends [] c c' → RB .A (app win3163 c) (app win3164 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw82 (app iw0 c0))) (app gw134 (app tw82 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce3164 : ∀ c c', Sends [] c c' → RB .A (app win3164 c) (app win3165 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw82 (app iw0 c0))) (app gw51 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce3165 : ∀ c c', Sends [] c c' → RB .A (app win3165 c) (app win3166 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw82 (app iw0 c0))) (app gw2 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce3166 : ∀ c c', Sends [] c c' → RB .A (app win3166 c) (app win3167 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw82 (app iw0 c0))) (app gw113 (app tw82 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce3167 : ∀ c c', Sends [] c c' → RB .A (app win3167 c) (app win3168 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw82 (app iw0 c0))) (app gw70 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce3168 : ∀ c c', Sends [] c c' → RB .A (app win3168 c) (app win3169 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw82 (app iw0 c0))) (app gw17 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce3169 : ∀ c c', Sends [] c c' → RB .A (app win3169 c) (app win3170 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw82 (app iw0 c0))) (app gw128 (app tw82 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce3170 : ∀ c c', Sends [] c c' → RB .A (app win3170 c) (app win3171 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw82 (app iw0 c0))) (app gw79 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce3171 : ∀ c c', Sends [] c c' → RB .A (app win3171 c) (app win3172 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw82 (app iw0 c0))) (app gw26 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce3172 : ∀ c c', Sends [] c c' → RB .A (app win3172 c) (app win3173 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw82 (app iw0 c0))) (app gw137 (app tw82 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce3173 : ∀ c c', Sends [] c c' → RB .A (app win3173 c) (app win3174 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw82 (app iw0 c0))) (app gw53 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t77 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce3174 : ∀ c c', Sends [] c c' → RB .A (app win3174 c) (app win3175 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw70 (app iw0 c0))) (app gw4 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce3175 : ∀ c c', Sends [] c c' → RB .A (app win3175 c) (app win3176 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw70 (app iw0 c0))) (app gw115 (app tw70 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce3176 : ∀ c c', Sends [] c c' → RB .A (app win3176 c) (app win3177 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw70 (app iw0 c0))) (app gw62 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce3177 : ∀ c c', Sends [] c c' → RB .A (app win3177 c) (app win3178 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw70 (app iw0 c0))) (app gw10 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce3178 : ∀ c c', Sends [] c c' → RB .A (app win3178 c) (app win3179 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw70 (app iw0 c0))) (app gw121 (app tw70 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce3179 : ∀ c c', Sends [] c c' → RB .A (app win3179 c) (app win3180 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw70 (app iw0 c0))) (app gw72 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce3180 : ∀ c c', Sends [] c c' → RB .A (app win3180 c) (app win3181 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw70 (app iw0 c0))) (app gw19 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce3181 : ∀ c c', Sends [] c c' → RB .A (app win3181 c) (app win3182 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw70 (app iw0 c0))) (app gw130 (app tw70 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce3182 : ∀ c c', Sends [] c c' → RB .A (app win3182 c) (app win3183 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw70 (app iw0 c0))) (app gw56 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce3183 : ∀ c c', Sends [] c c' → RB .A (app win3183 c) (app win3184 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw70 (app iw0 c0))) (app gw7 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce3184 : ∀ c c', Sends [] c c' → RB .A (app win3184 c) (app win3185 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw70 (app iw0 c0))) (app gw118 (app tw70 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce3185 : ∀ c c', Sends [] c c' → RB .A (app win3185 c) (app win3186 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw70 (app iw0 c0))) (app gw65 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce3186 : ∀ c c', Sends [] c c' → RB .A (app win3186 c) (app win3187 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw70 (app iw0 c0))) (app gw12 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce3187 : ∀ c c', Sends [] c c' → RB .A (app win3187 c) (app win3188 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw70 (app iw0 c0))) (app gw123 (app tw70 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce3188 : ∀ c c', Sends [] c c' → RB .A (app win3188 c) (app win3189 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw70 (app iw0 c0))) (app gw74 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce3189 : ∀ c c', Sends [] c c' → RB .A (app win3189 c) (app win3190 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw70 (app iw0 c0))) (app gw21 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce3190 : ∀ c c', Sends [] c c' → RB .A (app win3190 c) (app win3191 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw70 (app iw0 c0))) (app gw132 (app tw70 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce3191 : ∀ c c', Sends [] c c' → RB .A (app win3191 c) (app win3192 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw70 (app iw0 c0))) (app gw49 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce3192 : ∀ c c', Sends [] c c' → RB .A (app win3192 c) (app win3193 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw70 (app iw0 c0))) (app gw0 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce3193 : ∀ c c', Sends [] c c' → RB .A (app win3193 c) (app win3194 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw70 (app iw0 c0))) (app gw111 (app tw70 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce3194 : ∀ c c', Sends [] c c' → RB .A (app win3194 c) (app win3195 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw70 (app iw0 c0))) (app gw68 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce3195 : ∀ c c', Sends [] c c' → RB .A (app win3195 c) (app win3196 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw70 (app iw0 c0))) (app gw15 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce3196 : ∀ c c', Sends [] c c' → RB .A (app win3196 c) (app win3197 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw70 (app iw0 c0))) (app gw126 (app tw70 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce3197 : ∀ c c', Sends [] c c' → RB .A (app win3197 c) (app win3198 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw70 (app iw0 c0))) (app gw77 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce3198 : ∀ c c', Sends [] c c' → RB .A (app win3198 c) (app win3199 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw70 (app iw0 c0))) (app gw24 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce3199 : ∀ c c', Sends [] c c' → RB .A (app win3199 c) (app win3200 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw70 (app iw0 c0))) (app gw135 (app tw70 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce3200 : ∀ c c', Sends [] c c' → RB .A (app win3200 c) (app win3201 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw70 (app iw0 c0))) (app gw54 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce3201 : ∀ c c', Sends [] c c' → RB .A (app win3201 c) (app win3202 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw70 (app iw0 c0))) (app gw5 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce3202 : ∀ c c', Sends [] c c' → RB .A (app win3202 c) (app win3203 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw70 (app iw0 c0))) (app gw116 (app tw70 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce3203 : ∀ c c', Sends [] c c' → RB .A (app win3203 c) (app win3204 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw70 (app iw0 c0))) (app gw63 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce3204 : ∀ c c', Sends [] c c' → RB .A (app win3204 c) (app win3205 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw70 (app iw0 c0))) (app gw11 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce3205 : ∀ c c', Sends [] c c' → RB .A (app win3205 c) (app win3206 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw70 (app iw0 c0))) (app gw122 (app tw70 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce3206 : ∀ c c', Sends [] c c' → RB .A (app win3206 c) (app win3207 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw70 (app iw0 c0))) (app gw73 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce3207 : ∀ c c', Sends [] c c' → RB .A (app win3207 c) (app win3208 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw70 (app iw0 c0))) (app gw20 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce3208 : ∀ c c', Sends [] c c' → RB .A (app win3208 c) (app win3209 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw70 (app iw0 c0))) (app gw131 (app tw70 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce3209 : ∀ c c', Sends [] c c' → RB .A (app win3209 c) (app win3210 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw70 (app iw0 c0))) (app gw57 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce3210 : ∀ c c', Sends [] c c' → RB .A (app win3210 c) (app win3211 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw70 (app iw0 c0))) (app gw8 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce3211 : ∀ c c', Sends [] c c' → RB .A (app win3211 c) (app win3212 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw70 (app iw0 c0))) (app gw119 (app tw70 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce3212 : ∀ c c', Sends [] c c' → RB .A (app win3212 c) (app win1137 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw70 (app iw0 c0))) (app gw66 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t65 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce3213 : ∀ c c', Sends [] c c' → RB .A (app win3213 c) (app win3214 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw83 (app iw0 c0))) (app gw13 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce3214 : ∀ c c', Sends [] c c' → RB .A (app win3214 c) (app win3215 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw83 (app iw0 c0))) (app gw124 (app tw83 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce3215 : ∀ c c', Sends [] c c' → RB .A (app win3215 c) (app win3216 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw83 (app iw0 c0))) (app gw75 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce3216 : ∀ c c', Sends [] c c' → RB .A (app win3216 c) (app win3217 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw83 (app iw0 c0))) (app gw22 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce3217 : ∀ c c', Sends [] c c' → RB .A (app win3217 c) (app win3218 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw83 (app iw0 c0))) (app gw133 (app tw83 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce3218 : ∀ c c', Sends [] c c' → RB .A (app win3218 c) (app win3219 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw83 (app iw0 c0))) (app gw50 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce3219 : ∀ c c', Sends [] c c' → RB .A (app win3219 c) (app win3220 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw83 (app iw0 c0))) (app gw1 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce3220 : ∀ c c', Sends [] c c' → RB .A (app win3220 c) (app win3221 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw83 (app iw0 c0))) (app gw112 (app tw83 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce3221 : ∀ c c', Sends [] c c' → RB .A (app win3221 c) (app win3222 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw83 (app iw0 c0))) (app gw69 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce3222 : ∀ c c', Sends [] c c' → RB .A (app win3222 c) (app win3223 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw83 (app iw0 c0))) (app gw16 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce3223 : ∀ c c', Sends [] c c' → RB .A (app win3223 c) (app win3224 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw83 (app iw0 c0))) (app gw127 (app tw83 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce3224 : ∀ c c', Sends [] c c' → RB .A (app win3224 c) (app win3225 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw83 (app iw0 c0))) (app gw78 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce3225 : ∀ c c', Sends [] c c' → RB .A (app win3225 c) (app win3226 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw83 (app iw0 c0))) (app gw25 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce3226 : ∀ c c', Sends [] c c' → RB .A (app win3226 c) (app win3227 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw83 (app iw0 c0))) (app gw136 (app tw83 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce3227 : ∀ c c', Sends [] c c' → RB .A (app win3227 c) (app win3228 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw83 (app iw0 c0))) (app gw52 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce3228 : ∀ c c', Sends [] c c' → RB .A (app win3228 c) (app win3229 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw83 (app iw0 c0))) (app gw3 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce3229 : ∀ c c', Sends [] c c' → RB .A (app win3229 c) (app win3230 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw83 (app iw0 c0))) (app gw114 (app tw83 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce3230 : ∀ c c', Sends [] c c' → RB .A (app win3230 c) (app win3231 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw83 (app iw0 c0))) (app gw61 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce3231 : ∀ c c', Sends [] c c' → RB .A (app win3231 c) (app win3232 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw83 (app iw0 c0))) (app gw9 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce3232 : ∀ c c', Sends [] c c' → RB .A (app win3232 c) (app win3233 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw83 (app iw0 c0))) (app gw120 (app tw83 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce3233 : ∀ c c', Sends [] c c' → RB .A (app win3233 c) (app win3234 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw83 (app iw0 c0))) (app gw71 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce3234 : ∀ c c', Sends [] c c' → RB .A (app win3234 c) (app win3235 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw83 (app iw0 c0))) (app gw18 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce3235 : ∀ c c', Sends [] c c' → RB .A (app win3235 c) (app win3236 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw83 (app iw0 c0))) (app gw129 (app tw83 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce3236 : ∀ c c', Sends [] c c' → RB .A (app win3236 c) (app win3237 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw83 (app iw0 c0))) (app gw55 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce3237 : ∀ c c', Sends [] c c' → RB .A (app win3237 c) (app win3238 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw83 (app iw0 c0))) (app gw6 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce3238 : ∀ c c', Sends [] c c' → RB .A (app win3238 c) (app win3239 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw83 (app iw0 c0))) (app gw117 (app tw83 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce3239 : ∀ c c', Sends [] c c' → RB .A (app win3239 c) (app win3240 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw83 (app iw0 c0))) (app gw67 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce3240 : ∀ c c', Sends [] c c' → RB .A (app win3240 c) (app win3241 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw83 (app iw0 c0))) (app gw14 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce3241 : ∀ c c', Sends [] c c' → RB .A (app win3241 c) (app win3242 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw83 (app iw0 c0))) (app gw125 (app tw83 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce3242 : ∀ c c', Sends [] c c' → RB .A (app win3242 c) (app win3243 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw83 (app iw0 c0))) (app gw76 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce3243 : ∀ c c', Sends [] c c' → RB .A (app win3243 c) (app win3244 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw83 (app iw0 c0))) (app gw23 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce3244 : ∀ c c', Sends [] c c' → RB .A (app win3244 c) (app win3245 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw83 (app iw0 c0))) (app gw134 (app tw83 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce3245 : ∀ c c', Sends [] c c' → RB .A (app win3245 c) (app win3246 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw83 (app iw0 c0))) (app gw51 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce3246 : ∀ c c', Sends [] c c' → RB .A (app win3246 c) (app win3247 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw83 (app iw0 c0))) (app gw2 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce3247 : ∀ c c', Sends [] c c' → RB .A (app win3247 c) (app win3248 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw83 (app iw0 c0))) (app gw113 (app tw83 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce3248 : ∀ c c', Sends [] c c' → RB .A (app win3248 c) (app win3249 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw83 (app iw0 c0))) (app gw70 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce3249 : ∀ c c', Sends [] c c' → RB .A (app win3249 c) (app win3250 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw83 (app iw0 c0))) (app gw17 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce3250 : ∀ c c', Sends [] c c' → RB .A (app win3250 c) (app win3251 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw83 (app iw0 c0))) (app gw128 (app tw83 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce3251 : ∀ c c', Sends [] c c' → RB .A (app win3251 c) (app win3252 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw83 (app iw0 c0))) (app gw79 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce3252 : ∀ c c', Sends [] c c' → RB .A (app win3252 c) (app win3253 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw83 (app iw0 c0))) (app gw26 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce3253 : ∀ c c', Sends [] c c' → RB .A (app win3253 c) (app win3254 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw83 (app iw0 c0))) (app gw137 (app tw83 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce3254 : ∀ c c', Sends [] c c' → RB .A (app win3254 c) (app win3255 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw83 (app iw0 c0))) (app gw53 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t78 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce3255 : ∀ c c', Sends [] c c' → RB .A (app win3255 c) (app win3256 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw71 (app iw0 c0))) (app gw4 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce3256 : ∀ c c', Sends [] c c' → RB .A (app win3256 c) (app win3257 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw71 (app iw0 c0))) (app gw115 (app tw71 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce3257 : ∀ c c', Sends [] c c' → RB .A (app win3257 c) (app win3258 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw71 (app iw0 c0))) (app gw62 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce3258 : ∀ c c', Sends [] c c' → RB .A (app win3258 c) (app win3259 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw71 (app iw0 c0))) (app gw10 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce3259 : ∀ c c', Sends [] c c' → RB .A (app win3259 c) (app win3260 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw71 (app iw0 c0))) (app gw121 (app tw71 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce3260 : ∀ c c', Sends [] c c' → RB .A (app win3260 c) (app win3261 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw71 (app iw0 c0))) (app gw72 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce3261 : ∀ c c', Sends [] c c' → RB .A (app win3261 c) (app win3262 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw71 (app iw0 c0))) (app gw19 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce3262 : ∀ c c', Sends [] c c' → RB .A (app win3262 c) (app win3263 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw71 (app iw0 c0))) (app gw130 (app tw71 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce3263 : ∀ c c', Sends [] c c' → RB .A (app win3263 c) (app win3264 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw71 (app iw0 c0))) (app gw56 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce3264 : ∀ c c', Sends [] c c' → RB .A (app win3264 c) (app win3265 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw71 (app iw0 c0))) (app gw7 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce3265 : ∀ c c', Sends [] c c' → RB .A (app win3265 c) (app win3266 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw71 (app iw0 c0))) (app gw118 (app tw71 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce3266 : ∀ c c', Sends [] c c' → RB .A (app win3266 c) (app win3267 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw71 (app iw0 c0))) (app gw65 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce3267 : ∀ c c', Sends [] c c' → RB .A (app win3267 c) (app win3268 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw71 (app iw0 c0))) (app gw12 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce3268 : ∀ c c', Sends [] c c' → RB .A (app win3268 c) (app win3269 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw71 (app iw0 c0))) (app gw123 (app tw71 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce3269 : ∀ c c', Sends [] c c' → RB .A (app win3269 c) (app win3270 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw71 (app iw0 c0))) (app gw74 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce3270 : ∀ c c', Sends [] c c' → RB .A (app win3270 c) (app win3271 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw71 (app iw0 c0))) (app gw21 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce3271 : ∀ c c', Sends [] c c' → RB .A (app win3271 c) (app win3272 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw71 (app iw0 c0))) (app gw132 (app tw71 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce3272 : ∀ c c', Sends [] c c' → RB .A (app win3272 c) (app win3273 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw71 (app iw0 c0))) (app gw49 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce3273 : ∀ c c', Sends [] c c' → RB .A (app win3273 c) (app win3274 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw71 (app iw0 c0))) (app gw0 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce3274 : ∀ c c', Sends [] c c' → RB .A (app win3274 c) (app win3275 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw71 (app iw0 c0))) (app gw111 (app tw71 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce3275 : ∀ c c', Sends [] c c' → RB .A (app win3275 c) (app win3276 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw71 (app iw0 c0))) (app gw68 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce3276 : ∀ c c', Sends [] c c' → RB .A (app win3276 c) (app win3277 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw71 (app iw0 c0))) (app gw15 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce3277 : ∀ c c', Sends [] c c' → RB .A (app win3277 c) (app win3278 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw71 (app iw0 c0))) (app gw126 (app tw71 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce3278 : ∀ c c', Sends [] c c' → RB .A (app win3278 c) (app win3279 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw71 (app iw0 c0))) (app gw77 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce3279 : ∀ c c', Sends [] c c' → RB .A (app win3279 c) (app win3280 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw71 (app iw0 c0))) (app gw24 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce3280 : ∀ c c', Sends [] c c' → RB .A (app win3280 c) (app win3281 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw71 (app iw0 c0))) (app gw135 (app tw71 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce3281 : ∀ c c', Sends [] c c' → RB .A (app win3281 c) (app win3282 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw71 (app iw0 c0))) (app gw54 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce3282 : ∀ c c', Sends [] c c' → RB .A (app win3282 c) (app win3283 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw71 (app iw0 c0))) (app gw5 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce3283 : ∀ c c', Sends [] c c' → RB .A (app win3283 c) (app win3284 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw71 (app iw0 c0))) (app gw116 (app tw71 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce3284 : ∀ c c', Sends [] c c' → RB .A (app win3284 c) (app win3285 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw71 (app iw0 c0))) (app gw63 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce3285 : ∀ c c', Sends [] c c' → RB .A (app win3285 c) (app win3286 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw71 (app iw0 c0))) (app gw11 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce3286 : ∀ c c', Sends [] c c' → RB .A (app win3286 c) (app win3287 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw71 (app iw0 c0))) (app gw122 (app tw71 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce3287 : ∀ c c', Sends [] c c' → RB .A (app win3287 c) (app win3288 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw71 (app iw0 c0))) (app gw73 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce3288 : ∀ c c', Sends [] c c' → RB .A (app win3288 c) (app win3289 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw71 (app iw0 c0))) (app gw20 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce3289 : ∀ c c', Sends [] c c' → RB .A (app win3289 c) (app win3290 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw71 (app iw0 c0))) (app gw131 (app tw71 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce3290 : ∀ c c', Sends [] c c' → RB .A (app win3290 c) (app win3291 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw71 (app iw0 c0))) (app gw57 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce3291 : ∀ c c', Sends [] c c' → RB .A (app win3291 c) (app win3292 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw71 (app iw0 c0))) (app gw8 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce3292 : ∀ c c', Sends [] c c' → RB .A (app win3292 c) (app win3293 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw71 (app iw0 c0))) (app gw119 (app tw71 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce3293 : ∀ c c', Sends [] c c' → RB .A (app win3293 c) (app win771 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw71 (app iw0 c0))) (app gw66 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t66 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce3294 : ∀ c c', Sends [] c c' → RB .A (app win3294 c) (app win3295 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw84 (app iw0 c0))) (app gw13 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce3295 : ∀ c c', Sends [] c c' → RB .A (app win3295 c) (app win3296 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw84 (app iw0 c0))) (app gw124 (app tw84 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce3296 : ∀ c c', Sends [] c c' → RB .A (app win3296 c) (app win3297 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw84 (app iw0 c0))) (app gw75 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce3297 : ∀ c c', Sends [] c c' → RB .A (app win3297 c) (app win3298 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw84 (app iw0 c0))) (app gw22 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce3298 : ∀ c c', Sends [] c c' → RB .A (app win3298 c) (app win3299 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw84 (app iw0 c0))) (app gw133 (app tw84 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce3299 : ∀ c c', Sends [] c c' → RB .A (app win3299 c) (app win3300 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw84 (app iw0 c0))) (app gw50 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce3300 : ∀ c c', Sends [] c c' → RB .A (app win3300 c) (app win3301 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw84 (app iw0 c0))) (app gw1 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce3301 : ∀ c c', Sends [] c c' → RB .A (app win3301 c) (app win3302 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw84 (app iw0 c0))) (app gw112 (app tw84 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce3302 : ∀ c c', Sends [] c c' → RB .A (app win3302 c) (app win3303 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw84 (app iw0 c0))) (app gw69 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce3303 : ∀ c c', Sends [] c c' → RB .A (app win3303 c) (app win3304 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw84 (app iw0 c0))) (app gw16 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce3304 : ∀ c c', Sends [] c c' → RB .A (app win3304 c) (app win3305 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw84 (app iw0 c0))) (app gw127 (app tw84 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce3305 : ∀ c c', Sends [] c c' → RB .A (app win3305 c) (app win3306 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw84 (app iw0 c0))) (app gw78 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce3306 : ∀ c c', Sends [] c c' → RB .A (app win3306 c) (app win3307 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw84 (app iw0 c0))) (app gw25 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce3307 : ∀ c c', Sends [] c c' → RB .A (app win3307 c) (app win3308 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw84 (app iw0 c0))) (app gw136 (app tw84 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce3308 : ∀ c c', Sends [] c c' → RB .A (app win3308 c) (app win3309 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw84 (app iw0 c0))) (app gw52 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce3309 : ∀ c c', Sends [] c c' → RB .A (app win3309 c) (app win3310 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw84 (app iw0 c0))) (app gw3 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce3310 : ∀ c c', Sends [] c c' → RB .A (app win3310 c) (app win3311 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw84 (app iw0 c0))) (app gw114 (app tw84 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce3311 : ∀ c c', Sends [] c c' → RB .A (app win3311 c) (app win3312 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw84 (app iw0 c0))) (app gw61 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce3312 : ∀ c c', Sends [] c c' → RB .A (app win3312 c) (app win3313 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw84 (app iw0 c0))) (app gw9 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce3313 : ∀ c c', Sends [] c c' → RB .A (app win3313 c) (app win3314 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw84 (app iw0 c0))) (app gw120 (app tw84 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce3314 : ∀ c c', Sends [] c c' → RB .A (app win3314 c) (app win3315 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw84 (app iw0 c0))) (app gw71 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce3315 : ∀ c c', Sends [] c c' → RB .A (app win3315 c) (app win3316 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw84 (app iw0 c0))) (app gw18 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce3316 : ∀ c c', Sends [] c c' → RB .A (app win3316 c) (app win3317 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw84 (app iw0 c0))) (app gw129 (app tw84 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce3317 : ∀ c c', Sends [] c c' → RB .A (app win3317 c) (app win3318 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw84 (app iw0 c0))) (app gw55 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce3318 : ∀ c c', Sends [] c c' → RB .A (app win3318 c) (app win3319 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw84 (app iw0 c0))) (app gw6 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce3319 : ∀ c c', Sends [] c c' → RB .A (app win3319 c) (app win3320 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw84 (app iw0 c0))) (app gw117 (app tw84 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce3320 : ∀ c c', Sends [] c c' → RB .A (app win3320 c) (app win3321 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw84 (app iw0 c0))) (app gw67 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce3321 : ∀ c c', Sends [] c c' → RB .A (app win3321 c) (app win3322 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw84 (app iw0 c0))) (app gw14 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce3322 : ∀ c c', Sends [] c c' → RB .A (app win3322 c) (app win3323 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw84 (app iw0 c0))) (app gw125 (app tw84 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce3323 : ∀ c c', Sends [] c c' → RB .A (app win3323 c) (app win3324 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw84 (app iw0 c0))) (app gw76 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce3324 : ∀ c c', Sends [] c c' → RB .A (app win3324 c) (app win3325 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw84 (app iw0 c0))) (app gw23 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce3325 : ∀ c c', Sends [] c c' → RB .A (app win3325 c) (app win3326 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw84 (app iw0 c0))) (app gw134 (app tw84 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce3326 : ∀ c c', Sends [] c c' → RB .A (app win3326 c) (app win3327 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw84 (app iw0 c0))) (app gw51 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce3327 : ∀ c c', Sends [] c c' → RB .A (app win3327 c) (app win3328 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw84 (app iw0 c0))) (app gw2 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce3328 : ∀ c c', Sends [] c c' → RB .A (app win3328 c) (app win3329 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw84 (app iw0 c0))) (app gw113 (app tw84 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce3329 : ∀ c c', Sends [] c c' → RB .A (app win3329 c) (app win3330 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw84 (app iw0 c0))) (app gw70 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce3330 : ∀ c c', Sends [] c c' → RB .A (app win3330 c) (app win3331 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw84 (app iw0 c0))) (app gw17 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce3331 : ∀ c c', Sends [] c c' → RB .A (app win3331 c) (app win3332 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw84 (app iw0 c0))) (app gw128 (app tw84 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce3332 : ∀ c c', Sends [] c c' → RB .A (app win3332 c) (app win3333 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw84 (app iw0 c0))) (app gw79 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce3333 : ∀ c c', Sends [] c c' → RB .A (app win3333 c) (app win3334 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw84 (app iw0 c0))) (app gw26 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce3334 : ∀ c c', Sends [] c c' → RB .A (app win3334 c) (app win3335 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw84 (app iw0 c0))) (app gw137 (app tw84 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce3335 : ∀ c c', Sends [] c c' → RB .A (app win3335 c) (app win3336 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw84 (app iw0 c0))) (app gw53 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t79 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce3336 : ∀ c c', Sends [] c c' → RB .A (app win3336 c) (app win3337 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw72 (app iw0 c0))) (app gw4 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce3337 : ∀ c c', Sends [] c c' → RB .A (app win3337 c) (app win3338 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw72 (app iw0 c0))) (app gw115 (app tw72 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce3338 : ∀ c c', Sends [] c c' → RB .A (app win3338 c) (app win3339 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw72 (app iw0 c0))) (app gw62 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce3339 : ∀ c c', Sends [] c c' → RB .A (app win3339 c) (app win3340 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw72 (app iw0 c0))) (app gw10 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce3340 : ∀ c c', Sends [] c c' → RB .A (app win3340 c) (app win3341 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw72 (app iw0 c0))) (app gw121 (app tw72 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce3341 : ∀ c c', Sends [] c c' → RB .A (app win3341 c) (app win3342 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw72 (app iw0 c0))) (app gw72 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce3342 : ∀ c c', Sends [] c c' → RB .A (app win3342 c) (app win3343 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw72 (app iw0 c0))) (app gw19 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce3343 : ∀ c c', Sends [] c c' → RB .A (app win3343 c) (app win3344 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw72 (app iw0 c0))) (app gw130 (app tw72 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce3344 : ∀ c c', Sends [] c c' → RB .A (app win3344 c) (app win3345 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw72 (app iw0 c0))) (app gw56 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce3345 : ∀ c c', Sends [] c c' → RB .A (app win3345 c) (app win3346 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw72 (app iw0 c0))) (app gw7 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce3346 : ∀ c c', Sends [] c c' → RB .A (app win3346 c) (app win3347 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw72 (app iw0 c0))) (app gw118 (app tw72 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce3347 : ∀ c c', Sends [] c c' → RB .A (app win3347 c) (app win3348 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw72 (app iw0 c0))) (app gw65 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce3348 : ∀ c c', Sends [] c c' → RB .A (app win3348 c) (app win3349 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw72 (app iw0 c0))) (app gw12 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce3349 : ∀ c c', Sends [] c c' → RB .A (app win3349 c) (app win3350 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw72 (app iw0 c0))) (app gw123 (app tw72 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce3350 : ∀ c c', Sends [] c c' → RB .A (app win3350 c) (app win3351 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw72 (app iw0 c0))) (app gw74 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce3351 : ∀ c c', Sends [] c c' → RB .A (app win3351 c) (app win3352 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw72 (app iw0 c0))) (app gw21 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce3352 : ∀ c c', Sends [] c c' → RB .A (app win3352 c) (app win3353 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw72 (app iw0 c0))) (app gw132 (app tw72 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce3353 : ∀ c c', Sends [] c c' → RB .A (app win3353 c) (app win3354 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw72 (app iw0 c0))) (app gw49 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce3354 : ∀ c c', Sends [] c c' → RB .A (app win3354 c) (app win3355 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw72 (app iw0 c0))) (app gw0 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce3355 : ∀ c c', Sends [] c c' → RB .A (app win3355 c) (app win3356 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw72 (app iw0 c0))) (app gw111 (app tw72 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce3356 : ∀ c c', Sends [] c c' → RB .A (app win3356 c) (app win3357 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw72 (app iw0 c0))) (app gw68 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce3357 : ∀ c c', Sends [] c c' → RB .A (app win3357 c) (app win3358 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw72 (app iw0 c0))) (app gw15 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce3358 : ∀ c c', Sends [] c c' → RB .A (app win3358 c) (app win3359 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw72 (app iw0 c0))) (app gw126 (app tw72 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce3359 : ∀ c c', Sends [] c c' → RB .A (app win3359 c) (app win3360 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw72 (app iw0 c0))) (app gw77 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce3360 : ∀ c c', Sends [] c c' → RB .A (app win3360 c) (app win3361 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw72 (app iw0 c0))) (app gw24 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce3361 : ∀ c c', Sends [] c c' → RB .A (app win3361 c) (app win3362 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw72 (app iw0 c0))) (app gw135 (app tw72 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce3362 : ∀ c c', Sends [] c c' → RB .A (app win3362 c) (app win3363 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw72 (app iw0 c0))) (app gw54 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce3363 : ∀ c c', Sends [] c c' → RB .A (app win3363 c) (app win3364 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw72 (app iw0 c0))) (app gw5 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce3364 : ∀ c c', Sends [] c c' → RB .A (app win3364 c) (app win3365 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw72 (app iw0 c0))) (app gw116 (app tw72 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce3365 : ∀ c c', Sends [] c c' → RB .A (app win3365 c) (app win3366 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw72 (app iw0 c0))) (app gw63 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce3366 : ∀ c c', Sends [] c c' → RB .A (app win3366 c) (app win3367 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw72 (app iw0 c0))) (app gw11 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce3367 : ∀ c c', Sends [] c c' → RB .A (app win3367 c) (app win3368 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw72 (app iw0 c0))) (app gw122 (app tw72 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce3368 : ∀ c c', Sends [] c c' → RB .A (app win3368 c) (app win3369 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw72 (app iw0 c0))) (app gw73 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce3369 : ∀ c c', Sends [] c c' → RB .A (app win3369 c) (app win3370 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw72 (app iw0 c0))) (app gw20 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce3370 : ∀ c c', Sends [] c c' → RB .A (app win3370 c) (app win3371 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw72 (app iw0 c0))) (app gw131 (app tw72 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce3371 : ∀ c c', Sends [] c c' → RB .A (app win3371 c) (app win3372 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw72 (app iw0 c0))) (app gw57 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce3372 : ∀ c c', Sends [] c c' → RB .A (app win3372 c) (app win3373 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw72 (app iw0 c0))) (app gw8 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce3373 : ∀ c c', Sends [] c c' → RB .A (app win3373 c) (app win3374 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw72 (app iw0 c0))) (app gw119 (app tw72 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce3374 : ∀ c c', Sends [.A, .A, .A, .A, .A, .A, .A, .A] c c' → RB .A (app win3374 c) (app win933 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  have e : c8 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw72 (app iw0 c0))) (app gw66 (app tw68 (app iw0 c8)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t67 _ _) <|
    R_st (i1 _ _) <|
    R_snd h0 fun q hq => R_st (i6 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i7 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i8 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i9 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i12 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i13 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i15 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t1 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce3375 : ∀ c c', Sends [] c c' → RB .A (app win3375 c) (app win3376 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw88 (app iw0 c0))) (app gw13 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce3376 : ∀ c c', Sends [] c c' → RB .A (app win3376 c) (app win3377 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw88 (app iw0 c0))) (app gw124 (app tw88 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce3377 : ∀ c c', Sends [] c c' → RB .A (app win3377 c) (app win3378 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw88 (app iw0 c0))) (app gw75 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce3378 : ∀ c c', Sends [] c c' → RB .A (app win3378 c) (app win3379 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw88 (app iw0 c0))) (app gw22 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce3379 : ∀ c c', Sends [] c c' → RB .A (app win3379 c) (app win3380 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw88 (app iw0 c0))) (app gw133 (app tw88 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce3380 : ∀ c c', Sends [] c c' → RB .A (app win3380 c) (app win3381 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw88 (app iw0 c0))) (app gw50 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce3381 : ∀ c c', Sends [] c c' → RB .A (app win3381 c) (app win3382 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw88 (app iw0 c0))) (app gw1 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce3382 : ∀ c c', Sends [] c c' → RB .A (app win3382 c) (app win3383 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw88 (app iw0 c0))) (app gw112 (app tw88 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce3383 : ∀ c c', Sends [] c c' → RB .A (app win3383 c) (app win3384 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw88 (app iw0 c0))) (app gw69 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce3384 : ∀ c c', Sends [] c c' → RB .A (app win3384 c) (app win3385 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw88 (app iw0 c0))) (app gw16 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce3385 : ∀ c c', Sends [] c c' → RB .A (app win3385 c) (app win3386 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw88 (app iw0 c0))) (app gw127 (app tw88 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce3386 : ∀ c c', Sends [] c c' → RB .A (app win3386 c) (app win3387 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw88 (app iw0 c0))) (app gw78 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce3387 : ∀ c c', Sends [] c c' → RB .A (app win3387 c) (app win3388 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw88 (app iw0 c0))) (app gw25 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce3388 : ∀ c c', Sends [] c c' → RB .A (app win3388 c) (app win3389 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw88 (app iw0 c0))) (app gw136 (app tw88 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce3389 : ∀ c c', Sends [] c c' → RB .A (app win3389 c) (app win3390 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw88 (app iw0 c0))) (app gw52 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce3390 : ∀ c c', Sends [] c c' → RB .A (app win3390 c) (app win3391 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw88 (app iw0 c0))) (app gw3 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce3391 : ∀ c c', Sends [] c c' → RB .A (app win3391 c) (app win3392 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw88 (app iw0 c0))) (app gw114 (app tw88 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce3392 : ∀ c c', Sends [] c c' → RB .A (app win3392 c) (app win3393 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw88 (app iw0 c0))) (app gw61 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce3393 : ∀ c c', Sends [] c c' → RB .A (app win3393 c) (app win3394 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw88 (app iw0 c0))) (app gw9 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce3394 : ∀ c c', Sends [] c c' → RB .A (app win3394 c) (app win3395 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw88 (app iw0 c0))) (app gw120 (app tw88 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce3395 : ∀ c c', Sends [] c c' → RB .A (app win3395 c) (app win3396 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw88 (app iw0 c0))) (app gw71 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce3396 : ∀ c c', Sends [] c c' → RB .A (app win3396 c) (app win3397 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw88 (app iw0 c0))) (app gw18 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce3397 : ∀ c c', Sends [] c c' → RB .A (app win3397 c) (app win3398 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw88 (app iw0 c0))) (app gw129 (app tw88 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce3398 : ∀ c c', Sends [] c c' → RB .A (app win3398 c) (app win3399 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw88 (app iw0 c0))) (app gw55 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce3399 : ∀ c c', Sends [] c c' → RB .A (app win3399 c) (app win3400 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw88 (app iw0 c0))) (app gw6 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce3400 : ∀ c c', Sends [] c c' → RB .A (app win3400 c) (app win3401 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw88 (app iw0 c0))) (app gw117 (app tw88 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce3401 : ∀ c c', Sends [] c c' → RB .A (app win3401 c) (app win3402 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw88 (app iw0 c0))) (app gw67 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce3402 : ∀ c c', Sends [] c c' → RB .A (app win3402 c) (app win3403 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw88 (app iw0 c0))) (app gw14 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce3403 : ∀ c c', Sends [] c c' → RB .A (app win3403 c) (app win3404 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw88 (app iw0 c0))) (app gw125 (app tw88 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce3404 : ∀ c c', Sends [] c c' → RB .A (app win3404 c) (app win3405 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw88 (app iw0 c0))) (app gw76 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce3405 : ∀ c c', Sends [] c c' → RB .A (app win3405 c) (app win3406 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw88 (app iw0 c0))) (app gw23 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce3406 : ∀ c c', Sends [] c c' → RB .A (app win3406 c) (app win3407 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw88 (app iw0 c0))) (app gw134 (app tw88 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce3407 : ∀ c c', Sends [] c c' → RB .A (app win3407 c) (app win3408 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw88 (app iw0 c0))) (app gw51 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce3408 : ∀ c c', Sends [] c c' → RB .A (app win3408 c) (app win3409 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw88 (app iw0 c0))) (app gw2 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce3409 : ∀ c c', Sends [] c c' → RB .A (app win3409 c) (app win3410 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw88 (app iw0 c0))) (app gw113 (app tw88 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce3410 : ∀ c c', Sends [] c c' → RB .A (app win3410 c) (app win3411 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw88 (app iw0 c0))) (app gw70 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce3411 : ∀ c c', Sends [] c c' → RB .A (app win3411 c) (app win3412 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw88 (app iw0 c0))) (app gw17 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce3412 : ∀ c c', Sends [] c c' → RB .A (app win3412 c) (app win3413 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw88 (app iw0 c0))) (app gw128 (app tw88 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce3413 : ∀ c c', Sends [] c c' → RB .A (app win3413 c) (app win3414 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw88 (app iw0 c0))) (app gw79 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce3414 : ∀ c c', Sends [] c c' → RB .A (app win3414 c) (app win3415 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw88 (app iw0 c0))) (app gw26 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce3415 : ∀ c c', Sends [] c c' → RB .A (app win3415 c) (app win3416 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw88 (app iw0 c0))) (app gw137 (app tw88 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce3416 : ∀ c c', Sends [] c c' → RB .A (app win3416 c) (app win3417 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw88 (app iw0 c0))) (app gw53 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t80 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce3417 : ∀ c c', Sends [] c c' → RB .A (app win3417 c) (app win3418 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw54 (app iw0 c0))) (app gw4 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce3418 : ∀ c c', Sends [] c c' → RB .A (app win3418 c) (app win3419 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw54 (app iw0 c0))) (app gw115 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce3419 : ∀ c c', Sends [] c c' → RB .A (app win3419 c) (app win3420 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw54 (app iw0 c0))) (app gw62 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce3420 : ∀ c c', Sends [] c c' → RB .A (app win3420 c) (app win3421 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw54 (app iw0 c0))) (app gw10 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce3421 : ∀ c c', Sends [] c c' → RB .A (app win3421 c) (app win3422 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw54 (app iw0 c0))) (app gw121 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce3422 : ∀ c c', Sends [] c c' → RB .A (app win3422 c) (app win3423 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw54 (app iw0 c0))) (app gw72 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce3423 : ∀ c c', Sends [] c c' → RB .A (app win3423 c) (app win3424 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw54 (app iw0 c0))) (app gw19 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce3424 : ∀ c c', Sends [] c c' → RB .A (app win3424 c) (app win3425 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw54 (app iw0 c0))) (app gw130 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce3425 : ∀ c c', Sends [] c c' → RB .A (app win3425 c) (app win3426 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw54 (app iw0 c0))) (app gw56 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce3426 : ∀ c c', Sends [] c c' → RB .A (app win3426 c) (app win3427 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw54 (app iw0 c0))) (app gw7 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce3427 : ∀ c c', Sends [] c c' → RB .A (app win3427 c) (app win3428 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw54 (app iw0 c0))) (app gw118 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce3428 : ∀ c c', Sends [] c c' → RB .A (app win3428 c) (app win3429 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw54 (app iw0 c0))) (app gw65 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce3429 : ∀ c c', Sends [] c c' → RB .A (app win3429 c) (app win3430 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw54 (app iw0 c0))) (app gw12 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce3430 : ∀ c c', Sends [] c c' → RB .A (app win3430 c) (app win3431 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw54 (app iw0 c0))) (app gw123 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce3431 : ∀ c c', Sends [] c c' → RB .A (app win3431 c) (app win3432 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw54 (app iw0 c0))) (app gw74 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce3432 : ∀ c c', Sends [] c c' → RB .A (app win3432 c) (app win3433 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw54 (app iw0 c0))) (app gw21 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce3433 : ∀ c c', Sends [] c c' → RB .A (app win3433 c) (app win3434 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw54 (app iw0 c0))) (app gw132 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce3434 : ∀ c c', Sends [] c c' → RB .A (app win3434 c) (app win3435 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw54 (app iw0 c0))) (app gw49 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce3435 : ∀ c c', Sends [] c c' → RB .A (app win3435 c) (app win3436 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw54 (app iw0 c0))) (app gw0 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce3436 : ∀ c c', Sends [] c c' → RB .A (app win3436 c) (app win3437 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw54 (app iw0 c0))) (app gw111 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce3437 : ∀ c c', Sends [] c c' → RB .A (app win3437 c) (app win3438 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw54 (app iw0 c0))) (app gw68 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce3438 : ∀ c c', Sends [] c c' → RB .A (app win3438 c) (app win3439 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw54 (app iw0 c0))) (app gw15 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce3439 : ∀ c c', Sends [] c c' → RB .A (app win3439 c) (app win3440 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw54 (app iw0 c0))) (app gw126 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce3440 : ∀ c c', Sends [] c c' → RB .A (app win3440 c) (app win3441 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw54 (app iw0 c0))) (app gw77 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce3441 : ∀ c c', Sends [] c c' → RB .A (app win3441 c) (app win3442 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw54 (app iw0 c0))) (app gw24 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce3442 : ∀ c c', Sends [] c c' → RB .A (app win3442 c) (app win3443 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw54 (app iw0 c0))) (app gw135 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce3443 : ∀ c c', Sends [] c c' → RB .A (app win3443 c) (app win3444 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw54 (app iw0 c0))) (app gw54 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce3444 : ∀ c c', Sends [] c c' → RB .A (app win3444 c) (app win3445 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw54 (app iw0 c0))) (app gw5 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce3445 : ∀ c c', Sends [] c c' → RB .A (app win3445 c) (app win3446 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw54 (app iw0 c0))) (app gw116 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce3446 : ∀ c c', Sends [] c c' → RB .A (app win3446 c) (app win3447 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw54 (app iw0 c0))) (app gw63 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce3447 : ∀ c c', Sends [] c c' → RB .A (app win3447 c) (app win3448 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw54 (app iw0 c0))) (app gw11 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce3448 : ∀ c c', Sends [] c c' → RB .A (app win3448 c) (app win3449 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw54 (app iw0 c0))) (app gw122 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce3449 : ∀ c c', Sends [] c c' → RB .A (app win3449 c) (app win3450 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw54 (app iw0 c0))) (app gw73 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce3450 : ∀ c c', Sends [] c c' → RB .A (app win3450 c) (app win3451 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw54 (app iw0 c0))) (app gw20 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce3451 : ∀ c c', Sends [] c c' → RB .A (app win3451 c) (app win3452 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw54 (app iw0 c0))) (app gw131 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce3452 : ∀ c c', Sends [] c c' → RB .A (app win3452 c) (app win3453 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw54 (app iw0 c0))) (app gw57 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce3453 : ∀ c c', Sends [] c c' → RB .A (app win3453 c) (app win3454 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw54 (app iw0 c0))) (app gw8 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce3454 : ∀ c c', Sends [] c c' → RB .A (app win3454 c) (app win3455 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw54 (app iw0 c0))) (app gw119 (app tw54 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce3455 : ∀ c c', Sends [] c c' → RB .A (app win3455 c) (app win3456 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw54 (app iw0 c0))) (app gw66 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t49 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce3456 : ∀ c c', Sends [] c c' → RB .A (app win3456 c) (app win3457 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw45 (app iw0 c0))) (app gw13 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce3457 : ∀ c c', Sends [] c c' → RB .A (app win3457 c) (app win3458 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw45 (app iw0 c0))) (app gw124 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce3458 : ∀ c c', Sends [] c c' → RB .A (app win3458 c) (app win3459 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw45 (app iw0 c0))) (app gw75 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce3459 : ∀ c c', Sends [] c c' → RB .A (app win3459 c) (app win3460 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw45 (app iw0 c0))) (app gw22 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce3460 : ∀ c c', Sends [] c c' → RB .A (app win3460 c) (app win3461 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw45 (app iw0 c0))) (app gw133 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce3461 : ∀ c c', Sends [] c c' → RB .A (app win3461 c) (app win3462 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw45 (app iw0 c0))) (app gw50 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce3462 : ∀ c c', Sends [] c c' → RB .A (app win3462 c) (app win3463 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw45 (app iw0 c0))) (app gw1 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce3463 : ∀ c c', Sends [] c c' → RB .A (app win3463 c) (app win3464 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw45 (app iw0 c0))) (app gw112 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce3464 : ∀ c c', Sends [] c c' → RB .A (app win3464 c) (app win3465 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw45 (app iw0 c0))) (app gw69 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce3465 : ∀ c c', Sends [] c c' → RB .A (app win3465 c) (app win3466 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw45 (app iw0 c0))) (app gw16 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce3466 : ∀ c c', Sends [] c c' → RB .A (app win3466 c) (app win3467 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw45 (app iw0 c0))) (app gw127 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce3467 : ∀ c c', Sends [] c c' → RB .A (app win3467 c) (app win3468 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw45 (app iw0 c0))) (app gw78 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce3468 : ∀ c c', Sends [] c c' → RB .A (app win3468 c) (app win3469 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw45 (app iw0 c0))) (app gw25 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce3469 : ∀ c c', Sends [] c c' → RB .A (app win3469 c) (app win3470 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw45 (app iw0 c0))) (app gw136 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce3470 : ∀ c c', Sends [] c c' → RB .A (app win3470 c) (app win3471 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw45 (app iw0 c0))) (app gw52 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce3471 : ∀ c c', Sends [] c c' → RB .A (app win3471 c) (app win3472 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw45 (app iw0 c0))) (app gw3 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce3472 : ∀ c c', Sends [] c c' → RB .A (app win3472 c) (app win3473 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw45 (app iw0 c0))) (app gw114 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce3473 : ∀ c c', Sends [] c c' → RB .A (app win3473 c) (app win3474 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw45 (app iw0 c0))) (app gw61 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce3474 : ∀ c c', Sends [] c c' → RB .A (app win3474 c) (app win3475 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw45 (app iw0 c0))) (app gw9 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce3475 : ∀ c c', Sends [] c c' → RB .A (app win3475 c) (app win3476 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw45 (app iw0 c0))) (app gw120 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce3476 : ∀ c c', Sends [] c c' → RB .A (app win3476 c) (app win3477 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw45 (app iw0 c0))) (app gw71 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce3477 : ∀ c c', Sends [] c c' → RB .A (app win3477 c) (app win3478 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw45 (app iw0 c0))) (app gw18 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce3478 : ∀ c c', Sends [] c c' → RB .A (app win3478 c) (app win3479 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw45 (app iw0 c0))) (app gw129 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce3479 : ∀ c c', Sends [] c c' → RB .A (app win3479 c) (app win3480 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw45 (app iw0 c0))) (app gw55 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce3480 : ∀ c c', Sends [] c c' → RB .A (app win3480 c) (app win3481 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw45 (app iw0 c0))) (app gw6 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce3481 : ∀ c c', Sends [] c c' → RB .A (app win3481 c) (app win3482 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw45 (app iw0 c0))) (app gw117 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce3482 : ∀ c c', Sends [] c c' → RB .A (app win3482 c) (app win3483 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw45 (app iw0 c0))) (app gw67 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce3483 : ∀ c c', Sends [] c c' → RB .A (app win3483 c) (app win3484 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw45 (app iw0 c0))) (app gw14 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce3484 : ∀ c c', Sends [] c c' → RB .A (app win3484 c) (app win3485 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw45 (app iw0 c0))) (app gw125 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce3485 : ∀ c c', Sends [] c c' → RB .A (app win3485 c) (app win3486 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw45 (app iw0 c0))) (app gw76 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce3486 : ∀ c c', Sends [] c c' → RB .A (app win3486 c) (app win3487 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw45 (app iw0 c0))) (app gw23 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce3487 : ∀ c c', Sends [] c c' → RB .A (app win3487 c) (app win3488 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw45 (app iw0 c0))) (app gw134 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce3488 : ∀ c c', Sends [] c c' → RB .A (app win3488 c) (app win3489 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw45 (app iw0 c0))) (app gw51 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce3489 : ∀ c c', Sends [] c c' → RB .A (app win3489 c) (app win3490 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw45 (app iw0 c0))) (app gw2 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce3490 : ∀ c c', Sends [] c c' → RB .A (app win3490 c) (app win3491 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw45 (app iw0 c0))) (app gw113 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce3491 : ∀ c c', Sends [] c c' → RB .A (app win3491 c) (app win3492 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw45 (app iw0 c0))) (app gw70 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce3492 : ∀ c c', Sends [] c c' → RB .A (app win3492 c) (app win3493 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw45 (app iw0 c0))) (app gw17 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce3493 : ∀ c c', Sends [] c c' → RB .A (app win3493 c) (app win3494 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw45 (app iw0 c0))) (app gw128 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce3494 : ∀ c c', Sends [] c c' → RB .A (app win3494 c) (app win3495 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw45 (app iw0 c0))) (app gw79 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce3495 : ∀ c c', Sends [] c c' → RB .A (app win3495 c) (app win3496 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw45 (app iw0 c0))) (app gw26 (app tw45 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce3496 : ∀ c c', Sends [] c c' → RB .A (app win3496 c) (app win3497 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw45 (app iw0 c0))) (app gw137 (app tw45 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce3497 : ∀ c c', Sends [] c c' → RB .A (app win3497 c) (app win3498 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw45 (app iw0 c0))) (app gw53 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t40 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce3498 : ∀ c c', Sends [] c c' → RB .A (app win3498 c) (app win3499 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw67 (app iw0 c0))) (app gw4 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce3499 : ∀ c c', Sends [] c c' → RB .A (app win3499 c) (app win3500 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw67 (app iw0 c0))) (app gw115 (app tw67 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce3500 : ∀ c c', Sends [] c c' → RB .A (app win3500 c) (app win3501 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw67 (app iw0 c0))) (app gw62 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce3501 : ∀ c c', Sends [] c c' → RB .A (app win3501 c) (app win3502 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw67 (app iw0 c0))) (app gw10 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce3502 : ∀ c c', Sends [] c c' → RB .A (app win3502 c) (app win3503 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw67 (app iw0 c0))) (app gw121 (app tw67 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce3503 : ∀ c c', Sends [] c c' → RB .A (app win3503 c) (app win3504 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw67 (app iw0 c0))) (app gw72 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce3504 : ∀ c c', Sends [] c c' → RB .A (app win3504 c) (app win3505 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw67 (app iw0 c0))) (app gw19 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce3505 : ∀ c c', Sends [] c c' → RB .A (app win3505 c) (app win3506 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw67 (app iw0 c0))) (app gw130 (app tw67 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce3506 : ∀ c c', Sends [] c c' → RB .A (app win3506 c) (app win3507 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw67 (app iw0 c0))) (app gw56 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce3507 : ∀ c c', Sends [] c c' → RB .A (app win3507 c) (app win3508 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw67 (app iw0 c0))) (app gw7 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce3508 : ∀ c c', Sends [] c c' → RB .A (app win3508 c) (app win3509 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw67 (app iw0 c0))) (app gw118 (app tw67 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce3509 : ∀ c c', Sends [] c c' → RB .A (app win3509 c) (app win3510 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw67 (app iw0 c0))) (app gw65 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce3510 : ∀ c c', Sends [] c c' → RB .A (app win3510 c) (app win3511 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw67 (app iw0 c0))) (app gw12 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce3511 : ∀ c c', Sends [] c c' → RB .A (app win3511 c) (app win3512 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw67 (app iw0 c0))) (app gw123 (app tw67 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce3512 : ∀ c c', Sends [] c c' → RB .A (app win3512 c) (app win3513 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw67 (app iw0 c0))) (app gw74 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce3513 : ∀ c c', Sends [] c c' → RB .A (app win3513 c) (app win3514 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw67 (app iw0 c0))) (app gw21 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce3514 : ∀ c c', Sends [] c c' → RB .A (app win3514 c) (app win3515 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw67 (app iw0 c0))) (app gw132 (app tw67 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce3515 : ∀ c c', Sends [] c c' → RB .A (app win3515 c) (app win3516 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw67 (app iw0 c0))) (app gw49 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce3516 : ∀ c c', Sends [] c c' → RB .A (app win3516 c) (app win3517 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw67 (app iw0 c0))) (app gw0 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce3517 : ∀ c c', Sends [] c c' → RB .A (app win3517 c) (app win3518 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw67 (app iw0 c0))) (app gw111 (app tw67 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce3518 : ∀ c c', Sends [] c c' → RB .A (app win3518 c) (app win3519 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw67 (app iw0 c0))) (app gw68 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce3519 : ∀ c c', Sends [] c c' → RB .A (app win3519 c) (app win3520 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw67 (app iw0 c0))) (app gw15 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce3520 : ∀ c c', Sends [] c c' → RB .A (app win3520 c) (app win3521 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw67 (app iw0 c0))) (app gw126 (app tw67 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce3521 : ∀ c c', Sends [] c c' → RB .A (app win3521 c) (app win3522 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw67 (app iw0 c0))) (app gw77 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce3522 : ∀ c c', Sends [] c c' → RB .A (app win3522 c) (app win3523 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw67 (app iw0 c0))) (app gw24 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce3523 : ∀ c c', Sends [] c c' → RB .A (app win3523 c) (app win3524 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw67 (app iw0 c0))) (app gw135 (app tw67 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce3524 : ∀ c c', Sends [] c c' → RB .A (app win3524 c) (app win3525 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw67 (app iw0 c0))) (app gw54 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce3525 : ∀ c c', Sends [] c c' → RB .A (app win3525 c) (app win3526 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw67 (app iw0 c0))) (app gw5 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce3526 : ∀ c c', Sends [] c c' → RB .A (app win3526 c) (app win3527 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw67 (app iw0 c0))) (app gw116 (app tw67 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce3527 : ∀ c c', Sends [] c c' → RB .A (app win3527 c) (app win3528 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw67 (app iw0 c0))) (app gw63 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce3528 : ∀ c c', Sends [] c c' → RB .A (app win3528 c) (app win3529 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw67 (app iw0 c0))) (app gw11 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce3529 : ∀ c c', Sends [] c c' → RB .A (app win3529 c) (app win3530 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw67 (app iw0 c0))) (app gw122 (app tw67 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce3530 : ∀ c c', Sends [] c c' → RB .A (app win3530 c) (app win3531 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw67 (app iw0 c0))) (app gw73 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce3531 : ∀ c c', Sends [] c c' → RB .A (app win3531 c) (app win3532 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw67 (app iw0 c0))) (app gw20 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce3532 : ∀ c c', Sends [] c c' → RB .A (app win3532 c) (app win3533 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw67 (app iw0 c0))) (app gw131 (app tw67 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce3533 : ∀ c c', Sends [] c c' → RB .A (app win3533 c) (app win3534 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw67 (app iw0 c0))) (app gw57 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce3534 : ∀ c c', Sends [] c c' → RB .A (app win3534 c) (app win3535 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw67 (app iw0 c0))) (app gw8 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce3535 : ∀ c c', Sends [] c c' → RB .A (app win3535 c) (app win3536 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw67 (app iw0 c0))) (app gw119 (app tw67 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce3536 : ∀ c c', Sends [.A, .A, .A, .A, .A, .A, .A, .A] c c' → RB .A (app win3536 c) (app win648 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  have e : c8 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw67 (app iw0 c0))) (app gw66 (app tw66 (app iw0 c8)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t62 _ _) <|
    R_st (i1 _ _) <|
    R_snd h0 fun q hq => R_st (i6 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i7 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i8 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i9 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i12 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i13 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i15 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t4 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce3537 : ∀ c c', Sends [] c c' → RB .A (app win3537 c) (app win3538 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw89 (app iw0 c0))) (app gw13 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce3538 : ∀ c c', Sends [] c c' → RB .A (app win3538 c) (app win3539 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw89 (app iw0 c0))) (app gw124 (app tw89 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce3539 : ∀ c c', Sends [] c c' → RB .A (app win3539 c) (app win3540 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw89 (app iw0 c0))) (app gw75 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce3540 : ∀ c c', Sends [] c c' → RB .A (app win3540 c) (app win3541 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw89 (app iw0 c0))) (app gw22 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce3541 : ∀ c c', Sends [] c c' → RB .A (app win3541 c) (app win3542 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw89 (app iw0 c0))) (app gw133 (app tw89 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce3542 : ∀ c c', Sends [] c c' → RB .A (app win3542 c) (app win3543 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw89 (app iw0 c0))) (app gw50 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce3543 : ∀ c c', Sends [] c c' → RB .A (app win3543 c) (app win3544 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw89 (app iw0 c0))) (app gw1 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce3544 : ∀ c c', Sends [] c c' → RB .A (app win3544 c) (app win3545 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw89 (app iw0 c0))) (app gw112 (app tw89 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce3545 : ∀ c c', Sends [] c c' → RB .A (app win3545 c) (app win3546 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw89 (app iw0 c0))) (app gw69 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce3546 : ∀ c c', Sends [] c c' → RB .A (app win3546 c) (app win3547 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw89 (app iw0 c0))) (app gw16 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce3547 : ∀ c c', Sends [] c c' → RB .A (app win3547 c) (app win3548 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw89 (app iw0 c0))) (app gw127 (app tw89 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce3548 : ∀ c c', Sends [] c c' → RB .A (app win3548 c) (app win3549 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw89 (app iw0 c0))) (app gw78 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce3549 : ∀ c c', Sends [] c c' → RB .A (app win3549 c) (app win3550 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw89 (app iw0 c0))) (app gw25 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce3550 : ∀ c c', Sends [] c c' → RB .A (app win3550 c) (app win3551 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw89 (app iw0 c0))) (app gw136 (app tw89 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce3551 : ∀ c c', Sends [] c c' → RB .A (app win3551 c) (app win3552 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw89 (app iw0 c0))) (app gw52 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce3552 : ∀ c c', Sends [] c c' → RB .A (app win3552 c) (app win3553 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw89 (app iw0 c0))) (app gw3 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce3553 : ∀ c c', Sends [] c c' → RB .A (app win3553 c) (app win3554 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw89 (app iw0 c0))) (app gw114 (app tw89 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce3554 : ∀ c c', Sends [] c c' → RB .A (app win3554 c) (app win3555 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw89 (app iw0 c0))) (app gw61 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce3555 : ∀ c c', Sends [] c c' → RB .A (app win3555 c) (app win3556 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw89 (app iw0 c0))) (app gw9 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce3556 : ∀ c c', Sends [] c c' → RB .A (app win3556 c) (app win3557 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw89 (app iw0 c0))) (app gw120 (app tw89 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce3557 : ∀ c c', Sends [] c c' → RB .A (app win3557 c) (app win3558 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw89 (app iw0 c0))) (app gw71 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce3558 : ∀ c c', Sends [] c c' → RB .A (app win3558 c) (app win3559 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw89 (app iw0 c0))) (app gw18 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce3559 : ∀ c c', Sends [] c c' → RB .A (app win3559 c) (app win3560 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw89 (app iw0 c0))) (app gw129 (app tw89 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce3560 : ∀ c c', Sends [] c c' → RB .A (app win3560 c) (app win3561 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw89 (app iw0 c0))) (app gw55 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce3561 : ∀ c c', Sends [] c c' → RB .A (app win3561 c) (app win3562 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw89 (app iw0 c0))) (app gw6 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce3562 : ∀ c c', Sends [] c c' → RB .A (app win3562 c) (app win3563 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw89 (app iw0 c0))) (app gw117 (app tw89 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce3563 : ∀ c c', Sends [] c c' → RB .A (app win3563 c) (app win3564 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw89 (app iw0 c0))) (app gw67 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce3564 : ∀ c c', Sends [] c c' → RB .A (app win3564 c) (app win3565 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw89 (app iw0 c0))) (app gw14 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce3565 : ∀ c c', Sends [] c c' → RB .A (app win3565 c) (app win3566 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw89 (app iw0 c0))) (app gw125 (app tw89 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce3566 : ∀ c c', Sends [] c c' → RB .A (app win3566 c) (app win3567 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw89 (app iw0 c0))) (app gw76 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce3567 : ∀ c c', Sends [] c c' → RB .A (app win3567 c) (app win3568 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw89 (app iw0 c0))) (app gw23 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce3568 : ∀ c c', Sends [] c c' → RB .A (app win3568 c) (app win3569 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw89 (app iw0 c0))) (app gw134 (app tw89 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce3569 : ∀ c c', Sends [] c c' → RB .A (app win3569 c) (app win3570 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw89 (app iw0 c0))) (app gw51 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce3570 : ∀ c c', Sends [] c c' → RB .A (app win3570 c) (app win3571 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw89 (app iw0 c0))) (app gw2 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce3571 : ∀ c c', Sends [] c c' → RB .A (app win3571 c) (app win3572 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw89 (app iw0 c0))) (app gw113 (app tw89 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce3572 : ∀ c c', Sends [] c c' → RB .A (app win3572 c) (app win3573 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw89 (app iw0 c0))) (app gw70 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce3573 : ∀ c c', Sends [] c c' → RB .A (app win3573 c) (app win3574 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw89 (app iw0 c0))) (app gw17 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce3574 : ∀ c c', Sends [] c c' → RB .A (app win3574 c) (app win3575 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw89 (app iw0 c0))) (app gw128 (app tw89 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce3575 : ∀ c c', Sends [] c c' → RB .A (app win3575 c) (app win3576 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw89 (app iw0 c0))) (app gw79 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce3576 : ∀ c c', Sends [] c c' → RB .A (app win3576 c) (app win3577 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw89 (app iw0 c0))) (app gw26 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce3577 : ∀ c c', Sends [] c c' → RB .A (app win3577 c) (app win3578 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw89 (app iw0 c0))) (app gw137 (app tw89 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce3578 : ∀ c c', Sends [] c c' → RB .A (app win3578 c) (app win3579 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw89 (app iw0 c0))) (app gw53 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t81 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce3579 : ∀ c c', Sends [] c c' → RB .A (app win3579 c) (app win3580 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw55 (app iw0 c0))) (app gw4 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce3580 : ∀ c c', Sends [] c c' → RB .A (app win3580 c) (app win3581 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw55 (app iw0 c0))) (app gw115 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce3581 : ∀ c c', Sends [] c c' → RB .A (app win3581 c) (app win3582 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw55 (app iw0 c0))) (app gw62 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce3582 : ∀ c c', Sends [] c c' → RB .A (app win3582 c) (app win3583 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw55 (app iw0 c0))) (app gw10 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce3583 : ∀ c c', Sends [] c c' → RB .A (app win3583 c) (app win3584 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw55 (app iw0 c0))) (app gw121 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce3584 : ∀ c c', Sends [] c c' → RB .A (app win3584 c) (app win3585 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw55 (app iw0 c0))) (app gw72 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce3585 : ∀ c c', Sends [] c c' → RB .A (app win3585 c) (app win3586 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw55 (app iw0 c0))) (app gw19 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce3586 : ∀ c c', Sends [] c c' → RB .A (app win3586 c) (app win3587 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw55 (app iw0 c0))) (app gw130 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce3587 : ∀ c c', Sends [] c c' → RB .A (app win3587 c) (app win3588 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw55 (app iw0 c0))) (app gw56 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce3588 : ∀ c c', Sends [] c c' → RB .A (app win3588 c) (app win3589 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw55 (app iw0 c0))) (app gw7 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce3589 : ∀ c c', Sends [] c c' → RB .A (app win3589 c) (app win3590 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw55 (app iw0 c0))) (app gw118 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce3590 : ∀ c c', Sends [] c c' → RB .A (app win3590 c) (app win3591 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw55 (app iw0 c0))) (app gw65 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce3591 : ∀ c c', Sends [] c c' → RB .A (app win3591 c) (app win3592 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw55 (app iw0 c0))) (app gw12 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce3592 : ∀ c c', Sends [] c c' → RB .A (app win3592 c) (app win3593 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw55 (app iw0 c0))) (app gw123 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce3593 : ∀ c c', Sends [] c c' → RB .A (app win3593 c) (app win3594 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw55 (app iw0 c0))) (app gw74 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce3594 : ∀ c c', Sends [] c c' → RB .A (app win3594 c) (app win3595 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw55 (app iw0 c0))) (app gw21 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce3595 : ∀ c c', Sends [] c c' → RB .A (app win3595 c) (app win3596 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw55 (app iw0 c0))) (app gw132 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce3596 : ∀ c c', Sends [] c c' → RB .A (app win3596 c) (app win3597 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw55 (app iw0 c0))) (app gw49 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce3597 : ∀ c c', Sends [] c c' → RB .A (app win3597 c) (app win3598 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw55 (app iw0 c0))) (app gw0 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce3598 : ∀ c c', Sends [] c c' → RB .A (app win3598 c) (app win3599 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw55 (app iw0 c0))) (app gw111 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce3599 : ∀ c c', Sends [] c c' → RB .A (app win3599 c) (app win3600 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw55 (app iw0 c0))) (app gw68 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce3600 : ∀ c c', Sends [] c c' → RB .A (app win3600 c) (app win3601 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw55 (app iw0 c0))) (app gw15 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce3601 : ∀ c c', Sends [] c c' → RB .A (app win3601 c) (app win3602 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw55 (app iw0 c0))) (app gw126 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce3602 : ∀ c c', Sends [] c c' → RB .A (app win3602 c) (app win3603 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw55 (app iw0 c0))) (app gw77 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce3603 : ∀ c c', Sends [] c c' → RB .A (app win3603 c) (app win3604 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw55 (app iw0 c0))) (app gw24 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce3604 : ∀ c c', Sends [] c c' → RB .A (app win3604 c) (app win3605 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw55 (app iw0 c0))) (app gw135 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce3605 : ∀ c c', Sends [] c c' → RB .A (app win3605 c) (app win3606 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw55 (app iw0 c0))) (app gw54 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce3606 : ∀ c c', Sends [] c c' → RB .A (app win3606 c) (app win3607 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw55 (app iw0 c0))) (app gw5 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce3607 : ∀ c c', Sends [] c c' → RB .A (app win3607 c) (app win3608 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw55 (app iw0 c0))) (app gw116 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce3608 : ∀ c c', Sends [] c c' → RB .A (app win3608 c) (app win3609 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw55 (app iw0 c0))) (app gw63 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce3609 : ∀ c c', Sends [] c c' → RB .A (app win3609 c) (app win3610 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw55 (app iw0 c0))) (app gw11 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce3610 : ∀ c c', Sends [] c c' → RB .A (app win3610 c) (app win3611 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw55 (app iw0 c0))) (app gw122 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce3611 : ∀ c c', Sends [] c c' → RB .A (app win3611 c) (app win3612 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw55 (app iw0 c0))) (app gw73 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce3612 : ∀ c c', Sends [] c c' → RB .A (app win3612 c) (app win3613 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw55 (app iw0 c0))) (app gw20 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce3613 : ∀ c c', Sends [] c c' → RB .A (app win3613 c) (app win3614 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw55 (app iw0 c0))) (app gw131 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce3614 : ∀ c c', Sends [] c c' → RB .A (app win3614 c) (app win3615 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw55 (app iw0 c0))) (app gw57 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce3615 : ∀ c c', Sends [] c c' → RB .A (app win3615 c) (app win3616 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw55 (app iw0 c0))) (app gw8 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce3616 : ∀ c c', Sends [] c c' → RB .A (app win3616 c) (app win3617 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw55 (app iw0 c0))) (app gw119 (app tw55 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce3617 : ∀ c c', Sends [] c c' → RB .A (app win3617 c) (app win3618 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw55 (app iw0 c0))) (app gw66 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t50 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce3618 : ∀ c c', Sends [] c c' → RB .A (app win3618 c) (app win3619 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw46 (app iw0 c0))) (app gw13 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce3619 : ∀ c c', Sends [] c c' → RB .A (app win3619 c) (app win3620 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw46 (app iw0 c0))) (app gw124 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce3620 : ∀ c c', Sends [] c c' → RB .A (app win3620 c) (app win3621 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw46 (app iw0 c0))) (app gw75 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce3621 : ∀ c c', Sends [] c c' → RB .A (app win3621 c) (app win3622 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw46 (app iw0 c0))) (app gw22 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce3622 : ∀ c c', Sends [] c c' → RB .A (app win3622 c) (app win3623 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw46 (app iw0 c0))) (app gw133 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce3623 : ∀ c c', Sends [] c c' → RB .A (app win3623 c) (app win3624 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw46 (app iw0 c0))) (app gw50 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce3624 : ∀ c c', Sends [] c c' → RB .A (app win3624 c) (app win3625 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw46 (app iw0 c0))) (app gw1 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce3625 : ∀ c c', Sends [] c c' → RB .A (app win3625 c) (app win3626 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw46 (app iw0 c0))) (app gw112 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce3626 : ∀ c c', Sends [] c c' → RB .A (app win3626 c) (app win3627 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw46 (app iw0 c0))) (app gw69 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce3627 : ∀ c c', Sends [] c c' → RB .A (app win3627 c) (app win3628 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw46 (app iw0 c0))) (app gw16 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce3628 : ∀ c c', Sends [] c c' → RB .A (app win3628 c) (app win3629 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw46 (app iw0 c0))) (app gw127 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce3629 : ∀ c c', Sends [] c c' → RB .A (app win3629 c) (app win3630 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw46 (app iw0 c0))) (app gw78 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce3630 : ∀ c c', Sends [] c c' → RB .A (app win3630 c) (app win3631 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw46 (app iw0 c0))) (app gw25 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce3631 : ∀ c c', Sends [] c c' → RB .A (app win3631 c) (app win3632 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw46 (app iw0 c0))) (app gw136 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce3632 : ∀ c c', Sends [] c c' → RB .A (app win3632 c) (app win3633 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw46 (app iw0 c0))) (app gw52 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce3633 : ∀ c c', Sends [] c c' → RB .A (app win3633 c) (app win3634 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw46 (app iw0 c0))) (app gw3 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce3634 : ∀ c c', Sends [] c c' → RB .A (app win3634 c) (app win3635 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw46 (app iw0 c0))) (app gw114 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce3635 : ∀ c c', Sends [] c c' → RB .A (app win3635 c) (app win3636 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw46 (app iw0 c0))) (app gw61 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce3636 : ∀ c c', Sends [] c c' → RB .A (app win3636 c) (app win3637 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw46 (app iw0 c0))) (app gw9 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce3637 : ∀ c c', Sends [] c c' → RB .A (app win3637 c) (app win3638 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw46 (app iw0 c0))) (app gw120 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce3638 : ∀ c c', Sends [] c c' → RB .A (app win3638 c) (app win3639 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw46 (app iw0 c0))) (app gw71 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce3639 : ∀ c c', Sends [] c c' → RB .A (app win3639 c) (app win3640 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw46 (app iw0 c0))) (app gw18 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce3640 : ∀ c c', Sends [] c c' → RB .A (app win3640 c) (app win3641 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw46 (app iw0 c0))) (app gw129 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce3641 : ∀ c c', Sends [] c c' → RB .A (app win3641 c) (app win3642 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw46 (app iw0 c0))) (app gw55 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce3642 : ∀ c c', Sends [] c c' → RB .A (app win3642 c) (app win3643 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw46 (app iw0 c0))) (app gw6 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce3643 : ∀ c c', Sends [] c c' → RB .A (app win3643 c) (app win3644 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw46 (app iw0 c0))) (app gw117 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce3644 : ∀ c c', Sends [] c c' → RB .A (app win3644 c) (app win3645 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw46 (app iw0 c0))) (app gw67 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce3645 : ∀ c c', Sends [] c c' → RB .A (app win3645 c) (app win3646 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw46 (app iw0 c0))) (app gw14 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce3646 : ∀ c c', Sends [] c c' → RB .A (app win3646 c) (app win3647 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw46 (app iw0 c0))) (app gw125 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce3647 : ∀ c c', Sends [] c c' → RB .A (app win3647 c) (app win3648 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw46 (app iw0 c0))) (app gw76 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce3648 : ∀ c c', Sends [] c c' → RB .A (app win3648 c) (app win3649 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw46 (app iw0 c0))) (app gw23 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce3649 : ∀ c c', Sends [] c c' → RB .A (app win3649 c) (app win3650 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw46 (app iw0 c0))) (app gw134 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce3650 : ∀ c c', Sends [] c c' → RB .A (app win3650 c) (app win3651 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw46 (app iw0 c0))) (app gw51 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce3651 : ∀ c c', Sends [] c c' → RB .A (app win3651 c) (app win3652 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw46 (app iw0 c0))) (app gw2 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce3652 : ∀ c c', Sends [] c c' → RB .A (app win3652 c) (app win3653 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw46 (app iw0 c0))) (app gw113 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce3653 : ∀ c c', Sends [] c c' → RB .A (app win3653 c) (app win3654 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw46 (app iw0 c0))) (app gw70 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce3654 : ∀ c c', Sends [] c c' → RB .A (app win3654 c) (app win3655 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw46 (app iw0 c0))) (app gw17 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce3655 : ∀ c c', Sends [] c c' → RB .A (app win3655 c) (app win3656 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw46 (app iw0 c0))) (app gw128 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce3656 : ∀ c c', Sends [] c c' → RB .A (app win3656 c) (app win3657 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw46 (app iw0 c0))) (app gw79 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce3657 : ∀ c c', Sends [] c c' → RB .A (app win3657 c) (app win3658 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw46 (app iw0 c0))) (app gw26 (app tw46 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce3658 : ∀ c c', Sends [] c c' → RB .A (app win3658 c) (app win3659 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw46 (app iw0 c0))) (app gw137 (app tw46 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce3659 : ∀ c c', Sends [] c c' → RB .A (app win3659 c) (app win3660 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw46 (app iw0 c0))) (app gw53 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t41 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce3660 : ∀ c c', Sends [] c c' → RB .A (app win3660 c) (app win3661 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw68 (app iw0 c0))) (app gw4 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce3661 : ∀ c c', Sends [] c c' → RB .A (app win3661 c) (app win3662 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw68 (app iw0 c0))) (app gw115 (app tw68 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce3662 : ∀ c c', Sends [] c c' → RB .A (app win3662 c) (app win3663 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw68 (app iw0 c0))) (app gw62 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce3663 : ∀ c c', Sends [] c c' → RB .A (app win3663 c) (app win3664 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw68 (app iw0 c0))) (app gw10 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce3664 : ∀ c c', Sends [] c c' → RB .A (app win3664 c) (app win3665 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw68 (app iw0 c0))) (app gw121 (app tw68 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce3665 : ∀ c c', Sends [] c c' → RB .A (app win3665 c) (app win3666 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw68 (app iw0 c0))) (app gw72 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce3666 : ∀ c c', Sends [] c c' → RB .A (app win3666 c) (app win3667 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw68 (app iw0 c0))) (app gw19 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce3667 : ∀ c c', Sends [] c c' → RB .A (app win3667 c) (app win3668 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw68 (app iw0 c0))) (app gw130 (app tw68 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce3668 : ∀ c c', Sends [] c c' → RB .A (app win3668 c) (app win3669 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw68 (app iw0 c0))) (app gw56 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce3669 : ∀ c c', Sends [] c c' → RB .A (app win3669 c) (app win3670 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw68 (app iw0 c0))) (app gw7 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce3670 : ∀ c c', Sends [] c c' → RB .A (app win3670 c) (app win3671 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw68 (app iw0 c0))) (app gw118 (app tw68 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce3671 : ∀ c c', Sends [] c c' → RB .A (app win3671 c) (app win3672 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw68 (app iw0 c0))) (app gw65 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce3672 : ∀ c c', Sends [] c c' → RB .A (app win3672 c) (app win3673 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw68 (app iw0 c0))) (app gw12 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce3673 : ∀ c c', Sends [] c c' → RB .A (app win3673 c) (app win3674 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw68 (app iw0 c0))) (app gw123 (app tw68 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce3674 : ∀ c c', Sends [] c c' → RB .A (app win3674 c) (app win3675 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw68 (app iw0 c0))) (app gw74 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce3675 : ∀ c c', Sends [] c c' → RB .A (app win3675 c) (app win3676 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw68 (app iw0 c0))) (app gw21 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce3676 : ∀ c c', Sends [] c c' → RB .A (app win3676 c) (app win3677 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw68 (app iw0 c0))) (app gw132 (app tw68 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce3677 : ∀ c c', Sends [] c c' → RB .A (app win3677 c) (app win3678 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw68 (app iw0 c0))) (app gw49 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce3678 : ∀ c c', Sends [] c c' → RB .A (app win3678 c) (app win3679 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw68 (app iw0 c0))) (app gw0 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce3679 : ∀ c c', Sends [] c c' → RB .A (app win3679 c) (app win3680 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw68 (app iw0 c0))) (app gw111 (app tw68 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce3680 : ∀ c c', Sends [] c c' → RB .A (app win3680 c) (app win3681 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw68 (app iw0 c0))) (app gw68 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce3681 : ∀ c c', Sends [] c c' → RB .A (app win3681 c) (app win3682 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw68 (app iw0 c0))) (app gw15 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce3682 : ∀ c c', Sends [] c c' → RB .A (app win3682 c) (app win3683 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw68 (app iw0 c0))) (app gw126 (app tw68 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce3683 : ∀ c c', Sends [] c c' → RB .A (app win3683 c) (app win3684 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw68 (app iw0 c0))) (app gw77 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce3684 : ∀ c c', Sends [] c c' → RB .A (app win3684 c) (app win3685 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw68 (app iw0 c0))) (app gw24 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce3685 : ∀ c c', Sends [] c c' → RB .A (app win3685 c) (app win3686 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw68 (app iw0 c0))) (app gw135 (app tw68 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce3686 : ∀ c c', Sends [] c c' → RB .A (app win3686 c) (app win3687 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw68 (app iw0 c0))) (app gw54 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce3687 : ∀ c c', Sends [] c c' → RB .A (app win3687 c) (app win3688 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw68 (app iw0 c0))) (app gw5 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce3688 : ∀ c c', Sends [] c c' → RB .A (app win3688 c) (app win3689 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw68 (app iw0 c0))) (app gw116 (app tw68 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce3689 : ∀ c c', Sends [] c c' → RB .A (app win3689 c) (app win3690 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw68 (app iw0 c0))) (app gw63 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce3690 : ∀ c c', Sends [] c c' → RB .A (app win3690 c) (app win3691 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw68 (app iw0 c0))) (app gw11 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce3691 : ∀ c c', Sends [] c c' → RB .A (app win3691 c) (app win3692 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw68 (app iw0 c0))) (app gw122 (app tw68 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce3692 : ∀ c c', Sends [] c c' → RB .A (app win3692 c) (app win3693 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw68 (app iw0 c0))) (app gw73 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce3693 : ∀ c c', Sends [] c c' → RB .A (app win3693 c) (app win3694 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw68 (app iw0 c0))) (app gw20 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce3694 : ∀ c c', Sends [] c c' → RB .A (app win3694 c) (app win3695 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw68 (app iw0 c0))) (app gw131 (app tw68 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce3695 : ∀ c c', Sends [] c c' → RB .A (app win3695 c) (app win3696 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw68 (app iw0 c0))) (app gw57 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce3696 : ∀ c c', Sends [] c c' → RB .A (app win3696 c) (app win3697 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw68 (app iw0 c0))) (app gw8 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce3697 : ∀ c c', Sends [] c c' → RB .A (app win3697 c) (app win3698 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw68 (app iw0 c0))) (app gw119 (app tw68 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce3698 : ∀ c c', Sends [.A, .A, .A, .A, .A, .A, .A, .A] c c' → RB .A (app win3698 c) (app win162 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  have e : c8 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw68 (app iw0 c0))) (app gw66 (app tw64 (app iw0 c8)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t63 _ _) <|
    R_st (i1 _ _) <|
    R_snd h0 fun q hq => R_st (i6 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i7 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i8 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i9 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i12 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i13 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i15 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t5 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce3699 : ∀ c c', Sends [] c c' → RB .A (app win3699 c) (app win3700 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw90 (app iw0 c0))) (app gw13 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce3700 : ∀ c c', Sends [] c c' → RB .A (app win3700 c) (app win3701 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw90 (app iw0 c0))) (app gw124 (app tw90 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce3701 : ∀ c c', Sends [] c c' → RB .A (app win3701 c) (app win3702 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw90 (app iw0 c0))) (app gw75 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce3702 : ∀ c c', Sends [] c c' → RB .A (app win3702 c) (app win3703 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw90 (app iw0 c0))) (app gw22 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce3703 : ∀ c c', Sends [] c c' → RB .A (app win3703 c) (app win3704 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw90 (app iw0 c0))) (app gw133 (app tw90 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce3704 : ∀ c c', Sends [] c c' → RB .A (app win3704 c) (app win3705 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw90 (app iw0 c0))) (app gw50 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce3705 : ∀ c c', Sends [] c c' → RB .A (app win3705 c) (app win3706 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw90 (app iw0 c0))) (app gw1 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce3706 : ∀ c c', Sends [] c c' → RB .A (app win3706 c) (app win3707 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw90 (app iw0 c0))) (app gw112 (app tw90 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce3707 : ∀ c c', Sends [] c c' → RB .A (app win3707 c) (app win3708 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw90 (app iw0 c0))) (app gw69 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce3708 : ∀ c c', Sends [] c c' → RB .A (app win3708 c) (app win3709 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw90 (app iw0 c0))) (app gw16 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce3709 : ∀ c c', Sends [] c c' → RB .A (app win3709 c) (app win3710 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw90 (app iw0 c0))) (app gw127 (app tw90 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce3710 : ∀ c c', Sends [] c c' → RB .A (app win3710 c) (app win3711 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw90 (app iw0 c0))) (app gw78 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce3711 : ∀ c c', Sends [] c c' → RB .A (app win3711 c) (app win3712 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw90 (app iw0 c0))) (app gw25 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce3712 : ∀ c c', Sends [] c c' → RB .A (app win3712 c) (app win3713 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw90 (app iw0 c0))) (app gw136 (app tw90 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce3713 : ∀ c c', Sends [] c c' → RB .A (app win3713 c) (app win3714 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw90 (app iw0 c0))) (app gw52 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce3714 : ∀ c c', Sends [] c c' → RB .A (app win3714 c) (app win3715 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw90 (app iw0 c0))) (app gw3 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce3715 : ∀ c c', Sends [] c c' → RB .A (app win3715 c) (app win3716 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw90 (app iw0 c0))) (app gw114 (app tw90 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce3716 : ∀ c c', Sends [] c c' → RB .A (app win3716 c) (app win3717 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw90 (app iw0 c0))) (app gw61 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce3717 : ∀ c c', Sends [] c c' → RB .A (app win3717 c) (app win3718 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw90 (app iw0 c0))) (app gw9 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce3718 : ∀ c c', Sends [] c c' → RB .A (app win3718 c) (app win3719 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw90 (app iw0 c0))) (app gw120 (app tw90 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce3719 : ∀ c c', Sends [] c c' → RB .A (app win3719 c) (app win3720 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw90 (app iw0 c0))) (app gw71 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce3720 : ∀ c c', Sends [] c c' → RB .A (app win3720 c) (app win3721 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw90 (app iw0 c0))) (app gw18 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce3721 : ∀ c c', Sends [] c c' → RB .A (app win3721 c) (app win3722 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw90 (app iw0 c0))) (app gw129 (app tw90 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce3722 : ∀ c c', Sends [] c c' → RB .A (app win3722 c) (app win3723 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw90 (app iw0 c0))) (app gw55 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce3723 : ∀ c c', Sends [] c c' → RB .A (app win3723 c) (app win3724 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw90 (app iw0 c0))) (app gw6 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce3724 : ∀ c c', Sends [] c c' → RB .A (app win3724 c) (app win3725 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw90 (app iw0 c0))) (app gw117 (app tw90 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce3725 : ∀ c c', Sends [] c c' → RB .A (app win3725 c) (app win3726 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw90 (app iw0 c0))) (app gw67 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce3726 : ∀ c c', Sends [] c c' → RB .A (app win3726 c) (app win3727 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw90 (app iw0 c0))) (app gw14 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce3727 : ∀ c c', Sends [] c c' → RB .A (app win3727 c) (app win3728 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw90 (app iw0 c0))) (app gw125 (app tw90 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce3728 : ∀ c c', Sends [] c c' → RB .A (app win3728 c) (app win3729 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw90 (app iw0 c0))) (app gw76 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce3729 : ∀ c c', Sends [] c c' → RB .A (app win3729 c) (app win3730 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw90 (app iw0 c0))) (app gw23 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce3730 : ∀ c c', Sends [] c c' → RB .A (app win3730 c) (app win3731 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw90 (app iw0 c0))) (app gw134 (app tw90 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce3731 : ∀ c c', Sends [] c c' → RB .A (app win3731 c) (app win3732 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw90 (app iw0 c0))) (app gw51 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce3732 : ∀ c c', Sends [] c c' → RB .A (app win3732 c) (app win3733 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw90 (app iw0 c0))) (app gw2 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce3733 : ∀ c c', Sends [] c c' → RB .A (app win3733 c) (app win3734 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw90 (app iw0 c0))) (app gw113 (app tw90 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce3734 : ∀ c c', Sends [] c c' → RB .A (app win3734 c) (app win3735 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw90 (app iw0 c0))) (app gw70 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce3735 : ∀ c c', Sends [] c c' → RB .A (app win3735 c) (app win3736 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw90 (app iw0 c0))) (app gw17 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce3736 : ∀ c c', Sends [] c c' → RB .A (app win3736 c) (app win3737 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw90 (app iw0 c0))) (app gw128 (app tw90 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce3737 : ∀ c c', Sends [] c c' → RB .A (app win3737 c) (app win3738 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw90 (app iw0 c0))) (app gw79 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce3738 : ∀ c c', Sends [] c c' → RB .A (app win3738 c) (app win3739 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw90 (app iw0 c0))) (app gw26 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce3739 : ∀ c c', Sends [] c c' → RB .A (app win3739 c) (app win3740 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw90 (app iw0 c0))) (app gw137 (app tw90 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce3740 : ∀ c c', Sends [] c c' → RB .A (app win3740 c) (app win3741 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw90 (app iw0 c0))) (app gw53 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t82 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce3741 : ∀ c c', Sends [] c c' → RB .A (app win3741 c) (app win3742 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw56 (app iw0 c0))) (app gw4 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce3742 : ∀ c c', Sends [] c c' → RB .A (app win3742 c) (app win3743 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw56 (app iw0 c0))) (app gw115 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce3743 : ∀ c c', Sends [] c c' → RB .A (app win3743 c) (app win3744 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw56 (app iw0 c0))) (app gw62 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce3744 : ∀ c c', Sends [] c c' → RB .A (app win3744 c) (app win3745 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw56 (app iw0 c0))) (app gw10 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce3745 : ∀ c c', Sends [] c c' → RB .A (app win3745 c) (app win3746 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw56 (app iw0 c0))) (app gw121 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce3746 : ∀ c c', Sends [] c c' → RB .A (app win3746 c) (app win3747 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw56 (app iw0 c0))) (app gw72 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce3747 : ∀ c c', Sends [] c c' → RB .A (app win3747 c) (app win3748 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw56 (app iw0 c0))) (app gw19 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce3748 : ∀ c c', Sends [] c c' → RB .A (app win3748 c) (app win3749 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw56 (app iw0 c0))) (app gw130 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce3749 : ∀ c c', Sends [] c c' → RB .A (app win3749 c) (app win3750 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw56 (app iw0 c0))) (app gw56 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce3750 : ∀ c c', Sends [] c c' → RB .A (app win3750 c) (app win3751 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw56 (app iw0 c0))) (app gw7 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce3751 : ∀ c c', Sends [] c c' → RB .A (app win3751 c) (app win3752 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw56 (app iw0 c0))) (app gw118 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce3752 : ∀ c c', Sends [] c c' → RB .A (app win3752 c) (app win3753 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw56 (app iw0 c0))) (app gw65 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce3753 : ∀ c c', Sends [] c c' → RB .A (app win3753 c) (app win3754 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw56 (app iw0 c0))) (app gw12 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce3754 : ∀ c c', Sends [] c c' → RB .A (app win3754 c) (app win3755 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw56 (app iw0 c0))) (app gw123 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce3755 : ∀ c c', Sends [] c c' → RB .A (app win3755 c) (app win3756 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw56 (app iw0 c0))) (app gw74 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce3756 : ∀ c c', Sends [] c c' → RB .A (app win3756 c) (app win3757 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw56 (app iw0 c0))) (app gw21 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce3757 : ∀ c c', Sends [] c c' → RB .A (app win3757 c) (app win3758 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw56 (app iw0 c0))) (app gw132 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce3758 : ∀ c c', Sends [] c c' → RB .A (app win3758 c) (app win3759 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw56 (app iw0 c0))) (app gw49 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce3759 : ∀ c c', Sends [] c c' → RB .A (app win3759 c) (app win3760 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw56 (app iw0 c0))) (app gw0 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce3760 : ∀ c c', Sends [] c c' → RB .A (app win3760 c) (app win3761 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw56 (app iw0 c0))) (app gw111 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce3761 : ∀ c c', Sends [] c c' → RB .A (app win3761 c) (app win3762 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw56 (app iw0 c0))) (app gw68 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce3762 : ∀ c c', Sends [] c c' → RB .A (app win3762 c) (app win3763 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw56 (app iw0 c0))) (app gw15 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce3763 : ∀ c c', Sends [] c c' → RB .A (app win3763 c) (app win3764 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw56 (app iw0 c0))) (app gw126 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce3764 : ∀ c c', Sends [] c c' → RB .A (app win3764 c) (app win3765 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw56 (app iw0 c0))) (app gw77 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce3765 : ∀ c c', Sends [] c c' → RB .A (app win3765 c) (app win3766 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw56 (app iw0 c0))) (app gw24 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce3766 : ∀ c c', Sends [] c c' → RB .A (app win3766 c) (app win3767 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw56 (app iw0 c0))) (app gw135 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce3767 : ∀ c c', Sends [] c c' → RB .A (app win3767 c) (app win3768 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw56 (app iw0 c0))) (app gw54 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce3768 : ∀ c c', Sends [] c c' → RB .A (app win3768 c) (app win3769 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw56 (app iw0 c0))) (app gw5 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce3769 : ∀ c c', Sends [] c c' → RB .A (app win3769 c) (app win3770 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw56 (app iw0 c0))) (app gw116 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce3770 : ∀ c c', Sends [] c c' → RB .A (app win3770 c) (app win3771 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw56 (app iw0 c0))) (app gw63 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce3771 : ∀ c c', Sends [] c c' → RB .A (app win3771 c) (app win3772 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw56 (app iw0 c0))) (app gw11 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce3772 : ∀ c c', Sends [] c c' → RB .A (app win3772 c) (app win3773 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw56 (app iw0 c0))) (app gw122 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce3773 : ∀ c c', Sends [] c c' → RB .A (app win3773 c) (app win3774 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw56 (app iw0 c0))) (app gw73 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce3774 : ∀ c c', Sends [] c c' → RB .A (app win3774 c) (app win3775 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw56 (app iw0 c0))) (app gw20 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce3775 : ∀ c c', Sends [] c c' → RB .A (app win3775 c) (app win3776 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw56 (app iw0 c0))) (app gw131 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce3776 : ∀ c c', Sends [] c c' → RB .A (app win3776 c) (app win3777 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw56 (app iw0 c0))) (app gw57 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce3777 : ∀ c c', Sends [] c c' → RB .A (app win3777 c) (app win3778 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw56 (app iw0 c0))) (app gw8 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce3778 : ∀ c c', Sends [] c c' → RB .A (app win3778 c) (app win3779 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw56 (app iw0 c0))) (app gw119 (app tw56 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce3779 : ∀ c c', Sends [] c c' → RB .A (app win3779 c) (app win3780 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw56 (app iw0 c0))) (app gw66 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t51 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce3780 : ∀ c c', Sends [] c c' → RB .A (app win3780 c) (app win3781 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw47 (app iw0 c0))) (app gw13 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce3781 : ∀ c c', Sends [] c c' → RB .A (app win3781 c) (app win3782 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw47 (app iw0 c0))) (app gw124 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce3782 : ∀ c c', Sends [] c c' → RB .A (app win3782 c) (app win3783 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw47 (app iw0 c0))) (app gw75 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce3783 : ∀ c c', Sends [] c c' → RB .A (app win3783 c) (app win3784 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw47 (app iw0 c0))) (app gw22 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce3784 : ∀ c c', Sends [] c c' → RB .A (app win3784 c) (app win3785 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw47 (app iw0 c0))) (app gw133 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce3785 : ∀ c c', Sends [] c c' → RB .A (app win3785 c) (app win3786 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw47 (app iw0 c0))) (app gw50 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce3786 : ∀ c c', Sends [] c c' → RB .A (app win3786 c) (app win3787 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw47 (app iw0 c0))) (app gw1 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce3787 : ∀ c c', Sends [] c c' → RB .A (app win3787 c) (app win3788 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw47 (app iw0 c0))) (app gw112 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce3788 : ∀ c c', Sends [] c c' → RB .A (app win3788 c) (app win3789 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw47 (app iw0 c0))) (app gw69 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce3789 : ∀ c c', Sends [] c c' → RB .A (app win3789 c) (app win3790 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw47 (app iw0 c0))) (app gw16 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce3790 : ∀ c c', Sends [] c c' → RB .A (app win3790 c) (app win3791 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw47 (app iw0 c0))) (app gw127 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce3791 : ∀ c c', Sends [] c c' → RB .A (app win3791 c) (app win3792 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw47 (app iw0 c0))) (app gw78 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce3792 : ∀ c c', Sends [] c c' → RB .A (app win3792 c) (app win3793 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw47 (app iw0 c0))) (app gw25 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce3793 : ∀ c c', Sends [] c c' → RB .A (app win3793 c) (app win3794 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw47 (app iw0 c0))) (app gw136 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce3794 : ∀ c c', Sends [] c c' → RB .A (app win3794 c) (app win3795 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw47 (app iw0 c0))) (app gw52 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce3795 : ∀ c c', Sends [] c c' → RB .A (app win3795 c) (app win3796 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw47 (app iw0 c0))) (app gw3 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce3796 : ∀ c c', Sends [] c c' → RB .A (app win3796 c) (app win3797 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw47 (app iw0 c0))) (app gw114 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce3797 : ∀ c c', Sends [] c c' → RB .A (app win3797 c) (app win3798 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw47 (app iw0 c0))) (app gw61 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce3798 : ∀ c c', Sends [] c c' → RB .A (app win3798 c) (app win3799 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw47 (app iw0 c0))) (app gw9 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce3799 : ∀ c c', Sends [] c c' → RB .A (app win3799 c) (app win3800 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw47 (app iw0 c0))) (app gw120 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce3800 : ∀ c c', Sends [] c c' → RB .A (app win3800 c) (app win3801 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw47 (app iw0 c0))) (app gw71 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce3801 : ∀ c c', Sends [] c c' → RB .A (app win3801 c) (app win3802 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw47 (app iw0 c0))) (app gw18 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce3802 : ∀ c c', Sends [] c c' → RB .A (app win3802 c) (app win3803 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw47 (app iw0 c0))) (app gw129 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce3803 : ∀ c c', Sends [] c c' → RB .A (app win3803 c) (app win3804 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw47 (app iw0 c0))) (app gw55 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce3804 : ∀ c c', Sends [] c c' → RB .A (app win3804 c) (app win3805 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw47 (app iw0 c0))) (app gw6 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce3805 : ∀ c c', Sends [] c c' → RB .A (app win3805 c) (app win3806 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw47 (app iw0 c0))) (app gw117 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce3806 : ∀ c c', Sends [] c c' → RB .A (app win3806 c) (app win3807 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw47 (app iw0 c0))) (app gw67 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce3807 : ∀ c c', Sends [] c c' → RB .A (app win3807 c) (app win3808 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw47 (app iw0 c0))) (app gw14 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce3808 : ∀ c c', Sends [] c c' → RB .A (app win3808 c) (app win3809 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw47 (app iw0 c0))) (app gw125 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce3809 : ∀ c c', Sends [] c c' → RB .A (app win3809 c) (app win3810 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw47 (app iw0 c0))) (app gw76 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce3810 : ∀ c c', Sends [] c c' → RB .A (app win3810 c) (app win3811 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw47 (app iw0 c0))) (app gw23 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce3811 : ∀ c c', Sends [] c c' → RB .A (app win3811 c) (app win3812 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw47 (app iw0 c0))) (app gw134 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce3812 : ∀ c c', Sends [] c c' → RB .A (app win3812 c) (app win3813 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw47 (app iw0 c0))) (app gw51 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce3813 : ∀ c c', Sends [] c c' → RB .A (app win3813 c) (app win3814 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw47 (app iw0 c0))) (app gw2 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce3814 : ∀ c c', Sends [] c c' → RB .A (app win3814 c) (app win3815 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw47 (app iw0 c0))) (app gw113 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce3815 : ∀ c c', Sends [] c c' → RB .A (app win3815 c) (app win3816 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw47 (app iw0 c0))) (app gw70 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce3816 : ∀ c c', Sends [] c c' → RB .A (app win3816 c) (app win3817 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw47 (app iw0 c0))) (app gw17 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce3817 : ∀ c c', Sends [] c c' → RB .A (app win3817 c) (app win3818 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw47 (app iw0 c0))) (app gw128 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce3818 : ∀ c c', Sends [] c c' → RB .A (app win3818 c) (app win3819 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw47 (app iw0 c0))) (app gw79 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce3819 : ∀ c c', Sends [] c c' → RB .A (app win3819 c) (app win3820 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw47 (app iw0 c0))) (app gw26 (app tw47 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce3820 : ∀ c c', Sends [] c c' → RB .A (app win3820 c) (app win3821 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw47 (app iw0 c0))) (app gw137 (app tw47 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce3821 : ∀ c c', Sends [] c c' → RB .A (app win3821 c) (app win3822 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw47 (app iw0 c0))) (app gw53 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t42 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce3822 : ∀ c c', Sends [] c c' → RB .A (app win3822 c) (app win3823 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw53 (app tw69 (app iw0 c0))) (app gw4 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g31 _ _) <|
    Reaches.refl _

theorem bounce3823 : ∀ c c', Sends [] c c' → RB .A (app win3823 c) (app win3824 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw4 (app tw69 (app iw0 c0))) (app gw115 (app tw69 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g4 _ _) <|
    Reaches.refl _

theorem bounce3824 : ∀ c c', Sends [] c c' → RB .A (app win3824 c) (app win3825 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw115 (app tw69 (app iw0 c0))) (app gw62 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g58 _ _) <|
    Reaches.refl _

theorem bounce3825 : ∀ c c', Sends [] c c' → RB .A (app win3825 c) (app win3826 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw62 (app tw69 (app iw0 c0))) (app gw10 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g37 _ _) <|
    Reaches.refl _

theorem bounce3826 : ∀ c c', Sends [] c c' → RB .A (app win3826 c) (app win3827 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw10 (app tw69 (app iw0 c0))) (app gw121 (app tw69 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g10 _ _) <|
    Reaches.refl _

theorem bounce3827 : ∀ c c', Sends [] c c' → RB .A (app win3827 c) (app win3828 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw121 (app tw69 (app iw0 c0))) (app gw72 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g64 _ _) <|
    Reaches.refl _

theorem bounce3828 : ∀ c c', Sends [] c c' → RB .A (app win3828 c) (app win3829 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw72 (app tw69 (app iw0 c0))) (app gw19 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g46 _ _) <|
    Reaches.refl _

theorem bounce3829 : ∀ c c', Sends [] c c' → RB .A (app win3829 c) (app win3830 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw19 (app tw69 (app iw0 c0))) (app gw130 (app tw69 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g19 _ _) <|
    Reaches.refl _

theorem bounce3830 : ∀ c c', Sends [] c c' → RB .A (app win3830 c) (app win3831 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw130 (app tw69 (app iw0 c0))) (app gw56 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g73 _ _) <|
    Reaches.refl _

theorem bounce3831 : ∀ c c', Sends [] c c' → RB .A (app win3831 c) (app win3832 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw56 (app tw69 (app iw0 c0))) (app gw7 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g34 _ _) <|
    Reaches.refl _

theorem bounce3832 : ∀ c c', Sends [] c c' → RB .A (app win3832 c) (app win3833 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw7 (app tw69 (app iw0 c0))) (app gw118 (app tw69 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g7 _ _) <|
    Reaches.refl _

theorem bounce3833 : ∀ c c', Sends [] c c' → RB .A (app win3833 c) (app win3834 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw118 (app tw69 (app iw0 c0))) (app gw65 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g61 _ _) <|
    Reaches.refl _

theorem bounce3834 : ∀ c c', Sends [] c c' → RB .A (app win3834 c) (app win3835 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw65 (app tw69 (app iw0 c0))) (app gw12 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g39 _ _) <|
    Reaches.refl _

theorem bounce3835 : ∀ c c', Sends [] c c' → RB .A (app win3835 c) (app win3836 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw12 (app tw69 (app iw0 c0))) (app gw123 (app tw69 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g12 _ _) <|
    Reaches.refl _

theorem bounce3836 : ∀ c c', Sends [] c c' → RB .A (app win3836 c) (app win3837 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw123 (app tw69 (app iw0 c0))) (app gw74 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g66 _ _) <|
    Reaches.refl _

theorem bounce3837 : ∀ c c', Sends [] c c' → RB .A (app win3837 c) (app win3838 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw74 (app tw69 (app iw0 c0))) (app gw21 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g48 _ _) <|
    Reaches.refl _

theorem bounce3838 : ∀ c c', Sends [] c c' → RB .A (app win3838 c) (app win3839 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw21 (app tw69 (app iw0 c0))) (app gw132 (app tw69 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g21 _ _) <|
    Reaches.refl _

theorem bounce3839 : ∀ c c', Sends [] c c' → RB .A (app win3839 c) (app win3840 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw132 (app tw69 (app iw0 c0))) (app gw49 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g75 _ _) <|
    Reaches.refl _

theorem bounce3840 : ∀ c c', Sends [] c c' → RB .A (app win3840 c) (app win3841 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw49 (app tw69 (app iw0 c0))) (app gw0 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g27 _ _) <|
    Reaches.refl _

theorem bounce3841 : ∀ c c', Sends [] c c' → RB .A (app win3841 c) (app win3842 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw0 (app tw69 (app iw0 c0))) (app gw111 (app tw69 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g0 _ _) <|
    Reaches.refl _

theorem bounce3842 : ∀ c c', Sends [] c c' → RB .A (app win3842 c) (app win3843 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw111 (app tw69 (app iw0 c0))) (app gw68 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g54 _ _) <|
    Reaches.refl _

theorem bounce3843 : ∀ c c', Sends [] c c' → RB .A (app win3843 c) (app win3844 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw68 (app tw69 (app iw0 c0))) (app gw15 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g42 _ _) <|
    Reaches.refl _

theorem bounce3844 : ∀ c c', Sends [] c c' → RB .A (app win3844 c) (app win3845 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw15 (app tw69 (app iw0 c0))) (app gw126 (app tw69 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g15 _ _) <|
    Reaches.refl _

theorem bounce3845 : ∀ c c', Sends [] c c' → RB .A (app win3845 c) (app win3846 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw126 (app tw69 (app iw0 c0))) (app gw77 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g69 _ _) <|
    Reaches.refl _

theorem bounce3846 : ∀ c c', Sends [] c c' → RB .A (app win3846 c) (app win3847 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw77 (app tw69 (app iw0 c0))) (app gw24 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g51 _ _) <|
    Reaches.refl _

theorem bounce3847 : ∀ c c', Sends [] c c' → RB .A (app win3847 c) (app win3848 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw24 (app tw69 (app iw0 c0))) (app gw135 (app tw69 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g24 _ _) <|
    Reaches.refl _

theorem bounce3848 : ∀ c c', Sends [] c c' → RB .A (app win3848 c) (app win3849 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw135 (app tw69 (app iw0 c0))) (app gw54 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g78 _ _) <|
    Reaches.refl _

theorem bounce3849 : ∀ c c', Sends [] c c' → RB .A (app win3849 c) (app win3850 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw54 (app tw69 (app iw0 c0))) (app gw5 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g32 _ _) <|
    Reaches.refl _

theorem bounce3850 : ∀ c c', Sends [] c c' → RB .A (app win3850 c) (app win3851 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw5 (app tw69 (app iw0 c0))) (app gw116 (app tw69 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g5 _ _) <|
    Reaches.refl _

theorem bounce3851 : ∀ c c', Sends [] c c' → RB .A (app win3851 c) (app win3852 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw116 (app tw69 (app iw0 c0))) (app gw63 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g59 _ _) <|
    Reaches.refl _

theorem bounce3852 : ∀ c c', Sends [] c c' → RB .A (app win3852 c) (app win3853 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw63 (app tw69 (app iw0 c0))) (app gw11 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g38 _ _) <|
    Reaches.refl _

theorem bounce3853 : ∀ c c', Sends [] c c' → RB .A (app win3853 c) (app win3854 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw11 (app tw69 (app iw0 c0))) (app gw122 (app tw69 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g11 _ _) <|
    Reaches.refl _

theorem bounce3854 : ∀ c c', Sends [] c c' → RB .A (app win3854 c) (app win3855 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw122 (app tw69 (app iw0 c0))) (app gw73 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g65 _ _) <|
    Reaches.refl _

theorem bounce3855 : ∀ c c', Sends [] c c' → RB .A (app win3855 c) (app win3856 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw73 (app tw69 (app iw0 c0))) (app gw20 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g47 _ _) <|
    Reaches.refl _

theorem bounce3856 : ∀ c c', Sends [] c c' → RB .A (app win3856 c) (app win3857 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw20 (app tw69 (app iw0 c0))) (app gw131 (app tw69 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g20 _ _) <|
    Reaches.refl _

theorem bounce3857 : ∀ c c', Sends [] c c' → RB .A (app win3857 c) (app win3858 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw131 (app tw69 (app iw0 c0))) (app gw57 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g74 _ _) <|
    Reaches.refl _

theorem bounce3858 : ∀ c c', Sends [] c c' → RB .A (app win3858 c) (app win3859 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw57 (app tw69 (app iw0 c0))) (app gw8 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g35 _ _) <|
    Reaches.refl _

theorem bounce3859 : ∀ c c', Sends [] c c' → RB .A (app win3859 c) (app win3860 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw8 (app tw69 (app iw0 c0))) (app gw119 (app tw69 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g8 _ _) <|
    Reaches.refl _

theorem bounce3860 : ∀ c c', Sends [.A, .A, .A, .A, .A, .A, .A, .A, .A, .A, .A, .A, .A, .A, .A, .A] c c' → RB .A (app win3860 c) (app win243 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  obtain ⟨c9, h8, h⟩ := h.uncons
  obtain ⟨c10, h9, h⟩ := h.uncons
  obtain ⟨c11, h10, h⟩ := h.uncons
  obtain ⟨c12, h11, h⟩ := h.uncons
  obtain ⟨c13, h12, h⟩ := h.uncons
  obtain ⟨c14, h13, h⟩ := h.uncons
  obtain ⟨c15, h14, h⟩ := h.uncons
  obtain ⟨c16, h15, h⟩ := h.uncons
  have e : c16 = c' := h.nil_eq
  subst e
  show RB .A (app gw119 (app tw69 (app iw0 c0))) (app gw66 (app tw65 (app iw0 c16)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g62 _ _) <|
    R_st (t64 _ _) <|
    R_st (i1 _ _) <|
    R_snd h0 fun q hq => R_st (i6 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i7 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i8 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i9 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i12 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i13 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i15 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t3 _ _) <|
    R_st (i1 _ _) <|
    R_snd h8 fun q hq => R_st (i6 _ _ q hq) <|
    R_snd h9 fun q hq => R_st (i7 _ _ q hq) <|
    R_snd h10 fun q hq => R_st (i8 _ _ q hq) <|
    R_snd h11 fun q hq => R_st (i9 _ _ q hq) <|
    R_snd h12 fun q hq => R_st (i12 _ _ q hq) <|
    R_snd h13 fun q hq => R_st (i13 _ _ q hq) <|
    R_snd h14 fun q hq => R_st (i15 _ _ q hq) <|
    R_snd h15 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce3861 : ∀ c c', Sends [] c c' → RB .A (app win3861 c) (app win3862 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw97 (app iw0 c0))) (app gw13 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce3862 : ∀ c c', Sends [] c c' → RB .A (app win3862 c) (app win3863 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw97 (app iw0 c0))) (app gw124 (app tw97 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce3863 : ∀ c c', Sends [] c c' → RB .A (app win3863 c) (app win3864 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw97 (app iw0 c0))) (app gw75 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce3864 : ∀ c c', Sends [] c c' → RB .A (app win3864 c) (app win3865 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw97 (app iw0 c0))) (app gw22 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce3865 : ∀ c c', Sends [] c c' → RB .A (app win3865 c) (app win3866 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw97 (app iw0 c0))) (app gw133 (app tw97 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce3866 : ∀ c c', Sends [] c c' → RB .A (app win3866 c) (app win3867 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw97 (app iw0 c0))) (app gw50 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce3867 : ∀ c c', Sends [] c c' → RB .A (app win3867 c) (app win3868 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw97 (app iw0 c0))) (app gw1 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce3868 : ∀ c c', Sends [] c c' → RB .A (app win3868 c) (app win3869 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw97 (app iw0 c0))) (app gw112 (app tw97 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce3869 : ∀ c c', Sends [] c c' → RB .A (app win3869 c) (app win3870 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw97 (app iw0 c0))) (app gw69 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce3870 : ∀ c c', Sends [] c c' → RB .A (app win3870 c) (app win3871 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw97 (app iw0 c0))) (app gw16 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce3871 : ∀ c c', Sends [] c c' → RB .A (app win3871 c) (app win3872 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw97 (app iw0 c0))) (app gw127 (app tw97 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce3872 : ∀ c c', Sends [] c c' → RB .A (app win3872 c) (app win3873 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw97 (app iw0 c0))) (app gw78 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce3873 : ∀ c c', Sends [] c c' → RB .A (app win3873 c) (app win3874 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw97 (app iw0 c0))) (app gw25 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce3874 : ∀ c c', Sends [] c c' → RB .A (app win3874 c) (app win3875 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw97 (app iw0 c0))) (app gw136 (app tw97 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce3875 : ∀ c c', Sends [] c c' → RB .A (app win3875 c) (app win3876 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw97 (app iw0 c0))) (app gw52 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce3876 : ∀ c c', Sends [] c c' → RB .A (app win3876 c) (app win3877 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw97 (app iw0 c0))) (app gw3 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce3877 : ∀ c c', Sends [] c c' → RB .A (app win3877 c) (app win3878 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw97 (app iw0 c0))) (app gw114 (app tw97 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce3878 : ∀ c c', Sends [] c c' → RB .A (app win3878 c) (app win3879 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw97 (app iw0 c0))) (app gw61 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce3879 : ∀ c c', Sends [] c c' → RB .A (app win3879 c) (app win3880 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw97 (app iw0 c0))) (app gw9 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce3880 : ∀ c c', Sends [] c c' → RB .A (app win3880 c) (app win3881 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw97 (app iw0 c0))) (app gw120 (app tw97 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce3881 : ∀ c c', Sends [] c c' → RB .A (app win3881 c) (app win3882 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw97 (app iw0 c0))) (app gw71 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce3882 : ∀ c c', Sends [] c c' → RB .A (app win3882 c) (app win3883 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw97 (app iw0 c0))) (app gw18 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce3883 : ∀ c c', Sends [] c c' → RB .A (app win3883 c) (app win3884 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw97 (app iw0 c0))) (app gw129 (app tw97 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce3884 : ∀ c c', Sends [] c c' → RB .A (app win3884 c) (app win3885 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw97 (app iw0 c0))) (app gw55 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce3885 : ∀ c c', Sends [] c c' → RB .A (app win3885 c) (app win3886 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw97 (app iw0 c0))) (app gw6 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce3886 : ∀ c c', Sends [] c c' → RB .A (app win3886 c) (app win3887 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw97 (app iw0 c0))) (app gw117 (app tw97 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce3887 : ∀ c c', Sends [] c c' → RB .A (app win3887 c) (app win3888 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw97 (app iw0 c0))) (app gw67 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce3888 : ∀ c c', Sends [] c c' → RB .A (app win3888 c) (app win3889 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw97 (app iw0 c0))) (app gw14 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce3889 : ∀ c c', Sends [] c c' → RB .A (app win3889 c) (app win3890 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw97 (app iw0 c0))) (app gw125 (app tw97 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce3890 : ∀ c c', Sends [] c c' → RB .A (app win3890 c) (app win3891 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw97 (app iw0 c0))) (app gw76 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce3891 : ∀ c c', Sends [] c c' → RB .A (app win3891 c) (app win3892 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw97 (app iw0 c0))) (app gw23 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce3892 : ∀ c c', Sends [] c c' → RB .A (app win3892 c) (app win3893 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw97 (app iw0 c0))) (app gw134 (app tw97 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce3893 : ∀ c c', Sends [] c c' → RB .A (app win3893 c) (app win3894 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw97 (app iw0 c0))) (app gw51 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce3894 : ∀ c c', Sends [] c c' → RB .A (app win3894 c) (app win3895 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw97 (app iw0 c0))) (app gw2 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce3895 : ∀ c c', Sends [] c c' → RB .A (app win3895 c) (app win3896 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw97 (app iw0 c0))) (app gw113 (app tw97 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce3896 : ∀ c c', Sends [] c c' → RB .A (app win3896 c) (app win3897 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw97 (app iw0 c0))) (app gw70 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce3897 : ∀ c c', Sends [] c c' → RB .A (app win3897 c) (app win3898 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw97 (app iw0 c0))) (app gw17 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce3898 : ∀ c c', Sends [] c c' → RB .A (app win3898 c) (app win3899 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw97 (app iw0 c0))) (app gw128 (app tw97 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce3899 : ∀ c c', Sends [] c c' → RB .A (app win3899 c) (app win3900 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw97 (app iw0 c0))) (app gw79 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce3900 : ∀ c c', Sends [] c c' → RB .A (app win3900 c) (app win3901 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw97 (app iw0 c0))) (app gw26 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce3901 : ∀ c c', Sends [] c c' → RB .A (app win3901 c) (app win3902 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw97 (app iw0 c0))) (app gw137 (app tw97 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce3902 : ∀ c c', Sends [] c c' → RB .A (app win3902 c) (app win813 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw97 (app iw0 c0))) (app gw53 (app tw66 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t83 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce3903 : ∀ c c', Sends [] c c' → RB .A (app win3903 c) (app win3904 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw98 (app iw0 c0))) (app gw13 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce3904 : ∀ c c', Sends [] c c' → RB .A (app win3904 c) (app win3905 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw98 (app iw0 c0))) (app gw124 (app tw98 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce3905 : ∀ c c', Sends [] c c' → RB .A (app win3905 c) (app win3906 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw98 (app iw0 c0))) (app gw75 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce3906 : ∀ c c', Sends [] c c' → RB .A (app win3906 c) (app win3907 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw98 (app iw0 c0))) (app gw22 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce3907 : ∀ c c', Sends [] c c' → RB .A (app win3907 c) (app win3908 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw98 (app iw0 c0))) (app gw133 (app tw98 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce3908 : ∀ c c', Sends [] c c' → RB .A (app win3908 c) (app win3909 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw98 (app iw0 c0))) (app gw50 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce3909 : ∀ c c', Sends [] c c' → RB .A (app win3909 c) (app win3910 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw98 (app iw0 c0))) (app gw1 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce3910 : ∀ c c', Sends [] c c' → RB .A (app win3910 c) (app win3911 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw98 (app iw0 c0))) (app gw112 (app tw98 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce3911 : ∀ c c', Sends [] c c' → RB .A (app win3911 c) (app win3912 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw98 (app iw0 c0))) (app gw69 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce3912 : ∀ c c', Sends [] c c' → RB .A (app win3912 c) (app win3913 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw98 (app iw0 c0))) (app gw16 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce3913 : ∀ c c', Sends [] c c' → RB .A (app win3913 c) (app win3914 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw98 (app iw0 c0))) (app gw127 (app tw98 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce3914 : ∀ c c', Sends [] c c' → RB .A (app win3914 c) (app win3915 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw98 (app iw0 c0))) (app gw78 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce3915 : ∀ c c', Sends [] c c' → RB .A (app win3915 c) (app win3916 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw98 (app iw0 c0))) (app gw25 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce3916 : ∀ c c', Sends [] c c' → RB .A (app win3916 c) (app win3917 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw98 (app iw0 c0))) (app gw136 (app tw98 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce3917 : ∀ c c', Sends [] c c' → RB .A (app win3917 c) (app win3918 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw98 (app iw0 c0))) (app gw52 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce3918 : ∀ c c', Sends [] c c' → RB .A (app win3918 c) (app win3919 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw98 (app iw0 c0))) (app gw3 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce3919 : ∀ c c', Sends [] c c' → RB .A (app win3919 c) (app win3920 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw98 (app iw0 c0))) (app gw114 (app tw98 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce3920 : ∀ c c', Sends [] c c' → RB .A (app win3920 c) (app win3921 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw98 (app iw0 c0))) (app gw61 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce3921 : ∀ c c', Sends [] c c' → RB .A (app win3921 c) (app win3922 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw98 (app iw0 c0))) (app gw9 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce3922 : ∀ c c', Sends [] c c' → RB .A (app win3922 c) (app win3923 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw98 (app iw0 c0))) (app gw120 (app tw98 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce3923 : ∀ c c', Sends [] c c' → RB .A (app win3923 c) (app win3924 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw98 (app iw0 c0))) (app gw71 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce3924 : ∀ c c', Sends [] c c' → RB .A (app win3924 c) (app win3925 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw98 (app iw0 c0))) (app gw18 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce3925 : ∀ c c', Sends [] c c' → RB .A (app win3925 c) (app win3926 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw98 (app iw0 c0))) (app gw129 (app tw98 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce3926 : ∀ c c', Sends [] c c' → RB .A (app win3926 c) (app win3927 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw98 (app iw0 c0))) (app gw55 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce3927 : ∀ c c', Sends [] c c' → RB .A (app win3927 c) (app win3928 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw98 (app iw0 c0))) (app gw6 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce3928 : ∀ c c', Sends [] c c' → RB .A (app win3928 c) (app win3929 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw98 (app iw0 c0))) (app gw117 (app tw98 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce3929 : ∀ c c', Sends [] c c' → RB .A (app win3929 c) (app win3930 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw98 (app iw0 c0))) (app gw67 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce3930 : ∀ c c', Sends [] c c' → RB .A (app win3930 c) (app win3931 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw98 (app iw0 c0))) (app gw14 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce3931 : ∀ c c', Sends [] c c' → RB .A (app win3931 c) (app win3932 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw98 (app iw0 c0))) (app gw125 (app tw98 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce3932 : ∀ c c', Sends [] c c' → RB .A (app win3932 c) (app win3933 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw98 (app iw0 c0))) (app gw76 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce3933 : ∀ c c', Sends [] c c' → RB .A (app win3933 c) (app win3934 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw98 (app iw0 c0))) (app gw23 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce3934 : ∀ c c', Sends [] c c' → RB .A (app win3934 c) (app win3935 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw98 (app iw0 c0))) (app gw134 (app tw98 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce3935 : ∀ c c', Sends [] c c' → RB .A (app win3935 c) (app win3936 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw98 (app iw0 c0))) (app gw51 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce3936 : ∀ c c', Sends [] c c' → RB .A (app win3936 c) (app win3937 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw98 (app iw0 c0))) (app gw2 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce3937 : ∀ c c', Sends [] c c' → RB .A (app win3937 c) (app win3938 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw98 (app iw0 c0))) (app gw113 (app tw98 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce3938 : ∀ c c', Sends [] c c' → RB .A (app win3938 c) (app win3939 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw98 (app iw0 c0))) (app gw70 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce3939 : ∀ c c', Sends [] c c' → RB .A (app win3939 c) (app win3940 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw98 (app iw0 c0))) (app gw17 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce3940 : ∀ c c', Sends [] c c' → RB .A (app win3940 c) (app win3941 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw98 (app iw0 c0))) (app gw128 (app tw98 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce3941 : ∀ c c', Sends [] c c' → RB .A (app win3941 c) (app win3942 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw98 (app iw0 c0))) (app gw79 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce3942 : ∀ c c', Sends [] c c' → RB .A (app win3942 c) (app win3943 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw98 (app iw0 c0))) (app gw26 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce3943 : ∀ c c', Sends [] c c' → RB .A (app win3943 c) (app win3944 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw98 (app iw0 c0))) (app gw137 (app tw98 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce3944 : ∀ c c', Sends [] c c' → RB .A (app win3944 c) (app win975 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw98 (app iw0 c0))) (app gw53 (app tw64 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t84 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce3945 : ∀ c c', Sends [] c c' → RB .A (app win3945 c) (app win3946 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw66 (app tw99 (app iw0 c0))) (app gw13 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g40 _ _) <|
    Reaches.refl _

theorem bounce3946 : ∀ c c', Sends [] c c' → RB .A (app win3946 c) (app win3947 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw13 (app tw99 (app iw0 c0))) (app gw124 (app tw99 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g13 _ _) <|
    Reaches.refl _

theorem bounce3947 : ∀ c c', Sends [] c c' → RB .A (app win3947 c) (app win3948 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw124 (app tw99 (app iw0 c0))) (app gw75 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g67 _ _) <|
    Reaches.refl _

theorem bounce3948 : ∀ c c', Sends [] c c' → RB .A (app win3948 c) (app win3949 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw75 (app tw99 (app iw0 c0))) (app gw22 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g49 _ _) <|
    Reaches.refl _

theorem bounce3949 : ∀ c c', Sends [] c c' → RB .A (app win3949 c) (app win3950 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw22 (app tw99 (app iw0 c0))) (app gw133 (app tw99 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g22 _ _) <|
    Reaches.refl _

theorem bounce3950 : ∀ c c', Sends [] c c' → RB .A (app win3950 c) (app win3951 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw133 (app tw99 (app iw0 c0))) (app gw50 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g76 _ _) <|
    Reaches.refl _

theorem bounce3951 : ∀ c c', Sends [] c c' → RB .A (app win3951 c) (app win3952 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw50 (app tw99 (app iw0 c0))) (app gw1 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g28 _ _) <|
    Reaches.refl _

theorem bounce3952 : ∀ c c', Sends [] c c' → RB .A (app win3952 c) (app win3953 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw1 (app tw99 (app iw0 c0))) (app gw112 (app tw99 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g1 _ _) <|
    Reaches.refl _

theorem bounce3953 : ∀ c c', Sends [] c c' → RB .A (app win3953 c) (app win3954 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw112 (app tw99 (app iw0 c0))) (app gw69 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g55 _ _) <|
    Reaches.refl _

theorem bounce3954 : ∀ c c', Sends [] c c' → RB .A (app win3954 c) (app win3955 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw69 (app tw99 (app iw0 c0))) (app gw16 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g43 _ _) <|
    Reaches.refl _

theorem bounce3955 : ∀ c c', Sends [] c c' → RB .A (app win3955 c) (app win3956 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw16 (app tw99 (app iw0 c0))) (app gw127 (app tw99 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g16 _ _) <|
    Reaches.refl _

theorem bounce3956 : ∀ c c', Sends [] c c' → RB .A (app win3956 c) (app win3957 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw127 (app tw99 (app iw0 c0))) (app gw78 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g70 _ _) <|
    Reaches.refl _

theorem bounce3957 : ∀ c c', Sends [] c c' → RB .A (app win3957 c) (app win3958 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw78 (app tw99 (app iw0 c0))) (app gw25 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g52 _ _) <|
    Reaches.refl _

theorem bounce3958 : ∀ c c', Sends [] c c' → RB .A (app win3958 c) (app win3959 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw25 (app tw99 (app iw0 c0))) (app gw136 (app tw99 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g25 _ _) <|
    Reaches.refl _

theorem bounce3959 : ∀ c c', Sends [] c c' → RB .A (app win3959 c) (app win3960 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw136 (app tw99 (app iw0 c0))) (app gw52 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g79 _ _) <|
    Reaches.refl _

theorem bounce3960 : ∀ c c', Sends [] c c' → RB .A (app win3960 c) (app win3961 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw52 (app tw99 (app iw0 c0))) (app gw3 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g30 _ _) <|
    Reaches.refl _

theorem bounce3961 : ∀ c c', Sends [] c c' → RB .A (app win3961 c) (app win3962 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw3 (app tw99 (app iw0 c0))) (app gw114 (app tw99 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g3 _ _) <|
    Reaches.refl _

theorem bounce3962 : ∀ c c', Sends [] c c' → RB .A (app win3962 c) (app win3963 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw114 (app tw99 (app iw0 c0))) (app gw61 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g57 _ _) <|
    Reaches.refl _

theorem bounce3963 : ∀ c c', Sends [] c c' → RB .A (app win3963 c) (app win3964 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw61 (app tw99 (app iw0 c0))) (app gw9 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g36 _ _) <|
    Reaches.refl _

theorem bounce3964 : ∀ c c', Sends [] c c' → RB .A (app win3964 c) (app win3965 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw9 (app tw99 (app iw0 c0))) (app gw120 (app tw99 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g9 _ _) <|
    Reaches.refl _

theorem bounce3965 : ∀ c c', Sends [] c c' → RB .A (app win3965 c) (app win3966 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw120 (app tw99 (app iw0 c0))) (app gw71 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g63 _ _) <|
    Reaches.refl _

theorem bounce3966 : ∀ c c', Sends [] c c' → RB .A (app win3966 c) (app win3967 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw71 (app tw99 (app iw0 c0))) (app gw18 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g45 _ _) <|
    Reaches.refl _

theorem bounce3967 : ∀ c c', Sends [] c c' → RB .A (app win3967 c) (app win3968 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw18 (app tw99 (app iw0 c0))) (app gw129 (app tw99 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g18 _ _) <|
    Reaches.refl _

theorem bounce3968 : ∀ c c', Sends [] c c' → RB .A (app win3968 c) (app win3969 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw129 (app tw99 (app iw0 c0))) (app gw55 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g72 _ _) <|
    Reaches.refl _

theorem bounce3969 : ∀ c c', Sends [] c c' → RB .A (app win3969 c) (app win3970 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw55 (app tw99 (app iw0 c0))) (app gw6 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g33 _ _) <|
    Reaches.refl _

theorem bounce3970 : ∀ c c', Sends [] c c' → RB .A (app win3970 c) (app win3971 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw6 (app tw99 (app iw0 c0))) (app gw117 (app tw99 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g6 _ _) <|
    Reaches.refl _

theorem bounce3971 : ∀ c c', Sends [] c c' → RB .A (app win3971 c) (app win3972 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw117 (app tw99 (app iw0 c0))) (app gw67 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g60 _ _) <|
    Reaches.refl _

theorem bounce3972 : ∀ c c', Sends [] c c' → RB .A (app win3972 c) (app win3973 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw67 (app tw99 (app iw0 c0))) (app gw14 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g41 _ _) <|
    Reaches.refl _

theorem bounce3973 : ∀ c c', Sends [] c c' → RB .A (app win3973 c) (app win3974 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw14 (app tw99 (app iw0 c0))) (app gw125 (app tw99 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g14 _ _) <|
    Reaches.refl _

theorem bounce3974 : ∀ c c', Sends [] c c' → RB .A (app win3974 c) (app win3975 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw125 (app tw99 (app iw0 c0))) (app gw76 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g68 _ _) <|
    Reaches.refl _

theorem bounce3975 : ∀ c c', Sends [] c c' → RB .A (app win3975 c) (app win3976 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw76 (app tw99 (app iw0 c0))) (app gw23 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g50 _ _) <|
    Reaches.refl _

theorem bounce3976 : ∀ c c', Sends [] c c' → RB .A (app win3976 c) (app win3977 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw23 (app tw99 (app iw0 c0))) (app gw134 (app tw99 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g23 _ _) <|
    Reaches.refl _

theorem bounce3977 : ∀ c c', Sends [] c c' → RB .A (app win3977 c) (app win3978 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw134 (app tw99 (app iw0 c0))) (app gw51 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g77 _ _) <|
    Reaches.refl _

theorem bounce3978 : ∀ c c', Sends [] c c' → RB .A (app win3978 c) (app win3979 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw51 (app tw99 (app iw0 c0))) (app gw2 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g29 _ _) <|
    Reaches.refl _

theorem bounce3979 : ∀ c c', Sends [] c c' → RB .A (app win3979 c) (app win3980 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw2 (app tw99 (app iw0 c0))) (app gw113 (app tw99 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g2 _ _) <|
    Reaches.refl _

theorem bounce3980 : ∀ c c', Sends [] c c' → RB .A (app win3980 c) (app win3981 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw113 (app tw99 (app iw0 c0))) (app gw70 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g56 _ _) <|
    Reaches.refl _

theorem bounce3981 : ∀ c c', Sends [] c c' → RB .A (app win3981 c) (app win3982 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw70 (app tw99 (app iw0 c0))) (app gw17 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g44 _ _) <|
    Reaches.refl _

theorem bounce3982 : ∀ c c', Sends [] c c' → RB .A (app win3982 c) (app win3983 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw17 (app tw99 (app iw0 c0))) (app gw128 (app tw99 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g17 _ _) <|
    Reaches.refl _

theorem bounce3983 : ∀ c c', Sends [] c c' → RB .A (app win3983 c) (app win3984 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw128 (app tw99 (app iw0 c0))) (app gw79 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g71 _ _) <|
    Reaches.refl _

theorem bounce3984 : ∀ c c', Sends [] c c' → RB .A (app win3984 c) (app win3985 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw79 (app tw99 (app iw0 c0))) (app gw26 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g53 _ _) <|
    Reaches.refl _

theorem bounce3985 : ∀ c c', Sends [] c c' → RB .A (app win3985 c) (app win3986 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .A (app gw26 (app tw99 (app iw0 c0))) (app gw137 (app tw99 (app iw0 c0)))
  exact RB_of .D (.inr rfl) fun L =>
    R_st (g26 _ _) <|
    Reaches.refl _

theorem bounce3986 : ∀ c c', Sends [.A, .A, .A, .A, .A, .A, .A, .A] c c' → RB .A (app win3986 c) (app win285 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  have e : c8 = c' := h.nil_eq
  subst e
  show RB .A (app gw137 (app tw99 (app iw0 c0))) (app gw53 (app tw65 (app iw0 c8)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g80 _ _) <|
    R_st (t85 _ _) <|
    R_st (i1 _ _) <|
    R_snd h0 fun q hq => R_st (i6 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i7 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i8 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i9 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i12 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i13 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i15 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g92 _ _) <|
    Reaches.refl _

theorem bounce3987 : ∀ c c', Sends [] c c' → RB .E (app win3987 c) (app win3988 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw49 (app tw65 (app iw0 c0))) (app gw80 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g123 _ _) <|
    Reaches.refl _

theorem bounce3988 : ∀ c c', Sends [] c c' → RB .E (app win3988 c) (app win3989 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw80 (app tw65 (app iw0 c0))) (app gw27 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g154 _ _) <|
    Reaches.refl _

theorem bounce3989 : ∀ c c', Sends [] c c' → RB .E (app win3989 c) (app win3990 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw27 (app tw65 (app iw0 c0))) (app gw61 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g101 _ _) <|
    Reaches.refl _

theorem bounce3990 : ∀ c c', Sends [] c c' → RB .E (app win3990 c) (app win3991 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw61 (app tw65 (app iw0 c0))) (app gw92 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g135 _ _) <|
    Reaches.refl _

theorem bounce3991 : ∀ c c', Sends [] c c' → RB .E (app win3991 c) (app win3992 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw92 (app tw65 (app iw0 c0))) (app gw36 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g166 _ _) <|
    Reaches.refl _

theorem bounce3992 : ∀ c c', Sends [] c c' → RB .E (app win3992 c) (app win3993 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw36 (app tw65 (app iw0 c0))) (app gw65 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g110 _ _) <|
    Reaches.refl _

theorem bounce3993 : ∀ c c', Sends [] c c' → RB .E (app win3993 c) (app win3994 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw65 (app tw65 (app iw0 c0))) (app gw96 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g139 _ _) <|
    Reaches.refl _

theorem bounce3994 : ∀ c c', Sends [] c c' → RB .E (app win3994 c) (app win3995 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw96 (app tw65 (app iw0 c0))) (app gw42 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g170 _ _) <|
    Reaches.refl _

theorem bounce3995 : ∀ c c', Sends [] c c' → RB .E (app win3995 c) (app win3996 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw42 (app tw65 (app iw0 c0))) (app gw66 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g116 _ _) <|
    Reaches.refl _

theorem bounce3996 : ∀ c c', Sends [] c c' → RB .E (app win3996 c) (app win3997 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw65 (app iw0 c0))) (app gw97 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce3997 : ∀ c c', Sends [] c c' → RB .E (app win3997 c) (app win3998 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw65 (app iw0 c0))) (app gw44 (app tw92 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t126 _ _) <|
    R_st (g90 _ _) <|
    R_st (t99 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce3998 : ∀ c c', Sends [] c c' → RB .E (app win3998 c) (app win3999 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw92 (app iw0 c0))) (app gw66 (app tw16 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t153 _ _) <|
    R_st (g99 _ _) <|
    R_st (t117 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce3999 : ∀ c c', Sends [] c c' → RB .E (app win3999 c) (app win4000 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw16 (app iw0 c0))) (app gw97 (app tw16 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4000 : ∀ c c', Sends [] c c' → RB .E (app win4000 c) (app win4001 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw16 (app iw0 c0))) (app gw44 (app tw74 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t90 _ _) <|
    R_st (g90 _ _) <|
    R_st (t144 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4001 : ∀ c c', Sends [] c c' → RB .E (app win4001 c) (app win4002 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw74 (app iw0 c0))) (app gw66 (app tw101 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t135 _ _) <|
    R_st (g99 _ _) <|
    R_st (t108 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4002 : ∀ c c', Sends [] c c' → RB .E (app win4002 c) (app win4003 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw101 (app iw0 c0))) (app gw97 (app tw101 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4003 : ∀ c c', Sends [] c c' → RB .E (app win4003 c) (app win4004 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw101 (app iw0 c0))) (app gw44 (app tw22 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t162 _ _) <|
    R_st (g90 _ _) <|
    R_st (t123 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4004 : ∀ c c', Sends [] c c' → RB .E (app win4004 c) (app win4005 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw22 (app iw0 c0))) (app gw66 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t96 _ _) <|
    R_st (g99 _ _) <|
    R_st (t150 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4005 : ∀ c c', Sends [] c c' → RB .E (app win4005 c) (app win4006 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw49 (app iw0 c0))) (app gw97 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4006 : ∀ c c', Sends [] c c' → RB .E (app win4006 c) (app win4007 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw49 (app iw0 c0))) (app gw44 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t114 _ _) <|
    R_st (g90 _ _) <|
    R_st (t87 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4007 : ∀ c c', Sends [] c c' → RB .E (app win4007 c) (app win4008 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw80 (app iw0 c0))) (app gw66 (app tw31 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t141 _ _) <|
    R_st (g99 _ _) <|
    R_st (t132 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4008 : ∀ c c', Sends [] c c' → RB .E (app win4008 c) (app win4009 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw31 (app iw0 c0))) (app gw97 (app tw31 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4009 : ∀ c c', Sends [] c c' → RB .E (app win4009 c) (app win4010 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw31 (app iw0 c0))) (app gw44 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t105 _ _) <|
    R_st (g90 _ _) <|
    R_st (t159 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4010 : ∀ c c', Sends [] c c' → RB .E (app win4010 c) (app win4011 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw68 (app iw0 c0))) (app gw66 (app tw95 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t129 _ _) <|
    R_st (g99 _ _) <|
    R_st (t102 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4011 : ∀ c c', Sends [] c c' → RB .E (app win4011 c) (app win4012 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw95 (app iw0 c0))) (app gw97 (app tw95 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4012 : ∀ c c', Sends [] c c' → RB .E (app win4012 c) (app win4013 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw95 (app iw0 c0))) (app gw44 (app tw19 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t156 _ _) <|
    R_st (g90 _ _) <|
    R_st (t120 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4013 : ∀ c c', Sends [] c c' → RB .E (app win4013 c) (app win4014 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw19 (app iw0 c0))) (app gw66 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t93 _ _) <|
    R_st (g99 _ _) <|
    R_st (t147 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4014 : ∀ c c', Sends [] c c' → RB .E (app win4014 c) (app win4015 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw77 (app iw0 c0))) (app gw97 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4015 : ∀ c c', Sends [] c c' → RB .E (app win4015 c) (app win4016 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw77 (app iw0 c0))) (app gw44 (app tw104 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t138 _ _) <|
    R_st (g90 _ _) <|
    R_st (t111 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4016 : ∀ c c', Sends [] c c' → RB .E (app win4016 c) (app win4017 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw104 (app iw0 c0))) (app gw66 (app tw24 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t165 _ _) <|
    R_st (g99 _ _) <|
    R_st (t125 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4017 : ∀ c c', Sends [] c c' → RB .E (app win4017 c) (app win4018 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw24 (app iw0 c0))) (app gw97 (app tw24 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4018 : ∀ c c', Sends [] c c' → RB .E (app win4018 c) (app win4019 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw24 (app iw0 c0))) (app gw44 (app tw51 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t98 _ _) <|
    R_st (g90 _ _) <|
    R_st (t152 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4019 : ∀ c c', Sends [] c c' → RB .E (app win4019 c) (app win4020 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw51 (app iw0 c0))) (app gw66 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t116 _ _) <|
    R_st (g99 _ _) <|
    R_st (t89 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4020 : ∀ c c', Sends [] c c' → RB .E (app win4020 c) (app win4021 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw82 (app iw0 c0))) (app gw97 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4021 : ∀ c c', Sends [] c c' → RB .E (app win4021 c) (app win4022 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw82 (app iw0 c0))) (app gw44 (app tw33 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t143 _ _) <|
    R_st (g90 _ _) <|
    R_st (t134 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4022 : ∀ c c', Sends [] c c' → RB .E (app win4022 c) (app win4023 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw33 (app iw0 c0))) (app gw66 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t107 _ _) <|
    R_st (g99 _ _) <|
    R_st (t161 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4023 : ∀ c c', Sends [] c c' → RB .E (app win4023 c) (app win4024 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw60 (app iw0 c0))) (app gw97 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4024 : ∀ c c', Sends [] c c' → RB .E (app win4024 c) (app win4025 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw60 (app iw0 c0))) (app gw44 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t122 _ _) <|
    R_st (g90 _ _) <|
    R_st (t95 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4025 : ∀ c c', Sends [] c c' → RB .E (app win4025 c) (app win4026 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw88 (app iw0 c0))) (app gw66 (app tw12 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t149 _ _) <|
    R_st (g99 _ _) <|
    R_st (t113 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4026 : ∀ c c', Sends [] c c' → RB .E (app win4026 c) (app win4027 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw12 (app iw0 c0))) (app gw97 (app tw12 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4027 : ∀ c c', Sends [] c c' → RB .E (app win4027 c) (app win4028 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw12 (app iw0 c0))) (app gw44 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t86 _ _) <|
    R_st (g90 _ _) <|
    R_st (t140 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4028 : ∀ c c', Sends [] c c' → RB .E (app win4028 c) (app win4029 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw70 (app iw0 c0))) (app gw66 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t131 _ _) <|
    R_st (g99 _ _) <|
    R_st (t104 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4029 : ∀ c c', Sends [] c c' → RB .E (app win4029 c) (app win4030 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw97 (app iw0 c0))) (app gw97 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4030 : ∀ c c', Sends [] c c' → RB .E (app win4030 c) (app win4031 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw97 (app iw0 c0))) (app gw44 (app tw27 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t158 _ _) <|
    R_st (g90 _ _) <|
    R_st (t128 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4031 : ∀ c c', Sends [] c c' → RB .E (app win4031 c) (app win4032 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw27 (app iw0 c0))) (app gw66 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t101 _ _) <|
    R_st (g99 _ _) <|
    R_st (t155 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4032 : ∀ c c', Sends [] c c' → RB .E (app win4032 c) (app win4033 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw54 (app iw0 c0))) (app gw97 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4033 : ∀ c c', Sends [] c c' → RB .E (app win4033 c) (app win4034 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw54 (app iw0 c0))) (app gw44 (app tw85 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t119 _ _) <|
    R_st (g90 _ _) <|
    R_st (t92 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4034 : ∀ c c', Sends [] c c' → RB .E (app win4034 c) (app win4035 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw85 (app iw0 c0))) (app gw66 (app tw36 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t146 _ _) <|
    R_st (g99 _ _) <|
    R_st (t137 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4035 : ∀ c c', Sends [] c c' → RB .E (app win4035 c) (app win4036 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw36 (app iw0 c0))) (app gw97 (app tw36 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4036 : ∀ c c', Sends [] c c' → RB .E (app win4036 c) (app win4037 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw36 (app iw0 c0))) (app gw44 (app tw66 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t110 _ _) <|
    R_st (g90 _ _) <|
    R_st (t164 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4037 : ∀ c c', Sends [] c c' → RB .E (app win4037 c) (app win4038 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw66 (app iw0 c0))) (app gw66 (app tw93 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t127 _ _) <|
    R_st (g99 _ _) <|
    R_st (t100 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4038 : ∀ c c', Sends [] c c' → RB .E (app win4038 c) (app win4039 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw93 (app iw0 c0))) (app gw97 (app tw93 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4039 : ∀ c c', Sends [] c c' → RB .E (app win4039 c) (app win4040 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw93 (app iw0 c0))) (app gw44 (app tw17 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t154 _ _) <|
    R_st (g90 _ _) <|
    R_st (t118 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4040 : ∀ c c', Sends [] c c' → RB .E (app win4040 c) (app win4041 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw17 (app iw0 c0))) (app gw66 (app tw75 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t91 _ _) <|
    R_st (g99 _ _) <|
    R_st (t145 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4041 : ∀ c c', Sends [] c c' → RB .E (app win4041 c) (app win4042 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw75 (app iw0 c0))) (app gw97 (app tw75 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4042 : ∀ c c', Sends [] c c' → RB .E (app win4042 c) (app win4043 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw75 (app iw0 c0))) (app gw44 (app tw102 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t136 _ _) <|
    R_st (g90 _ _) <|
    R_st (t109 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4043 : ∀ c c', Sends [] c c' → RB .E (app win4043 c) (app win4044 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw102 (app iw0 c0))) (app gw66 (app tw23 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t163 _ _) <|
    R_st (g99 _ _) <|
    R_st (t124 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4044 : ∀ c c', Sends [] c c' → RB .E (app win4044 c) (app win4045 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw23 (app iw0 c0))) (app gw97 (app tw23 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4045 : ∀ c c', Sends [] c c' → RB .E (app win4045 c) (app win4046 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw23 (app iw0 c0))) (app gw44 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t97 _ _) <|
    R_st (g90 _ _) <|
    R_st (t151 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4046 : ∀ c c', Sends [] c c' → RB .E (app win4046 c) (app win4047 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw50 (app iw0 c0))) (app gw66 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t115 _ _) <|
    R_st (g99 _ _) <|
    R_st (t88 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4047 : ∀ c c', Sends [] c c' → RB .E (app win4047 c) (app win4048 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw81 (app iw0 c0))) (app gw97 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4048 : ∀ c c', Sends [] c c' → RB .E (app win4048 c) (app win4049 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw81 (app iw0 c0))) (app gw44 (app tw32 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t142 _ _) <|
    R_st (g90 _ _) <|
    R_st (t133 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4049 : ∀ c c', Sends [] c c' → RB .E (app win4049 c) (app win4050 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw32 (app iw0 c0))) (app gw66 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t106 _ _) <|
    R_st (g99 _ _) <|
    R_st (t160 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4050 : ∀ c c', Sends [] c c' → RB .E (app win4050 c) (app win4051 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw69 (app iw0 c0))) (app gw97 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4051 : ∀ c c', Sends [] c c' → RB .E (app win4051 c) (app win4052 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw69 (app iw0 c0))) (app gw44 (app tw96 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t130 _ _) <|
    R_st (g90 _ _) <|
    R_st (t103 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4052 : ∀ c c', Sends [] c c' → RB .E (app win4052 c) (app win4053 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw96 (app iw0 c0))) (app gw66 (app tw20 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t157 _ _) <|
    R_st (g99 _ _) <|
    R_st (t121 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4053 : ∀ c c', Sends [] c c' → RB .E (app win4053 c) (app win4054 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw20 (app iw0 c0))) (app gw97 (app tw20 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4054 : ∀ c c', Sends [] c c' → RB .E (app win4054 c) (app win4055 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw20 (app iw0 c0))) (app gw44 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t94 _ _) <|
    R_st (g90 _ _) <|
    R_st (t148 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4055 : ∀ c c', Sends [] c c' → RB .E (app win4055 c) (app win4056 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw78 (app iw0 c0))) (app gw66 (app tw105 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t139 _ _) <|
    R_st (g99 _ _) <|
    R_st (t112 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4056 : ∀ c c', Sends [] c c' → RB .E (app win4056 c) (app win4057 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw105 (app iw0 c0))) (app gw97 (app tw105 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4057 : ∀ c c', Sends [.A, .A, .A, .A, .A, .A, .A, .A] c c' → RB .E (app win4057 c) (app win4058 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  have e : c8 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw105 (app iw0 c0))) (app gw44 (app tw25 (app iw0 c8)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t166 _ _) <|
    R_st (i1 _ _) <|
    R_snd h0 fun q hq => R_st (i6 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i7 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i8 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i9 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i12 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i13 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i15 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g90 _ _) <|
    R_st (t126 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4058 : ∀ c c', Sends [] c c' → RB .E (app win4058 c) (app win4059 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw25 (app iw0 c0))) (app gw66 (app tw52 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t99 _ _) <|
    R_st (g99 _ _) <|
    R_st (t153 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4059 : ∀ c c', Sends [] c c' → RB .E (app win4059 c) (app win4060 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw52 (app iw0 c0))) (app gw97 (app tw52 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4060 : ∀ c c', Sends [] c c' → RB .E (app win4060 c) (app win4061 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw52 (app iw0 c0))) (app gw44 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t117 _ _) <|
    R_st (g90 _ _) <|
    R_st (t90 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4061 : ∀ c c', Sends [] c c' → RB .E (app win4061 c) (app win4062 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw83 (app iw0 c0))) (app gw66 (app tw34 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t144 _ _) <|
    R_st (g99 _ _) <|
    R_st (t135 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4062 : ∀ c c', Sends [] c c' → RB .E (app win4062 c) (app win4063 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw34 (app iw0 c0))) (app gw97 (app tw34 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4063 : ∀ c c', Sends [] c c' → RB .E (app win4063 c) (app win4064 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw34 (app iw0 c0))) (app gw44 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t108 _ _) <|
    R_st (g90 _ _) <|
    R_st (t162 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4064 : ∀ c c', Sends [] c c' → RB .E (app win4064 c) (app win4065 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw61 (app iw0 c0))) (app gw66 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t123 _ _) <|
    R_st (g99 _ _) <|
    R_st (t96 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4065 : ∀ c c', Sends [] c c' → RB .E (app win4065 c) (app win4066 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw89 (app iw0 c0))) (app gw97 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4066 : ∀ c c', Sends [] c c' → RB .E (app win4066 c) (app win4067 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw89 (app iw0 c0))) (app gw44 (app tw13 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t150 _ _) <|
    R_st (g90 _ _) <|
    R_st (t114 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4067 : ∀ c c', Sends [] c c' → RB .E (app win4067 c) (app win4068 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw13 (app iw0 c0))) (app gw66 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t87 _ _) <|
    R_st (g99 _ _) <|
    R_st (t141 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4068 : ∀ c c', Sends [] c c' → RB .E (app win4068 c) (app win4069 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw71 (app iw0 c0))) (app gw97 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4069 : ∀ c c', Sends [] c c' → RB .E (app win4069 c) (app win4070 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw71 (app iw0 c0))) (app gw44 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t132 _ _) <|
    R_st (g90 _ _) <|
    R_st (t105 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4070 : ∀ c c', Sends [] c c' → RB .E (app win4070 c) (app win4071 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw98 (app iw0 c0))) (app gw66 (app tw28 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t159 _ _) <|
    R_st (g99 _ _) <|
    R_st (t129 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4071 : ∀ c c', Sends [] c c' → RB .E (app win4071 c) (app win4072 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw28 (app iw0 c0))) (app gw97 (app tw28 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4072 : ∀ c c', Sends [] c c' → RB .E (app win4072 c) (app win4073 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw28 (app iw0 c0))) (app gw44 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t102 _ _) <|
    R_st (g90 _ _) <|
    R_st (t156 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4073 : ∀ c c', Sends [] c c' → RB .E (app win4073 c) (app win4074 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw55 (app iw0 c0))) (app gw66 (app tw86 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t120 _ _) <|
    R_st (g99 _ _) <|
    R_st (t93 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4074 : ∀ c c', Sends [] c c' → RB .E (app win4074 c) (app win4075 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw86 (app iw0 c0))) (app gw97 (app tw86 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4075 : ∀ c c', Sends [] c c' → RB .E (app win4075 c) (app win4076 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw86 (app iw0 c0))) (app gw44 (app tw37 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t147 _ _) <|
    R_st (g90 _ _) <|
    R_st (t138 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4076 : ∀ c c', Sends [] c c' → RB .E (app win4076 c) (app win4077 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw37 (app iw0 c0))) (app gw66 (app tw64 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t111 _ _) <|
    R_st (g99 _ _) <|
    R_st (t165 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4077 : ∀ c c', Sends [] c c' → RB .E (app win4077 c) (app win4078 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw64 (app iw0 c0))) (app gw97 (app tw64 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4078 : ∀ c c', Sends [] c c' → RB .E (app win4078 c) (app win4079 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw64 (app iw0 c0))) (app gw44 (app tw91 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t125 _ _) <|
    R_st (g90 _ _) <|
    R_st (t98 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4079 : ∀ c c', Sends [] c c' → RB .E (app win4079 c) (app win4080 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw91 (app iw0 c0))) (app gw66 (app tw15 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t152 _ _) <|
    R_st (g99 _ _) <|
    R_st (t116 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4080 : ∀ c c', Sends [] c c' → RB .E (app win4080 c) (app win4081 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw15 (app iw0 c0))) (app gw97 (app tw15 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4081 : ∀ c c', Sends [] c c' → RB .E (app win4081 c) (app win4082 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw15 (app iw0 c0))) (app gw44 (app tw73 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t89 _ _) <|
    R_st (g90 _ _) <|
    R_st (t143 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4082 : ∀ c c', Sends [] c c' → RB .E (app win4082 c) (app win4083 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw73 (app iw0 c0))) (app gw66 (app tw100 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t134 _ _) <|
    R_st (g99 _ _) <|
    R_st (t107 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4083 : ∀ c c', Sends [] c c' → RB .E (app win4083 c) (app win4084 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw100 (app iw0 c0))) (app gw97 (app tw100 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4084 : ∀ c c', Sends [] c c' → RB .E (app win4084 c) (app win4085 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw100 (app iw0 c0))) (app gw44 (app tw21 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t161 _ _) <|
    R_st (g90 _ _) <|
    R_st (t122 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4085 : ∀ c c', Sends [] c c' → RB .E (app win4085 c) (app win4086 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw21 (app iw0 c0))) (app gw66 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t95 _ _) <|
    R_st (g99 _ _) <|
    R_st (t149 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4086 : ∀ c c', Sends [] c c' → RB .E (app win4086 c) (app win4087 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw48 (app iw0 c0))) (app gw97 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4087 : ∀ c c', Sends [] c c' → RB .E (app win4087 c) (app win4088 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw48 (app iw0 c0))) (app gw44 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t113 _ _) <|
    R_st (g90 _ _) <|
    R_st (t86 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4088 : ∀ c c', Sends [] c c' → RB .E (app win4088 c) (app win4089 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw79 (app iw0 c0))) (app gw66 (app tw30 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t140 _ _) <|
    R_st (g99 _ _) <|
    R_st (t131 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4089 : ∀ c c', Sends [] c c' → RB .E (app win4089 c) (app win4090 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw30 (app iw0 c0))) (app gw97 (app tw30 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4090 : ∀ c c', Sends [] c c' → RB .E (app win4090 c) (app win4091 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw30 (app iw0 c0))) (app gw44 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t104 _ _) <|
    R_st (g90 _ _) <|
    R_st (t158 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4091 : ∀ c c', Sends [] c c' → RB .E (app win4091 c) (app win4092 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw67 (app iw0 c0))) (app gw66 (app tw94 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t128 _ _) <|
    R_st (g99 _ _) <|
    R_st (t101 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4092 : ∀ c c', Sends [] c c' → RB .E (app win4092 c) (app win4093 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw94 (app iw0 c0))) (app gw97 (app tw94 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4093 : ∀ c c', Sends [] c c' → RB .E (app win4093 c) (app win4094 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw94 (app iw0 c0))) (app gw44 (app tw18 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t155 _ _) <|
    R_st (g90 _ _) <|
    R_st (t119 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4094 : ∀ c c', Sends [] c c' → RB .E (app win4094 c) (app win4095 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw18 (app iw0 c0))) (app gw66 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t92 _ _) <|
    R_st (g99 _ _) <|
    R_st (t146 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4095 : ∀ c c', Sends [] c c' → RB .E (app win4095 c) (app win4096 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw76 (app iw0 c0))) (app gw97 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4096 : ∀ c c', Sends [] c c' → RB .E (app win4096 c) (app win4097 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw76 (app iw0 c0))) (app gw44 (app tw103 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t137 _ _) <|
    R_st (g90 _ _) <|
    R_st (t110 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4097 : ∀ c c', Sends [] c c' → RB .E (app win4097 c) (app win4098 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw103 (app iw0 c0))) (app gw66 (app tw26 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t164 _ _) <|
    R_st (g99 _ _) <|
    R_st (t127 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4098 : ∀ c c', Sends [] c c' → RB .E (app win4098 c) (app win4099 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw26 (app iw0 c0))) (app gw97 (app tw26 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4099 : ∀ c c', Sends [] c c' → RB .E (app win4099 c) (app win4100 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw26 (app iw0 c0))) (app gw44 (app tw53 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t100 _ _) <|
    R_st (g90 _ _) <|
    R_st (t154 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4100 : ∀ c c', Sends [] c c' → RB .E (app win4100 c) (app win4101 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw53 (app iw0 c0))) (app gw66 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t118 _ _) <|
    R_st (g99 _ _) <|
    R_st (t91 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4101 : ∀ c c', Sends [] c c' → RB .E (app win4101 c) (app win4102 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw84 (app iw0 c0))) (app gw97 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4102 : ∀ c c', Sends [] c c' → RB .E (app win4102 c) (app win4103 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw84 (app iw0 c0))) (app gw44 (app tw35 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t145 _ _) <|
    R_st (g90 _ _) <|
    R_st (t136 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4103 : ∀ c c', Sends [] c c' → RB .E (app win4103 c) (app win4104 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw35 (app iw0 c0))) (app gw66 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t109 _ _) <|
    R_st (g99 _ _) <|
    R_st (t163 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4104 : ∀ c c', Sends [] c c' → RB .E (app win4104 c) (app win4105 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw62 (app iw0 c0))) (app gw97 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4105 : ∀ c c', Sends [] c c' → RB .E (app win4105 c) (app win4106 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw62 (app iw0 c0))) (app gw44 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t124 _ _) <|
    R_st (g90 _ _) <|
    R_st (t97 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4106 : ∀ c c', Sends [] c c' → RB .E (app win4106 c) (app win4107 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw90 (app iw0 c0))) (app gw66 (app tw14 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t151 _ _) <|
    R_st (g99 _ _) <|
    R_st (t115 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4107 : ∀ c c', Sends [] c c' → RB .E (app win4107 c) (app win4108 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw14 (app iw0 c0))) (app gw97 (app tw14 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4108 : ∀ c c', Sends [] c c' → RB .E (app win4108 c) (app win4109 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw14 (app iw0 c0))) (app gw44 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t88 _ _) <|
    R_st (g90 _ _) <|
    R_st (t142 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4109 : ∀ c c', Sends [] c c' → RB .E (app win4109 c) (app win4110 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw72 (app iw0 c0))) (app gw66 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t133 _ _) <|
    R_st (g99 _ _) <|
    R_st (t106 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4110 : ∀ c c', Sends [] c c' → RB .E (app win4110 c) (app win4111 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw99 (app iw0 c0))) (app gw97 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4111 : ∀ c c', Sends [] c c' → RB .E (app win4111 c) (app win4112 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw99 (app iw0 c0))) (app gw44 (app tw29 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t160 _ _) <|
    R_st (g90 _ _) <|
    R_st (t130 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4112 : ∀ c c', Sends [] c c' → RB .E (app win4112 c) (app win4113 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw29 (app iw0 c0))) (app gw66 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t103 _ _) <|
    R_st (g99 _ _) <|
    R_st (t157 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4113 : ∀ c c', Sends [] c c' → RB .E (app win4113 c) (app win4114 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw56 (app iw0 c0))) (app gw97 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4114 : ∀ c c', Sends [] c c' → RB .E (app win4114 c) (app win4115 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw56 (app iw0 c0))) (app gw44 (app tw87 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t121 _ _) <|
    R_st (g90 _ _) <|
    R_st (t94 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4115 : ∀ c c', Sends [] c c' → RB .E (app win4115 c) (app win4116 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw87 (app iw0 c0))) (app gw66 (app tw38 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t148 _ _) <|
    R_st (g99 _ _) <|
    R_st (t139 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4116 : ∀ c c', Sends [] c c' → RB .E (app win4116 c) (app win4117 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw38 (app iw0 c0))) (app gw97 (app tw38 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4117 : ∀ c c', Sends [.A, .A, .A, .A, .A, .A, .A, .A] c c' → RB .E (app win4117 c) (app win4118 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  have e : c8 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw38 (app iw0 c0))) (app gw44 (app tw65 (app iw0 c8)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t112 _ _) <|
    R_st (g90 _ _) <|
    R_st (t166 _ _) <|
    R_st (i1 _ _) <|
    R_snd h0 fun q hq => R_st (i6 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i7 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i8 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i9 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i12 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i13 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i15 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4118 : ∀ c c', Sends [] c c' → RB .E (app win4118 c) (app win4119 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw65 (app iw0 c0))) (app gw66 (app tw92 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t126 _ _) <|
    R_st (g99 _ _) <|
    R_st (t99 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4119 : ∀ c c', Sends [] c c' → RB .E (app win4119 c) (app win4120 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw92 (app iw0 c0))) (app gw97 (app tw92 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4120 : ∀ c c', Sends [] c c' → RB .E (app win4120 c) (app win4121 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw92 (app iw0 c0))) (app gw44 (app tw16 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t153 _ _) <|
    R_st (g90 _ _) <|
    R_st (t117 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4121 : ∀ c c', Sends [] c c' → RB .E (app win4121 c) (app win4122 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw16 (app iw0 c0))) (app gw66 (app tw74 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t90 _ _) <|
    R_st (g99 _ _) <|
    R_st (t144 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4122 : ∀ c c', Sends [] c c' → RB .E (app win4122 c) (app win4123 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw74 (app iw0 c0))) (app gw97 (app tw74 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4123 : ∀ c c', Sends [] c c' → RB .E (app win4123 c) (app win4124 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw74 (app iw0 c0))) (app gw44 (app tw101 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t135 _ _) <|
    R_st (g90 _ _) <|
    R_st (t108 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4124 : ∀ c c', Sends [] c c' → RB .E (app win4124 c) (app win4125 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw101 (app iw0 c0))) (app gw66 (app tw22 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t162 _ _) <|
    R_st (g99 _ _) <|
    R_st (t123 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4125 : ∀ c c', Sends [] c c' → RB .E (app win4125 c) (app win4126 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw22 (app iw0 c0))) (app gw97 (app tw22 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4126 : ∀ c c', Sends [] c c' → RB .E (app win4126 c) (app win4127 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw22 (app iw0 c0))) (app gw44 (app tw49 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t96 _ _) <|
    R_st (g90 _ _) <|
    R_st (t150 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4127 : ∀ c c', Sends [] c c' → RB .E (app win4127 c) (app win4128 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw49 (app iw0 c0))) (app gw66 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t114 _ _) <|
    R_st (g99 _ _) <|
    R_st (t87 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4128 : ∀ c c', Sends [] c c' → RB .E (app win4128 c) (app win4129 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw80 (app iw0 c0))) (app gw97 (app tw80 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4129 : ∀ c c', Sends [] c c' → RB .E (app win4129 c) (app win4130 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw80 (app iw0 c0))) (app gw44 (app tw31 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t141 _ _) <|
    R_st (g90 _ _) <|
    R_st (t132 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4130 : ∀ c c', Sends [] c c' → RB .E (app win4130 c) (app win4131 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw31 (app iw0 c0))) (app gw66 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t105 _ _) <|
    R_st (g99 _ _) <|
    R_st (t159 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4131 : ∀ c c', Sends [] c c' → RB .E (app win4131 c) (app win4132 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw68 (app iw0 c0))) (app gw97 (app tw68 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4132 : ∀ c c', Sends [] c c' → RB .E (app win4132 c) (app win4133 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw68 (app iw0 c0))) (app gw44 (app tw95 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t129 _ _) <|
    R_st (g90 _ _) <|
    R_st (t102 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4133 : ∀ c c', Sends [] c c' → RB .E (app win4133 c) (app win4134 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw95 (app iw0 c0))) (app gw66 (app tw19 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t156 _ _) <|
    R_st (g99 _ _) <|
    R_st (t120 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4134 : ∀ c c', Sends [] c c' → RB .E (app win4134 c) (app win4135 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw19 (app iw0 c0))) (app gw97 (app tw19 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4135 : ∀ c c', Sends [] c c' → RB .E (app win4135 c) (app win4136 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw19 (app iw0 c0))) (app gw44 (app tw77 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t93 _ _) <|
    R_st (g90 _ _) <|
    R_st (t147 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4136 : ∀ c c', Sends [] c c' → RB .E (app win4136 c) (app win4137 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw77 (app iw0 c0))) (app gw66 (app tw104 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t138 _ _) <|
    R_st (g99 _ _) <|
    R_st (t111 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4137 : ∀ c c', Sends [] c c' → RB .E (app win4137 c) (app win4138 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw104 (app iw0 c0))) (app gw97 (app tw104 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4138 : ∀ c c', Sends [] c c' → RB .E (app win4138 c) (app win4139 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw104 (app iw0 c0))) (app gw44 (app tw24 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t165 _ _) <|
    R_st (g90 _ _) <|
    R_st (t125 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4139 : ∀ c c', Sends [] c c' → RB .E (app win4139 c) (app win4140 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw24 (app iw0 c0))) (app gw66 (app tw51 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t98 _ _) <|
    R_st (g99 _ _) <|
    R_st (t152 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4140 : ∀ c c', Sends [] c c' → RB .E (app win4140 c) (app win4141 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw51 (app iw0 c0))) (app gw97 (app tw51 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4141 : ∀ c c', Sends [] c c' → RB .E (app win4141 c) (app win4142 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw51 (app iw0 c0))) (app gw44 (app tw82 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t116 _ _) <|
    R_st (g90 _ _) <|
    R_st (t89 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4142 : ∀ c c', Sends [] c c' → RB .E (app win4142 c) (app win4143 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw82 (app iw0 c0))) (app gw66 (app tw33 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t143 _ _) <|
    R_st (g99 _ _) <|
    R_st (t134 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4143 : ∀ c c', Sends [] c c' → RB .E (app win4143 c) (app win4144 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw33 (app iw0 c0))) (app gw97 (app tw33 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4144 : ∀ c c', Sends [] c c' → RB .E (app win4144 c) (app win4145 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw33 (app iw0 c0))) (app gw44 (app tw60 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t107 _ _) <|
    R_st (g90 _ _) <|
    R_st (t161 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4145 : ∀ c c', Sends [] c c' → RB .E (app win4145 c) (app win4146 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw60 (app iw0 c0))) (app gw66 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t122 _ _) <|
    R_st (g99 _ _) <|
    R_st (t95 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4146 : ∀ c c', Sends [] c c' → RB .E (app win4146 c) (app win4147 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw88 (app iw0 c0))) (app gw97 (app tw88 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4147 : ∀ c c', Sends [] c c' → RB .E (app win4147 c) (app win4148 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw88 (app iw0 c0))) (app gw44 (app tw12 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t149 _ _) <|
    R_st (g90 _ _) <|
    R_st (t113 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4148 : ∀ c c', Sends [] c c' → RB .E (app win4148 c) (app win4149 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw12 (app iw0 c0))) (app gw66 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t86 _ _) <|
    R_st (g99 _ _) <|
    R_st (t140 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4149 : ∀ c c', Sends [] c c' → RB .E (app win4149 c) (app win4150 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw70 (app iw0 c0))) (app gw97 (app tw70 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4150 : ∀ c c', Sends [] c c' → RB .E (app win4150 c) (app win4151 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw70 (app iw0 c0))) (app gw44 (app tw97 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t131 _ _) <|
    R_st (g90 _ _) <|
    R_st (t104 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4151 : ∀ c c', Sends [] c c' → RB .E (app win4151 c) (app win4152 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw97 (app iw0 c0))) (app gw66 (app tw27 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t158 _ _) <|
    R_st (g99 _ _) <|
    R_st (t128 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4152 : ∀ c c', Sends [] c c' → RB .E (app win4152 c) (app win4153 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw27 (app iw0 c0))) (app gw97 (app tw27 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4153 : ∀ c c', Sends [] c c' → RB .E (app win4153 c) (app win4154 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw27 (app iw0 c0))) (app gw44 (app tw54 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t101 _ _) <|
    R_st (g90 _ _) <|
    R_st (t155 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4154 : ∀ c c', Sends [] c c' → RB .E (app win4154 c) (app win4155 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw54 (app iw0 c0))) (app gw66 (app tw85 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t119 _ _) <|
    R_st (g99 _ _) <|
    R_st (t92 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4155 : ∀ c c', Sends [] c c' → RB .E (app win4155 c) (app win4156 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw85 (app iw0 c0))) (app gw97 (app tw85 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4156 : ∀ c c', Sends [] c c' → RB .E (app win4156 c) (app win4157 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw85 (app iw0 c0))) (app gw44 (app tw36 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t146 _ _) <|
    R_st (g90 _ _) <|
    R_st (t137 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4157 : ∀ c c', Sends [] c c' → RB .E (app win4157 c) (app win4158 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw36 (app iw0 c0))) (app gw66 (app tw66 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t110 _ _) <|
    R_st (g99 _ _) <|
    R_st (t164 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4158 : ∀ c c', Sends [] c c' → RB .E (app win4158 c) (app win4159 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw66 (app iw0 c0))) (app gw97 (app tw66 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4159 : ∀ c c', Sends [] c c' → RB .E (app win4159 c) (app win4160 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw66 (app iw0 c0))) (app gw44 (app tw93 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t127 _ _) <|
    R_st (g90 _ _) <|
    R_st (t100 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4160 : ∀ c c', Sends [] c c' → RB .E (app win4160 c) (app win4161 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw93 (app iw0 c0))) (app gw66 (app tw17 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t154 _ _) <|
    R_st (g99 _ _) <|
    R_st (t118 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4161 : ∀ c c', Sends [] c c' → RB .E (app win4161 c) (app win4162 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw17 (app iw0 c0))) (app gw97 (app tw17 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4162 : ∀ c c', Sends [] c c' → RB .E (app win4162 c) (app win4163 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw17 (app iw0 c0))) (app gw44 (app tw75 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t91 _ _) <|
    R_st (g90 _ _) <|
    R_st (t145 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4163 : ∀ c c', Sends [] c c' → RB .E (app win4163 c) (app win4164 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw75 (app iw0 c0))) (app gw66 (app tw102 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t136 _ _) <|
    R_st (g99 _ _) <|
    R_st (t109 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4164 : ∀ c c', Sends [] c c' → RB .E (app win4164 c) (app win4165 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw102 (app iw0 c0))) (app gw97 (app tw102 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4165 : ∀ c c', Sends [] c c' → RB .E (app win4165 c) (app win4166 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw102 (app iw0 c0))) (app gw44 (app tw23 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t163 _ _) <|
    R_st (g90 _ _) <|
    R_st (t124 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4166 : ∀ c c', Sends [] c c' → RB .E (app win4166 c) (app win4167 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw23 (app iw0 c0))) (app gw66 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t97 _ _) <|
    R_st (g99 _ _) <|
    R_st (t151 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4167 : ∀ c c', Sends [] c c' → RB .E (app win4167 c) (app win4168 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw50 (app iw0 c0))) (app gw97 (app tw50 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4168 : ∀ c c', Sends [] c c' → RB .E (app win4168 c) (app win4169 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw50 (app iw0 c0))) (app gw44 (app tw81 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t115 _ _) <|
    R_st (g90 _ _) <|
    R_st (t88 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4169 : ∀ c c', Sends [] c c' → RB .E (app win4169 c) (app win4170 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw81 (app iw0 c0))) (app gw66 (app tw32 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t142 _ _) <|
    R_st (g99 _ _) <|
    R_st (t133 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4170 : ∀ c c', Sends [] c c' → RB .E (app win4170 c) (app win4171 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw32 (app iw0 c0))) (app gw97 (app tw32 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4171 : ∀ c c', Sends [] c c' → RB .E (app win4171 c) (app win4172 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw32 (app iw0 c0))) (app gw44 (app tw69 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t106 _ _) <|
    R_st (g90 _ _) <|
    R_st (t160 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4172 : ∀ c c', Sends [] c c' → RB .E (app win4172 c) (app win4173 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw69 (app iw0 c0))) (app gw66 (app tw96 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t130 _ _) <|
    R_st (g99 _ _) <|
    R_st (t103 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4173 : ∀ c c', Sends [] c c' → RB .E (app win4173 c) (app win4174 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw96 (app iw0 c0))) (app gw97 (app tw96 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4174 : ∀ c c', Sends [] c c' → RB .E (app win4174 c) (app win4175 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw96 (app iw0 c0))) (app gw44 (app tw20 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t157 _ _) <|
    R_st (g90 _ _) <|
    R_st (t121 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4175 : ∀ c c', Sends [] c c' → RB .E (app win4175 c) (app win4176 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw20 (app iw0 c0))) (app gw66 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t94 _ _) <|
    R_st (g99 _ _) <|
    R_st (t148 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4176 : ∀ c c', Sends [] c c' → RB .E (app win4176 c) (app win4177 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw78 (app iw0 c0))) (app gw97 (app tw78 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4177 : ∀ c c', Sends [] c c' → RB .E (app win4177 c) (app win4178 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw78 (app iw0 c0))) (app gw44 (app tw105 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t139 _ _) <|
    R_st (g90 _ _) <|
    R_st (t112 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4178 : ∀ c c', Sends [.A, .A, .A, .A, .A, .A, .A, .A] c c' → RB .E (app win4178 c) (app win4179 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  have e : c8 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw105 (app iw0 c0))) (app gw66 (app tw25 (app iw0 c8)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t166 _ _) <|
    R_st (i1 _ _) <|
    R_snd h0 fun q hq => R_st (i6 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i7 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i8 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i9 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i12 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i13 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i15 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g99 _ _) <|
    R_st (t126 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4179 : ∀ c c', Sends [] c c' → RB .E (app win4179 c) (app win4180 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw25 (app iw0 c0))) (app gw97 (app tw25 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4180 : ∀ c c', Sends [] c c' → RB .E (app win4180 c) (app win4181 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw25 (app iw0 c0))) (app gw44 (app tw52 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t99 _ _) <|
    R_st (g90 _ _) <|
    R_st (t153 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4181 : ∀ c c', Sends [] c c' → RB .E (app win4181 c) (app win4182 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw52 (app iw0 c0))) (app gw66 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t117 _ _) <|
    R_st (g99 _ _) <|
    R_st (t90 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4182 : ∀ c c', Sends [] c c' → RB .E (app win4182 c) (app win4183 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw83 (app iw0 c0))) (app gw97 (app tw83 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4183 : ∀ c c', Sends [] c c' → RB .E (app win4183 c) (app win4184 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw83 (app iw0 c0))) (app gw44 (app tw34 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t144 _ _) <|
    R_st (g90 _ _) <|
    R_st (t135 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4184 : ∀ c c', Sends [] c c' → RB .E (app win4184 c) (app win4185 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw34 (app iw0 c0))) (app gw66 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t108 _ _) <|
    R_st (g99 _ _) <|
    R_st (t162 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4185 : ∀ c c', Sends [] c c' → RB .E (app win4185 c) (app win4186 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw61 (app iw0 c0))) (app gw97 (app tw61 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4186 : ∀ c c', Sends [] c c' → RB .E (app win4186 c) (app win4187 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw61 (app iw0 c0))) (app gw44 (app tw89 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t123 _ _) <|
    R_st (g90 _ _) <|
    R_st (t96 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4187 : ∀ c c', Sends [] c c' → RB .E (app win4187 c) (app win4188 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw89 (app iw0 c0))) (app gw66 (app tw13 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t150 _ _) <|
    R_st (g99 _ _) <|
    R_st (t114 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4188 : ∀ c c', Sends [] c c' → RB .E (app win4188 c) (app win4189 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw13 (app iw0 c0))) (app gw97 (app tw13 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4189 : ∀ c c', Sends [] c c' → RB .E (app win4189 c) (app win4190 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw13 (app iw0 c0))) (app gw44 (app tw71 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t87 _ _) <|
    R_st (g90 _ _) <|
    R_st (t141 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4190 : ∀ c c', Sends [] c c' → RB .E (app win4190 c) (app win4191 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw71 (app iw0 c0))) (app gw66 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t132 _ _) <|
    R_st (g99 _ _) <|
    R_st (t105 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4191 : ∀ c c', Sends [] c c' → RB .E (app win4191 c) (app win4192 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw98 (app iw0 c0))) (app gw97 (app tw98 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4192 : ∀ c c', Sends [] c c' → RB .E (app win4192 c) (app win4193 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw98 (app iw0 c0))) (app gw44 (app tw28 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t159 _ _) <|
    R_st (g90 _ _) <|
    R_st (t129 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4193 : ∀ c c', Sends [] c c' → RB .E (app win4193 c) (app win4194 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw28 (app iw0 c0))) (app gw66 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t102 _ _) <|
    R_st (g99 _ _) <|
    R_st (t156 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4194 : ∀ c c', Sends [] c c' → RB .E (app win4194 c) (app win4195 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw55 (app iw0 c0))) (app gw97 (app tw55 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4195 : ∀ c c', Sends [] c c' → RB .E (app win4195 c) (app win4196 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw55 (app iw0 c0))) (app gw44 (app tw86 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t120 _ _) <|
    R_st (g90 _ _) <|
    R_st (t93 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4196 : ∀ c c', Sends [] c c' → RB .E (app win4196 c) (app win4197 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw86 (app iw0 c0))) (app gw66 (app tw37 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t147 _ _) <|
    R_st (g99 _ _) <|
    R_st (t138 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4197 : ∀ c c', Sends [] c c' → RB .E (app win4197 c) (app win4198 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw37 (app iw0 c0))) (app gw97 (app tw37 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4198 : ∀ c c', Sends [] c c' → RB .E (app win4198 c) (app win4199 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw37 (app iw0 c0))) (app gw44 (app tw64 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t111 _ _) <|
    R_st (g90 _ _) <|
    R_st (t165 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4199 : ∀ c c', Sends [] c c' → RB .E (app win4199 c) (app win4200 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw64 (app iw0 c0))) (app gw66 (app tw91 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t125 _ _) <|
    R_st (g99 _ _) <|
    R_st (t98 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4200 : ∀ c c', Sends [] c c' → RB .E (app win4200 c) (app win4201 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw91 (app iw0 c0))) (app gw97 (app tw91 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4201 : ∀ c c', Sends [] c c' → RB .E (app win4201 c) (app win4202 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw91 (app iw0 c0))) (app gw44 (app tw15 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t152 _ _) <|
    R_st (g90 _ _) <|
    R_st (t116 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4202 : ∀ c c', Sends [] c c' → RB .E (app win4202 c) (app win4203 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw15 (app iw0 c0))) (app gw66 (app tw73 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t89 _ _) <|
    R_st (g99 _ _) <|
    R_st (t143 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4203 : ∀ c c', Sends [] c c' → RB .E (app win4203 c) (app win4204 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw73 (app iw0 c0))) (app gw97 (app tw73 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4204 : ∀ c c', Sends [] c c' → RB .E (app win4204 c) (app win4205 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw73 (app iw0 c0))) (app gw44 (app tw100 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t134 _ _) <|
    R_st (g90 _ _) <|
    R_st (t107 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4205 : ∀ c c', Sends [] c c' → RB .E (app win4205 c) (app win4206 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw100 (app iw0 c0))) (app gw66 (app tw21 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t161 _ _) <|
    R_st (g99 _ _) <|
    R_st (t122 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4206 : ∀ c c', Sends [] c c' → RB .E (app win4206 c) (app win4207 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw21 (app iw0 c0))) (app gw97 (app tw21 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4207 : ∀ c c', Sends [] c c' → RB .E (app win4207 c) (app win4208 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw21 (app iw0 c0))) (app gw44 (app tw48 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t95 _ _) <|
    R_st (g90 _ _) <|
    R_st (t149 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4208 : ∀ c c', Sends [] c c' → RB .E (app win4208 c) (app win4209 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw48 (app iw0 c0))) (app gw66 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t113 _ _) <|
    R_st (g99 _ _) <|
    R_st (t86 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4209 : ∀ c c', Sends [] c c' → RB .E (app win4209 c) (app win4210 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw79 (app iw0 c0))) (app gw97 (app tw79 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4210 : ∀ c c', Sends [] c c' → RB .E (app win4210 c) (app win4211 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw79 (app iw0 c0))) (app gw44 (app tw30 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t140 _ _) <|
    R_st (g90 _ _) <|
    R_st (t131 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4211 : ∀ c c', Sends [] c c' → RB .E (app win4211 c) (app win4212 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw30 (app iw0 c0))) (app gw66 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t104 _ _) <|
    R_st (g99 _ _) <|
    R_st (t158 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4212 : ∀ c c', Sends [] c c' → RB .E (app win4212 c) (app win4213 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw67 (app iw0 c0))) (app gw97 (app tw67 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4213 : ∀ c c', Sends [] c c' → RB .E (app win4213 c) (app win4214 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw67 (app iw0 c0))) (app gw44 (app tw94 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t128 _ _) <|
    R_st (g90 _ _) <|
    R_st (t101 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4214 : ∀ c c', Sends [] c c' → RB .E (app win4214 c) (app win4215 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw94 (app iw0 c0))) (app gw66 (app tw18 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t155 _ _) <|
    R_st (g99 _ _) <|
    R_st (t119 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4215 : ∀ c c', Sends [] c c' → RB .E (app win4215 c) (app win4216 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw18 (app iw0 c0))) (app gw97 (app tw18 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4216 : ∀ c c', Sends [] c c' → RB .E (app win4216 c) (app win4217 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw18 (app iw0 c0))) (app gw44 (app tw76 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t92 _ _) <|
    R_st (g90 _ _) <|
    R_st (t146 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4217 : ∀ c c', Sends [] c c' → RB .E (app win4217 c) (app win4218 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw76 (app iw0 c0))) (app gw66 (app tw103 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t137 _ _) <|
    R_st (g99 _ _) <|
    R_st (t110 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4218 : ∀ c c', Sends [] c c' → RB .E (app win4218 c) (app win4219 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw103 (app iw0 c0))) (app gw97 (app tw103 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4219 : ∀ c c', Sends [] c c' → RB .E (app win4219 c) (app win4220 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw103 (app iw0 c0))) (app gw44 (app tw26 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t164 _ _) <|
    R_st (g90 _ _) <|
    R_st (t127 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4220 : ∀ c c', Sends [] c c' → RB .E (app win4220 c) (app win4221 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw26 (app iw0 c0))) (app gw66 (app tw53 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t100 _ _) <|
    R_st (g99 _ _) <|
    R_st (t154 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4221 : ∀ c c', Sends [] c c' → RB .E (app win4221 c) (app win4222 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw53 (app iw0 c0))) (app gw97 (app tw53 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4222 : ∀ c c', Sends [] c c' → RB .E (app win4222 c) (app win4223 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw53 (app iw0 c0))) (app gw44 (app tw84 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t118 _ _) <|
    R_st (g90 _ _) <|
    R_st (t91 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4223 : ∀ c c', Sends [] c c' → RB .E (app win4223 c) (app win4224 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw84 (app iw0 c0))) (app gw66 (app tw35 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t145 _ _) <|
    R_st (g99 _ _) <|
    R_st (t136 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4224 : ∀ c c', Sends [] c c' → RB .E (app win4224 c) (app win4225 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw35 (app iw0 c0))) (app gw97 (app tw35 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4225 : ∀ c c', Sends [] c c' → RB .E (app win4225 c) (app win4226 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw35 (app iw0 c0))) (app gw44 (app tw62 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t109 _ _) <|
    R_st (g90 _ _) <|
    R_st (t163 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4226 : ∀ c c', Sends [] c c' → RB .E (app win4226 c) (app win4227 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw62 (app iw0 c0))) (app gw66 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t124 _ _) <|
    R_st (g99 _ _) <|
    R_st (t97 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4227 : ∀ c c', Sends [] c c' → RB .E (app win4227 c) (app win4228 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw90 (app iw0 c0))) (app gw97 (app tw90 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4228 : ∀ c c', Sends [] c c' → RB .E (app win4228 c) (app win4229 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw90 (app iw0 c0))) (app gw44 (app tw14 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t151 _ _) <|
    R_st (g90 _ _) <|
    R_st (t115 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4229 : ∀ c c', Sends [] c c' → RB .E (app win4229 c) (app win4230 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw14 (app iw0 c0))) (app gw66 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t88 _ _) <|
    R_st (g99 _ _) <|
    R_st (t142 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4230 : ∀ c c', Sends [] c c' → RB .E (app win4230 c) (app win4231 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw72 (app iw0 c0))) (app gw97 (app tw72 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4231 : ∀ c c', Sends [] c c' → RB .E (app win4231 c) (app win4232 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw72 (app iw0 c0))) (app gw44 (app tw99 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t133 _ _) <|
    R_st (g90 _ _) <|
    R_st (t106 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4232 : ∀ c c', Sends [] c c' → RB .E (app win4232 c) (app win4233 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw99 (app iw0 c0))) (app gw66 (app tw29 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t160 _ _) <|
    R_st (g99 _ _) <|
    R_st (t130 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4233 : ∀ c c', Sends [] c c' → RB .E (app win4233 c) (app win4234 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw29 (app iw0 c0))) (app gw97 (app tw29 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4234 : ∀ c c', Sends [] c c' → RB .E (app win4234 c) (app win4235 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw29 (app iw0 c0))) (app gw44 (app tw56 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t103 _ _) <|
    R_st (g90 _ _) <|
    R_st (t157 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4235 : ∀ c c', Sends [] c c' → RB .E (app win4235 c) (app win4236 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw56 (app iw0 c0))) (app gw66 (app tw87 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t121 _ _) <|
    R_st (g99 _ _) <|
    R_st (t94 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4236 : ∀ c c', Sends [] c c' → RB .E (app win4236 c) (app win4237 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw66 (app tw87 (app iw0 c0))) (app gw97 (app tw87 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g140 _ _) <|
    Reaches.refl _

theorem bounce4237 : ∀ c c', Sends [] c c' → RB .E (app win4237 c) (app win4238 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw97 (app tw87 (app iw0 c0))) (app gw44 (app tw38 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g171 _ _) <|
    R_st (t148 _ _) <|
    R_st (g90 _ _) <|
    R_st (t139 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4238 : ∀ c c', Sends [.A, .A, .A, .A, .A, .A, .A, .A] c c' → RB .E (app win4238 c) (app win3996 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  have e : c8 = c' := h.nil_eq
  subst e
  show RB .E (app gw44 (app tw38 (app iw0 c0))) (app gw66 (app tw65 (app iw0 c8)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g118 _ _) <|
    R_st (t112 _ _) <|
    R_st (g99 _ _) <|
    R_st (t166 _ _) <|
    R_st (i1 _ _) <|
    R_snd h0 fun q hq => R_st (i6 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i7 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i8 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i9 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i12 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i13 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i15 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4239 : ∀ c c', Sends [] c c' → RB .E (app win4239 c) (app win4240 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw50 (app tw65 (app iw0 c0))) (app gw81 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g124 _ _) <|
    Reaches.refl _

theorem bounce4240 : ∀ c c', Sends [] c c' → RB .E (app win4240 c) (app win4241 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw81 (app tw65 (app iw0 c0))) (app gw28 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g155 _ _) <|
    Reaches.refl _

theorem bounce4241 : ∀ c c', Sends [] c c' → RB .E (app win4241 c) (app win4242 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw28 (app tw65 (app iw0 c0))) (app gw62 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g102 _ _) <|
    Reaches.refl _

theorem bounce4242 : ∀ c c', Sends [] c c' → RB .E (app win4242 c) (app win4243 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw62 (app tw65 (app iw0 c0))) (app gw93 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g136 _ _) <|
    Reaches.refl _

theorem bounce4243 : ∀ c c', Sends [] c c' → RB .E (app win4243 c) (app win4244 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw93 (app tw65 (app iw0 c0))) (app gw37 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g167 _ _) <|
    Reaches.refl _

theorem bounce4244 : ∀ c c', Sends [] c c' → RB .E (app win4244 c) (app win3996 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw37 (app tw65 (app iw0 c0))) (app gw66 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g111 _ _) <|
    Reaches.refl _

theorem bounce4245 : ∀ c c', Sends [] c c' → RB .E (app win4245 c) (app win4246 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw51 (app tw65 (app iw0 c0))) (app gw82 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g125 _ _) <|
    Reaches.refl _

theorem bounce4246 : ∀ c c', Sends [] c c' → RB .E (app win4246 c) (app win4247 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw82 (app tw65 (app iw0 c0))) (app gw29 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g156 _ _) <|
    Reaches.refl _

theorem bounce4247 : ∀ c c', Sends [] c c' → RB .E (app win4247 c) (app win4248 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw29 (app tw65 (app iw0 c0))) (app gw63 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g103 _ _) <|
    Reaches.refl _

theorem bounce4248 : ∀ c c', Sends [] c c' → RB .E (app win4248 c) (app win4249 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw63 (app tw65 (app iw0 c0))) (app gw94 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g137 _ _) <|
    Reaches.refl _

theorem bounce4249 : ∀ c c', Sends [] c c' → RB .E (app win4249 c) (app win4250 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw94 (app tw65 (app iw0 c0))) (app gw38 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g168 _ _) <|
    Reaches.refl _

theorem bounce4250 : ∀ c c', Sends [] c c' → RB .E (app win4250 c) (app win4251 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw38 (app tw65 (app iw0 c0))) (app gw67 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g112 _ _) <|
    Reaches.refl _

theorem bounce4251 : ∀ c c', Sends [] c c' → RB .E (app win4251 c) (app win4252 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw67 (app tw65 (app iw0 c0))) (app gw98 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g141 _ _) <|
    Reaches.refl _

theorem bounce4252 : ∀ c c', Sends [.E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E] c c' → RB .E (app win4252 c) (app win4118 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  obtain ⟨c9, h8, h⟩ := h.uncons
  obtain ⟨c10, h9, h⟩ := h.uncons
  obtain ⟨c11, h10, h⟩ := h.uncons
  obtain ⟨c12, h11, h⟩ := h.uncons
  obtain ⟨c13, h12, h⟩ := h.uncons
  obtain ⟨c14, h13, h⟩ := h.uncons
  obtain ⟨c15, h14, h⟩ := h.uncons
  obtain ⟨c16, h15, h⟩ := h.uncons
  obtain ⟨c17, h16, h⟩ := h.uncons
  obtain ⟨c18, h17, h⟩ := h.uncons
  obtain ⟨c19, h18, h⟩ := h.uncons
  obtain ⟨c20, h19, h⟩ := h.uncons
  obtain ⟨c21, h20, h⟩ := h.uncons
  obtain ⟨c22, h21, h⟩ := h.uncons
  obtain ⟨c23, h22, h⟩ := h.uncons
  obtain ⟨c24, h23, h⟩ := h.uncons
  obtain ⟨c25, h24, h⟩ := h.uncons
  obtain ⟨c26, h25, h⟩ := h.uncons
  obtain ⟨c27, h26, h⟩ := h.uncons
  obtain ⟨c28, h27, h⟩ := h.uncons
  obtain ⟨c29, h28, h⟩ := h.uncons
  obtain ⟨c30, h29, h⟩ := h.uncons
  obtain ⟨c31, h30, h⟩ := h.uncons
  obtain ⟨c32, h31, h⟩ := h.uncons
  have e : c32 = c' := h.nil_eq
  subst e
  show RB .E (app gw98 (app tw65 (app iw0 c0))) (app gw44 (app tw65 (app iw0 c32)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g172 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h0 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g87 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h8 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h9 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h10 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h11 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h12 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h13 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h14 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h15 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g88 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h16 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h17 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h18 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h19 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h20 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h21 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h22 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h23 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g89 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h24 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h25 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h26 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h27 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h28 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h29 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h30 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h31 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4253 : ∀ c c', Sends [] c c' → RB .E (app win4253 c) (app win4254 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw52 (app tw65 (app iw0 c0))) (app gw83 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g126 _ _) <|
    Reaches.refl _

theorem bounce4254 : ∀ c c', Sends [] c c' → RB .E (app win4254 c) (app win4255 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw83 (app tw65 (app iw0 c0))) (app gw30 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g157 _ _) <|
    Reaches.refl _

theorem bounce4255 : ∀ c c', Sends [] c c' → RB .E (app win4255 c) (app win3993 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw30 (app tw65 (app iw0 c0))) (app gw65 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g104 _ _) <|
    Reaches.refl _

theorem bounce4256 : ∀ c c', Sends [] c c' → RB .E (app win4256 c) (app win4257 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw53 (app tw65 (app iw0 c0))) (app gw84 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g127 _ _) <|
    Reaches.refl _

theorem bounce4257 : ∀ c c', Sends [] c c' → RB .E (app win4257 c) (app win4258 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw84 (app tw65 (app iw0 c0))) (app gw31 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g158 _ _) <|
    Reaches.refl _

theorem bounce4258 : ∀ c c', Sends [] c c' → RB .E (app win4258 c) (app win3996 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw31 (app tw65 (app iw0 c0))) (app gw66 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g105 _ _) <|
    Reaches.refl _

theorem bounce4259 : ∀ c c', Sends [] c c' → RB .E (app win4259 c) (app win4260 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw54 (app tw65 (app iw0 c0))) (app gw85 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g128 _ _) <|
    Reaches.refl _

theorem bounce4260 : ∀ c c', Sends [] c c' → RB .E (app win4260 c) (app win4261 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw85 (app tw65 (app iw0 c0))) (app gw32 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g159 _ _) <|
    Reaches.refl _

theorem bounce4261 : ∀ c c', Sends [] c c' → RB .E (app win4261 c) (app win4251 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw32 (app tw65 (app iw0 c0))) (app gw67 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g106 _ _) <|
    Reaches.refl _

theorem bounce4262 : ∀ c c', Sends [] c c' → RB .E (app win4262 c) (app win4263 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw55 (app tw65 (app iw0 c0))) (app gw86 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g129 _ _) <|
    Reaches.refl _

theorem bounce4263 : ∀ c c', Sends [] c c' → RB .E (app win4263 c) (app win4264 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw86 (app tw65 (app iw0 c0))) (app gw33 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g160 _ _) <|
    Reaches.refl _

theorem bounce4264 : ∀ c c', Sends [] c c' → RB .E (app win4264 c) (app win4265 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw33 (app tw65 (app iw0 c0))) (app gw68 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g107 _ _) <|
    Reaches.refl _

theorem bounce4265 : ∀ c c', Sends [] c c' → RB .E (app win4265 c) (app win4266 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw68 (app tw65 (app iw0 c0))) (app gw99 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g142 _ _) <|
    Reaches.refl _

theorem bounce4266 : ∀ c c', Sends [.E, .E, .E, .E, .E, .E, .E, .E] c c' → RB .E (app win4266 c) (app win4267 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  have e : c8 = c' := h.nil_eq
  subst e
  show RB .E (app gw99 (app tw65 (app iw0 c0))) (app gw45 (app tw65 (app iw0 c8)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g173 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h0 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g85 _ _) <|
    Reaches.refl _

theorem bounce4267 : ∀ c c', Sends [.E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E] c c' → RB .E (app win4267 c) (app win3996 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  obtain ⟨c9, h8, h⟩ := h.uncons
  obtain ⟨c10, h9, h⟩ := h.uncons
  obtain ⟨c11, h10, h⟩ := h.uncons
  obtain ⟨c12, h11, h⟩ := h.uncons
  obtain ⟨c13, h12, h⟩ := h.uncons
  obtain ⟨c14, h13, h⟩ := h.uncons
  obtain ⟨c15, h14, h⟩ := h.uncons
  obtain ⟨c16, h15, h⟩ := h.uncons
  obtain ⟨c17, h16, h⟩ := h.uncons
  obtain ⟨c18, h17, h⟩ := h.uncons
  obtain ⟨c19, h18, h⟩ := h.uncons
  obtain ⟨c20, h19, h⟩ := h.uncons
  obtain ⟨c21, h20, h⟩ := h.uncons
  obtain ⟨c22, h21, h⟩ := h.uncons
  obtain ⟨c23, h22, h⟩ := h.uncons
  obtain ⟨c24, h23, h⟩ := h.uncons
  obtain ⟨c25, h24, h⟩ := h.uncons
  obtain ⟨c26, h25, h⟩ := h.uncons
  obtain ⟨c27, h26, h⟩ := h.uncons
  obtain ⟨c28, h27, h⟩ := h.uncons
  obtain ⟨c29, h28, h⟩ := h.uncons
  obtain ⟨c30, h29, h⟩ := h.uncons
  obtain ⟨c31, h30, h⟩ := h.uncons
  obtain ⟨c32, h31, h⟩ := h.uncons
  have e : c32 = c' := h.nil_eq
  subst e
  show RB .E (app gw45 (app tw65 (app iw0 c0))) (app gw66 (app tw65 (app iw0 c32)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g119 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h0 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g96 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h8 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h9 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h10 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h11 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h12 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h13 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h14 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h15 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g97 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h16 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h17 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h18 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h19 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h20 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h21 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h22 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h23 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g98 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h24 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h25 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h26 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h27 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h28 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h29 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h30 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h31 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4268 : ∀ c c', Sends [] c c' → RB .E (app win4268 c) (app win4269 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw56 (app tw65 (app iw0 c0))) (app gw87 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g130 _ _) <|
    Reaches.refl _

theorem bounce4269 : ∀ c c', Sends [] c c' → RB .E (app win4269 c) (app win4270 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw87 (app tw65 (app iw0 c0))) (app gw34 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g161 _ _) <|
    Reaches.refl _

theorem bounce4270 : ∀ c c', Sends [] c c' → RB .E (app win4270 c) (app win4271 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw34 (app tw65 (app iw0 c0))) (app gw69 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g108 _ _) <|
    Reaches.refl _

theorem bounce4271 : ∀ c c', Sends [] c c' → RB .E (app win4271 c) (app win4272 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw69 (app tw65 (app iw0 c0))) (app gw100 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g143 _ _) <|
    Reaches.refl _

theorem bounce4272 : ∀ c c', Sends [.E, .E, .E, .E, .E, .E, .E, .E] c c' → RB .E (app win4272 c) (app win4273 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  have e : c8 = c' := h.nil_eq
  subst e
  show RB .E (app gw100 (app tw65 (app iw0 c0))) (app gw43 (app tw65 (app iw0 c8)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g174 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h0 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g86 _ _) <|
    Reaches.refl _

theorem bounce4273 : ∀ c c', Sends [] c c' → RB .E (app win4273 c) (app win4274 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw43 (app tw65 (app iw0 c0))) (app gw64 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g117 _ _) <|
    Reaches.refl _

theorem bounce4274 : ∀ c c', Sends [] c c' → RB .E (app win4274 c) (app win4275 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw64 (app tw65 (app iw0 c0))) (app gw95 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g138 _ _) <|
    Reaches.refl _

theorem bounce4275 : ∀ c c', Sends [] c c' → RB .E (app win4275 c) (app win4118 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw95 (app tw65 (app iw0 c0))) (app gw44 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g169 _ _) <|
    Reaches.refl _

theorem bounce4276 : ∀ c c', Sends [] c c' → RB .E (app win4276 c) (app win4277 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw57 (app tw65 (app iw0 c0))) (app gw88 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g131 _ _) <|
    Reaches.refl _

theorem bounce4277 : ∀ c c', Sends [] c c' → RB .E (app win4277 c) (app win4278 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw88 (app tw65 (app iw0 c0))) (app gw35 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g162 _ _) <|
    Reaches.refl _

theorem bounce4278 : ∀ c c', Sends [] c c' → RB .E (app win4278 c) (app win4279 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw35 (app tw65 (app iw0 c0))) (app gw70 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g109 _ _) <|
    Reaches.refl _

theorem bounce4279 : ∀ c c', Sends [] c c' → RB .E (app win4279 c) (app win4280 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw70 (app tw65 (app iw0 c0))) (app gw101 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g144 _ _) <|
    Reaches.refl _

theorem bounce4280 : ∀ c c', Sends [.E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E] c c' → RB .E (app win4280 c) (app win4118 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  obtain ⟨c9, h8, h⟩ := h.uncons
  obtain ⟨c10, h9, h⟩ := h.uncons
  obtain ⟨c11, h10, h⟩ := h.uncons
  obtain ⟨c12, h11, h⟩ := h.uncons
  obtain ⟨c13, h12, h⟩ := h.uncons
  obtain ⟨c14, h13, h⟩ := h.uncons
  obtain ⟨c15, h14, h⟩ := h.uncons
  obtain ⟨c16, h15, h⟩ := h.uncons
  have e : c16 = c' := h.nil_eq
  subst e
  show RB .E (app gw101 (app tw65 (app iw0 c0))) (app gw44 (app tw65 (app iw0 c16)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g175 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h0 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g84 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h8 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h9 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h10 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h11 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h12 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h13 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h14 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h15 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4281 : ∀ c c', Sends [] c c' → RB .E (app win4281 c) (app win4282 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw71 (app tw65 (app iw0 c0))) (app gw102 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g145 _ _) <|
    Reaches.refl _

theorem bounce4282 : ∀ c c', Sends [] c c' → RB .E (app win4282 c) (app win4283 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw102 (app tw65 (app iw0 c0))) (app gw48 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g176 _ _) <|
    Reaches.refl _

theorem bounce4283 : ∀ c c', Sends [.E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E] c c' → RB .E (app win4283 c) (app win3996 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  obtain ⟨c9, h8, h⟩ := h.uncons
  obtain ⟨c10, h9, h⟩ := h.uncons
  obtain ⟨c11, h10, h⟩ := h.uncons
  obtain ⟨c12, h11, h⟩ := h.uncons
  obtain ⟨c13, h12, h⟩ := h.uncons
  obtain ⟨c14, h13, h⟩ := h.uncons
  obtain ⟨c15, h14, h⟩ := h.uncons
  obtain ⟨c16, h15, h⟩ := h.uncons
  have e : c16 = c' := h.nil_eq
  subst e
  show RB .E (app gw48 (app tw65 (app iw0 c0))) (app gw66 (app tw65 (app iw0 c16)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g122 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h0 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g93 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h8 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h9 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h10 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h11 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h12 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h13 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h14 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h15 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g100 _ _) <|
    Reaches.refl _

theorem bounce4284 : ∀ c c', Sends [] c c' → RB .E (app win4284 c) (app win4285 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw72 (app tw65 (app iw0 c0))) (app gw103 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g146 _ _) <|
    Reaches.refl _

theorem bounce4285 : ∀ c c', Sends [] c c' → RB .E (app win4285 c) (app win4286 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw103 (app tw65 (app iw0 c0))) (app gw46 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g177 _ _) <|
    Reaches.refl _

theorem bounce4286 : ∀ c c', Sends [.E, .E, .E, .E, .E, .E, .E, .E] c c' → RB .E (app win4286 c) (app win4251 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  have e : c8 = c' := h.nil_eq
  subst e
  show RB .E (app gw46 (app tw65 (app iw0 c0))) (app gw67 (app tw65 (app iw0 c8)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g120 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h0 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g94 _ _) <|
    Reaches.refl _

theorem bounce4287 : ∀ c c', Sends [] c c' → RB .E (app win4287 c) (app win4288 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw73 (app tw65 (app iw0 c0))) (app gw104 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g147 _ _) <|
    Reaches.refl _

theorem bounce4288 : ∀ c c', Sends [.E, .E, .E, .E, .E, .E, .E, .E] c c' → RB .E (app win4288 c) (app win4289 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  have e : c8 = c' := h.nil_eq
  subst e
  show RB .E (app gw104 (app tw65 (app iw0 c0))) (app gw47 (app tw65 (app iw0 c8)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g178 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h0 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g82 _ _) <|
    Reaches.refl _

theorem bounce4289 : ∀ c c', Sends [.E, .E, .E, .E, .E, .E, .E, .E] c c' → RB .E (app win4289 c) (app win3993 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  have e : c8 = c' := h.nil_eq
  subst e
  show RB .E (app gw47 (app tw65 (app iw0 c0))) (app gw65 (app tw65 (app iw0 c8)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g121 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h0 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g95 _ _) <|
    Reaches.refl _

theorem bounce4290 : ∀ c c', Sends [] c c' → RB .E (app win4290 c) (app win4291 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw74 (app tw65 (app iw0 c0))) (app gw105 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g148 _ _) <|
    Reaches.refl _

theorem bounce4291 : ∀ c c', Sends [] c c' → RB .E (app win4291 c) (app win4292 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw105 (app tw65 (app iw0 c0))) (app gw41 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g179 _ _) <|
    Reaches.refl _

theorem bounce4292 : ∀ c c', Sends [] c c' → RB .E (app win4292 c) (app win4293 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw41 (app tw65 (app iw0 c0))) (app gw60 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g115 _ _) <|
    Reaches.refl _

theorem bounce4293 : ∀ c c', Sends [] c c' → RB .E (app win4293 c) (app win4294 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw60 (app tw65 (app iw0 c0))) (app gw91 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g134 _ _) <|
    Reaches.refl _

theorem bounce4294 : ∀ c c', Sends [] c c' → RB .E (app win4294 c) (app win4267 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw91 (app tw65 (app iw0 c0))) (app gw45 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g165 _ _) <|
    Reaches.refl _

theorem bounce4295 : ∀ c c', Sends [] c c' → RB .E (app win4295 c) (app win4296 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw75 (app tw65 (app iw0 c0))) (app gw106 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g149 _ _) <|
    Reaches.refl _

theorem bounce4296 : ∀ c c', Sends [] c c' → RB .E (app win4296 c) (app win4297 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw106 (app tw65 (app iw0 c0))) (app gw39 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g180 _ _) <|
    Reaches.refl _

theorem bounce4297 : ∀ c c', Sends [] c c' → RB .E (app win4297 c) (app win4298 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw39 (app tw65 (app iw0 c0))) (app gw58 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g113 _ _) <|
    Reaches.refl _

theorem bounce4298 : ∀ c c', Sends [] c c' → RB .E (app win4298 c) (app win4299 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw58 (app tw65 (app iw0 c0))) (app gw89 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g132 _ _) <|
    Reaches.refl _

theorem bounce4299 : ∀ c c', Sends [] c c' → RB .E (app win4299 c) (app win4273 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw89 (app tw65 (app iw0 c0))) (app gw43 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g163 _ _) <|
    Reaches.refl _

theorem bounce4300 : ∀ c c', Sends [] c c' → RB .E (app win4300 c) (app win4301 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw76 (app tw65 (app iw0 c0))) (app gw107 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g150 _ _) <|
    Reaches.refl _

theorem bounce4301 : ∀ c c', Sends [.E, .E, .E, .E, .E, .E, .E, .E] c c' → RB .E (app win4301 c) (app win4302 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  have e : c8 = c' := h.nil_eq
  subst e
  show RB .E (app gw107 (app tw65 (app iw0 c0))) (app gw40 (app tw65 (app iw0 c8)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g181 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h0 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g83 _ _) <|
    Reaches.refl _

theorem bounce4302 : ∀ c c', Sends [] c c' → RB .E (app win4302 c) (app win4303 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw40 (app tw65 (app iw0 c0))) (app gw59 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g114 _ _) <|
    Reaches.refl _

theorem bounce4303 : ∀ c c', Sends [] c c' → RB .E (app win4303 c) (app win4304 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw59 (app tw65 (app iw0 c0))) (app gw90 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g133 _ _) <|
    Reaches.refl _

theorem bounce4304 : ∀ c c', Sends [] c c' → RB .E (app win4304 c) (app win4118 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw90 (app tw65 (app iw0 c0))) (app gw44 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g164 _ _) <|
    Reaches.refl _

theorem bounce4305 : ∀ c c', Sends [] c c' → RB .E (app win4305 c) (app win4306 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw77 (app tw65 (app iw0 c0))) (app gw108 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g151 _ _) <|
    Reaches.refl _

theorem bounce4306 : ∀ c c', Sends [.E, .E, .E, .E, .E, .E, .E, .E] c c' → RB .E (app win4306 c) (app win4118 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  have e : c8 = c' := h.nil_eq
  subst e
  show RB .E (app gw108 (app tw65 (app iw0 c0))) (app gw44 (app tw65 (app iw0 c8)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g182 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h0 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g91 _ _) <|
    Reaches.refl _

theorem bounce4307 : ∀ c c', Sends [] c c' → RB .E (app win4307 c) (app win4308 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw78 (app tw65 (app iw0 c0))) (app gw109 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g152 _ _) <|
    Reaches.refl _

theorem bounce4308 : ∀ c c', Sends [] c c' → RB .E (app win4308 c) (app win4267 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw109 (app tw65 (app iw0 c0))) (app gw45 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g183 _ _) <|
    Reaches.refl _

theorem bounce4309 : ∀ c c', Sends [] c c' → RB .E (app win4309 c) (app win4310 c') := by
  intro c0 c' h
  have e : c0 = c' := h.nil_eq
  subst e
  show RB .E (app gw79 (app tw65 (app iw0 c0))) (app gw110 (app tw65 (app iw0 c0)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g153 _ _) <|
    Reaches.refl _

theorem bounce4310 : ∀ c c', Sends [.E, .E, .E, .E, .E, .E, .E, .E] c c' → RB .E (app win4310 c) (app win4273 c') := by
  intro c0 c' h
  obtain ⟨c1, h0, h⟩ := h.uncons
  obtain ⟨c2, h1, h⟩ := h.uncons
  obtain ⟨c3, h2, h⟩ := h.uncons
  obtain ⟨c4, h3, h⟩ := h.uncons
  obtain ⟨c5, h4, h⟩ := h.uncons
  obtain ⟨c6, h5, h⟩ := h.uncons
  obtain ⟨c7, h6, h⟩ := h.uncons
  obtain ⟨c8, h7, h⟩ := h.uncons
  have e : c8 = c' := h.nil_eq
  subst e
  show RB .E (app gw110 (app tw65 (app iw0 c0))) (app gw43 (app tw65 (app iw0 c8)))
  exact RB_of .B (.inl rfl) fun L =>
    R_st (g184 _ _) <|
    R_st (t60 _ _) <|
    R_st (i0 _ _) <|
    R_snd h0 fun q hq => R_st (i2 _ _ q hq) <|
    R_snd h1 fun q hq => R_st (i3 _ _ q hq) <|
    R_snd h2 fun q hq => R_st (i4 _ _ q hq) <|
    R_snd h3 fun q hq => R_st (i5 _ _ q hq) <|
    R_snd h4 fun q hq => R_st (i10 _ _ q hq) <|
    R_snd h5 fun q hq => R_st (i11 _ _ q hq) <|
    R_snd h6 fun q hq => R_st (i14 _ _ q hq) <|
    R_snd h7 fun q hq => R_st (i16 _ _ q hq) <|
    R_st (t9 _ _) <|
    R_st (g81 _ _) <|
    Reaches.refl _

/-! ## The graph as data -/

/-- A node: entry mode, exit state, the sends in order, its window, its successor's number. -/
structure BNode where
  mode : St
  exit : St
  sends : List St
  win : List Bool
  succ : Nat

/-- An orbit: the pre-period, then the cycle. -/
structure Orbit where
  pre : List Nat
  cyc : List Nat

/-- A binary tree of nodes. -/
inductive BTree where
  | leaf (n : BNode)
  | node (l r : BTree)

/-- The node at number `i` (bits of `i` lowest first pick the branch). -/
def BTree.get : BTree → Nat → BNode
  | .leaf n, _ => n
  | .node l r, i => cond (i % 2 == 0) (l.get (i / 2)) (r.get (i / 2))


end H154101
