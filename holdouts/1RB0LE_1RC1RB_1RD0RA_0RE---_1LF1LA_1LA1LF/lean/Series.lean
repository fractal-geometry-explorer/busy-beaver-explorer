import FarFirst

/-!
# Many sweeps of the bulk at once

Second layer of the certificate (`CERT_PLAN.md`).  A stream `f : Nat → Bool` is a power series over GF(2).  With
`D f = f + y f`, one sweep `Q c` of the bulk satisfies `D (Q c f) = y f + c` (`D_Q`), so after the sweeps `cs`
`D^n (Rn cs f) = y^n f + Cs cs` (`Dn_Rn`).  For `n = 2^t`, `D^n g = g + y^n g` (`Dn_pow2`), and that map is
injective on prefixes (`agree_of_Dk`): a candidate for `Rn cs f` that passes one shifted-XOR check is right.
`Q_succ` read backwards gives every earlier row from the last one.
-/

namespace H58953

abbrev Ser := Nat → Bool

def sh (f : Ser) : Ser
  | 0 => false
  | i + 1 => f i
def shn (k : Nat) (f : Ser) : Ser := fun i => if i < k then false else f (i - k)
def xr (f g : Ser) : Ser := fun i => bne (f i) (g i)
def zs : Ser := fun _ => false
/-- The constant series `c`. -/
def dl (c : Bool) : Ser
  | 0 => c
  | _ + 1 => false
def D (f : Ser) : Ser := xr f (sh f)
def Dn : Nat → Ser → Ser
  | 0, f => f
  | n + 1, f => D (Dn n f)
/-- One sweep of the bulk: `c`, then `c` XOR the letters so far (`qs` on streams). -/
def Q (c : Bool) (f : Ser) : Ser
  | 0 => c
  | i + 1 => bne (Q c f i) (f i)
/-- The sweeps `cs`, first one first. -/
def Rn : List Bool → Ser → Ser
  | [], f => f
  | c :: cs, f => Rn cs (Q c f)
/-- The constant part after the sweeps `cs`. -/
def Cs : List Bool → Ser
  | [] => zs
  | c :: cs => xr (shn cs.length (dl c)) (D (Cs cs))

theorem Q_succ (c : Bool) (f : Ser) (i : Nat) : f i = bne (Q c f (i + 1)) (Q c f i) := by
  show f i = bne (bne (Q c f i) (f i)) (Q c f i)
  cases Q c f i <;> cases f i <;> rfl

theorem D_Q (c : Bool) (f : Ser) : D (Q c f) = xr (sh f) (dl c) := by
  funext i
  cases i with
  | zero => show bne c false = bne false c; cases c <;> rfl
  | succ i =>
    show bne (bne (Q c f i) (f i)) (Q c f i) = bne (f i) false
    cases Q c f i <;> cases f i <;> rfl

theorem sh_xr (f g : Ser) : sh (xr f g) = xr (sh f) (sh g) := by
  funext i; cases i <;> rfl

theorem D_xr (f g : Ser) : D (xr f g) = xr (D f) (D g) := by
  funext i
  cases i with
  | zero => show bne (bne (f 0) (g 0)) false = bne (bne (f 0) false) (bne (g 0) false); cases f 0 <;> cases g 0 <;> rfl
  | succ i =>
    show bne (bne (f (i+1)) (g (i+1))) (bne (f i) (g i)) = bne (bne (f (i+1)) (f i)) (bne (g (i+1)) (g i))
    cases f (i+1) <;> cases g (i+1) <;> cases f i <;> cases g i <;> rfl

theorem shn_zero (f : Ser) : shn 0 f = f := by
  funext i; simp [shn]

theorem shn_succ (k : Nat) (f : Ser) : shn (k + 1) f = sh (shn k f) := by
  funext i
  cases i with
  | zero => simp [shn, sh]
  | succ i =>
    show (if i + 1 < k + 1 then false else f (i + 1 - (k + 1))) = (if i < k then false else f (i - k))
    have e : i + 1 - (k + 1) = i - k := by omega
    by_cases h : i < k
    · have h' : i + 1 < k + 1 := by omega
      simp [h, h']
    · have h' : ¬ (i + 1 < k + 1) := by omega
      simp [h, h', e]

theorem shn_xr (k : Nat) (f g : Ser) : shn k (xr f g) = xr (shn k f) (shn k g) := by
  funext i; simp only [shn, xr]; split <;> rfl

theorem D_sh (f : Ser) : D (sh f) = sh (D f) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem D_shn (k : Nat) (f : Ser) : D (shn k f) = shn k (D f) := by
  induction k with
  | zero => rw [shn_zero, shn_zero]
  | succ k ih => rw [shn_succ, shn_succ, D_sh, ih]

theorem Dn_xr (n : Nat) : ∀ f g : Ser, Dn n (xr f g) = xr (Dn n f) (Dn n g) := by
  induction n with
  | zero => intro f g; rfl
  | succ n ih => intro f g; simp only [Dn, ih, D_xr]

theorem Dn_shn (n k : Nat) : ∀ f : Ser, Dn n (shn k f) = shn k (Dn n f) := by
  induction n with
  | zero => intro f; rfl
  | succ n ih => intro f; simp only [Dn, ih, D_shn]

theorem Dn_add (a b : Nat) (f : Ser) : Dn (a + b) f = Dn a (Dn b f) := by
  induction a with
  | zero => simp [Dn]
  | succ a ih =>
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e]; simp only [Dn, ih]

theorem shn_shn (a b : Nat) (f : Ser) : shn a (shn b f) = shn (a + b) f := by
  induction a with
  | zero => rw [shn_zero]; simp
  | succ a ih =>
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e, shn_succ, shn_succ, ih]

/-- **Frobenius.**  `(1 + y)^(2^t) = 1 + y^(2^t)`. -/
theorem Dn_pow2 (t : Nat) : ∀ f : Ser, Dn (2 ^ t) f = xr f (shn (2 ^ t) f) := by
  induction t with
  | zero =>
    intro f
    show D f = xr f (shn 1 f)
    rw [shn_succ, shn_zero]; rfl
  | succ t ih =>
    intro f
    have e : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by omega
    rw [e, Dn_add, ih, ih, shn_xr, shn_shn]
    funext i
    simp only [xr]
    cases f i <;> cases shn (2 ^ t) f i <;> cases shn (2 ^ t + 2 ^ t) f i <;> rfl

theorem D_zs : D zs = zs := by
  funext i; cases i <;> rfl

theorem xr_zs (f : Ser) : xr f zs = f := by
  funext i; simp [xr, zs]

/-- **The sweeps `cs` in one equation.** -/
theorem Dn_Rn (cs : List Bool) : ∀ f : Ser, Dn cs.length (Rn cs f) = xr (shn cs.length f) (Cs cs) := by
  induction cs with
  | nil => intro f; simp [Dn, Rn, Cs, shn_zero, xr_zs]
  | cons c cs ih =>
    intro f
    show D (Dn cs.length (Rn cs (Q c f))) = xr (shn (cs.length + 1) f) (xr (shn cs.length (dl c)) (D (Cs cs)))
    have e1 : sh f = shn 1 f := by rw [shn_succ, shn_zero]
    have e : shn cs.length (sh f) = shn (cs.length + 1) f := by rw [e1, shn_shn]
    rw [ih, D_xr, D_shn, D_Q, shn_xr, e]
    funext i
    simp only [xr]
    cases shn (cs.length + 1) f i <;> cases shn cs.length (dl c) i <;> cases D (Cs cs) i <;> rfl

/-- `g + y^k g` determines `g` on every prefix (`k > 0`). -/
theorem agree_of_Dk (k M : Nat) (hk : 0 < k) (g h : Ser)
    (H : ∀ i, i < M → xr g (shn k g) i = xr h (shn k h) i) : ∀ i, i < M → g i = h i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have h1 := H i hi
    simp only [xr, shn] at h1
    by_cases hik : i < k
    · simp only [hik, ↓reduceIte] at h1
      revert h1; cases g i <;> cases h i <;> simp
    · simp only [hik, ↓reduceIte] at h1
      have h2 := ih (i - k) (by omega) (by omega)
      rw [h2] at h1
      revert h1; cases g i <;> cases h i <;> cases h (i - k) <;> simp

end H58953
