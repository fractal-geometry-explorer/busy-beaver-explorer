"""Generate lean/StartCover.lean: which transfer starts are taken by a theorem, as a Lean case split.

usage: python3 py/gen_startcover.py lean/StartCover.lean      (from the machine's folder)

`Taken a b` has one constructor per transfer theorem, with that theorem's own start and end (read from the Lean
files, so the two cannot drift apart).  The case split itself is arithmetic on the gap `c` and the fuel `f`
(parities and differences), which is what `omega` decides; the regular-set checker `TM/Cover.lean` cannot compare
two counters.
"""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, '..', 'lean')
FILES = ['Copy', 'Drain', 'Nest', 'Unnest', 'FuelGap', 'Boundary', 'Cases']
NAMES = ("nest_head_zero nest_head_zero0 nest_head_one eq_one_head p1_zero_head nest_head_even eq_even_head "
         "fuel_gap_head_any copy_even_f2 copy_odd_f3 copy_even copy_odd nest_head_odd eq_odd_head p1_even_head "
         "p2_odd_head drain_even drain_odd merge_even merge_odd fuel_gap_solo").split()

def statements():
    out = {}
    for f in FILES:
        s = open(os.path.join(LEAN, f + '.lean')).read()
        for m in re.finditer(r'^theorem (\w+)((?:(?!^theorem ).)*?):=', s, re.M | re.S):
            name, body = m.group(1), ' '.join(m.group(2).split())
            if name not in NAMES: continue
            binders, concl = body.split(' : ∃ s, steps s ', 1)
            # split `(START) = some END`: START is the first balanced bracket
            d = 0
            for i, ch in enumerate(concl):
                d += ch in '(⟨'; d -= ch in ')⟩'
                if d == 0: break
            start, rest = concl[:i + 1], concl[i + 1:]
            assert rest.startswith(' = some '), (name, rest[:30])
            end = rest[len(' = some '):]
            args = re.findall(r'\(([^:()]+) :', binders)
            out[name] = (binders, start, end, ' '.join(' '.join(args).split()))
    assert set(out) == set(NAMES), set(NAMES) - set(out)
    return out

TAIL = r'''
theorem gaps2 {n : Nat} {rest : List Nat} (hr : ∀ g ∈ rest, 1 ≤ g) : ∀ g ∈ (n + 2) :: rest, 1 ≤ g := by
  intro g hg
  rcases List.mem_cons.mp hg with h | h
  · omega
  · exact hr g h

/-- **A right block of two or more movers, next gap at least 2, a mover below the left block's top gap: every
start is taken.**  Any gap `c`, any run `a + 2` on Q, any fuel `f`. -/
theorem two_movers_taken (c a f n x : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Z : Tape) :
    ∃ b, Taken (Cfgm false c (a + 2) (f :: (n + 2) :: rest) (w0 (mv (x + 1) Z))) b := by
  rcases Nat.lt_or_ge f 2 with hf | hf
  · rcases Nat.eq_zero_or_pos f with rfl | hf0
    · -- fuel 0
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · exact ⟨_, .nest_head_zero0 a n rest hr (mv (x + 1) Z)⟩
      · obtain ⟨y, rfl⟩ : ∃ y, c = y + 1 := ⟨c - 1, by omega⟩
        exact ⟨_, .nest_head_zero (a + 1) y n rest hr _⟩
    · -- fuel 1
      obtain rfl : f = 1 := by omega
      rcases Nat.lt_or_ge c 2 with hc | hc
      · rcases Nat.eq_zero_or_pos c with rfl | hc0
        · exact ⟨_, .p1_zero_head a n rest hr (mv (x + 1) Z)⟩
        · obtain rfl : c = 1 := by omega
          exact ⟨_, .eq_one_head (a + 1) n rest hr (mv (x + 1) Z)⟩
      · obtain ⟨y, rfl⟩ : ∃ y, c = y + 2 := ⟨c - 2, by omega⟩
        exact ⟨_, .nest_head_one (a + 1) y n rest hr _⟩
  · rcases Nat.mod_two_eq_zero_or_one f with he | ho
    · -- even fuel 2k + 2
      obtain ⟨k, rfl⟩ : ∃ k, f = 2 * k + 2 := ⟨(f - 2) / 2, by omega⟩
      rcases Nat.lt_or_ge c (2 * k) with h1 | h1
      · rcases Nat.mod_two_eq_zero_or_one c with ce | co
        · obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j := ⟨c / 2, by omega⟩
          obtain ⟨m, hm⟩ : ∃ m, 2 * k + 2 = m + 2 * j + 3 := ⟨2 * k + 2 - (2 * j + 3), by omega⟩
          rw [hm]
          exact ⟨_, .copy_even j m x a _ (gaps2 hr) Z⟩
        · obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j + 1 := ⟨c / 2, by omega⟩
          rcases Nat.lt_or_ge (2 * j + 1 + 3) (2 * k + 2) with h2 | h2
          · obtain ⟨m, hm⟩ : ∃ m, 2 * k + 2 = m + 2 * j + 5 := ⟨2 * k + 2 - (2 * j + 5), by omega⟩
            rw [hm]
            exact ⟨_, .copy_odd j m x a _ (gaps2 hr) Z⟩
          · obtain rfl : k = j + 1 := by omega
            exact ⟨_, .copy_odd_f3 j n x a rest hr Z⟩
      · rcases Nat.lt_or_ge c (2 * k + 3) with h2 | h2
        · obtain rfl | rfl | rfl : c = 2 * k ∨ c = 2 * k + 1 ∨ c = 2 * k + 2 := by omega
          · exact ⟨_, .copy_even_f2 k n x a rest hr (w0 Z)⟩
          · exact ⟨_, .fuel_gap_head_any (a + 1) k n rest hr (mv (x + 1) Z)⟩
          · exact ⟨_, .eq_even_head (a + 1) k n rest hr (mv (x + 1) Z)⟩
        · obtain ⟨y, rfl⟩ : ∃ y, c = y + 2 * k + 3 := ⟨c - (2 * k + 3), by omega⟩
          exact ⟨_, .nest_head_even (a + 1) k y n rest hr _⟩
    · -- odd fuel 2k + 3
      obtain ⟨k, rfl⟩ : ∃ k, f = 2 * k + 3 := ⟨(f - 3) / 2, by omega⟩
      rcases Nat.lt_or_ge c (2 * k + 1) with h1 | h1
      · rcases Nat.mod_two_eq_zero_or_one c with ce | co
        · obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j := ⟨c / 2, by omega⟩
          obtain ⟨m, hm⟩ : ∃ m, 2 * k + 3 = m + 2 * j + 3 := ⟨2 * k + 3 - (2 * j + 3), by omega⟩
          rw [hm]
          exact ⟨_, .copy_even j m x a _ (gaps2 hr) Z⟩
        · obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j + 1 := ⟨c / 2, by omega⟩
          obtain ⟨m, hm⟩ : ∃ m, 2 * k + 3 = m + 2 * j + 5 := ⟨2 * k + 3 - (2 * j + 5), by omega⟩
          rw [hm]
          exact ⟨_, .copy_odd j m x a _ (gaps2 hr) Z⟩
      · rcases Nat.lt_or_ge c (2 * k + 4) with h2 | h2
        · obtain rfl | rfl | rfl : c = 2 * k + 1 ∨ c = 2 * k + 2 ∨ c = 2 * k + 3 := by omega
          · exact ⟨_, .p2_odd_head (a + 1) k n x rest hr Z⟩
          · exact ⟨_, .p1_even_head (a + 1) k n rest hr (mv (x + 1) Z)⟩
          · exact ⟨_, .eq_odd_head (a + 1) k n rest hr (mv (x + 1) Z)⟩
        · obtain ⟨y, rfl⟩ : ∃ y, c = y + 2 * k + 4 := ⟨c - (2 * k + 4), by omega⟩
          exact ⟨_, .nest_head_odd (a + 1) k y n rest hr _⟩

/-- The starts with a right block of one mover that no theorem of the list takes: fuel 0 or 1; even fuel with the
gap from 3 below it to 2 above it (except the proved case fuel = gap + 1 with run 4 and two pairs below); odd fuel
with the gap from 2 below it to 1 above it. -/
def Open1 (c a f x : Nat) : Prop :=
  f ≤ 1 ∨ (f % 2 = 0 ∧ f ≤ c + 3 ∧ c ≤ f + 2 ∧ (a ≠ 2 ∨ f ≠ c + 1 ∨ x = 0)) ∨ (f % 2 = 1 ∧ f ≤ c + 2 ∧ c ≤ f + 1)

instance (c a f x : Nat) : Decidable (Open1 c a f x) := by unfold Open1; infer_instance

/-- **A right block of one mover, a mover below: every start is taken or is in the open list.** -/
theorem one_mover_taken_or_open (c a f x : Nat) (Z : Tape) :
    (∃ b, Taken (Cfgm false c (a + 2) [f] (w0 (mv (x + 1) Z))) b) ∨ Open1 c a f x := by
  refine if ho : Open1 c a f x then Or.inr ho else Or.inl ?_
  · have hf : ¬f ≤ 1 := fun h => ho (Or.inl h)
    have he : ¬(f % 2 = 0 ∧ f ≤ c + 3 ∧ c ≤ f + 2 ∧ (a ≠ 2 ∨ f ≠ c + 1 ∨ x = 0)) := fun h => ho (Or.inr (Or.inl h))
    have hodd : ¬(f % 2 = 1 ∧ f ≤ c + 2 ∧ c ≤ f + 1) := fun h => ho (Or.inr (Or.inr h))
    rcases Nat.mod_two_eq_zero_or_one f with fe | fo
    · obtain ⟨k, rfl⟩ : ∃ k, f = 2 * k + 2 := ⟨(f - 2) / 2, by omega⟩
      rcases Nat.lt_or_ge (c + 3) (2 * k + 2) with h1 | h1
      · rcases Nat.mod_two_eq_zero_or_one c with ce | co
        · obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j := ⟨c / 2, by omega⟩
          obtain ⟨m, hm⟩ : ∃ m, 2 * k + 2 = m + 2 * j + 3 := ⟨2 * k + 2 - (2 * j + 3), by omega⟩
          rw [hm]
          exact ⟨_, .copy_even j m x a [] (by simp) Z⟩
        · obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j + 1 := ⟨c / 2, by omega⟩
          obtain ⟨m, hm⟩ : ∃ m, 2 * k + 2 = m + 2 * j + 5 := ⟨2 * k + 2 - (2 * j + 5), by omega⟩
          rw [hm]
          exact ⟨_, .copy_odd j m x a [] (by simp) Z⟩
      · rcases Nat.lt_or_ge (2 * k + 2 + 2) c with h2 | h2
        · obtain ⟨y, rfl⟩ : ∃ y, c = y + 2 * k + 5 := ⟨c - (2 * k + 5), by omega⟩
          rcases Nat.mod_two_eq_zero_or_one a with ae | ao
          · obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b := ⟨a / 2, by omega⟩
            exact ⟨_, .drain_even b k y _⟩
          · obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b + 1 := ⟨a / 2, by omega⟩
            exact ⟨_, .merge_even b k y _⟩
        · obtain ⟨rfl, hc, hx⟩ : a = 2 ∧ 2 * k + 2 = c + 1 ∧ 1 ≤ x := by omega
          obtain rfl : c = 2 * k + 1 := by omega
          obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
          exact ⟨_, .fuel_gap_solo k m Z⟩
    · obtain ⟨k, rfl⟩ : ∃ k, f = 2 * k + 3 := ⟨(f - 3) / 2, by omega⟩
      rcases Nat.lt_or_ge (c + 2) (2 * k + 3) with h1 | h1
      · rcases Nat.mod_two_eq_zero_or_one c with ce | co
        · obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j := ⟨c / 2, by omega⟩
          obtain ⟨m, hm⟩ : ∃ m, 2 * k + 3 = m + 2 * j + 3 := ⟨2 * k + 3 - (2 * j + 3), by omega⟩
          rw [hm]
          exact ⟨_, .copy_even j m x a [] (by simp) Z⟩
        · obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j + 1 := ⟨c / 2, by omega⟩
          obtain ⟨m, hm⟩ : ∃ m, 2 * k + 3 = m + 2 * j + 5 := ⟨2 * k + 3 - (2 * j + 5), by omega⟩
          rw [hm]
          exact ⟨_, .copy_odd j m x a [] (by simp) Z⟩
      · have h2 : 2 * k + 3 + 1 < c := by omega
        obtain ⟨y, rfl⟩ : ∃ y, c = y + 2 * k + 5 := ⟨c - (2 * k + 5), by omega⟩
        rcases Nat.mod_two_eq_zero_or_one a with ae | ao
        · obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b := ⟨a / 2, by omega⟩
          exact ⟨_, .merge_odd b k y _⟩
        · obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b + 1 := ⟨a / 2, by omega⟩
          exact ⟨_, .drain_odd b k y _⟩
'''

def main(path):
    st = statements()
    o = ['''import Cases

/-!
# Which transfer starts a theorem takes

Generated by `py/gen_startcover.py` (`python3 py/gen_startcover.py lean/StartCover.lean`); do not edit by hand.

Every transfer start is one shape, `Cfgm false c n0 (f :: rest) L`: the left block's top gap `c`, the run `n0` on
Q, the fuel `f`, the other gaps of the right block, the tape below the top gap.  `Taken a b` lists the transfer
theorems of `Copy`, `Drain`, `Nest`, `Unnest`, `FuelGap`, `Boundary` and `Cases` with their own starts and ends;
`taken_runs` is those theorems again.  The two theorems at the end are the case split over all `c` and `f`:

* `two_movers_taken`: with a mover below and a right block of two or more movers whose next gap is at least 2,
  every start is taken, for every gap, fuel and run on Q (at least 2).  No case is open there.
* `one_mover_taken_or_open`: with a right block of one mover, every start is taken or lies in `Open1`, the
  explicit list of fuel and gap combinations that have no theorem yet.

What this does not say: that the run only meets these shapes (a next gap of 1, a frozen bit or the left end below
the top gap are other shapes), or what the tape looks like after the step.  That is the whole-tape invariant,
still open.
-/

namespace H71372
open TM

/-- `Taken a b`: a transfer theorem has the start `a` and the end `b`. -/
inductive Taken : Config → Config → Prop''']
    for n in NAMES:
        b, s, e, _ = st[n]
        o.append(f'  | {n} {b} :\n      Taken {s}\n        {e}')
    o.append('''
/-- A taken start runs to its end: the theorem named by the constructor. -/
theorem taken_runs {a b : Config} (h : Taken a b) : ∃ s, steps s a = some b := by
  cases h with''')
    for n in NAMES:
        args = st[n][3]
        o.append(f'  | {n} {args} => exact H71372.{n} {args}')
    o.append(TAIL)
    o.append('end H71372')
    open(path, 'w').write('\n'.join(o) + '\n')

if __name__ == '__main__':
    main(sys.argv[1])
