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
FILES = ['Copy', 'Drain', 'Unnest', 'FuelGap', 'Boundary', 'NextAny']
NAMES = ("nest_head_zero_any nest_head_zero0_any nest_head_one_any eq_one_head_any p1_zero_head_any nest_head_even_any eq_even_head_any fuel_gap_head_any_any copy_even_f2_any "
         "copy_odd_f3_any copy_even copy_odd nest_head_odd_any eq_odd_head_any p1_even_head_any p2_odd_head_any drain_even drain_odd "
         "merge_even merge_odd fuel_gap_solo unnest_own1 unnest_own0 unnest_join1 unnest_join0 bot_start").split()
HEADS = "nest_head_zero nest_head_zero0 nest_head_one eq_one_head p1_zero_head nest_head_even eq_even_head fuel_gap_head_any copy_even_f2 copy_odd_f3 nest_head_odd eq_odd_head p1_even_head p2_odd_head".split()
NAMES += [h + "_solo" for h in HEADS]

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
theorem gapsh {h : Nat} {rest : List Nat} (hh : 1 ≤ h) (hr : ∀ g ∈ rest, 1 ≤ g) : ∀ g ∈ h :: rest, 1 ≤ g := by
  intro g hg
  rcases List.mem_cons.mp hg with e | e
  · omega
  · exact hr g e

/-- **A right block of two or more movers, a mover below the left block's top gap: every start is taken.**  Any
gap `c`, any run `a + 2` on Q, any fuel `f`, any next gap `h ≥ 1`. -/
theorem two_movers_taken (c a f h x : Nat) (hh : 1 ≤ h) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Z : Tape) :
    ∃ b, Taken (Cfgm false c (a + 2) (f :: h :: rest) (w0 (mv (x + 1) Z))) b := by
  rcases Nat.lt_or_ge f 2 with hf | hf
  · rcases Nat.eq_zero_or_pos f with rfl | hf0
    · -- fuel 0
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · exact ⟨_, .nest_head_zero0_any a h hh rest hr (mv (x + 1) Z)⟩
      · obtain ⟨y, rfl⟩ : ∃ y, c = y + 1 := ⟨c - 1, by omega⟩
        exact ⟨_, .nest_head_zero_any (a + 1) y h hh rest hr _⟩
    · -- fuel 1
      obtain rfl : f = 1 := by omega
      rcases Nat.lt_or_ge c 2 with hc | hc
      · rcases Nat.eq_zero_or_pos c with rfl | hc0
        · exact ⟨_, .p1_zero_head_any a h hh rest hr (mv (x + 1) Z)⟩
        · obtain rfl : c = 1 := by omega
          exact ⟨_, .eq_one_head_any (a + 1) h hh rest hr (mv (x + 1) Z)⟩
      · obtain ⟨y, rfl⟩ : ∃ y, c = y + 2 := ⟨c - 2, by omega⟩
        exact ⟨_, .nest_head_one_any (a + 1) y h hh rest hr _⟩
  · rcases Nat.mod_two_eq_zero_or_one f with he | ho
    · -- even fuel 2k + 2
      obtain ⟨k, rfl⟩ : ∃ k, f = 2 * k + 2 := ⟨(f - 2) / 2, by omega⟩
      rcases Nat.lt_or_ge c (2 * k) with h1 | h1
      · rcases Nat.mod_two_eq_zero_or_one c with ce | co
        · obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j := ⟨c / 2, by omega⟩
          obtain ⟨m, hm⟩ : ∃ m, 2 * k + 2 = m + 2 * j + 3 := ⟨2 * k + 2 - (2 * j + 3), by omega⟩
          rw [hm]
          exact ⟨_, .copy_even j m x a _ (gapsh hh hr) Z⟩
        · obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j + 1 := ⟨c / 2, by omega⟩
          rcases Nat.lt_or_ge (2 * j + 1 + 3) (2 * k + 2) with h2 | h2
          · obtain ⟨m, hm⟩ : ∃ m, 2 * k + 2 = m + 2 * j + 5 := ⟨2 * k + 2 - (2 * j + 5), by omega⟩
            rw [hm]
            exact ⟨_, .copy_odd j m x a _ (gapsh hh hr) Z⟩
          · obtain rfl : k = j + 1 := by omega
            exact ⟨_, .copy_odd_f3_any j h x a hh rest hr Z⟩
      · rcases Nat.lt_or_ge c (2 * k + 3) with h2 | h2
        · obtain rfl | rfl | rfl : c = 2 * k ∨ c = 2 * k + 1 ∨ c = 2 * k + 2 := by omega
          · exact ⟨_, .copy_even_f2_any k h x a hh rest hr (w0 Z)⟩
          · exact ⟨_, .fuel_gap_head_any_any (a + 1) k h hh rest hr (mv (x + 1) Z)⟩
          · exact ⟨_, .eq_even_head_any (a + 1) k h hh rest hr (mv (x + 1) Z)⟩
        · obtain ⟨y, rfl⟩ : ∃ y, c = y + 2 * k + 3 := ⟨c - (2 * k + 3), by omega⟩
          exact ⟨_, .nest_head_even_any (a + 1) k y h hh rest hr _⟩
    · -- odd fuel 2k + 3
      obtain ⟨k, rfl⟩ : ∃ k, f = 2 * k + 3 := ⟨(f - 3) / 2, by omega⟩
      rcases Nat.lt_or_ge c (2 * k + 1) with h1 | h1
      · rcases Nat.mod_two_eq_zero_or_one c with ce | co
        · obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j := ⟨c / 2, by omega⟩
          obtain ⟨m, hm⟩ : ∃ m, 2 * k + 3 = m + 2 * j + 3 := ⟨2 * k + 3 - (2 * j + 3), by omega⟩
          rw [hm]
          exact ⟨_, .copy_even j m x a _ (gapsh hh hr) Z⟩
        · obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j + 1 := ⟨c / 2, by omega⟩
          obtain ⟨m, hm⟩ : ∃ m, 2 * k + 3 = m + 2 * j + 5 := ⟨2 * k + 3 - (2 * j + 5), by omega⟩
          rw [hm]
          exact ⟨_, .copy_odd j m x a _ (gapsh hh hr) Z⟩
      · rcases Nat.lt_or_ge c (2 * k + 4) with h2 | h2
        · obtain rfl | rfl | rfl : c = 2 * k + 1 ∨ c = 2 * k + 2 ∨ c = 2 * k + 3 := by omega
          · exact ⟨_, .p2_odd_head_any (a + 1) k h x hh rest hr Z⟩
          · exact ⟨_, .p1_even_head_any (a + 1) k h hh rest hr (mv (x + 1) Z)⟩
          · exact ⟨_, .eq_odd_head_any (a + 1) k h hh rest hr (mv (x + 1) Z)⟩
        · obtain ⟨y, rfl⟩ : ∃ y, c = y + 2 * k + 4 := ⟨c - (2 * k + 4), by omega⟩
          exact ⟨_, .nest_head_odd_any (a + 1) k y h hh rest hr _⟩
'''

TAIL += r"""
/-- **Fuel under the gap, two or more movers on the right: every start is taken, whatever tape is below the left
block's top gap** (a nesting; the head theorems do not read below the gap). -/
theorem under_gap_taken (c a f h : Nat) (hh : 1 ≤ h) (hcf : f < c) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ b, Taken (Cfgm false c (a + 2) (f :: h :: rest) L) b := by
  rcases Nat.lt_or_ge f 2 with hf | hf
  · rcases Nat.eq_zero_or_pos f with rfl | hf0
    · obtain ⟨y, rfl⟩ : ∃ y, c = y + 1 := ⟨c - 1, by omega⟩
      exact ⟨_, .nest_head_zero_any (a + 1) y h hh rest hr _⟩
    · obtain rfl : f = 1 := by omega
      obtain ⟨y, rfl⟩ : ∃ y, c = y + 2 := ⟨c - 2, by omega⟩
      exact ⟨_, .nest_head_one_any (a + 1) y h hh rest hr _⟩
  · rcases Nat.mod_two_eq_zero_or_one f with he | ho
    · obtain ⟨k, rfl⟩ : ∃ k, f = 2 * k + 2 := ⟨(f - 2) / 2, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y, c = y + 2 * k + 3 := ⟨c - (2 * k + 3), by omega⟩
      exact ⟨_, .nest_head_even_any (a + 1) k y h hh rest hr _⟩
    · obtain ⟨k, rfl⟩ : ∃ k, f = 2 * k + 3 := ⟨(f - 3) / 2, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y, c = y + 2 * k + 4 := ⟨c - (2 * k + 4), by omega⟩
      exact ⟨_, .nest_head_odd_any (a + 1) k y h hh rest hr _⟩

/-- **A frozen bit `q` and a run of `m` pairs below the top gap, fuel at least the gap plus 2** (any right
block): taken, except that for an even gap the bit 1 needs a run of at least 2 pairs, and the bit 0 needs fuel
at least the gap plus 3 and a run of at least 1 pair. -/
theorem frozen_taken (q : Bool) (c a f m : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Y : Tape)
    (hf : c + 2 ≤ f) (h1 : c % 2 = 0 → q = true → 2 ≤ m) (h0 : c % 2 = 0 → q = false → c + 3 ≤ f ∧ 1 ≤ m) :
    ∃ b, Taken (Cfgm false c (a + 2) (f :: rest) (cons q (rep m [true, false] (w0 Y)))) b := by
  rcases Nat.mod_two_eq_zero_or_one c with ce | co
  · obtain ⟨k, rfl⟩ : ∃ k, c = 2 * k := ⟨c / 2, by omega⟩
    cases q with
    | true =>
      have := h1 ce rfl
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n, f = n + 2 * k + 2 := ⟨f - (2 * k + 2), by omega⟩
      exact ⟨_, .unnest_own1 a k m' n rest hr Y⟩
    | false =>
      have := h0 ce rfl
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n, f = n + 2 * k + 3 := ⟨f - (2 * k + 3), by omega⟩
      exact ⟨_, .unnest_own0 a k m' n rest hr Y⟩
  · obtain ⟨k, rfl⟩ : ∃ k, c = 2 * k + 1 := ⟨c / 2, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, f = n + 2 * k + 3 := ⟨f - (2 * k + 3), by omega⟩
    cases q with
    | true => exact ⟨_, .unnest_join1 a k m n rest hr Y⟩
    | false => exact ⟨_, .unnest_join0 a k m n rest hr Y⟩

/-- **The left end below, no gap left, fuel at least 3** (any right block): taken. -/
theorem left_end_taken (a f : Nat) (hf : 3 ≤ f) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) :
    ∃ b, Taken (Cfgm false 0 (a + 2) (f :: rest) Bot) b := by
  obtain ⟨n, rfl⟩ : ∃ n, f = n + 3 := ⟨f - 3, by omega⟩
  exact ⟨_, .bot_start a n rest hr⟩
"""

def solo_split(text, old_sig, new_sig, doc):
    """the same case split with no next mover: the `_solo` theorems"""
    i = text.index(old_sig)
    j = text.index('\n\n', i)
    t = text[i:j].replace(old_sig, new_sig).replace('(f :: h :: rest)', '[f]')
    t = re.sub(r'_any((?: \S+| \([^()]*\))*?) (h hh rest hr|h x a hh rest hr|h x hh rest hr)',
               lambda m: '_solo' + m.group(1) + m.group(2).replace('hh rest hr', '').replace('h ', ' ').rstrip().replace('  ', ' ').rstrip(), t)
    t = re.sub(r'_solo((?: \S+| \([^()]*\))*?) h$', r'_solo\1', t, flags=re.M)
    t = t.replace('_ (gapsh hh hr)', '[] (by simp)')
    assert 'hh' not in t and not re.search(r'\bh\b', t), re.findall(r'.*\bhh?\b.*', t)
    return '\n' + doc + '\n' + t + '\n'

TAIL += solo_split(TAIL, 'theorem two_movers_taken (c a f h x : Nat) (hh : 1 ≤ h) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Z : Tape)',
                   'theorem one_mover_taken (c a f x : Nat) (Z : Tape)',
                   """/-- **A right block of one mover, a mover below the left block's top gap: every start is taken.**  The same
case split as `two_movers_taken`, with the heads that have no next mover (`*_solo`): Q then walks on its own
frozen run or on the mover it has just made. -/""")
TAIL += solo_split(TAIL, 'theorem under_gap_taken (c a f h : Nat) (hh : 1 ≤ h) (hcf : f < c) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape)',
                   'theorem under_gap_taken_solo (c a f : Nat) (hcf : f < c) (L : Tape)',
                   """/-- **Fuel under the gap, one mover on the right: taken, whatever tape is below the top gap.** -/""")

TAIL += r"""
/-- **A mover below the left block's top gap: every start is taken**, for every gap, fuel, run on Q (at least 2)
and right block (every gap at least one pair). -/
theorem mover_below_taken (c a f x : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Z : Tape) :
    ∃ b, Taken (Cfgm false c (a + 2) (f :: rest) (w0 (mv (x + 1) Z))) b := by
  cases rest with
  | nil => exact one_mover_taken c a f x Z
  | cons h rest =>
    exact two_movers_taken c a f h x (hr h (by simp)) rest (fun g hg => hr g (by simp [hg])) Z

/-- **Fuel under the gap: every start is taken**, whatever lies below the gap. -/
theorem fuel_under_gap_taken (c a f : Nat) (hcf : f < c) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ b, Taken (Cfgm false c (a + 2) (f :: rest) L) b := by
  cases rest with
  | nil => exact under_gap_taken_solo c a f hcf L
  | cons h rest =>
    exact under_gap_taken c a f h (hr h (by simp)) hcf rest (fun g hg => hr g (by simp [hg])) L
"""

def main(path):
    st = statements()
    o = ['''import NextAny

/-!
# Which transfer starts a theorem takes

Generated by `py/gen_startcover.py` (`python3 py/gen_startcover.py lean/StartCover.lean`); do not edit by hand.

Every transfer start is one shape, `Cfgm false c n0 (f :: rest) L`: the left block's top gap `c`, the run `n0` on
Q, the fuel `f`, the other gaps of the right block, the tape below the top gap.  `Taken a b` lists the transfer
theorems of `Copy`, `Drain`, `Unnest`, `FuelGap`, `Boundary` and `NextAny` (the heads of `Nest`, `Boundary` and
`Cases` for every next gap) with their own starts and ends; `taken_runs` is those theorems again.  The theorems at
the end are case splits over all `c` and `f`:

* `mover_below_taken`: with a mover below the top gap, every start is taken, for every gap, fuel, run on Q (at
  least 2) and right block.  It joins `two_movers_taken` (a next mover with any gap of at least one pair) and
  `one_mover_taken` (the fuel mover alone, the heads `*_solo`).  No case is open.
* `fuel_under_gap_taken`: fuel under the gap: taken, whatever lies below the gap.
* `frozen_taken`, `left_end_taken`: a frozen bit and a run, or the left end, below the top gap, with enough fuel.

What this does not say: that the run only meets these shapes with these bounds, or what the tape looks like after
the step.  That is the whole-tape invariant, still open.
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
