# What DeepMind's cryptids PR 121 teaches (23 December 2026)

[cryptids PR 121](https://github.com/google-deepmind/cryptids/pull/121) (Bortlesboat, opened 23 December, open, base
`b4d84c3`) adds 504 lines to DeepMind's stack reduction of `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA`. It is a reformulation, not a decision, and nothing
was compiled here.

## What it proves

Every drain of the left stack starts at a *chain start* `C(0, 2, L, 0, [0])` where every entry of `L` is odd. The
first one is `L = [5, 5, 1]`, after 44 accelerated steps. From a chain start a cascade `B_0 = 2`,
`B_(i+1) = c_i + B_i / 2` runs until the first odd `B`, and then a pure shift sweep follows. Together they give the
next chain start (`cycleList`). With `V(L) = sum c_i 2^i + 2^|L|` (`cycleValue`), each cascade step halves
`B + 2V(L)`, so:

- `cycleNext_eq_none_iff`: a cycle halts exactly when `1 + V(L)` is a power of two;
- `isHalt_iff_exists_pow_two`: the machine halts iff the orbit of `[5, 5, 1]` under `cycleNext` reaches such a stack.

This matches our page. The cascade is our halving chain (`W(2^j q) -> W(q)`, with a halt at a power of two), and
the shift sweep is the "long sweep" that our page left unproved. Our page already had a full reduction in Lean,
`F10.halts_iff` with the map `F10.nxt` on block lists (`F10-doubling/`). PR 121 adds the closed form: one number
`V(L)` and one test.

## What we checked (trusted Python, `holdouts/1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA/py/cycle_pr121.py`)

The script is a port of `cycleList` and `cycleValue` and reproduces the two `example`s of the Lean file.

1. **Only the tail matters.** The stack is a long run of ones followed by a short *tail* `T` (4 to 11 entries,
   first entry at least 3). Since `V(1^k ++ T) = 2^k - 1 + 2^k V(T)`, we have `1 + V(L) = 2^k (1 + V(T))`, so the
   machine halts iff `1 + V(T)` is a power of two. The leading ones are irrelevant.
2. **The tail stays small.** `1 + V(T)` has 17 bits at cycle 5,000 and 20 to 22 bits at cycles 20,000 to 40,000. It
   grows about linearly in the number of cycles: `sum(L)` gains exactly 4 in 94% of cycles.
3. **No residue obstruction.** The odd part of `1 + V(T)` is spread evenly modulo 3, 5, 7, 9, 15, 17 and 31, with
   the class of 1 included (20,000 cycles). So no small modulus rules out a power of two.
4. **A weak race.** If `1 + V(T)` behaved like a random number of size `N ≈ 26·i` at cycle `i`, a cycle would hit
   a power of two with chance about `log2(N)/N`. Between cycles 21 and 40,000 that adds up to about 3.5 expected
   hits, and none occurs (probability about 3% under that model). The sum diverges like `(ln i)^2`, so the random
   model alone does not predict non-halting. Either some structure keeps `1 + V(T)` off the powers of two, or a
   halt comes very late. DeepMind's README calls the machine "probviously non-halting (weak race)".

## Lessons

1. **A closed-form halting test beats a map.** Our `F10.nxt` reduction and PR 121's `cycleNext` are the same
   dynamics. PR 121's single number `V(L)` shows that the question lives in a short tail of 4 to 11 numbers, about
   20 bits in all.
2. **A residue argument is not available at small moduli.** A non-halting proof needs an invariant on the tail
   itself, such as a set of tails closed under the cycle map that avoids `1 + V(T) = 2^k`. Since the tail is a few
   numbers that grow linearly, that is a counter-machine closure question.

## Follow-ups

1. Derive the cycle map on the tail alone, `(k, T) -> (k', T')`. Then look for a closed description of the tails,
   for example linear inequalities between consecutive entries in the style of PR 158, that excludes
   `1 + V(T) = 2^k`.
2. Prove in Lean that `F10.nxt` and PR 121's `cycleNext` agree, so that our pages can quote the power-of-two
   criterion as a statement about our own reduction.
3. When PR 121 merges, the watch thread records it.
