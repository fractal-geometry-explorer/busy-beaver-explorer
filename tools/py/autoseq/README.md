# autoseq: a checker for first-order claims about automatic sequences

Many tapes and event streams in this project are Thue-Morse-like, ruler-like or Pascal-triangle-like. Such
sequences are *k-automatic*: the n-th term is computed by a finite automaton reading the base-k digits of n. For
them every first-order statement built from `+`, `<`, constants and the sequence itself is decidable (Büchi,
Bruyère; this is the method of the Walnut prover). This package is a small, self-contained implementation in
plain Python, with direct algorithms for the questions that come up most here (longest run, factors) and the
closure operations needed to get from a machine's bulk rule to a sequence (running sums, transducers).

**Status of an answer.** A `TRUE` or `FALSE` from this tool is a *trusted computation*: there is no Lean or Coq
certificate. The self test compares every part against brute force and against known theorems. A sequence obtained
with `AutSeq.guess` from data is a conjecture; anything decided about it is about the guessed automaton, not about
the machine, until the automaton is proved to describe the machine.

## Use

```python
import sys; sys.path.insert(0, "tools/py")
from autoseq import AutSeq, Checker, max_run, factors, kernel_profile, library

T = library.thue_morse()
ck = Checker(2).add_seq("T", T)
ck.decide("E n. A i < 3. T[n+i] = 1")                         # False: never three 1s in a row
ck.max("E n. A i < L. T[n+i] = 1")                            # 2: the longest run of 1s
ck.decide("E i, n. n >= 1 & A j <= n. T[i+j] = T[i+j+n]")     # False: Thue-Morse has no overlap
ck.compile("n >= 1 & E i. A j < n. T[i+j] = T[i+j+n]").members(40)   # orders of squares: 1 2 3 4 6 8 12 16 24 32

max_run(library.rudin_shapiro(), 0)                           # (4, 7): longest run of 0s and where
PD = library.period_doubling()
PD.map(lambda v: 1 - v).running_sum(2, inclusive=False).same_as(T)   # True: T is a prefix XOR

P = library.pascal(2)                                         # P[n, j] = binomial(n, j) mod 2, two indices
ck.add_seq("P", P)
ck.decide("A n, j. (P[n+1, j+1] = 1) <-> (P[n, j] != P[n, j+1])")    # True: the addition rule
ck.decide("A j, n, L. (n >= j & A i < L. P[n+i, j] = 0) -> L <= 2*j")  # True: zero runs in column j are short
```

Command line (from `tools/py`): `python3 -m autoseq decide 'E n. A i < 3. T[n+i] = 1' --seq T=thue_morse`,
and `eval`, `maxrun`, `kernel`, `guess` (`python3 -m autoseq -h`).

### Formulas

`E x.` and `A x.` are the quantifiers (also `exists`, `forall`; several variables with commas); `E i < t.` and
`A i <= t.` are bounded. Connectives `~ & | -> <->`. Terms are linear: `2*n + i - 3`. Atoms compare two terms
(`= != < <= > >=`), a sequence value with a constant or with another sequence value (`T[n+i] = 1`,
`T[i] != U[2*i+1]`, `P[n, j] = 1`), or call a predicate defined before (`ck.define("run", "A i < L. T[n+i] = 1",
params=("n", "L"))`, then `$run(n, 3)`). Variables range over 0, 1, 2, ...; an atom that reads a sequence at a
negative index is false. A quantifier reaches to the end of its bracket.

### What is in it

| file | what |
|---|---|
| `dfa.py` | automata on several digit tracks (most significant digit first, leading zeros ignored): product, complement, projection with the subset construction, minimization, linear equations and inequalities, and the questions asked of a result (`truth`, `witness`, `is_empty`, `is_finite`, `min`, `max`, `members`). `dfa.LIMIT` (2,000,000 states) stops a blow-up with `TooBig` |
| `formula.py` | the parser, the compiler from formulas to automata (`Checker`), `seq_from_formulas`, and a brute-force evaluator used only by the tests |
| `seq.py` | `AutSeq`: an automatic sequence in one or more indices. From a uniform morphism, from an automaton reading the least significant digit first, eventually periodic, or guessed from data by its k-kernel (`guess`, `kernel_profile`). Closure: `map`, `zip`, `shift`, **`transduce`** (any finite-state transducer run along the sequence, Dekking's theorem) and so `running_sum(m)`: with m = 2 the prefix XOR, which is division by 1 + z over GF(2), the Pascal bulk rule of several machines here |
| `runs.py` | `max_run` (longest run of a set of letters, or unbounded) and `factors`/`occurs`, straight from the block structure, linear in the automaton: 20,000 states in under a second, where the formula route already struggles at 80 |
| `library.py` | Thue-Morse, period doubling, Rudin-Shapiro, paperfolding, capped and modular ruler sequences (carry lengths of a base-k counter), Pascal's triangle mod a prime, digit sums |
| `selftest.py` | `python3 -m autoseq.selftest [seed]` (6 s): definitions of the library sequences; classical theorems (no overlap in Thue-Morse, its square orders, uniform recurrence, no fourth power in period doubling, Lucas and the addition rule for Pascal mod 2); 200 random formulas with bounded quantifiers against brute force, with one- and two-index sequences in bases 2 and 3; set queries; 150 random transducers, running sums and shifts against direct computation; guessing; longest runs and factor sets against brute force and against the formula route |

### Limits

- Cost. Each quantifier alternation can cost an exponential, and the automata before minimization are much
  larger than the results (`dfa.STATS["raw_peak"]`). The longest-run formula on a random 40-state sequence takes
  9 s and fails at 80 states; `max_run` does not have this problem. Use the direct functions when they fit.
- Only base-k numeration (no Fibonacci or other numeration systems), no multiplication of variables.
- The ruler sequence itself is not automatic (infinitely many values); `ruler(cap)` and `ruler_mod(m)` are.
- Two sequences in one formula must have the same base.

## First use: the copy-bit stream of 1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD (23 December 2026)

That machine halts only if its Pascal bulk sends 303 copy bits in a row to the left zone (its README). The plan
was: the bulk rule is a prefix XOR, so the copy-bit stream is 2-automatic, and a bounded run in an automatic
sequence is one call of `max_run`. The tool is ready for that, but the premise fails on the real stream:

`examples/copybits.py 1e9` extracts the stream from the real run (8,596 determined bits, 4,224 ones, longest run of
copy bits 13; data in `examples/copybits_1RB0RC_0LA0RA_1e9.txt`). `python3 -m autoseq kernel` on it:

| depth i | distinct subsequences s(2^i n + j) | of | terms each |
|---|---|---|---|
| 5 | 32 | 32 | 268 |
| 7 | 128 | 128 | 67 |
| 8 | 256 | 256 | 33 |
| 9 | 507 | 512 | 16 |

A 2-automatic sequence levels off; this is what coin flips give (511 of 512 at depth 9), and bases 3 and 4 look
the same. So, indexed by sweep number, the stream shows no sign of being 2-automatic with fewer than about 500
kernel classes. (It cannot rule out a very large automaton, and it says nothing about other indexings.) This
agrees with the 5 December finding that the zone feeds the bulk nonlinearly: the bulk alone maps automatic input
to automatic output (`running_sum`), but its input is what the zone wrote. A proof along these lines would need
the two-index array (sweep, slot) and the zone's injections described first.
