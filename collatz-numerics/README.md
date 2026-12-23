# Numerical checks of the Collatz L-hardness draft

The draft *A proposed L-hardness proof for Collatz prediction* (research draft, 19 December 2026; `collatz_logspace.pdf`
in the project files) claims that F(x) = T^bitlength(x)(x) mod 2, with T(x) = x/2 or (3x+1)/2, is L-hard under
nonuniform TC0 reductions. These scripts test numerically the analytic estimates it rests on, and check the explainer
page's live few-slot demo. They were first written during the review of the draft (20 December 2026); that code did
not survive, so this is a rewrite from the draft and the review's reported numbers, which it reproduces.

Related work elsewhere in the repository: the exact finite claims (seven-step switch, six-step prefix, mod-8 table,
Lemma 2 path, Appendix B blocks and S12, the ORD walk) are proved in Lean in `collatz-lhard/` and checked in Python in
`collatz-fewslot/`; the explainer is `pages/collatz/index.html`.

| file | what |
|---|---|
| `coalescence.py` | Monte Carlo for estimate (1) / Appendix A: Pr(H and H + z not yet met with equal odd counts by t), by direct integer runs and by the Appendix A chain (p, Z) |
| `fourier_lemma1.py` | exact FFT checks of the facts Lemma 1's Fourier step uses, for t = 10..20 |
| `test_page_machine.py` | runs the explainer page's own few-slot machine code (2 to 5 slots) in Node for every word of up to 6 moves and every slot, against exact Python |
| `test_page_compile.py` | runs the explainer page's compile-your-own-program widget in Node: its block table against `collatz-fewslot/results`, its starting number x against `collatz-fewslot/compile.py` for random programs on 2 to 5 slots and every input, and F(x) against the program's answer (about 7 s; a step of CI job `collatz-numerics`) |
| `test_numerics.py` | fast checks of all three (about 1 s; CI job `collatz-numerics`) |

```sh
python3 collatz-numerics/test_numerics.py
python3 collatz-numerics/coalescence.py direct --runs 3000 --z 1 1000 --t 160 640 2560 --seed 1       # ~3 s
python3 collatz-numerics/coalescence.py gap --runs 4000 --z 1 1000 --t 2560 10240 40960 163840 --seed 20261219  # ~45 s
python3 collatz-numerics/fourier_lemma1.py                                                               # ~5 s
```

## Coalescence rate (estimate (1), Appendix A)

Lemma 1 needs the parity-bit error at t = K log2 w to be a pure C·sqrt(log Q / t); an extra log t factor would force
K to grow and make the reduction superpolynomial. So the test is whether sqrt(t)·P(tau > t) levels off.

`direct` runs H and H + z as exact integers (with t + 64 random bits, so meeting with equal odd counts is exactly the
2-adic event). `gap` runs the chain the proof analyses: Y = 3^p X + Z, x fair, y = (x + Z) mod 2,
p' = p + y − x, Z' = (3^y Z + y − 3^p' x)/2, with the even input put first when p' would be −1.
`test_numerics.py` checks step by step that the chain tracks real integer pairs X = 3^a H + b, Y = 3^(a+p) H + c, and
that the two methods agree in distribution.

`direct`, 3000 runs, seed 1:

| t | P, z = 1 | P, z = 1000 |
|---|---|---|
| 160 | 0.431 | 0.753 |
| 640 | 0.296 | 0.546 |
| 2560 | 0.188 | 0.338 |

`gap`, 4000 runs, seed 20261219 (± one standard error):

| t | sqrt(t)·P, z = 1 | sqrt(t)·P, z = 1000 |
|---|---|---|
| 2,560 | 9.98 ± 0.32 | 16.63 ± 0.38 |
| 10,240 | 11.00 ± 0.50 | 18.01 ± 0.61 |
| 40,960 | 10.57 ± 0.71 | 17.91 ± 0.91 |
| 163,840 | 11.94 ± 1.08 | 17.20 ± 1.29 |

Both columns level off within noise, as a C/sqrt(t) rate predicts, and the larger offset only raises the constant.
This matches the review (which got 10.3, 11.2, 11.8, 12.4 and 16.8, 18.8, 19.3, 19.6 with other seeds). It is
evidence for the rate over these horizons, not a proof.

## Lemma 1 Fourier step

With N = 2^(t+1), P = 2^(t−1) and f(x) = (−1)^(T^t(x) mod 2) on Z/NZ, `fourier_lemma1.py` checks for t = 10..20:

- f(x + N/2) = −f(x) exactly, so fhat vanishes on even frequencies; Parseval holds.
- nu2(3^d − 1) is 1 for odd d and 2 + nu2(d) for even d (d ≤ 2000), and 3 has order P modulo N.
- Low-frequency mass: the mass on odd |h| ≤ N/16 grows from 0.25 at t = 10 to 0.34 at t = 20. It grows slowly, which
  is why the draft's K is a huge (but absolute) constant.
- Dilation: for a band B of odd frequencies, the mass of fhat on 3^d B averaged over all d in Z/PZ is **exactly**
  |B|/(2P), half the draft's bound |B|/P. (f is real and B = −B, and the odd residues are the two orbits ±⟨3⟩, each
  carrying half the mass.) The review's "0.016 against a bound of 0.031" is the band |h| ≤ N/128. The density of
  exceptional d (mass > 0.05) stays well inside the Markov bound the draft uses for |E|/P.

## Not here

- The 16-slot constant search from the review (a C scanner over C values, about 38 billion candidates, best 13 of 16
  slots) is not reproduced; few-slot tooling is in `collatz-fewslot/`, and a many-slot search is separate work.
- The draft's own `collatz_ladder.py` was never available.
