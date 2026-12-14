# Can the Yeyito parity be checked independently? (feasibility study, 14 December 2026)

The halt of `1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF` rests on one bit: `H^m(10)` is odd, with
`H(n) = floor(3n/2)` and `m = 114,817,814,715,809`. Lean here (`lean/HydraPoint.lean`) and Yeyito's Rocq both prove
that this bit decides the halt. The bit itself comes from one 94-hour run of Yeyito's engine
([bb6-hydra-point](https://github.com/Yeyito777/bbchallenge-discoveries/tree/main/bb6-hydra-point), commit `bc68650`).
This note asks what an independent check of that bit would take.

## Verdict

- **No shortcut.** Nothing cheaper than redoing the whole iteration is known, and Yeyito's own research
  (`research/breakthrough/REPORT.md`) argues none is in reach. The low `m − t` bits of the value at step `t` are
  all needed to finish, so some stage of any halving run holds about `0.37·m` bits, about 5.3 TB. An independent
  check is a second full run.
- **Not possible on project machines.** A project container has 4 cores, 15 GB of RAM and 60 GB of disk. The run
  needs about 5 TB of live numbers, 50 to 100 TB of scratch disk, and 7,000 to 15,000 core-hours. The largest run
  that fits here is about 2^34 steps, which is 1/7,000 of m.
- **Possible with a cloud budget.** Section 3 lists three options. The cheapest real check costs about $300 and 4 days
  on one AWS `i8ge.48xlarge`. It needs an AWS account from the person.

## 1. What was checked today

- **An independent implementation** (`c/hydra_indep.c`, 70 lines of C with GMP). It was written from the halving
  identity `H^k(2^k q + r) = 3^k q + H^k(r)` and locality alone, without reading Yeyito's engine. It splits the
  run differently: in halves rounded to 64 steps, with a 128-bit leaf of at most 64 steps. It agrees with plain
  iteration (`x += x >> 1`) in 13 comparisons, for 11 values of n up to 10^6 and two starting values, and gives `H^33(10) = 6153400`,
  Yeyito's start value.
- **Yeyito's engine, rebuilt here.** FLINT 3.4.0 has to be built with `--enable-avx2` (otherwise `fft_small`
  is left out and the link fails). `make USE_FFTW=0 bin/hydra`. Its low limb equals ours at every size tried:

  | n | low 64 bits of H^n(10) | engine mode |
  |---|---|---|
  | 100,000 | `9bd6daeef3243db3` | RAM |
  | 2^24 | `395aec6d127528b4` | RAM |
  | 2^26 + 33 | `e4b42c930bc916e2` | RAM |
  | 2^30 + 33 | `f58f566497c869ea` | disk depths on 2 directories, `-C -Z 2`: `certificate: OK (8 segments, 1,048,576 leaves)` |
  | 2^32 + 33 | `0adf07cd20bd0a09` | disk depths, `-C -Z 1`: `certificate: OK (6 segments, 4,194,304 leaves)`; ours took 15 min on one core |

  Sizes of the form 2^k + 33 have the shape of m (m = 33 + 64·j). The engine's out-of-core path, its segment
  certificate and its high-limb assembly all ran in the 2^30 + 33 case.
  This confirms the engine on small inputs only. It says nothing about the 94-hour run itself.
- **The checker `cert.c` (266 lines) was read in full.** The leaf recomputation (32-step passes with an 8-step
  table), the sum `A = Σ R_j (2/3)^(t_j) − H^(k_j)(R_j)(2/3)^(t_j + k_j)`, and the final test
  `in = A + (2/3)^S out (mod p)` match `log_certificate` of their `Certificate.v`. A wrongly logged leaf input
  only changes which bits go into the identity, and `certificate` shows that bits which satisfy the identity are the
  true ones. So the design is sound. Two small points:
  - The primes are drawn as random 64-bit values, mapped into [2^60, 2^61), and kept if prime. A prime after a
    long gap is drawn more often than one after a short gap. The bound in `check_run.py` assumes uniform primes.
    Near 2^60 the largest prime gaps are about 1,500 against a mean of 42, so the bias is at most about 36-fold
    per prime. That leaves the bound below 10^-10, so this does not matter in practice.
  - The bound holds only if the engine's numbers do not depend on the primes. This is true by construction: the
    primes are used only in the checker's residue code.

## 2. What the published evidence lets an outsider re-check

`run/check_run.py` passes here (30 November). But the release holds only part of what the run's final check used:

- **Segment records.** The manifest line `G` is published for segment r0 only. The other 15 segments appear in
  `run.err` only as `certificate segment …: OK` lines. Their leaf sums and residues are not published.
- **High limbs.** The 15 recorded 64-bit high limbs `q_d` (manifest lines `Q`) are not published either. The bit is
  `(o + Σ_d 3^(n_d) q_d) mod 2`, and every `3^(n_d)` is odd, so **one flipped low bit in any `q_d` flips the
  answer**. PROOF.md section 5 names this as the one step outside the probability bound. Today nobody outside
  can redo the final assembly.

If Yeyito published the full final manifest (all `G` and `Q` lines, and the residues of `o`), anyone could redo
every segment identity, every link and the final assembly in under a second. That costs nothing, but it still
assumes their checker ran correctly on the run machine.

## 3. Ways to get a second computation

| Option | What it removes | Cost | Engineering |
|---|---|---|---|
| A. Ask for the full manifest (section 2) | Lets anyone redo the final assembly and all 16 segment checks | $0 | none; it needs a request to Yeyito, which is an outside message |
| B. Rerun Yeyito's engine on a fresh box with a different split (`-M`), and keep the full manifest | Hardware faults, the `q_d` copy, the lost first-box log; a different split gives different segments, so the agreement is not a replay | about $300, 4 days (their run: $295 including the S3 copy) | about 1 day: their `VERIFY.md` section 4 gives the steps |
| C. An independent engine: `c/hydra_indep.c`'s recursion, FLINT or own NTT products in RAM, plus a new out-of-core multiply for the top 10 to 15 depths (products up to about 6 TB) | Also bugs in Yeyito's engine. Their certificate already makes an engine bug very unlikely to pass, so this adds the least | 8 to 15 days on one `i8ge.48xlarge`, about $500 to $900 at spot prices (their own early, less tuned engines estimated 7 to 10 days) | 2 to 3 weeks: the out-of-core multiply is the hard part; GMP's `mpz` stops at about 2^37 bits |

Our implementation's single-core speed: 2^30 steps in 183 s, about 170 ns per step. Their plain-GMP reference is
similar (374 core-days for the whole run). So a one-thread GMP engine is not an option even with enough memory.

**Recommendation.** Do A first. It is free, but it is a message to an outside person, so the person decides.
Then B, if the person wants a second computation and can provide an AWS account with about $300. Option C is only
worth it if a fully code-independent result is wanted for a formal record.

**Coq port.** Yeyito's Rocq files (`HydraPoint.v`, `Certificate.v`, `Run.v`) already compile here on busycoq's
files with no axioms (30 November). Porting them would not change what the result rests on. busycoq upstream is
also unlikely to accept a theorem whose hypothesis comes from a probabilistic certificate. So a port only makes
sense after option B or C.

## Reproduce

```sh
gcc -O2 -o hp holdouts/1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF/c/hydra_indep.c -lgmp
./hp 33            # 33 00000000005de4b8   (= 6153400)
./hp 1073741857    # f58f566497c869ea, about 3 minutes
./hp 100000 10 x   # third argument: plain iteration, for comparison
```
