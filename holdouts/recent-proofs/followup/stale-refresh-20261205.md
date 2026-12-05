# Refresh of the 140 pages dated 8 November (5 December 2026)

140 open machines still had a status page dated 8 November. Every one was refreshed on 5 December 2026:

- **What the December screens found** (a new ledger claim on each page): what the sweeps of 3 and 4 December in this
  folder found for that machine, in plain words: the best-mode accelerator (`auto-sweep.tsv`, 120 s), one-cycle
  Collatz, affine and order-split rules where they fired, whole-tape translated cycles (`globcycle-sweep.tsv`),
  Quick_Sim (`iqs-sweep.tsv`), the level screen (`../../levgram.json`), the closed-language searches, the random-tape
  screen (`fuzzscreen-sweep.tsv`) and the DeepMind reductions compiled here (`../../external.json`).
- **A next step**, written by hand from that and from the machine's own ledger, related machines and the equivalence
  screens; it is appended to the open claim and shown as the explainer section "What to try next".
- A fresh 180 s run of `rleaccel_rec.py MACHINE auto` on the 16 machines where the 4 December sweep had gone past the
  page's deepest claim. On 15 of them the ledger already held a deeper claim; one gains a claim
  (1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA, 10^81,027 steps).

Nothing was decided. What stands out across the 140:

- 38 have a DeepMind stack reduction (PRs 55, 57 and 58), 13 a one-sided word-stack reduction (PR 68, compiled here on
  5 December; a 14th did not build), 3 a word-run reduction (PR 61) and 2 an odometer reduction (PR 60): for these the next step is usually
  to state the missing rule inside that Lean-proved reduced system.
- Several pairs run the same tapes or the same reduced system (twins, mirror pairs, same-run pairs); the next step
  there is a re-sync proof (`tools/py/syncpair.py`) so that one argument serves both.
- The random-tape screen gives a local signal (flips or block resamples of the machine's own tape never halt) on a
  few dozen of them; these are the best candidates for a closed tape language over the machine's own words.

The scripts that wrote the refresh (digest of all sweep results per machine, and the page update) are kept with the
project notes, not in the repository; the page text is the record.
