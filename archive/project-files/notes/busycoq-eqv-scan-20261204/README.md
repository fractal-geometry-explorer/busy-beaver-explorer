# busycoq equivalence scan against the 608 holdouts (4 Dec 2026)

Upstream: ccz181078/busycoq BB6 head 69c20cb, plus every open pull request head (up to #127).
`scan.py`: extracts every 6-state TM string in verify/*.v, normalises up to state renaming and mirroring, and unions
every Module that proves `halts tm c0 <-> halts tm' c0` (3,590 pairs). `res.json`: per holdout, the files it appears in
and its equivalence class with each member's files. `prscan.py`: the same for files changed by open PRs.

Results
- No holdout is equivalent to a decided machine beyond what holdouts/external.json already records. Class members of
  holdouts that appear outside Eqv files are only in cryptid rule files (CubicCap.v, HaltingCryptidCandidate1.v), which decide nothing.
- Only holdout-holdout equivalence: 1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE <-> 1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC (#77, recorded).
- Quine's PRs 6, 10, 11, 12 (Sep/Oct 2026): equivalences of 6 holdouts with undecided partners; already merged upstream in Eqv_RegularPairs.v / Eqv_WordPairs.v.
- verify/FIBv7.v (maintainer, 33209bc) proves 1RB0LE_1RC1RE_0RD1RC_1LA0LB_1LF0RB_---1LD never halts: compiled at 69c20cb, Coq 8.20.1, 133 s, functional_extensionality_dep only.
- Merged #55 and #59 (26 Nov) were missing 'merged' entries for 5 holdouts; rebuilt at 69c20cb, closed (#59's rewrite needs PR72_73Check.v, 871 s).
Coq 8.20.1: `nix profile install nixpkgs#coqPackages_8_20.coq --extra-experimental-features 'nix-command flakes'`.
