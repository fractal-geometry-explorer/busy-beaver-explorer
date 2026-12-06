# Hub-signature screen tools

See [../HUB_SIGNATURE_SCREEN.md](../HUB_SIGNATURE_SCREEN.md) for the method and results.

- `hubx.c`: excursion stream out of the hub (busiest cells) of one machine.
- `match.py`: windows of 32 excursions as (side, level) words, mirrored; pairs by shared rare words (`OUT=<dir>`).
- `classify.py`, `known.py`: drop pairs with a link recorded in `holdouts/` (`known.py` is the 4 December screen's union of relations).
- `verify.py`, `verify2.py`: rerun two machines from step 0 and align their deep excursions (exact and affine).
- `tdist.py`: table distance up to renaming of B..F and mirror.
- `candidates.json`: the 193 unlinked pairs with at least 10 shared rare windows, sorted by alignment.
