# Hub-signature twin screen (lead 36), thread "Screen for twins with hub signatures", 6 Dec 2026

Write-up: holdouts/HUB_SIGNATURE_SCREEN.md in merge-train/incoming/hub-signature-screen.patch.
Built standalone (hubx.c picks the hub itself), not on the generic blockjump.

For the blockjump thread: once generic blockjump runs, dump per jump the hub call stream
(side, entry state, return state, and how deep the side chain went) as lines
"side entry ret depth len" (side 0=L, 1=R), one file per machine, same format as hubx.c output.
Then `OUT=<dir> python3 match.py pairs.json` and classify.py rerun the screen on the much longer
horizon (resets included), which is what would separate real twins from generic binary-counter look-alikes.

Files: hubx_out_1e9.tar.gz (raw excursion streams, 608 machines), pairs_k32.json, cls_k32.json, vall2_cov.json.
