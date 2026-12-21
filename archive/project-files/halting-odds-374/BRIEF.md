# Brief: heuristic halting odds for one batch of open BB(6) holdouts

Goal: for every machine in your batch file `/mnt/project-files/halting-odds-374/batchNN.json`, write one JSON row
with heuristic halting odds, in the same style as the 108 machines that already have a `halting_odds` field. Where no
random model can honestly be stated, record "no model" (route `decode` or `model`). These are heuristics, not results.

## Inputs (read-only)

- Digest per machine: `/mnt/project-files/halting-odds-374/digest/<MACHINE>.txt` (verdict, summary, claims, README
  paragraphs with keyword hits). Start here.
- Full repo checkout: `/home/user/bbe` (holdouts/<MACHINE>/README.md, status.json, py/, c/, lean/). Read the README
  when the digest is not enough. Do NOT modify or commit anything in the repo.
- Examples of finished rows: `/mnt/project-files/halting-odds/scripts/odds_data.py` (63 rows) and
  `/mnt/project-files/halting-odds/halting-odds-table.md`. Also `/home/user/bbe/holdouts/LEMMA_ODDS.md` (lemma
  classes S/H/V/M/F; machines in it can reuse that class) and the near-miss rows (targets `blocked`, `receding`)
  found in some status.json files, e.g. holdouts/1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---/status.json.
- If a sibling machine (same table renamed/mirrored, or same core family) already has a `halting_odds` field in its
  status.json, reuse its model and say so in `basis`.

## How to judge

1. Find the halting mechanism: what tape/macro configuration halts ("The halting configurations", "Where a halt can
   come from", near misses).
2. Find the source of randomness, if any: a residue/parity of a growing number, a chaotic word, a map with
   remainders. If the decoded run is regular (counters, bouncers, deterministic nested growth with no arithmetic
   coincidence) and the halting configuration is structurally excluded on the observed shape, the odds are about 0
   for structural reasons: target `regular`, route `proof`, outlook `negligible` (or `unlikely` if the structure is
   only observed, not proved), `log10_p_ever` null unless a number is justified.
3. If there is a random model, estimate P(ever halts from the deepest point checked) as log10 (0 = about 1), using the
   numbers the repo gives (sizes reached, per-event chances, events per decade). Do small calculations yourself;
   short computations (under ~10 minutes, one core) with the repo's own simulators are fine. Do not start anything
   longer; instead describe it in `compute_wanted`.
4. P(halt within about 100x the compute already spent) goes in `p_hunt`.
5. If the machine is not decoded enough to name a halting mechanism plus a random element: route `decode`, target
   `unknown`, p_ever "no model yet". If decoded but the odds were not worked out: route `model`.
6. Never invent numbers. Every number must come from the repo text or your own stated calculation. Prefer "about
   10^-k" style strings. State confidence honestly.

## Output

Write `/mnt/project-files/halting-odds-374/rows/batchNN.jsonl` (one JSON object per line, one line per machine in the
batch, same order; write the whole file at once at the end and again whenever you have progress, by writing to a
`.tmp` name then renaming). Fields:

```
{"machine": "...", "log10_p_ever": number or null, "p_ever": "about 10^-12", "p_hunt": "negligible",
 "outlook": one of "halt-found","probably-halts-reachable","probably-halts-unreachable","coin-unreachable",
            "unlikely","negligible","unknown",
 "route": one of "verify","hunt","neither","proof","model","decode",
 "target": one of "power","exact","walk","coin","word","blocked","receding","regular","unknown",
 "model": "one or two sentences: the random model (or why the run is regular, or what is missing)",
 "basis": "where the number comes from: file/claim names, your calculation",
 "confidence": "low"|"medium"|"high",
 "compute_wanted": "" or "a longer computation that would sharpen the odds"}
```

Plain English, full sentences, no em-dashes, and always the full TNF machine name. `/mnt/project-files` is a network
mount: write each file once with the final content (tmp + rename), never append in a loop.

Final message to the coordinator: the counts per route and target, the 3 to 5 most interesting machines (highest
halting odds, or a structural proof that looks close), and any doubts. Keep it under 300 words.
