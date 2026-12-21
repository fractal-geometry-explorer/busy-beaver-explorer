# Attention-debt refresh of the 140 pages dated 8 November (leads-50 item 45)

Owner and only pusher: thread "Refresh 140 stale machine pages". Helper threads write notes files only; they do not
edit the repo, push or open PRs.

## Files

- `machines.txt`: the 140 machines, in order. Batch N = lines 10(N-1)+1 .. 10N.
- `digest/<M>.md`: everything the repo's sweeps (3-4 Dec), levgram, related.json, external.json (DeepMind reductions),
  families and the docs say about M, plus its current summary, verdict, claim titles and open claim.
  `bash brief.sh FROM TO` prints a condensed view of machines FROM..TO.
- `harvest.py`: builds the digests (`python3 harvest.py REPO machines.txt digest`).
- `apply.py`: writes the refresh into each status.json: claim "What the December screens found" (generated from the
  digest, plain language), a deeper-run claim if `fresh/<M>.txt` beats the ledger, the next step appended to the
  open claim and as explainer section "next", and asof "5 December 2026".
- `fresh/<M>.txt`: fresh 180 s runs of `rleaccel_rec.py MACHINE auto 180` on machines where the 4 Dec sweep beat
  the page.
- `notes/batchNN.json`: the hand-written part, one per batch of 10.

## Writing a notes file

For each machine of the batch, read its digest (and the machine's README.md / status.json in the repo if needed),
then write one entry:

```json
{"<full TNF name>": {"next": "2 to 4 sentences of HTML: the most promising concrete next step, grounded in what the
   digest shows (a DeepMind reduction compiled here, a twin or equivalence partner, a fuzzscreen signal, a levgram
   pass, an accelerator stall, a lead in LEADS.md (describe it, do not cite its number), a missing rule named in the open claim).",
  "summary": "optional: only if the current one-line summary is wrong or stale",
  "extra": "optional: one sentence added to the screens claim, for a finding not covered by the generator"}}
```

Style: plain sentences, no em dashes, machines by full TNF name, code in `<code>`, exponents as
`10<sup>n</sup>`. Say only what the digest or the repo supports; a step is a suggestion, not a claim. Do not repeat
what the generated screens claim already lists (accelerator depth, globcycle, Quick_Sim, levgram pass/fail,
closed-language searches, fuzzscreen signal, DeepMind reduction) except to build the next step on it.

Check the file parses: `python3 -c "import json;json.load(open('notes/batchNN.json'))"`.
