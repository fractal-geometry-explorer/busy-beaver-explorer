# F07 work in progress (thread "Investigate chaotic block-list bell family")

Scratch tools, copied from /tmp/w of the thread's container. Not reviewed, not in the repo yet.

- `rsim.py`: exact accelerated simulator (rope of repeated words, learned crossing rules, trip-level jumps).
  Validated against direct simulation (`at.c`) to 2e10 steps on 72859; see `val.py`. `farrun.py` records lists at
  right-end visits; `screen.py` validates then runs a machine for a time budget.
- `ctlx.py`: closed-tape-language search with windows plus features, and a token-level variant (`TokSide`). On 72859
  every variant tried so far allows a spurious halt.
- 6j+1 set, list level (m-lists: stretch (01)^m 1; 0 = a lone 1): units `a 0^k 1 1 b`, trip takes 3 from k;
  k=2 merges a+b; k=1 gives a transitional form and then an F-event; regroup at the right end turns a pair (m, m)
  into `(m+1) 0^(2m-7) 1 1`. Observed to 1e12 steps: every 0-run is followed by `1 1 b` (b >= 2) or by the tape end.
  Halting pattern in list terms: transitional form followed by stretches `1 0`.
