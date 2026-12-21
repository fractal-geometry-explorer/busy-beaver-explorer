# Item 36: decode F09 (14 Dec 2026), state for a later session

Family F09 has 10 machines; `1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE` is excluded (Long49 lead, in progress elsewhere).

Done:
- 23160 `1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC`: doubling-front model (m -> 2m+1 per front pass, fronts on longer runs slower). Patch queued: merge-train/incoming/f09-doubling-fronts-23160.patch. Next step: front cycle as symtm rules, right-end birth rule, front-meeting rule.
- 180739 `1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD` (not in a patch yet): tape at E-left visits = a^N then a list of (10)-runs separated by single 1 or 0 cells. Most E-left visits are short (2 steps, or ~2N steps reaching just past a^N, the known 6-cycle). About one in 4 is a full sweep (5,000 to 7,600 steps at 2.8e5). In a full sweep the rightward motion is itself a bouncer: excursions 321->73->467->325->523->471->573->527->591->577->623->597 (shrinking back-swings), then a crawl of +8/-6 zigzags (E..B forward 8, D back 6; 28 steps per net 2 cells) across stretches, again a nested bouncer. The field after a sweep is NOT a rigid shift of the field before (best shift leaves 21 to 93 mismatches in the last 500 cells). Tools: sweeps.c (per-visit excursion), trace.c (step trace).
Not started: 30773/114265 (lockstep pair, has a Lean shift), 111009/13552 (twin E0), 104920/149506, 21414 (proposed F11 defect sea).

## Pass 2 (14 Dec, ~08:00 UTC)
Queued merge-train/incoming/f09-decode-pass2.patch (pass 1 landed in #915): 23160 front meetings (0-6 fronts, merging); 180739 nested sweep note; 149506 frozen segments x^S sep 10110 (S ~70, 1939, 4345, 25426; births at 6.5e4, 4.65e7, 4.86e8, ~1.25e10) + travelling 00 marker; twins 111009/13552 new blocks born at left (old ones mostly persist).
Still not decoded: 30773/114265 (already deep, Lean lockstep), 104920, 21414 (F11 defect sea).
Next ideas: what triggers a birth (likely head reaching far end); 149506 marker passage as symtm rules.
Pass 3: queued f09-decode-pass3.patch (104920 c table, 21414 3-mod-4 runs). 30773/114265 already decoded upstream (carry table, Lean); nothing added.
Rules (14 Dec pm): queued f09-trips-23160.patch: 12 kernel trips over lists (py/trips.py, lean/Seq.lean, lean/Trips.lean). Next: Lean re-cut lemma sq (A∘B)(t::ts) X = A t (sq (B∘A) ts (B X)) + canonicalizer to close the cycle (c+2, b-1). Note: rep (a+K) in rfl steps costs ~2^K; keep minimums <= 4-5.
15 Dec: Recut.lean queued (f09-recut-23160.patch). Cycle needs seqtm re-cut move + fix of rep(a+K) Lean cost.

## 15 Dec ~01:30 UTC: right-end study (23160), handoff state
- Queued: merge-train/incoming/f09-recut-symtm-23160.patch (symtm generic-count crossing fix, Recut.lean, 25 trips a+8, notes).
- Real right end at left records: tail (1 s)^k 1110, i.e. "... s^b 1 (1110101)^u 1110101110" (my 14 Dec start lacked the final s; fixed form: "(1110101)^u+3 1 1 1 0 1 0 1 1 1 0 0^inf").
- With the fixed end and realistic start
  "0^inf F> 0 1 0 1 0 (111010)^x+12 1 [ (111010)^a+20 1 ]^ts (111010)^c+1 1 1 1 0 (111010)^1 1 0 (111010)^b+16 1 (1110101)^u+3 1 1 1 0 1 0 1 1 1 0 0^inf"
  seqtm runs 37 trips (fails at x drift). Full trips at 2, 12, 22, 32 (one per 10). The right end is a SOURCE: each full trip adds one (1 s) unit to the tail (with the boundary phase rotating). Left part + middle front period 10 trips (x-2, c+4, b-2).
- Real run statistics (to 2e9, every 7th record): tail of 1-runs usually 10-13 long, closed by a 1->3 front (words 11101, 1110110101, 10101, 11100101); but for long stretches there is no 1->3 front and the tail grows (to >1200). So 1->3 fronts arrive from the left like the others; the right end only feeds.
- Proof plan (multi-week): region lemmas (left reservoir turn; list crossing = seqtm + sq_recut; front passage per phase; right-end source), an abstract state (list of runs + fronts with phases), and the front-meeting cases (the only place a halt could come from). Tools: findcyc.py (concrete pattern compare), sqloop.py (symbolic trips), seg.py/tr2.py (local runs).

## 15 Dec ~01:50 UTC: stack model (thread "Prove F09's bouncer region by region"), handoff
- Queued merge-train/incoming/f09-stack-trip-23160.patch (applies after f09-recut-symtm-23160): decode/STACK.md, py/stack.py (rules + pass_map), decode/stacksim.c, decode/window_closure.py.
- Key: DeepMind's StackReduction file for this machine (cryptids, kernel) gives 11 list rules. Left sweeps always reach the left end; FL never meets a 0 entry; so halt iff BR meets M = 0,0,c>=1. One trip (c, M) -> (c', M') is a left-to-right transducer (pass_map). 1e9 macro steps = 80,212 trips in 2 s (asim.c / stacksim.c).
- Fails: n-gram on macro steps (n<=7), exact window closure at trip level (k 4..8, with/without parity), naive token-grammar CEGAR (stack/auto.py + tokclose.py, diverges with 1^n, (32)^n families because gap-1 runs allowed).
- Promising: random placements of the 15 common separators (stack/tokrand.py) never halt unless a 0 front touches another front. Next: hand-written token grammar with min gap 2 + meeting words, exact check (adapt tokclose.py: classes X=13, Y=14, F fronts, H heads; ban F-F, require X^2 between fronts), then Lean.
- Tried (02:00 UTC): token grammar with min gap 2 between fronts (stack/tokclose2.py + auto2.py, g3.json). Stops with no progress: the counterexamples are all at the head (left end, c then 1 to 3 tokens), where fronts are born with gap 1 (e.g. in 5314213 -> out 2 13 114 2 13). The head region needs its own sub-grammar (the left-end birth rule); whether the body away from the head closes is not yet known.

## 16 Dec ~04:50 UTC: left end and the front counter
- Fronts are digits of a binary counter: B turns only at phases 31/3 (blocking), crosses 11/1 (passable); turned -> passable, crossed -> blocking (stack/turnsep.py). Written into decode/STACK.md (patch f09-front-counter-23160).
- Left end: a plain 14 walks to the head one 13 per two trips; on arrival c=5 then c=2, then a new front is born at the head.
- Census grammar (stack/tc5.py, chk5.py, census.json): does not close; failures are short c=5 words with fronts near the head. Next: grammar with one blocking/passable bit per front and c tied to the first front's phase.
- 16 Dec ~05:10: first-front bit (c=1 <-> blocking, c=4 <-> passable; stack/corr.py) + CEGAR (stack/tc6.py, chk6.py, auto6.py): diverges, 291 separators / 522 tail words after 40 rounds, families (1114 13)^n and (132)^n. Bounded-alphabet grammars look insufficient; next: front list with distances (counts), show the k-th front stays far from the (k+1)-th.
