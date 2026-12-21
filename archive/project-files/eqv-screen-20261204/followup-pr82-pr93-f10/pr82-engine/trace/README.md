# OD2 engine trace for 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA (source frame, o_tm = 1LB1RD_1LC0RA_0LD1LB_1LE0LF_0RA1RE_---0LA)

`states_first7139.jsonl`: one line per engine state, i = fast-step index (0 = start, blank, RAW A R), until the tape passes 3,000 cells.
The engine does not log rule names; consecutive states give each step's before/after.

- `mode`: ["RAW", q, d] (actual o_tm state; d=R: head on first cell of R, d=L: head on first cell of L),
  or VA/VB/VC (o_tm E,R / B,L / C,L with an extra 1 in front of R), or MR/ML/MJ (o_tm forms l {E}> 10100 r, l <{B} 11 r, l <{C} 1100 r).
- `L`: runs near-head first: [[word, count], ...]; word = ["raw", [bits]] or ["D", n] / ["S", n] / ["PL", n]
  (D n = 1 (11)^n 00, S n = 1 (01)^(n+1), PL n = (10)^(n+4) (11)^n S0 S0), all read outward from the head.
- `R`: {r_raw: runs, d_front: [[n,k],...] = D(n)^k in order, d_back: [[n,k],...] = D(n)^k in reverse list order, r_tail: runs}.
  R reads r_raw, then d_front, then d_back reversed, then r_tail, outward from the head.
`../verify_dump.py` expands these and checks them against direct simulation (all 7,139 occur in order).
