# New view (9 December): the right counter is a template with one-cell defects, and halting is a parity question

Thread "Find the clean reset table for #136". Scripts in `c/` and `py/` of this folder (copies of `/mnt/project-files/reset-decode-136/defects/`) (C: `rend.c` tape at each new right end,
`wv.c` overflow-wave detector, `tr.c` turn-point trace from a snapshot; Python: `defects.py`, `parse.py`, `endx.py`,
`ex2.py`, `sym1.py`; snapshots `s0.txt` = hub event at step 4,985,678,776 just before an overflow, `s1.txt` mid-wave).
Only M2 (`1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA`) so far.

**1 Defects.** Read the right side from hub+5 in the 4-cell template `111x`. Over all 29 logged relayouts
(the cjump_wide relayout log, up to 5.33e34) every break of the template is one of three tokens: a single extra `0`
cell (378 times), the end piece `110` (95), or `10` (2, in the first two rows only). So the right counter is a binary
counter whose digit train carries single-cell phase defects; consecutive defects are always 4k+1 cells apart.
Each hub relayout turns the low L digits (5 cells each = one 4-cell digit + one extra cell) into new defects next
to the hub. Between relayouts, relative to the right end, every defect moves 4 cells toward the end per right
overflow (absolutely +6 per overflow; the end moves +2), with mutual gaps unchanged. When the last defect reaches the
end it is absorbed and the end gains a 7-cell piece `1111110` (2 pieces until 2.99e24, 3 from 1.43e25, 4 from 2.22e31).

**2 Where a halt could come from.** The halt is `B>1 0 0`. At an overflow the carry wave (the hub pattern
`A> 1 0 0 1` travelling right 2 cells per 8 steps) crosses the defects and then a solid run of 1s up to the end
pieces. Changing the length of that last solid run by one cell (snapshot `s0.txt`, `ex2.py`) changes the end it
leaves behind (`1^10 0 1^6` instead of `1^6 0 1^6 0 1^6`); following the end words alone (`endx.py`) the bad ends
lead to `HALT` at a later odd arrival. Changing cells left of the last defect changes nothing at the end: each
single `0` resynchronises the wave.

**3 Symbolic end rule** (symtm, all n and k; `sym1.py`, output `sym1.out`). With r extra cells:
`L A> 1001 (1111)^(n+1) 1^r (0 1^6)^(k+1) 0^inf` ->
r=0: `L C> 011 (1011)^(n+1) 1^8 (0 1^6)^k 0^inf`; r=1: `L C> 011 (1011)^(n+1) 11 (1101111)^(k+1) 11 0^inf`;
r=2: `L A> 000 (1110)^(n+1) 1^10 (0 1^6)^k 0^inf`; r=3: `L A> 000 (1110)^(n+1) 1111 (1101111)^(k+1) 11 0^inf`.
These can be stated in Lean with `symtm.prove` (not done yet).

**4 The invariant seen in the run.** `wv.c` catches the wave as `A> 1 0 0 1 1^m (0 1^6)^k 0^inf` (direct
simulation to 2e10 steps, 18 overflows). m mod 4 cycles 0,3,2,1 and k alternates 3,2, but the distance to blank tape
D = m + 7k is always odd: 49,49,51,51,53,53,55,55,57,57,59,59 (hub at -33), then 103,103,105,105,107,107 (hub at -75).
D grows by 2 every second overflow. In the 29 cjump relayouts, the solid run between the last defect and the
end pieces is ≡ 0 mod 4 every time (b = 40, 88, 92, ..., 60), i.e. the same parity.

**So the reset table that matters for halting is small.** The hub relayout (how far the hub shifts, which needs
L mod 2^s) decides *when* things happen but not *whether* the machine can halt: it only adds one-cell defects, which
cannot change the parity of D. A nonhalting proof along these lines needs (a) the end rule above in Lean for the
two parities that occur, (b) the carry-through-a-defect rule, (c) that a hub relayout only creates one-cell defects
and never shows `B>1 0 0` in the gearbox. (c) is the open part; (a) and (b) are finite symbolic rules.
Not yet checked: the matching picture for M1 (`1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC`), whose halt is `0 C> 0`
and whose right end cycles through three end words (`rend.c` output).
