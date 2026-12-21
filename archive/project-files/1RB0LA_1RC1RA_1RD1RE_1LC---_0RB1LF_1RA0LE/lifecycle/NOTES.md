# 15. Life cycle of the irregular tokens (9 December 2026, brainstorm-20-dec09 item 14)

Thread "Write the irregular tokens' life-cycle table". Continues parity-law/NOTES.md sections 10-14. The repo write-up is
README section "The charge life cycle" of the machine folder (tools copied there as py/charge_life.py,
py/charge_closure.py, lean/Tokens.lean).

## Files here
- sym.py: the token rules as pure arithmetic (no tape); cmp.py compares with parity-law/tokens/macro.py replay
  (0 mismatches in 1.9e7 macro steps = 3e8 TM steps). cost.py fitted the step counts (exact).
- track.py: first lineage tracker (irregular = residue class); showed that "deaths" at Sdef are really transfers.
- charge.py: the charge tracker. A charge = token whose length is in the irregular class; every rule routes each charge
  to one output token. Source: popping a missing left block (b = 0). Sinks: annihilation (defect + even chain at Sdef;
  c and k2 both charged at Sdef1), right end (SdefL with blank), Sdef1 defect (never seen).
- long.py -> long2e10.pkl/log: 2e10 steps, 1,290,322,168 macro steps, 706 s. 58 charges, 26 pairs, 5 right end, 1 alive.
- skel.py, sdef.py, scarlife.py, scarside.py: skeleton views, defect contexts, scar histories, charges left of scars.
- scar.py, scarrand.py: candidate invariant "no charged gap left of a scar": holds on the run, not inductive (fails only
  through a charged head gap arriving next to a scar: Deven with b2 = 0 mod 4 or missing, S at a scar with c = 3 mod 4,
  Sdef with a 2-chain defect body).
- absclose.py (= repo py/charge_closure.py): skeleton closure, X=8, runs 1/2+, max 10 items, 2000 seeds: 19.0M expanded,
  28.2M seen, 79,930 cut, no Danger, not saturated after 28 min (abs_8_2_10.log).
- Tokens.lean: Tok.step, Good, Danger, good_step, good_no_halt, ch_* lemmas (compiles, core Lean 4.34 only).

## Findings
1. The 10 token rules (README table) are exact as arithmetic, with missing left blocks = 0.
2. Parity (closed blocks even, gaps even, c odd at S, g odd at D) is preserved by every rule except S at a defect
   (k >= 2) followed by a lone 1 with a finite gap (Danger). Lean: good_step.
3. Charges (mod-4 irregularity) are conserved: a Z/2 particle. One source (left end), sinks as above.
   The life-cycle table (carrier -> carrier) is in the README; counts over 2e10 steps in long2e10.pkl (W.trans).
4. Typical life: left end -> B0 cD3 k2 cS3 B4 cD3 ke cS3 B8 ... (the left-end staircase is ONE charge bouncing) ->
   popped as b2 -> g5+ -> z0 (gap, -4 per visit) ... z4 -> g1 -> def -> transfer to next chain (k2-1 even) -> back left
   as cS3/B0 or on -> eventually annihilates with another charge or is absorbed at the right end.
5. The end chain's length k counts down by 1 per defect arriving (each flips its parity); at k = 1 the next defect is
   absorbed (SdefL blank) and a new end chain of length (c+5)/2 is pushed. This is the "right-end counter" of section 13.
6. Danger needs a scar (interior lone 1, made only by defect + 2-chain away from the end; 3 times in 2e10 steps, gaps
   10, 2, 2) and a charge at rest directly left of it before the head closes it (S2 at gap 2). So the parity law is a
   race between rare charges and short-lived scars; regular closed languages cannot express it unless they count the
   visits a scar has left.

## Next
- Bound the race: travel time of a charge from the left end to a scar vs. (z-2)/4 visits; or skeleton closure with a
  "visits left" counter on each scar and a "can a charge cross this stretch in that many visits" flag.
- Link Tok.step to the TM in Lean (bbtools.symtm with lengths as variables).

## Pointer (14 December)

Planted scars (`../planted-scars/NOTES.md`): about 1% of scars planted at real defect events reach Danger, and the
planted configurations then halt on the real machine, so the race is not won structurally.
