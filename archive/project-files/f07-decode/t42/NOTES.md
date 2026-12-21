
## T42 15 Dec (8): sparse levels at the top end
engine/topend.py counts levels with 0 or 1 blocks as levels (gap labels |skipN, ABSENT) and rebuilds the three tables.
On ./rules 300000 full, 3,657 cases in good rounds: eaten 160 keys (7 nondet), loss 160 (6), gap 161 (30). Inside the tape
almost deterministic; at the top two levels 232/341 eaten, 229/341 loss, 118/341 gap cases fall in nondet keys, nearly all
with ABSENT or |skip above. So the top end needs more context (likely pending calls of the top raw episode). Committed as
the fifth commit of the f07-t42-bit-not-local patch.
