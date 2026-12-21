import json, sys, os
R = "/home/user/wt/m11/holdouts/"
M1 = "1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD"
M2 = "1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF"
MM = "1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC"
N = json.load(open("/tmp/w/docs/numbers.json"))

def wall_table(fE, other, onote=""):
    return ("<table class=\"tbl\"><thead><tr><th>wall</th><th>rightward, first cell read in %s</th><th>rightward, in %s</th><th>leftward</th></tr></thead><tbody>"
            "<tr><td><code>11</code>, <code>111</code>, <code>1111</code>, <code>11111</code></td><td>through</td><td>back</td><td>through</td></tr>"
            "<tr><td><code>00</code></td><td>back</td><td>through</td><td>back</td></tr>"
            "<tr><td><code>000</code></td><td><b>halts</b></td><td>back</td><td>back</td></tr>"
            "<tr><td><code>0000</code></td><td>back%s</td><td><b>halts</b></td><td>back</td></tr>"
            "<tr><td>blank right end</td><td>back</td><td>back</td><td></td></tr></tbody></table>") % (fE, other, onote)

def update(m, spec):
    p = R + m + "/status.json"
    d = json.load(open(p))
    d["asof"] = "Status as of 9 December 2026."
    d["summary"] = spec["summary"]
    d["family"] = spec["family"]
    d["verdict"] = [spec["verdict"]]
    d["halting_odds"] = spec["odds"]
    claims = d["claims"]
    out = []
    for c in claims:
        t = c["title"]
        if t in ("Nearly halving domains", "Domains shrinking by halves"):
            out.extend(spec["new_claims"])
            continue
        if c["level"] == "open":
            c["text"] = spec["open_text"]
        out.append(c)
    d["claims"] = out
    ex = d["explainer"]
    ex["lede"] = spec["lede"]
    ex["facts"] = spec["facts"]
    keep = [s for s in ex["sections"] if s["id"] in ("shape", "related-machines")]
    ex["sections"] = spec["sections"] + keep
    json.dump(d, open(p, "w"), indent=1, ensure_ascii=False)
    open(p, "a").write("\n")

# ---------------- M1 ----------------
m1 = dict(
 summary=("Decoded: one transition away from the ray-among-walls table of " + MM + " (B0 differs, fired only at the right end): "
          "the head is a ray among walls in alternating tape, and the walls form a counter whose blocks are S, S/4, S/4, S/8, S/16, ... "
          "with a regular part that keeps deepening. No turn on 1100, the only known source of a halt, in 2.4&middot;10<sup>14</sup> steps."),
 family="a ray among mirror walls: a counter whose regular levels keep deepening",
 verdict=("<b>Open.</b> Decoded on 9 December 2026. With C and D renamed, the table is that of " + MM +
          " (decoded the same day) except B0, which fires only at the blank right end, so the same ray rules hold: the head is a ray bouncing among walls "
          "(two equal neighbouring cells) in alternating tape, and each wall lets it through or turns it back according to the ray's phase (Lean, <code>lean/Rays.lean</code>). "
          "The walls form a counter whose blocks are S, S/4, S/4, S/8, S/16, S/32, ... cells (S the sweep count; the earlier &ldquo;nearly halving domains&rdquo;), and the part of the tape where it is exactly regular keeps growing. "
          "26 of the 32 sweep classes are proved in Lean for all block lengths. A halt needs a zero run 000 met in phase E; in the related table that only follows a turn on 1100, which this run has never made in 2.4&middot;10<sup>14</sup> steps."),
 odds={
  "asof": "9 December 2026",
  "log10_p_ever": -0.5,
  "p_ever": "about 0.3 (the random model diverges, but very slowly, and the growing regular part may stop it)",
  "p_hunt": "about 0.02 for 100 times the compute of the 2.4*10^14-step run (3 more doublings of the sweeps)",
  "outlook": "probably-halts-unreachable",
  "route": "neither",
  "target": "word",
  "model": "A halt is a rightward ray reading 0001 with E on the first 0 (or 00001 with D). In the related table such a run arises only when the ray turns back on 1100 and the returning ray reads it in E. Here: 0 turns on 1100 in 2.4*10^14 steps; reflections at distance 2 from a 00 come about once per doubling of the sweeps; with the related run's ratio of distance-0 to distance-2 turns (about 1 to 50) and a 38% chance of return in E, about 0.007 halts per doubling of the sweep count, some 100 doublings away.",
  "proof": "A non-halting proof would need an invariant keeping turns on 1100 (or any 000 met in phase E) away; the run shows a lead (the distance from a reflection to the next 00 is never 1, 3, 5, 7 or 9 here, unlike in the sister run) but no proof.",
  "basis": "Claims 'The ray rules' (Lean), 'Halting needs a 000 met in phase E' (Lean), 'No turn on 1100' (c/raysim.cpp to 2.4*10^14 steps, stats mode to 10^13) and 'The random model' (heuristic).",
  "confidence": "low"
 },
 new_claims=[
  {"level": "kernel", "title": "The ray rules",
   "text": "With C and D swapped this is the table of " + MM + " with B0 = 1RD instead of 1LC. Going right the head crosses alternating tape in the cycle E@1, E@0, F@1, D@0, going left in C@0, D@1, complementing it (<code>fly_right_E</code>, <code>fly_right_F</code>, <code>fly_left</code>, for any length). At each wall (<code>11</code>, <code>111</code>, <code>1111</code>, <code>11111</code>, <code>00</code>, <code>000</code>, <code>0000</code>) and in each phase the ray goes through or turns back: 19 wall rules, each a finite run with the rest of the tape unknown; the only one that uses B0 is <code>0000</code> met in E (back, 23 steps). The blank right end turns the ray back (<code>right_end_E</code>, <code>right_end_D</code>).",
   "where": "<code>lean/Rays.lean</code> (generated by <code>py/rays.py</code>)"},
  {"level": "kernel", "title": "Halting needs a 000 met in phase E",
   "text": "B is entered only from A on 0 and A only from F on 0; a rightward ray in phase E meeting <code>0001</code> halts, and so does one in phase D meeting <code>00001</code>.",
   "where": "<code>enter_B</code>, <code>enter_A</code>, <code>halt_000</code>, <code>halt_0000</code>, <code>lean/Rays.lean</code>"},
  {"level": "kernel", "title": "26 of the 32 sweep classes, for all block lengths",
   "text": "The sweeps (from a new left cell in C to the next) of the classes 0, 1, 2, 4, 5, 7, 8, 9, 10, 12 to 18, 20, 21, 23 to 26, 28 to 31 mod 32 (as in sweeps 16,001 to 16,032 of the run) are proved for every length of the up to four long blocks they cross; the step count is linear in the block counts (e.g. <code>24 * a + 40 * b + 32 * c + 951</code>). Classes 3, 6, 11, 19, 22, 27 are carries into deeper levels.",
   "where": "<code>sweep_k</code>, <code>lean/Sweeps1.lean</code> to <code>Sweeps4.lean</code> (generated by <code>py/sweeps.py</code>)"},
  {"level": "trusted", "title": "The ray simulator, and no halt in 2.4&middot;10<sup>14</sup> steps",
   "text": "<code>c/raysim.cpp</code> runs the ray picture exactly (flights in O(log n)); it matches direct simulation (<code>c/leftsnaps.c</code>) byte for byte on all 16,826 sweep snapshots of the first 10<sup>9</sup> steps (<code>py/check_raysim.py</code>). It runs 2.4&middot;10<sup>14</sup> steps without a halt: 8,388,608 sweeps (2<sup>23</sup>, step 241,838,916,190,617), tape from &minus;16,777,215 to 311,346, 34,568 walls, in about 30 minutes.",
   "where": "<code>c/raysim.cpp</code>, <code>py/check_raysim.py</code>"},
  {"level": "trusted", "title": "The counter: blocks S, S/4, S/4, S/8, S/16, ...",
   "text": "At sweep 2<sup>20</sup> the blocks of alternating cells from the left end are 1048685, 262139, 262141, 131069, 65570, 32755, 24585, ... cells (1.0001 S, 0.2500 S, 0.2500 S, 0.1250 S, 0.0625 S, 0.0312 S, 0.0234 S, ...). From one doubling of S to the next every block of a regular prefix doubles and the wall clusters between the blocks stay the same words; that prefix had 4 blocks at S = 2<sup>14</sup>, 8 at 2<sup>16</sup>, 14 at 2<sup>20</sup> (1.82 S of the 1.99 S cells). The clusters after the first 1, 3, 4 and 5 blocks repeat every 8, 16, 32 and 128 sweeps.",
   "where": "<code>raysim ... sweeps</code>, <code>raysim ... depth</code>"},
  {"level": "trusted", "title": "No turn on 1100",
   "text": "In the related table a 000 ahead of the ray only ever came from a turn of the ray on <code>1100</code>. This run has made none in 2.4&middot;10<sup>14</sup> steps (and met no 000 at all, in any phase); The distance from a reflection (D on a 1) to the next <code>00</code> is 2, 4, 6, 8 or more than 9, never odd up to 9, while in the sister run of 1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF odd distances are common (to 10<sup>13</sup> steps).",
   "where": "<code>raysim ... stats</code> and the counters <code>pre1100</code>, <code>near3</code>"},
  {"level": "heuristic", "title": "The random model",
   "text": "Reflections two cells before a <code>00</code> come about once per doubling of the sweep count; taking the sister run's ratio of turns on <code>1100</code> to these (about 1 to 50) and the 38% chance that the next ray reaches the turning cell in E, a halt has a chance of roughly 0.007 per doubling of the sweeps. The sum diverges, but some 100 doublings (a factor 4 in steps each) away; the growing regular part may drive the chance per doubling to 0.",
   "where": ""},
 ],
 open_text=("Not known. The ray rules and the low sweeps are proved; the deep part of the counter has no formula. A halt is a rightward ray meeting <code>0001</code> in phase E or <code>00001</code> in phase D, and in 2.4&middot;10<sup>14</sup> steps no zero run 000 has stood ahead of a rightward ray at all. <b>Next step.</b> Find the invariant behind the missing turns on 1100 and the even distances to the next 00 (it would be a non-halting proof), e.g. as a closed language of wall clusters with gaps mod 4."),
 lede="Nobody knows. The run is decoded: the head is a ray bouncing among walls, the same rules as " + MM + "; the walls form a counter with halving blocks. This page shows the rules and what a halt would need.",
 facts=[
  {"level": "trusted", "value": "2.4&middot;10<sup>14</sup> steps", "text": "No halt in the exact ray simulator <code>c/raysim.cpp</code>."},
  {"level": "kernel", "value": "19 wall rules", "text": "How a wall lets the ray through or turns it back, proved in Lean; plus 26 whole sweeps for all block lengths."},
  {"level": "trusted", "value": "S, S/4, S/4, S/8, ...", "text": "The block lengths of the counter (S the sweep count)."},
  {"level": "trusted", "value": "0", "text": "Turns on 1100 (the only known source of a halt) in 2.4&middot;10<sup>14</sup> steps."},
 ],
 sections=[
  {"id": "ray", "eyebrow": "Decode", "heading": "A ray among walls",
   "html": ["<p>Swap the names C and D and the table is that of " + MM + ", decoded the same day, with one transition changed: B0. B0 comes only after F and A have read 0s, i.e. when a rightward ray reads three 0s in a row, and inside the tape that never happens: it fires at the blank right end only.</p>",
            "<p>Away from <em>walls</em> (two equal neighbouring cells) the tape alternates <code>1010</code>. Going right the head crosses alternating tape in the cycle E@1, E@0, F@1, D@0, going left in C@0, D@1, and complements every cell it crosses. So the head is a ray flying from wall to wall; its state on arrival depends on the distance mod 4 (right) or mod 2 (left). At a wall it goes through or turns back:</p>",
            wall_table("E", "F or D", " (23 steps; uses B0)"),
            "<p>All proved in Lean (<code>lean/Rays.lean</code>). The C++ simulator <code>c/raysim.cpp</code> runs this picture exactly and matches direct simulation byte for byte on every sweep of the first 10<sup>9</sup> steps.</p>"]},
  {"id": "counter", "eyebrow": "The counter", "heading": "Blocks S, S/4, S/4, S/8, S/16, ...",
   "html": ["<p>Each sweep starts at the left end, where the head writes two new cells, and ends when the ray comes back. The walls gather into clusters between long blocks of alternating cells. At sweep S = 2<sup>20</sup> (step 3.78&middot;10<sup>12</sup>) the blocks from the left end are</p>",
            "<pre>cells:  1048685 262139 262141 131069 65570  32755  24585  10240  12317  10307  14326  20484 ...\n/ S:     1.0001 0.2500 0.2500 0.1250 0.0625 0.0312 0.0234 0.0098 0.0117 0.0098 0.0137 0.0195 ...</pre>",
            "<p>These are the &ldquo;nearly halving domains&rdquo;. Every block of the regular prefix grows linearly in S, and the clusters between them repeat exactly: every 8 sweeps after the first block, 16 after the third, 32 after the fourth, 128 after the fifth. Of each 32 sweeps, 26 stay within the first four blocks (proved in Lean for all block lengths, <code>lean/Sweeps1.lean</code> to <code>Sweeps4.lean</code>), and 6 carry deeper. The regular prefix keeps deepening: 4 blocks at S = 2<sup>14</sup>, 14 blocks (1.82 S of the 1.99 S cells) at 2<sup>20</sup>; the rest, near the right end, is an irregular mix of short blocks.</p>",
            "<p>1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF builds the same kind of counter by the same rules, but only two of its levels are regular.</p>"]},
  {"id": "halting", "eyebrow": "What halting would need", "heading": "A 000 met in phase E",
   "html": ["<p>Only B on 1 halts; B comes only after A on 0, A only after F on 0. So a halt is a rightward ray reading <code>0001</code> with E on the first 0, or <code>00001</code> with D on the first 0 (Lean: <code>halt_000</code>, <code>halt_0000</code>). In the related table such a zero run ahead of the ray only ever came from the ray turning back on <code>1100</code>, and the next ray then halts if it reads that cell in E. This run has never turned on <code>1100</code> in 2.4&middot;10<sup>14</sup> steps, and no 000 has ever stood ahead of a rightward ray.</p>",
            "<p>Random model: about 0.007 halts per doubling of the sweep count (borrowing the sister run's rate of 1100 turns relative to near turns). The sum diverges, but some 100 doublings away, and the growing regular part may stop it altogether: a hunt does not pay; a proof of the missing invariant would decide it.</p>"]},
 ],
)

# ---------------- M2 ----------------
m2 = dict(
 summary=("Decoded: the table is that of " + MM + " (renamed) started in another state, so the same ray-among-walls rules hold; "
          "the walls form a counter with two regular levels (S and S/4 cells) and an irregular high part. A halt needs a turn on 1100 that comes back in the wrong phase; "
          "%s such turns in 10<sup>15</sup> steps, all safe." % N["m2"]["turns_word"]),
 family="a ray among mirror walls: a counter with periodic low levels and a chaotic high part",
 verdict=("<b>Open.</b> Decoded on 9 December 2026. Renamed, the table is exactly that of " + MM + " (decoded the same day), started in that table's state F, "
          "so its ray rules hold here: the head is a ray bouncing among walls (two equal neighbouring cells) in alternating tape, and each wall lets it through or turns it back according to the ray's phase (Lean, <code>lean/Rays.lean</code>). "
          "The walls form a counter whose first two blocks are S and S/4 cells (S the sweep count; the clusters after them repeat every 8 and 32 sweeps; 18 of 32 sweep classes proved in Lean for all block lengths) and whose high part is irregular. "
          "A halt needs a zero run 000 met in phase F, which only follows a turn on 1100; the random model expects about %s halts per doubling of the sweeps, so a halt is plausible but far." % N["m2"]["halt_rate"]),
 odds={
  "asof": "9 December 2026",
  "log10_p_ever": 0,
  "p_ever": "about 1 in the model (about %s per doubling of the sweep count; the sum diverges)" % N["m2"]["halt_rate"],
  "p_hunt": "about %s for 100 times the compute of the 10^15-step run (c/raysim.cpp to about 10^17 steps)" % N["m2"]["p_hunt"],
  "outlook": "probably-halts-reachable" if N["m2"]["reachable"] else "probably-halts-unreachable",
  "route": "hunt" if N["m2"]["reachable"] else "neither",
  "target": "word",
  "model": "A halt is a rightward ray reading 0001 with F on the first 0 (or 00001 with D). Such a run ahead of the ray only arises when the ray turns back on 1100; the returning ray reads that cell in F (halt) instead of D when the leftward ray between crossed 1-runs. Turns on 1100: %s in 10^15 steps (about %s per doubling of the sweep count); for ordinary turns the return is in F 35%% of the time; so about %s halts per doubling of the sweeps (a factor 4 in steps)." % (N["m2"]["turns"], N["m2"]["turn_rate"], N["m2"]["halt_rate"]),
  "proof": "A non-halting proof would have to show that turns on 1100 always come back in the safe phase; local configurations with 1-runs in between halt, so it depends on the irregular high part.",
  "basis": "Claims 'The ray rules' (Lean), 'Halting needs a 000 met in phase F' (Lean), 'Near misses' (c/raysim.cpp to 10^15 steps) and 'The random model' (heuristic).",
  "confidence": "low"
 },
 new_claims=[
  {"level": "kernel", "title": "The ray rules",
   "text": "Renaming A..F as F, A, B, C, D, E gives the table of " + MM + ". Going right the head crosses alternating tape in the cycle F@1, F@0, A@1, D@0, going left in E@0, D@1, complementing it (<code>fly_right_F</code>, <code>fly_right_A</code>, <code>fly_left</code>, for any length). At each wall (<code>11</code>, <code>111</code>, <code>1111</code>, <code>11111</code>, <code>00</code>, <code>000</code>, <code>0000</code>) and in each phase the ray goes through or turns back: 19 wall rules, each a finite run with the rest of the tape unknown. The blank right end turns the ray back (<code>right_end_F</code>, <code>right_end_D</code>).",
   "where": "<code>lean/Rays.lean</code> (generated by <code>py/rays.py</code>)"},
  {"level": "kernel", "title": "Halting needs a 000 met in phase F",
   "text": "C is entered only from B on 0 and B only from A on 0; a rightward ray in phase F meeting <code>0001</code> halts, and so does one in phase D meeting <code>00001</code>.",
   "where": "<code>enter_C</code>, <code>enter_B</code>, <code>halt_000</code>, <code>halt_0000</code>, <code>lean/Rays.lean</code>"},
  {"level": "kernel", "title": "18 of the 32 sweep classes, for all block lengths",
   "text": "The sweeps (from a new left cell in E to the next) of the classes 0, 1, 2, 4, 5, 7, 8, 10, 12, 16, 17, 18, 20, 21, 23, 24, 26, 28 mod 32 (as in sweeps 16,001 to 16,032 of the run) are proved for every length of the up to two long blocks they cross; the step count is linear in them (e.g. <code>24 * a + 16 * b + 369</code>). The other 14 classes are carries into the high part.",
   "where": "<code>sweep_k</code>, <code>lean/Sweeps.lean</code> (generated by <code>py/sweeps.py</code>)"},
  {"level": "trusted", "title": "The ray simulator, and no halt in 10<sup>15</sup> steps",
   "text": "<code>c/raysim.cpp</code> runs the ray picture exactly (flights in O(log n)); it matches direct simulation (<code>c/leftsnaps.c</code>) byte for byte on all 16,597 sweep snapshots of the first 10<sup>9</sup> steps (<code>py/check_raysim.py</code>). It runs 10<sup>15</sup> steps without a halt: %s sweeps, tape from %s to %s, %s walls, in %s." % (N["m2"]["sweeps"], N["m2"]["lo"], N["m2"]["hi"], N["m2"]["walls"], N["m2"]["time"]),
   "where": "<code>c/raysim.cpp</code>, <code>py/check_raysim.py</code>"},
  {"level": "trusted", "title": "The counter: two regular levels",
   "text": "At sweep 2<sup>20</sup> the first blocks of alternating cells are 1048617 and 262159 cells (S and S/4), then 408601, 12201, 31807, ...: the third block was 0.25 S, 0.41 S and 0.39 S at sweeps 2<sup>18</sup>, 2<sup>19</sup>, 2<sup>20</sup>. The clusters after the first two blocks repeat every 8 and 32 sweeps; beyond them no period up to 256 (sweeps 26,000 to 52,000).",
   "where": "<code>raysim ... sweeps</code>, <code>raysim ... depth</code>"},
  {"level": "trusted", "title": "Near misses",
   "text": "Turns of the ray on <code>1100</code> (which leave <code>1000</code> ahead of the next rightward ray): %s in 10<sup>15</sup> steps, at sweeps %s; each time the next ray met the 000 in the safe phase D." % (N["m2"]["turns"], N["m2"]["turn_sweeps"]),
   "where": "<code>raysim</code> counters <code>pre1100</code>, <code>near3</code>"},
  {"level": "heuristic", "title": "The random model",
   "text": "For an ordinary turn of D on a 1, the next rightward ray reaches that cell in F 35%% of the time (10<sup>13</sup> steps). Turns on 1100 come about %s per doubling of the sweep count, so a halt has a chance of about %s per doubling of the sweeps (a factor 4 in steps). The sum diverges; a hunt to 10<sup>17</sup> steps (about 3 more doublings of the sweeps) has a chance of about %s." % (N["m2"]["turn_rate"], N["m2"]["halt_rate"], N["m2"]["p_hunt"]),
   "where": ""},
 ],
 open_text=("Not known. The ray rules and the low sweeps are proved; the high part of the counter is irregular. A halt is a rightward ray meeting <code>0001</code> in phase F or <code>00001</code> in phase D; such a run only follows a turn on 1100, %s times so far, each met in the safe phase. <b>Next step.</b> A halt hunt with <code>c/raysim.cpp</code> beyond 10<sup>15</sup> steps, shared with " % N["m2"]["turns"] + MM + ", whose run obeys the same rules."),
 lede="Nobody knows. The run is decoded: it is the table of " + MM + " started in another state, a ray bouncing among walls; this page shows the rules and what a halt would need.",
 facts=[
  {"level": "trusted", "value": "10<sup>15</sup> steps", "text": "No halt in the exact ray simulator <code>c/raysim.cpp</code>."},
  {"level": "kernel", "value": "19 wall rules", "text": "How a wall lets the ray through or turns it back, proved in Lean; plus 18 whole sweeps for all block lengths."},
  {"level": "trusted", "value": "S, S/4", "text": "The two regular blocks of the counter (S the sweep count); the rest is irregular."},
  {"level": "heuristic", "value": "~%s" % N["m2"]["halt_rate"], "text": "Chance of a halt per doubling of the sweep count, in the random model."},
 ],
 sections=[
  {"id": "ray", "eyebrow": "Decode", "heading": "A ray among walls",
   "html": ["<p>Rename the states A..F as F, A, B, C, D, E and the table is exactly that of " + MM + ", decoded the same day; this run is that table started in its state F. The runs differ, the rules are the same.</p>",
            "<p>Away from <em>walls</em> (two equal neighbouring cells) the tape alternates <code>1010</code>. Going right the head crosses alternating tape in the cycle F@1, F@0, A@1, D@0, going left in E@0, D@1, and complements every cell it crosses. So the head is a ray flying from wall to wall; its state on arrival depends on the distance mod 4 (right) or mod 2 (left). At a wall it goes through or turns back:</p>",
            wall_table("F", "A or D"),
            "<p>All proved in Lean (<code>lean/Rays.lean</code>). The C++ simulator <code>c/raysim.cpp</code> runs this picture exactly and matches direct simulation byte for byte on every sweep of the first 10<sup>9</sup> steps.</p>"]},
  {"id": "counter", "eyebrow": "The counter", "heading": "Two regular levels and a chaotic high part",
   "html": ["<p>Each sweep starts at the left end, where the head writes two new cells, and ends when the ray comes back. The walls gather into clusters between long blocks of alternating cells. At sweep S = 2<sup>20</sup>, from the left end (gap to the previous wall : the wall's cell):</p>",
            "<pre>11:0 1048617:0 9:0 4:1 262159:1 38:0 120:1 15:1 408601:1 12201:1 31807:1 5581:1 17955:1 1:1 1:1 ...</pre>",
            "<p>The first block is S cells, the second S/4; the clusters after them repeat every 8 and 32 sweeps, and 18 of each 32 sweeps stay within them (proved in Lean for all block lengths, <code>lean/Sweeps.lean</code>). The other sweeps carry into the high part, about three quarters of S cells of irregular blocks that merge and split. The sister machine 1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD, one transition away, builds the same kind of counter with many more regular levels.</p>"]},
  {"id": "halting", "eyebrow": "What halting would need", "heading": "A 000 met in phase F",
   "html": ["<p>Only C on 1 halts; C comes only after B on 0, B only after A on 0. So a halt is a rightward ray reading <code>0001</code> with F on the first 0, or <code>00001</code> with D on the first 0 (Lean: <code>halt_000</code>, <code>halt_0000</code>). A zero run 000 ahead of the ray only arises when the ray turns back on <code>1100</code> (D on the second 1 rewrites it to 0). The next ray reads that cell in D (safe) if the leftward ray between retraced the first one's phases, and in F (halt) if it crossed 1-runs that shifted its phase.</p>",
            "<p>%s turns on 1100 in 10<sup>15</sup> steps, all safe. Random model: about %s halts per doubling of the sweep count; plausible, but far.</p>" % (N["m2"]["turns_word"].capitalize(), N["m2"]["halt_rate"])]},
 ],
)
update(M1, m1)
update(M2, m2)
print("ok")
