"""Finalize the segnext deep-run write-up in a busy-beaver-explorer checkout.
usage: python3 fin.py REPO ROUNDS L NSTEPS HOURS CLOSEST XBITS
(ROUNDS = mode-0 states after the start, L = |w| at the end, NSTEPS = applications of next, XBITS = bits of X-2^L at the end)"""
import json, os, sys
repo, R, L, N, H, CL, XB = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7])
A = "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---"; B = "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---"
fmt = lambda x: f"{x:,}"
lg = round(0.71 * L * 0.30103 / 1e6, 1)   # 10^6 units
odds_s = f"about 10^-{lg:g}·10^6"
JOB = "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB----segnext-deep"

claim_text = (f"DeepMind's map <code>next</code>, for which Lean proves <code>halts_iff_next</code> for both "
  f"1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB--- and 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---, transcribed as an integer map "
  f"(each bit list stored as its length and value) and run on the GMP map engine: {fmt(N)} applications of "
  f"<code>next</code> from <code>s0</code>, {fmt(R)} rounds, never <code>none</code>. At the end the left counter w has "
  f"{fmt(L)} cells and X &minus; 2<sup>L</sup> has {fmt(XB)} bits. The mode-0 states of <code>next</code> are exactly the "
  f"rounds of the Coq model: L = |w| and X = z + rem(w) + 1 (checked for the first 60 rounds, and at rounds 10,000, "
  f"20,000 and 96,982 against <code>c/model23.c</code>: same L, same bits of X &minus; 2<sup>L</sup>, same X mod "
  f"2<sup>64</sup>). So the Lean reduction and the Coq reduction, made independently, describe the same orbit, and "
  f"this run extends the model orbit's 400,000 rounds to {fmt(R)} with no corner. The integer module agrees with a "
  f"list-level copy of the Lean definitions on 27,449 random valid states and 3,000 orbit states; the engine agrees "
  f"with the module on 20,000 orbit states and 7,000 evaluations (<code>difftest.py</code>, 0 mismatches). "
  f"{H:.0f} hours on one core (longrun job <code>{JOB}</code>).")
claim = {"level": "trusted", "title": f"DeepMind's map next runs {fmt(R)} rounds without a halt", "text": claim_text,
         "where": "<code>tools/sweep/maps/m_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBZZZ.py</code>, "
                  "<code>tools/sweep/gmp/</code>, <code>tools/deepmind/segmented/pair-1RB1LA/README.md</code>"}
md_bullet = (f"- **DeepMind's map `next` runs {fmt(R)} rounds without a halt.** Lean's `halts_iff_next` map, transcribed "
  f"as an integer map (each bit list as length and value) and run on the GMP map engine: {fmt(N)} applications from "
  f"`s0`, {fmt(R)} rounds, never `none`; at the end |w| = L = {fmt(L)} and X − 2^L has {fmt(XB)} bits. The mode-0 "
  f"states of `next` are exactly the Coq model's rounds (L = |w|, X = z + rem(w) + 1; checked for rounds 0–59 and at "
  f"rounds 10,000, 20,000 and 96,982 against `c/model23.c`), so the Lean and Coq reductions describe the same orbit, and "
  f"this extends the model orbit's 400,000 rounds. Module checked against a list copy of the Lean definitions "
  f"(27,449 random states, 3,000 orbit states), engine against module by `difftest.py` (0 mismatches). "
  f"(`tools/sweep/maps/m_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBZZZ.py`, `tools/deepmind/segmented/pair-1RB1LA/README.md`)\n")

for M in (A, B):
    p = os.path.join(repo, "holdouts", M, "status.json")
    d = json.load(open(p))
    d["claims"] = [c for c in d["claims"] if not c["title"].startswith("DeepMind's map next runs")]
    i = next(k for k, c in enumerate(d["claims"]) if c["title"].startswith("The model orbit avoids corners"))
    d["claims"].insert(i + 1, claim)
    d["asof"] = "Status as of 7 December 2026."
    json.dump(d, open(p, "w"), indent=1, ensure_ascii=False); open(p, "a").write("\n")
    p = os.path.join(repo, "holdouts", M, "README.md")
    s = open(p).read()
    if "DeepMind's map `next` runs" not in s:
        j = s.index("- **The model orbit avoids corners")
        j = s.index("\n", j) + 1
        s = s[:j] + md_bullet + s[j:]
        open(p, "w").write(s)

# board entry evidence
p = os.path.join(repo, "holdouts", "one_lemma_away.json")
d = json.load(open(p))
for e in d["entries"]:
    if A in e.get("machines", []):
        e["evidence"] = (f"400,000 model rounds (L up to 1.32·10^8) at least 0.47·L bits away; DeepMind's Lean map next "
                         f"(halts_iff_next) run {fmt(R)} rounds (L = {fmt(L)}) on the GMP engine with no halt; "
                         "10^9 rounds for the last two.")
        e["proved"] = ("halts_iff_corner and halts_iff_r5_match (Coq, and Lean for the model); halts_iff_next and "
                       "halts_iff_pair (Lean, DeepMind's segmented reduction); M1c_needs_unmarked and M1d_needs_unmarked "
                       "(Coq, one direction).")
json.dump(d, open(p, "w"), indent=1, ensure_ascii=False); open(p, "a").write("\n")
print("odds string:", odds_s, "log10:", -round(0.71 * L * 0.30103))

for p in ("tools/sweep/README.md", "tools/deepmind/segmented/pair-1RB1LA/README.md"):
    p = os.path.join(repo, p)
    s = open(p).read()
    s = s.replace("{R}", fmt(R)).replace("{N}", fmt(N)).replace("{L}", fmt(L)).replace("{XB}", fmt(XB)).replace("{H}", f"{H:.0f}")
    open(p, "w").write(s)

p = os.path.join(repo, "tools/halting-odds/odds_data.py")
s = open(p).read()
lg10 = round(0.71 * L * 0.30103)
s = s.replace("SEGNEXT_LOG", str(-lg10)).replace("SEGNEXT_P", '"about 10^-%s"' % fmt(lg10))
s = s.replace("SEGNEXT_ROUNDS", fmt(R)).replace("SEGNEXT_L", fmt(L)).replace("  # segnext", "")
open(p, "w").write(s)

p = os.path.join(repo, "holdouts/recent.d/2026-12-07-segnext-1RB1LA-deep.json")
ent = {"date": "2026-12-07", "prs": [], "kind": "run",
       "title": "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF pair: DeepMind's Lean map next run %s rounds, and it is the Coq model's orbit" % fmt(R),
       "text": ("The map next, for which Lean proves halts_iff_next for 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB--- and "
                "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC--- at once, now runs on the GMP map engine (difftest: 0 mismatches). "
                "Its mode-0 states are exactly the rounds of the Coq model behind halts_iff_corner (L = |w|, X = z + rem(w) + 1; "
                "same L and X mod 2^64 as c/model23.c at rounds 10,000, 20,000 and 96,982), so the two independent reductions "
                "ask one question. The run reached %s rounds (L = %s, %s applications of next) with no halt, past the earlier "
                "400,000 model rounds. Heuristic halting odds added for both machines: %s." % (fmt(R), fmt(L), fmt(N), "about 10^-" + fmt(lg10))),
       "rests": "trusted",
       "machines": [A, B]}
json.dump(ent, open(p, "w"), indent=1, ensure_ascii=False); open(p, "a").write("\n")
