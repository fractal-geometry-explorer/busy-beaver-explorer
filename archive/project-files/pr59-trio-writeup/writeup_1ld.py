#!/usr/bin/env python3
"""Fill the 1LD 15M write-up into the repo from the job's final checkpoint.
usage: writeup_1ld.py REPO STATE_JSON DATE(YYYY-MM-DD) DATETEXT("19 December 2026")
"""
import json, sys, re, os

repo, statef, date, datetext = sys.argv[1:5]
M = "1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---"
H = os.path.join(repo, "holdouts")
D = os.path.join(H, M)
s = json.load(open(statef))
ev = s["events"]
junk = [int(e.split()[2]) for e in ev if e.startswith("JUNK")]
r1011 = [int(e.split()[2]) for e in ev if e.startswith("1011 round")]
assert len(junk) == len(r1011) and all(o - 1 in set(junk) for o in r1011)
d2 = [e for e in ev if e.startswith("1011 round") and "deficit 1 " not in e]
near = s["near"]
j2c8 = [int(n.split()[2]) for n in near if " j 2 c 8 " in n]
inwin_j2 = [n for n in near if " j 2 " in n and "junk" in n]
bad = [n for n in near if "junk" in n and "junk-safe" not in n]
assert not bad and not inwin_j2, (bad, inwin_j2)
final_round = s["round"] if s["round"] % 1000 == 0 else s["round"] + 1   # piperun round r = visp round r+1; the job stops at the target itself
length = s["length"]
n_new = len(r1011)
n_tot = 20 + n_new
fmt = lambda x: f"{x:,}"
def lst(xs):
    xs = [fmt(x) for x in xs]
    return ", ".join(xs[:-1]) + " and " + xs[-1]
FR = fmt(final_round)
words = {71: "seventy-one", 72: "seventy-two", 73: "seventy-three", 74: "seventy-four", 75: "seventy-five", 76: "seventy-six"}
chance = 0.463 ** n_tot
exp = int(f"{chance:.0e}".split("e")[1])
mant = f"{chance:.0e}".split("e")[0]

def sub(path, old, new, count=1):
    t = open(path).read()
    assert t.count(old) == count, (path, old[:80], t.count(old))
    open(path, "w").write(t.replace(old, new))

# README
R = os.path.join(D, "README.md")
sub(R, "and twenty of about 2·10^-7.",
    f"and twenty of about 2·10^-7 ({words.get(n_tot, str(n_tot))}, the count to round {FR}, of about {mant}·10^{exp}).")
sub(R, "20 visits to `1011` to round 4,000,000) have `k = 2`",
    f"20 visits to `1011` to round 4,000,000, {n_tot} to round {FR}) have `k = 2`")
dnote = ""
if d2:
    rr = [int(e.split()[2]) for e in d2]
    dnote = ((f" In rounds {lst(rr)} the visit" if len(rr) > 1 else f" In round {fmt(rr[0])} the visit") +
             " met `1011` with deficit 2 instead of 1; it was still harmless.")
sec = f"""
<!-- word-pass-run:begin -->
## The word pass to round {FR} ({datetext})

**Computed (not proved): no halt in the first {FR} rounds.** `c/piperun.c` with `PIPE_MODE_A=1` (see above) was
started from the `visp` word at round 4,000,000 and run as a restartable long-run job (`c/piperun_driver2.py` in
`../1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---/`, checkpoints every 8,000 rounds, 3 threads). Through round {FR}
no visit meets `111`. A visit meets `1011` (and writes `1000`) {n_new} more times, in rounds {lst(r1011)}: {n_tot} times in
{FR} rounds with the 20 of the table above. Each time the round before ends in the shape that `lean/JunkShapes.lean`
proves harmless: the last doubling block, one block `000` with count 2 (j = 1, c = 2), then the junk.{dnote} No dirty stop
has had two or more blocks after the last doubling block, which is the only way to a dangerous one (c not a power of
2). The run's junk-window log shows two blocks after the last doubler with count 8, one visit above the window 4 to 7
where j = 2 junk would happen, {len(j2c8)} times (rounds {lst(j2c8)}), and never a count in that window. The word is then
{fmt(length)} cells long. The same pattern holds for the two `0LB` relatives to round 20,000,000 (see their READMEs).
<!-- word-pass-run:end -->"""
sub(R, "<!-- word-pass-a:end -->", "<!-- word-pass-a:end -->" + sec)

# status.json (string edits keep its formatting)
S = os.path.join(D, "status.json")
t = open(S).read()
reps = [
    ('"asof": "Status as of 24 November 2026."', f'"asof": "Status as of {datetext}."'),
    ("no halt up to round 4,000,000 (a faster simulator, <code>c/visp.c</code>; a visit meets <code>1011</code> only 20 times, always at the right end of the word)",
     f"no halt up to round {FR} (faster simulators, <code>c/visp.c</code> to round 4,000,000 and the word pass <code>c/piperun.c</code> beyond; a visit meets <code>1011</code> only {n_tot} times, always at the right end of the word and always in the shape proved harmless)"),
    ('"asof": "8 December 2026"', f'"asof": "{datetext}"'),
    ("unknown; locally blocked: 20 dirty stops in 4,000,000 rounds, all of the safe kind",
     f"unknown; locally blocked: {n_tot} dirty stops in {FR} rounds, all of the safe kind"),
    ("20 safe dirty stops would have chance about 2*10^-7",
     f"{n_tot} safe dirty stops would have chance about {mant}*10^{exp}"),
    ("(rounds 1 to 4,000,000, c/visps.c", f"(rounds 1 to {FR}, c/visps.c, c/piperun.c"),
    ("3,701,314, 3,988,383; full list in the README), each time at the right end of the word. Computed, not proved.",
     f"3,701,314, 3,988,383; full list in the README), each time at the right end of the word. The word pass <code>c/piperun.c</code> continues it to round {FR}: no visit to <code>111</code>, and {n_new} more visits to <code>1011</code> ({n_tot} in all), each after a dirty stop of the proved-harmless shape (one block after the last doubling block, c = 2). Computed, not proved."),
    ('"value": "round 4,000,000"', f'"value": "round {FR}"'),
    ("and carries on; no halt up to round 4,000,000.</p>", f"and carries on; no halt up to round {FR}.</p>"),
    ("(computed: no halt up to round 4,000,000)", f"(computed: no halt up to round {FR})"),
]
for a, b in reps:
    assert t.count(a) == 1, a[:80]
    t = t.replace(a, b)
open(S, "w").write(t)
json.loads(t)

# HALTING_ODDS.md row
sub(os.path.join(H, "HALTING_ODDS.md"),
    f"README.md) | unknown; locally blocked: 20 dirty stops in 4,000,000 rounds, all of the safe kind |",
    f"README.md) | unknown; locally blocked: {n_tot} dirty stops in {FR} rounds, all of the safe kind |")

# recent.d
rec = {
    "date": date, "prs": [], "kind": "progress",
    "title": f"The 1LD visit-law machine: no halt to round {FR} of the word pass",
    "text": (f"For {M}, the word pass (c/piperun.c, mode A) is continued from the visp word at round 4,000,000 to round {FR}: "
             f"no 111, so no halt. {n_new} more visits to 1011 (rounds {fmt(r1011[0])} to {fmt(r1011[-1])}), each after a dirty stop "
             f"of the proved-harmless shape (one block 000 with count 2 after the last doubling block): {n_tot} in {FR} rounds. "
             f"A dirty stop after two blocks (j = 2) never happened; the count there was 8, one visit above the window 4 to 7, "
             f"{len(j2c8)} times. The word is then {fmt(length)} cells long."),
    "rests": "c/piperun.c runs (trusted); the harmlessness of the j = 1 shape is lean/JunkShapes.lean (kernel)",
    "machines": [M],
}
open(os.path.join(H, "recent.d", f"{date}-1ld-visit-law-{final_round//1000000}m.json"), "w").write(json.dumps(rec, indent=1, ensure_ascii=False) + "\n")
print("ok", FR, n_new, n_tot, len(j2c8), length, len(d2), mant, exp)
