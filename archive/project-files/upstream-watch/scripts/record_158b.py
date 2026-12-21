#!/usr/bin/env python3
"""Record busycoq PR 158 update (head 5a8f4b5, 17 Dec 2026): adds 1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC."""
import json, re
R = "/home/user/busy-beaver-explorer/holdouts"
DATE, NICE, BASE, N, HEAD = "2026-12-17", "17 December 2026", "1db1e73", 158, "5a8f4b5"
URL = f"https://github.com/ccz181078/busycoq/pull/{N}"
A = "1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB"
M = "1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC"
F = "verify/M_1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_HHH1LC.v"
SECS, CHK = 7, 97
THM = "nonhalt : ~ halts tm c0"
HOW = (f'Its proof is short: mirrored and with its states renamed, this machine is <code>{A}</code> started in state E instead of A, '
       'so it reuses that proof\'s symbolic runner, block laws and stack invariant and only adds the opening run from the E start.')
def save(p, d):
    with open(p, "w") as f: f.write(json.dumps(d, indent=1, ensure_ascii=False) + "\n")
sp = f"{R}/{M}/status.json"; s = json.load(open(sp))
head = (f"<b>Decided by an outside Rocq proof: it never halts.</b> <a href=\"{URL}\">Busycoq pull request {N}</a> "
        f"(ddwalias, {NICE}; open, not merged) contains <code>{F}</code>, whose theorem <code>{THM}</code> "
        f"we compiled on {NICE} with Coq 8.20.1 against busycoq's BB6 branch ({BASE}): {SECS} s, <code>Print Assumptions</code> "
        f"says closed under the global context, <code>coqchk</code> accepts it, and <code>tm</code> is this machine. {HOW} "
        "It is their proof, not one written in this repository; everything else on this page is what this repository found on its own.")
v = s["verdict"]
v[0] = re.sub(r"^<b>The question is open([^<]*)\.</b>", lambda m: "<b>From this repository's own work alone, the question is open" + m[1] + ".</b>", v[0])
assert v[0].startswith("<b>From this")
s["verdict"] = [head] + v
s["intro"][0] = re.sub(r"^Nobody knows whether this six-state, two-symbol Turing machine halts when started on a blank tape: it is one of the holdouts left open by the bbchallenge project\.",
    f"This six-state, two-symbol Turing machine was one of the holdouts left open by the bbchallenge project. On {NICE} an outside Rocq proof settled it: it never halts.", s["intro"][0])
assert not s["intro"][0].startswith("Nobody")
s["explainer"]["lede"] = re.sub(r"^Nobody knows\.", "It never halts: an outside Rocq proof settles it (see the ledger). What follows is what this repository found on its own.", s["explainer"]["lede"])
assert not s["explainer"]["lede"].startswith("Nobody")
s["asof"] = f"Status as of {NICE}."
s["summary"] = s["summary"].rstrip() + f" Decided outside: busycoq PR {N} (Rocq, compiled here) proves it never halts."
s["decision"] = "nonhalting"; s["decision_level"] = "outside"; s.pop("halting_odds", None)
save(sp, s)
rp = f"{R}/{M}/README.md"; t = open(rp).read()
sec = (f"\n## Decided upstream ({NICE}): never halts\n\n[busycoq pull request {N}]({URL}) (ddwalias, open; commit {HEAD}) proves `{THM}` in `{F}` (85 lines).\n"
       f"Compiled here on {NICE} (Coq 8.20.1, BB6 {BASE}, {SECS} s, closed under the global context; coqchk OK, {CHK} s). "
       + re.sub(r"<code>(.*?)</code>", r"`\1`", HOW) + "\n")
i = t.index("\n## What it does"); t = t[:i] + "\n" + sec + t[i:]
open(rp, "w").write(t)
# first machine: file rewritten at the new head; recompiled
ra = f"{R}/{A}/README.md"; t = open(ra).read()
t = t.replace("(ddwalias, open) proves `nonhalt : ~ halts tm c0` in `verify/M_1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_HHH1RB.v` (2,517 lines).",
              f"(ddwalias, open) proves `nonhalt : ~ halts tm c0` in `verify/M_1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_HHH1RB.v` (2,517 lines; 2,641 lines at commit {HEAD}, which also proves `{M}`; recompiled: 29 s, closed, coqchk OK 115 s).")
open(ra, "w").write(t)
ep = f"{R}/external.json"; e = json.load(open(ep))
e["prs"][str(N)] = {"title": "BB6: prove nonhalting for two mirror-related holdouts", "author": "ddwalias", "date": DATE}
for p in e["machines"][A]["prs"]:
    if p["n"] == N: p["compiled"].update({"head": HEAD, "seconds": 29})
comp = {"coq": "8.20.1", "base": BASE, "head": HEAD, "date": NICE, "seconds": SECS, "theorem": THM, "axioms": [], "coqchk": True}
e["machines"].setdefault(M, {}).setdefault("prs", []).append({"n": N, "claim": "nonhalting", "file": F, "compiled": comp})
e["asof"] = NICE
with open(ep, "w") as f: f.write(json.dumps(e, indent=1, ensure_ascii=False))
mp = f"{R}/benchmark/methods.json"; mj = json.load(open(mp))
mj[M] = ["N2", "high", f"N2: busycoq PR {N} (ddwalias): mirror and state renaming of {A} started in E; reuses its stack invariant and potential"]
save(mp, mj)
rec = {"date": DATE, "prs": [], "kind": "nonhalting",
 "title": f"Another holdout decided upstream: busycoq pull request {N} adds {M} (never halts)",
 "text": (f"ddwalias extended busycoq pull request <a href=\"{URL}\">{N}</a> (commit {HEAD}) with an 85-line proof that {M} never halts: mirrored and renamed, it is {A} started in state E, "
          f"so it reuses that proof's stack invariant. Compiled here with Coq 8.20.1 against the BB6 branch ({BASE}) in {SECS} s, closed under the global context, and coqchk accepts it."),
 "rests": "coq", "machines": [M]}
save(f"{R}/recent.d/{DATE}-busycoq-pr-{N}b.json", rec)
print("ok")
