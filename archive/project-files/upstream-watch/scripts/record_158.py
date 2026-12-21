#!/usr/bin/env python3
"""Record busycoq PR 158 (ddwalias; compiled 17 Dec 2026, library = BB6 1db1e73). Usage: record_158.py SECS CHKSECS"""
import json, re, sys
R = "/home/user/busy-beaver-explorer/holdouts"
DATE, NICE, BASE, N = "2026-12-17", "17 December 2026", "1db1e73", 158
SECS, CHK = int(sys.argv[1]), int(sys.argv[2])
URL = f"https://github.com/ccz181078/busycoq/pull/{N}"
M = "1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB"
F = "verify/M_1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_HHH1RB.v"
THM = "nonhalt : ~ halts tm c0"
HOW = ('It runs the machine symbolically on run-length-encoded tapes with five kernel-checked macro rules, models the tape as a block machine with a stack, '
       'and closes the argument with a semantic stack invariant and a potential function (found by Bellman-Ford) that rules out the halting branch; the file stores no certificate data.')
def save(p, d):
    with open(p, "w") as f: f.write(json.dumps(d, indent=1, ensure_ascii=False) + "\n")
sp = f"{R}/{M}/status.json"; s = json.load(open(sp))
head = (f"<b>Decided by an outside Rocq proof: it never halts.</b> <a href=\"{URL}\">Busycoq pull request {N}</a> "
        f"(ddwalias, {NICE}; open, not merged) contains <code>{F}</code>, whose theorem <code>{THM}</code> "
        f"we compiled on {NICE} with Coq 8.20.1 against busycoq's BB6 branch ({BASE}): {SECS} s, <code>Print Assumptions</code> "
        f"says closed under the global context" + (f", <code>coqchk</code> accepts it" if CHK else "") + f", and <code>tm</code> is this machine. {HOW} "
        "It is their proof, not one written in this repository; everything else on this page is what this repository found on its own.")
v = s["verdict"]
v[0] = re.sub(r"^<b>The question is open([^<]*)\.</b>", lambda m: "<b>From this repository's own work alone, the question is open" + m[1] + ".</b>", v[0])
assert v[0].startswith("<b>From this")
s["verdict"] = [head] + v
s["intro"][0] = re.sub(r"^Nobody knows whether this six-state, two-symbol Turing machine halts when started on a blank tape\.",
    f"This six-state, two-symbol Turing machine was one of the holdouts left open by the bbchallenge project. On {NICE} an outside Rocq proof settled it: it never halts.", s["intro"][0])
assert not s["intro"][0].startswith("Nobody")
s["explainer"]["lede"] = re.sub(r"^Nobody knows whether it halts\.", "It never halts: an outside Rocq proof settles it (see the ledger). What follows is what this repository found on its own.", s["explainer"]["lede"])
assert not s["explainer"]["lede"].startswith("Nobody")
s["asof"] = f"Status as of {NICE}."
s["summary"] = s["summary"].rstrip() + f" Decided outside: busycoq PR {N} (Rocq, compiled here) proves it never halts."
s["decision"] = "nonhalting"; s["decision_level"] = "outside"; s.pop("halting_odds", None)
save(sp, s)
rp = f"{R}/{M}/README.md"; t = open(rp).read()
sec = (f"\n## Decided upstream ({NICE}): never halts\n\n[busycoq pull request {N}]({URL}) (ddwalias, open) proves `{THM}` in `{F}` (2,517 lines).\n"
       f"Compiled here on {NICE} (Coq 8.20.1, BB6 {BASE}, {SECS} s, closed under the global context" + (f"; coqchk OK, {CHK} s" if CHK else "") + "). "
       + HOW + "\n")
i = t.index("\n## What it does"); t = t[:i] + "\n" + sec + t[i:]
open(rp, "w").write(t)
ep = f"{R}/external.json"; e = json.load(open(ep))
e["prs"][str(N)] = {"title": f"BB6: prove {M} nonhalting", "author": "ddwalias", "date": DATE}
comp = {"coq": "8.20.1", "base": BASE, "date": NICE, "seconds": SECS, "theorem": THM, "axioms": []}
if CHK: comp["coqchk"] = True
e["machines"].setdefault(M, {}).setdefault("prs", []).append({"n": N, "claim": "nonhalting", "file": F, "compiled": comp})
e["asof"] = NICE
with open(ep, "w") as f: f.write(json.dumps(e, indent=1, ensure_ascii=False))
mp = f"{R}/benchmark/methods.json"; mj = json.load(open(mp))
mj[M] = ["N2", "high", f"N2: busycoq PR {N} (ddwalias): symbolic RLE runner with macro rules, block machine with a stack, semantic stack invariant plus a Bellman-Ford potential"]
save(mp, mj)
rec = {"date": DATE, "prs": [], "kind": "nonhalting",
 "title": f"Another holdout decided upstream: busycoq pull request {N} (never halts)",
 "text": (f"ddwalias's busycoq pull request <a href=\"{URL}\">{N}</a> (opened {NICE}, open, not merged) compiles here with Coq 8.20.1 against the BB6 branch ({BASE}) in {SECS} s, closed under the global context"
          + (", and coqchk accepts it" if CHK else "") + f". It proves with a semantic stack invariant and a potential function on a block machine that {M} never halts."),
 "rests": "coq", "machines": [M]}
save(f"{R}/recent.d/{DATE}-busycoq-pr-{N}.json", rec)
print("ok")
