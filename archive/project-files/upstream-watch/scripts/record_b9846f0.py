#!/usr/bin/env python3
"""Record busycoq BB6 b9846f0 (12 Dec 2026): maintainer's Long49.v proves 1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA--- never halts."""
import json, re
R = "/home/user/busy-beaver-explorer/holdouts"
M = "1RB0RC_1LC1RE_0LD0LD_1LC0LB_0RA0RF_1RA---".replace("0LD0LD", "0LE0LD")
C, F, SECS, CHK, NICE = "b9846f0", "verify/Long49.v", 13, 3, "12 December 2026"
URL = f"https://github.com/ccz181078/busycoq/blob/{C}/{F}"
HOW = ("The proof tracks ordinary calls and insertions across a decomposition of the tape into words, and bounds the price of the whole suffix "
       "(including shifted binary ends) with a weighted invariant, so that each round returns and preserves the invariant (2,872 lines; uses busycoq's Longitudinal and DivModCases libraries).")
p = f"{R}/external.json"; e = json.load(open(p))
e["machines"].setdefault(M, {})["merged"] = {"where": "busycoq, BB6 branch", "commit": C, "head": C, "date": "2026-12-12", "claim": "nonhalting",
    "files": [F], "native": False, "note": "Added by busycoq's maintainer in commit b9846f0 (\"BB6: prove Long49 nonhalting by a weighted suffix invariant\"). " + HOW,
    "rechecked": {"coq": "8.20.1", "head": C, "date": "2026-12-12", "seconds": SECS, "coqchk": True, "theorem": "Long49.nonhalt : ~ halts tm c0", "axioms": []}}
e["asof"] = NICE
open(p, "w").write(json.dumps(e, indent=1, ensure_ascii=False))
sp = f"{R}/{M}/status.json"; s = json.load(open(sp))
head = (f"<b>Decided by an outside Rocq proof: it never halts.</b> busycoq's maintainer added <code>{F}</code> to the BB6 branch "
        f"(<a href=\"https://github.com/ccz181078/busycoq/commit/{C}\">commit {C}</a>, {NICE}, \"BB6: prove Long49 nonhalting by a weighted suffix invariant\"). "
        f"We compiled its theorem <code>Long49.nonhalt : ~ halts tm c0</code> on {NICE} with Coq 8.20.1 at that commit ({SECS} s): <code>Print Assumptions</code> "
        f"says closed under the global context, <code>coqchk</code> accepts it ({CHK} s), and <code>tm</code> is this machine. {HOW} "
        "It is their proof, not one written in this repository; everything else on this page is what this repository found on its own.")
v = s["verdict"]
v[0] = re.sub(r"^<b>The question is open([^<]*)\.</b>", lambda m: "<b>Without that proof, the question is open" + m[1] + ".</b>", v[0])
s["verdict"] = [head] + v
s["intro"][0] = re.sub(r"^Nobody knows whether this six-state, two-symbol Turing machine halts when started on a blank tape: it is one of the holdouts left open by the bbchallenge project\.",
    f"This six-state, two-symbol Turing machine was one of the holdouts left open by the bbchallenge project. On {NICE} busycoq's maintainer settled it with a Rocq proof added straight to the BB6 branch: it never halts.", s["intro"][0])
assert not s["intro"][0].startswith("Nobody")
s["explainer"]["lede"] = re.sub(r"^Nobody knows whether it halts\.", "It never halts: an outside Rocq proof settles it (see the ledger). What follows is what this repository found on its own.", s["explainer"]["lede"])
assert not s["explainer"]["lede"].startswith("Nobody")
s["asof"] = f"Status as of {NICE}."
s["summary"] = s["summary"].rstrip() + f" Decided outside: busycoq's maintainer proved in Rocq (BB6 {C}, Long49.v, weighted suffix invariant, compiled here) that it never halts."
s["decision"] = "nonhalting"; s["decision_level"] = "outside"; s.pop("halting_odds", None)
open(sp, "w").write(json.dumps(s, indent=1, ensure_ascii=False) + "\n")
rp = f"{R}/{M}/README.md"; t = open(rp).read()
sec = (f"\n## Decided upstream ({NICE}): never halts\n\nbusycoq's maintainer proved it directly in the BB6 branch: [`{F}`]({URL}) (commit {C}), theorem `Long49.nonhalt`.\n"
       f"Compiled here on {NICE} (Coq 8.20.1, {SECS} s, closed under the global context; coqchk OK, {CHK} s). " + HOW + "\n")
i = t.index("\n## What it does"); t = t[:i] + "\n" + sec + t[i:]
open(rp, "w").write(t)
rec = {"date": "2026-12-12", "prs": [], "kind": "nonhalting",
 "title": "A shift-overflow counter never halts: busycoq's maintainer proves 1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---",
 "text": (f"busycoq's maintainer added <a href=\"{URL}\"><code>Long49.v</code></a> to the BB6 branch on {NICE}: a proof by a weighted suffix invariant that "
          f"1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA--- never halts. It compiles here in {SECS} s with Coq 8.20.1, closed under the global context, and coqchk accepts it. "
          "This repository had followed the machine's two binary counters at a hub to 5.34·10<sup>27</sup> steps without decoding the overflows."),
 "rests": "coq", "machines": [M]}
open(f"{R}/recent.d/2026-12-12-busycoq-long49.json", "w").write(json.dumps(rec, indent=1, ensure_ascii=False) + "\n")
print("ok")
