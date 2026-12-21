#!/usr/bin/env python3
"""Record busycoq BB6 1db1e73 (13 Dec 2026): 38e75fb SOC_Long49b.v (nonhalt) + Eqv_Long45.v (pair equivalence)."""
import json, re
R = "/home/user/busy-beaver-explorer/holdouts"
M = "1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---"
import sys
C, F, SECS, CHK, NICE = "38e75fb", "verify/SOC_Long49b.v", 167, (int(sys.argv[1]) if len(sys.argv) > 1 else None), "13 December 2026"
URL = f"https://github.com/ccz181078/busycoq/blob/{C}/{F}"
HOW = ("It is the second machine of the Long49 family (SOC20): a full round inserts 10 before a single service, the tape is summarized as normal digits followed by a port, and a weighted digit invariant "
       "with eleven suffix cases reduces closure to a contract at the port, checked directly for small widths and by propagated affine bounds for larger widths up to the pure binary loops (6,593 lines; uses busycoq's Longitudinal and DivModCases libraries).")
p = f"{R}/external.json"; e = json.load(open(p))
e["machines"].setdefault(M, {})["merged"] = {"where": "busycoq, BB6 branch", "commit": C, "head": C, "date": "2026-12-13", "claim": "nonhalting",
    "files": [F], "native": False, "note": "Added by busycoq's maintainer in commit 38e75fb (\"BB6: prove nonhalting of the second Long49 machine (SOC20)\"). " + HOW,
    "rechecked": {"coq": "8.20.1", "head": C, "date": "2026-12-13", "seconds": SECS, **({"coqchk": True} if CHK else {}), "theorem": "SOC20.nonhalt : ~ halts tm c0", "axioms": []}}
e["asof"] = NICE
open(p, "w").write(json.dumps(e, indent=1, ensure_ascii=False))
sp = f"{R}/{M}/status.json"; s = json.load(open(sp))
head = (f"<b>Decided by an outside Rocq proof: it never halts.</b> busycoq's maintainer added <code>{F}</code> to the BB6 branch "
        f"(<a href=\"https://github.com/ccz181078/busycoq/commit/{C}\">commit {C}</a>, {NICE}, \"BB6: prove nonhalting of the second Long49 machine (SOC20)\"). "
        f"We compiled its theorem <code>SOC20.nonhalt : ~ halts tm c0</code> on {NICE} with Coq 8.20.1 at that commit ({SECS} s): <code>Print Assumptions</code> "
        f"says closed under the global context, " + (f"<code>coqchk</code> accepts it ({CHK} s), " if CHK else "") + f"and <code>tm</code> is this machine. {HOW} "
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
s["summary"] = s["summary"].rstrip() + f" Decided outside: busycoq's maintainer proved in Rocq (BB6 {C}, SOC_Long49b.v, weighted digit invariant, compiled here) that it never halts."
s["decision"] = "nonhalting"; s["decision_level"] = "outside"; s.pop("halting_odds", None)
open(sp, "w").write(json.dumps(s, indent=1, ensure_ascii=False) + "\n")
rp = f"{R}/{M}/README.md"; t = open(rp).read()
sec = (f"\n## Decided upstream ({NICE}): never halts\n\nbusycoq's maintainer proved it directly in the BB6 branch: [`{F}`]({URL}) (commit {C}), theorem `SOC20.nonhalt`.\n"
       f"Compiled here on {NICE} (Coq 8.20.1, {SECS} s, closed under the global context" + (f"; coqchk OK, {CHK} s" if CHK else "") + "). " + HOW + "\n")
i = t.index("\n## What it does"); t = t[:i] + "\n" + sec + t[i:]
open(rp, "w").write(t)
# equivalence pair (Eqv_Long45.v, 1db1e73)
A, B = "1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---", "1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF"
e = json.load(open(p))
for X, Y in ((A, B), (B, A)):
    e["machines"][X]["merged_equivalence"] = {"where": "busycoq, BB6 branch", "commit": "1db1e73", "head": "1db1e73", "date": "2026-12-13", "partner": Y,
        "files": ["Eqv_Long45.v"], "theorem": "eqv: tm halts from blank tape iff tm' does (tm' is the mirror image of " + B + ")",
        "note": "Long45 and mirrored Long63 run one common stack machine; the stack frames are complementary (0 followed by n+1 ones, resp. 1 followed by n+1 zeros) and the right side is shared.",
        "rechecked": {"coq": "8.20.1", "head": "1db1e73", "date": "2026-12-13", "seconds": 7, "coqchk": True, "theorem": "Eqv_Long45.TM108.eqv", "axioms": []}}
open(p, "w").write(json.dumps(e, indent=1, ensure_ascii=False))
for X, Y in ((A, B), (B, A)):
    rp = f"{R}/{X}/README.md"; t = open(rp).read()
    sec = (f"\n## Halts exactly when `{Y}` does (busycoq, 13 December 2026)\n\nbusycoq's maintainer proved in [`verify/Eqv_Long45.v`](https://github.com/ccz181078/busycoq/blob/1db1e73/verify/Eqv_Long45.v) (BB6 commit 1db1e73) "
           f"that {A} halts from blank tape exactly when the mirror image of {B} does, so these two holdouts halt together. Both run one common stack machine whose frames are complementary "
           "(0 followed by n+1 ones, resp. 1 followed by n+1 zeros), with the right side shared. It decides neither machine. Compiled here (Coq 8.20.1, 7 s, closed under the global context; coqchk OK).\n")
    i = t.index("\n## "); t = t[:i] + "\n" + sec + t[i:]
    open(rp, "w").write(t)
qp = f"{R}/equivalences.json"; q = json.load(open(qp))
q["relations"].append({"kind": "proved", "machines": [A, B], "label": "Long45 / Long63 pair", "how": "One common stack machine with complementary frames (0 then n+1 ones, resp. 1 then n+1 zeros) and a shared right side; the second machine mirrored.",
    "rests": "Coq, merged in busycoq BB6 (Eqv_Long45.TM108.eqv in verify/Eqv_Long45.v, commit 1db1e73; maintainer's own)", "date": "2026-12-13", "src": "holdouts/EQUIVALENCES.md#the-long45--long63-pair-13-december-2026"})
open(qp, "w").write(json.dumps(q, indent=1, ensure_ascii=False) + "\n")
ep = f"{R}/EQUIVALENCES.md"; t = open(ep).read()
i = t.index("\n## Count")
t = t[:i] + (f"\n## The Long45 / Long63 pair (13 December 2026)\n\n`{A}` halts from blank tape exactly when `{B}` does. busycoq's maintainer proved it in "
     "[`verify/Eqv_Long45.v`](https://github.com/ccz181078/busycoq/blob/1db1e73/verify/Eqv_Long45.v) (BB6 1db1e73): both machines (the second mirrored) run one common stack machine whose frames are complementary, "
     "0 followed by n+1 ones in one and 1 followed by n+1 zeros in the other, with the right side shared. Compiled here with Coq 8.20.1 (7 s, closed under the global context, coqchk OK). Neither machine is decided.\n") + t[i:]
open(ep, "w").write(t)
rec = {"date": "2026-12-13", "prs": [], "kind": "nonhalting",
 "title": "busycoq's maintainer proves 1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA--- never halts and ties two more holdouts together",
 "text": (f"busycoq's maintainer added <a href=\"{URL}\"><code>SOC_Long49b.v</code></a> to the BB6 branch on {NICE} (commit 38e75fb): a proof by a weighted digit invariant that "
          f"1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA--- never halts, compiled here in {SECS} s with Coq 8.20.1, closed under the global context. "
          f"In <a href=\"https://github.com/ccz181078/busycoq/blob/1db1e73/verify/Eqv_Long45.v\"><code>Eqv_Long45.v</code></a> (commit 1db1e73) the maintainer also proved that {A} and {B} halt together (one common stack machine, the second mirrored); compiled here in 7 s, closed."),
 "rests": "coq", "machines": [M, A, B]}
open(f"{R}/recent.d/2026-12-13-busycoq-1db1e73.json", "w").write(json.dumps(rec, indent=1, ensure_ascii=False) + "\n")
print("ok")
