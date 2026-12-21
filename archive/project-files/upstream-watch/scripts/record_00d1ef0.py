#!/usr/bin/env python3
"""Record busycoq BB6 00d1ef0 (12 Dec 2026): 2c891f3 Sk1Class1_M5_Binary.v (closes #146-#151) and 00d1ef0 Long56.v (merges #152-#155).
Usage: record_00d1ef0.py SECS_LONG56 [SECS_SK1]  (omit SECS_SK1 if not rebuilt)"""
import json, re, sys
R = "/home/user/busy-beaver-explorer/holdouts"
sL = int(sys.argv[1]); sS = int(sys.argv[2]) if len(sys.argv) > 2 else None
SK = ("verify/Sk1Class1_M5_Binary.v", "2c891f3", sS, "Dahoas (Alex Havrilla)",
      "The maintainer adapted the six proofs into one shared development (2,697 lines): common carry rules and a five-gap invariant, with a binary clock for the separate entry checks; its entry checks end with <code>native_check_eq</code>.")
LG = ("verify/Long56.v", "00d1ef0", sL, "FireflySentinel",
      "The maintainer consolidated the four proofs into one shared development (1,223 lines): the seven local visits checked on each table, the fixed prefix factored out so both pairs use the same integer balance argument, front and initial word computed from the blank entry.")
X = {146: ("1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD", "TM97", SK), 147: ("1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC", "TM100", SK),
     148: ("1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD", "TM96", SK), 149: ("1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB", "TM101", SK),
     150: ("1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB", "TM99", SK), 151: ("1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC", "TM98", SK),
     152: ("1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE", "TM1", LG), 153: ("1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE", "TM2", LG),
     154: ("1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA", "TM3", LG), 155: ("1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE", "TM4", LG)}
p = f"{R}/external.json"; e = json.load(open(p))
for n, (M, mod, (f, c, secs, who, note)) in X.items():
    stem = f.split("/")[1][:-2]; thm = f"{stem}.{mod}.nonhalt"
    e["machines"][M]["merged"] = {"where": "busycoq, BB6 branch", "commit": c, "date": "2026-12-12", "claim": "nonhalting", "pr": n, "files": [f],
        "revised": True, "native": f.endswith("Binary.v"), "note": re.sub(r"<[^>]+>", "", note), "head": "00d1ef0",
        **({"rechecked": {"coq": "8.20.1", "head": "00d1ef0", "date": "2026-12-12", "seconds": secs, "theorem": thm, "axioms": []}} if secs else
           {"not_rechecked": "its entry checks are native_check_eq; without the native compiler the VM fallback did not finish here"})}
    how = ("pull request merged and then consolidated" if f == LG[0] else "pull request closed in favour of the maintainer's adaptation")
    W = (f"busycoq's maintainer added a revised shared version to the BB6 branch on 12 December 2026 ({how}; commit {c}, <code>{f}</code>, theorem "
         f"<code>{mod}.nonhalt</code>); " + (f"rebuilt here too (Coq 8.20.1, {secs} s for the whole file, closed under the global context)" if secs else
         "not rebuilt here: its entry checks use <code>native_check_eq</code>, which needs Coq's native compiler"))
    sp = f"{R}/{M}/status.json"; t = open(sp).read()
    t2, k = re.subn(r"(Busycoq pull request %d</a> \([^()]*?); open, not merged\)" % n, lambda m: m[1] + "; " + W.replace('"', '\\"') + ")", t)
    assert k == 1, (M, k)
    d = json.loads(t2); d["asof"] = "Status as of 12 December 2026."
    open(sp, "w").write(json.dumps(d, indent=1, ensure_ascii=False) + "\n")
    rp = f"{R}/{M}/README.md"; t = open(rp).read()
    t, k = re.subn(r"\(((?:Alex Havrilla|FireflySentinel|Dahoas)[^)]*?), open\)", lambda m: f"({m[1]}; upstream on 12 December 2026 as BB6 {c} `{f}`, theorem `{mod}.nonhalt`; " + (f"rebuilt here: Coq 8.20.1, {secs} s, closed under the global context)" if secs else "not rebuilt here: native_check_eq)"), t, count=1)
    assert k == 1, (M, "readme")
    open(rp, "w").write(t)
e["asof"] = "12 December 2026"
open(p, "w").write(json.dumps(e, indent=1, ensure_ascii=False))
rec = {"date": "2026-12-12", "prs": [], "kind": "halts", "title": "busycoq adopts ten more nonhalting proofs (pull requests 146 to 155)",
 "text": ("On 12 December 2026 busycoq's maintainer added two shared developments to the BB6 branch. <code>verify/Sk1Class1_M5_Binary.v</code> (commit 2c891f3) adapts the six proofs of pull requests 146 to 151 "
  "(1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD, 1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC, 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD, 1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB, 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB, 1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC) "
  "with shared carry rules and a five-gap invariant; <code>verify/Long56.v</code> (commit 00d1ef0) consolidates FireflySentinel's pull requests 152 to 155 "
  "(1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE, 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE, 1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA, 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE). "
  + (f"Both rebuilt here with Coq 8.20.1 ({sL} s and {sS} s), all ten theorems closed under the global context." if sS else
     f"Long56.v was rebuilt here with Coq 8.20.1 ({sL} s, all four theorems closed under the global context); Sk1Class1_M5_Binary.v ends its entry checks with native_check_eq, which this machine could not finish without the native compiler.")),
 "rests": "coq", "machines": [x[0] for x in X.values()]}
open(f"{R}/recent.d/2026-12-12-busycoq-146-155-merged.json", "w").write(json.dumps(rec, indent=1, ensure_ascii=False) + "\n")
print("ok")
