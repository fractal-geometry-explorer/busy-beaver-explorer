#!/usr/bin/env python3
"""(PR 157 merge was recorded by another thread in train 98; this records only PR 158.) Record busycoq BB6 b99f327/8263e43: PRs 157 and 158 merged and consolidated into SOBC157.v and FT7Pair.v (18 Dec 2026)."""
import json, re
R = "/home/user/busy-beaver-explorer/holdouts"
DATE, NICE, HEAD = "2026-12-18", "18 December 2026", "8263e43"
X = [  # machine, pr, author, commit, file, theorem, secs, chk, note
 ("1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD", 157, "sennemmi", "b99f327", "verify/SOBC157.v", "SOBC157.TM59.nonhalt", 16, 4,
  "The maintainer consolidated the three proofs of PR 157 into one 658-line file (shift-overflow bouncer-counters; the two siblings by mirror and renaming of states)."),
 ("1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---", 157, "sennemmi", "b99f327", "verify/SOBC157.v", "SOBC157.TM73.nonhalt", 16, 4,
  "The maintainer consolidated the three proofs of PR 157 into one 658-line file; this machine is a mirrored, renamed start of TM59 there."),
 ("1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---", 157, "sennemmi", "b99f327", "verify/SOBC157.v", "SOBC157.TM348.nonhalt", 16, 4,
  "The maintainer consolidated the three proofs of PR 157 into one 658-line file; this machine is a mirrored, renamed start of TM59 there."),
 ("1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB", 158, "ddwalias", "8263e43", "verify/FT7Pair.v", "FT7Pair.TM22.nonhalt", 50, 227,
  "The maintainer consolidated the two proofs of PR 158 into one 2,054-line file (fractal type 7): both blank starts reach the same call system, and the cache and the paths to its inductive invariant are computed, not stored."),
 ("1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC", 158, "ddwalias", "8263e43", "verify/FT7Pair.v", "FT7Pair.TM21.nonhalt", 50, 227,
  "The maintainer consolidated the two proofs of PR 158 into one 2,054-line file (fractal type 7); this machine, reflected and renamed, reaches the same call system as TM22."),
]
p = f"{R}/external.json"; e = json.load(open(p))
for M, n, who, c, f, thm, secs, chk, note in X[3:]:
    e["machines"][M]["merged"] = {"where": "busycoq, BB6 branch", "commit": c, "date": DATE, "claim": "nonhalting", "pr": n, "files": [f],
        "revised": True, "native": False, "note": note, "head": HEAD,
        "rechecked": {"coq": "8.20.1", "head": HEAD, "date": NICE, "seconds": secs, "theorem": thm, "axioms": [], "coqchk": True}}
    W = (f"busycoq's maintainer merged it on {NICE}, consolidated into <code>{f}</code> (BB6 commit {c}, theorem <code>{thm.split('.', 1)[1]}</code>); "
         f"the merged version was rebuilt here too (Coq 8.20.1, {secs} s, closed under the global context, <code>coqchk</code> OK)")
    sp = f"{R}/{M}/status.json"; t = open(sp).read()
    t2, k = re.subn(r"(Busycoq pull request %d</a> \([^()]*?); open, not merged\)" % n, lambda m: m[1] + "; " + W.replace('"', '\\"') + ")", t)
    assert k >= 1, (M, k)
    d = json.loads(t2); d["asof"] = f"Status as of {NICE}."
    open(sp, "w").write(json.dumps(d, indent=1, ensure_ascii=False) + "\n")
    rp = f"{R}/{M}/README.md"; t = open(rp).read()
    t3, k2 = re.subn(r"\((%s), open(; commit 5a8f4b5)?\)" % who,
        lambda m: f"({who}; merged on {NICE} and consolidated by the maintainer into BB6 {c} as `{f}`, theorem `{thm.split('.', 1)[1]}`; rebuilt here: Coq 8.20.1, {secs} s, closed under the global context, coqchk OK)", t)
    assert k2 >= 1, (M, "readme")
    open(rp, "w").write(t3)
    print(M, k, k2)
for n in ("158",):
    e["prs"][n]["merged"] = DATE
e["asof"] = NICE
open(p, "w").write(json.dumps(e, indent=1, ensure_ascii=False))
rec = {"date": DATE, "prs": [], "kind": "nonhalting", "title": "busycoq merges pull request 158 (two holdouts never halt)",
 "text": ("busycoq's maintainer merged ddwalias's pull request 158 into the BB6 branch on 18 December 2026 and consolidated its two proofs into "
  "<a href=\"https://github.com/ccz181078/busycoq/blob/8263e43/verify/FT7Pair.v\"><code>FT7Pair.v</code></a> (commit 8263e43, 2,054 lines, fractal type 7): "
  f"{X[3][0]} and {X[4][0]} reach the same call system. Rebuilt here with Coq 8.20.1 in 50 s, both theorems closed under the global context, coqchk OK."),
 "rests": "coq", "machines": [X[3][0], X[4][0]]}
open(f"{R}/recent.d/{DATE}-busycoq-158-merged.json", "w").write(json.dumps(rec, indent=1, ensure_ascii=False) + "\n")
print("ok")
