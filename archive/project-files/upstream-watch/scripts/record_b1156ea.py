#!/usr/bin/env python3
"""Record busycoq BB6 b1156ea: merged #64 (PR64Counter.v) and #144 (PR144Loop4Mono.v). Usage: record_b1156ea.py SECS144"""
import json, re, sys
R = "/home/user/busy-beaver-explorer/holdouts"
s144 = int(sys.argv[1]) if len(sys.argv) > 1 else None
X = {64: ("1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_---0LA", "fe00850", "verify/PR64Counter.v", "PR64Counter.TM1.halt", 26, False,
          "The maintainer adapted Dennis Koshta's proof: checked finite runs and symbolic crossings composed with uniform 12-letter relays, without the original per-level tables (480 lines)."),
     144: ("1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---", "b1156ea", "verify/PR144Loop4Mono.v", "PR144Loop4Mono.TM144.halt", s144, False,
          "The maintainer adapted Alex Havrilla's proof: left digit pairs tracked by insertion time and earliest deadline, terminal computation checked with the local carry rules (2,377 lines in place of 8,287).")}
p = f"{R}/external.json"; e = json.load(open(p))
for n, (M, c, f, thm, secs, nat, note) in X.items():
    e["machines"][M]["merged"] = {"where": "busycoq, BB6 branch", "commit": c, "date": "2026-12-11", "claim": "halts", "pr": n, "files": [f],
        "revised": True, "native": nat, "note": note, "head": "b1156ea",
        **({"rechecked": {"coq": "8.20.1", "head": "b1156ea", "date": "2026-12-11", "seconds": secs, "theorem": thm, "axioms": []}} if secs else
           {"not_rechecked": "its last step is native_check_eq on 1,200,000,000 fuel; without the native compiler the VM fallback ran over 45 minutes here without finishing"})}
    sp = f"{R}/{M}/status.json"; t = open(sp).read()
    W = (f"busycoq's maintainer merged a revised version into the BB6 branch on 11 December 2026 (commit {c}, <code>{f}</code>, theorem "
         f"<code>{thm.split('.', 1)[1]}</code>); " + (f"the merged version was rebuilt here too (Coq 8.20.1, {secs} s, closed under the global context)" if secs else
         "the merged version was not rebuilt here: its final <code>native_check_eq</code> step needs Coq's native compiler, which this machine lacks"))
    t2, k = re.subn(r"(Busycoq pull request %d</a> \([^()]*?); open, not merged\)" % n, lambda m: m[1] + "; " + W.replace('"', '\\"') + ")", t)
    if k == 0 and n == 64:
        old = "Busycoq pull request 64 (Dennis Koshta, 2026-11-09)"
        k = t2.count(old)
        t2 = t2.replace(old, "Busycoq pull request 64 (Dennis Koshta, 2026-11-09; " + W.replace('"', '\\"') + ")")
    print(M, "status hits", k)
    d = json.loads(t2); d["asof"] = "Status as of 11 December 2026."
    open(sp, "w").write(json.dumps(d, indent=1, ensure_ascii=False) + "\n")
    rp = f"{R}/{M}/README.md"; t = open(rp).read()
    if n == 64:
        t = t.replace("## Outside halting proof: busycoq PR 64 (21 November 2026)\n", "## Outside halting proof: busycoq PR 64 (21 November 2026)\n\nMerged upstream on 11 December 2026: busycoq's maintainer merged a revised version into the BB6 branch (commit fe00850, `verify/PR64Counter.v`, 480 lines, theorem `TM1.halt`), composed from checked finite runs and symbolic crossings with uniform 12-letter relays. Rebuilt here with Coq 8.20.1 (26 s), closed under the global context.\n", 1)
    k = t.count("(Alex Havrilla, open)")
    t = t.replace("(Alex Havrilla, open)", f"(Alex Havrilla; merged revised on 11 December 2026 into BB6 {c} as `{f}`, theorem `{thm.split('.', 1)[1]}`; " + (f"rebuilt here: Coq 8.20.1, {secs} s, closed under the global context)" if secs else "not rebuilt here: its final native_check_eq step needs the native compiler)"))
    open(rp, "w").write(t); print(" readme hits", k)
e["asof"] = "11 December 2026"
open(p, "w").write(json.dumps(e, indent=1, ensure_ascii=False))
rec = {"date": "2026-12-11", "prs": [], "kind": "halts", "title": "busycoq merges halting proofs from pull requests 64 and 144",
 "text": ("busycoq's maintainer merged revised versions of two halting proofs into the BB6 branch on 11 December 2026: <code>verify/PR64Counter.v</code> "
  "(commit fe00850; Dennis Koshta's proof that 1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_---0LA halts, rewritten with uniform 12-letter relays) and <code>verify/PR144Loop4Mono.v</code> "
  f"(commit b1156ea; Alex Havrilla's proof that 1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD--- halts, rewritten around earliest deadlines of the left digit pairs). " + (f"Both rebuilt here with Coq 8.20.1 (26 s and {s144} s), closed under the global context." if s144 else "The first was rebuilt here with Coq 8.20.1 (26 s, closed under the global context); the second ends with a native_compute check that this machine cannot run in reasonable time, so it was not rebuilt here.")),
 "rests": "coq", "machines": [X[64][0], X[144][0]]}
open(f"{R}/recent.d/2026-12-11-busycoq-64-144-merged.json", "w").write(json.dumps(rec, indent=1, ensure_ascii=False) + "\n")
