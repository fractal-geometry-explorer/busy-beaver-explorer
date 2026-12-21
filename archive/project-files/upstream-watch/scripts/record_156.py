#!/usr/bin/env python3
"""Record busycoq PR 156 (compiled 12 Dec 2026 at BB6 b1156ea)."""
import json, os, re
R = "/home/user/busy-beaver-explorer/holdouts"
DATE, NICE, BASE = "2026-12-12", "12 December 2026", "b1156ea"
P = {
 156: dict(m="1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA", claim="nonhalting", secs=10, chk=2,
   file="verify/M_1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_HHH1RA.v", thm="nonhalt : ~ halts tm c0", lines=1171,
   how='It is a return calculus for a queue of gaps between unit runs: an inductive relation <code>ret</code> describes how a call on a word of run lengths returns, with a flag bit; a halting run would yield a reachable word whose return carries the flag (<code>blank_loss</code>), and a descent on paired unit runs shows that no reachable word does.'),
}
def save(p, d):
    with open(p, "w") as f: f.write(json.dumps(d, indent=1, ensure_ascii=False) + "\n")
def verb(c): return "it halts" if c == "halts" else "it never halts"
def chk_words(x):
    return f", and <code>coqchk</code> accepts it ({x['chk']} s)" if x["chk"] else ""
for n, x in P.items():
    M = x["m"]; sp = f"{R}/{M}/status.json"; s = json.load(open(sp))
    url = f"https://github.com/ccz181078/busycoq/pull/{n}"
    head = (f"<b>Decided by an outside Rocq proof: {verb(x['claim'])}.</b> <a href=\"{url}\">Busycoq pull request {n}</a> "
            f"(Dennis Koshta, 12 December 2026; open, not merged) contains <code>{x['file']}</code>, whose theorem <code>{x['thm']}</code> "
            f"we compiled on {NICE} with Coq 8.20.1 on busycoq's BB6 branch ({BASE}): {x['secs']} s, <code>Print Assumptions</code> "
            f"says closed under the global context{chk_words(x)}, and <code>tm</code> is this machine. {x['how']} "
            "It is their proof, not one written in this repository; everything else on this page is what this repository found on its own.")
    v = s["verdict"]
    v[0] = re.sub(r"^<b>The question is open([^<]*)\.</b>", lambda m: "<b>From this repository's own work alone, the question is open" + m[1] + ".</b>", v[0])
    s["verdict"] = [head] + v
    s["intro"][0] = re.sub(r"^Nobody knows whether this six-state, two-symbol Turing machine halts when started on a blank tape: it is one of the holdouts left open by the bbchallenge project\.",
        f"This six-state, two-symbol Turing machine was one of the holdouts left open by the bbchallenge project. On 12 December 2026 an outside Rocq proof settled it: {verb(x['claim'])}.", s["intro"][0])
    assert not s["intro"][0].startswith("Nobody"), M
    lede = s["explainer"]["lede"]
    lede = re.sub(r"^Nobody knows( yet| whether it halts)?\.", (("It halts" if x['claim']=="halts" else "It never halts") + ": an outside Rocq proof settles it (see the ledger). What follows is what this repository found on its own."), lede)
    assert not lede.startswith("Nobody"), M
    s["explainer"]["lede"] = lede
    s["asof"] = f"Status as of {NICE}."
    s["summary"] = s["summary"].rstrip() + f" Decided outside: busycoq PR {n} (Rocq, compiled here) proves {verb(x['claim'])}."
    s["decision"] = x["claim"]; s["decision_level"] = "outside"
    s.pop("halting_odds", None)
    save(sp, s)
    rp = f"{R}/{M}/README.md"; t = open(rp).read()
    sec = (f"\n## Decided upstream ({NICE}): {'halts' if x['claim']=='halts' else 'never halts'}\n\n"
           f"[busycoq pull request {n}]({url}) (Dennis Koshta, open) proves `{x['thm']}` ({x['lines']:,} lines).\n"
           f"Compiled here on {NICE} (Coq 8.20.1, BB6 {BASE}, {x['secs']} s, closed under the global context"
           + (f"; coqchk OK, {x['chk']} s" if x['chk'] else "") + "). "
           + re.sub(r"<code>(.*?)</code>", r"`\1`", x['how']).replace("&middot;", "·").replace("<sup>", "^").replace("</sup>", "") + "\n")
    i = t.index("\n## What it does")
    t = t[:i] + "\n" + sec + t[i:]
    open(rp, "w").write(t)
# external.json
ep = f"{R}/external.json"; e = json.load(open(ep))
titles = {156: "does not halt"}
for n, x in P.items():
    e["prs"][str(n)] = {"title": f"Prove {x['m']} {titles[n]}", "author": "Dennis Koshta", "date": "2026-12-12"}
    ent = e["machines"].setdefault(x["m"], {})
    comp = {"coq": "8.20.1", "base": BASE, "date": NICE, "seconds": x["secs"], "theorem": x["thm"], "axioms": []}
    if x["chk"]: comp["coqchk"] = True
    ent.setdefault("prs", []).append({"n": n, "claim": x["claim"], "file": x["file"], "compiled": comp})
e["asof"] = NICE
with open(ep, "w") as f: f.write(json.dumps(e, indent=1, ensure_ascii=False))
# recent.d
rec = {"date": DATE, "prs": [], "kind": "halts",
 "title": "Another holdout decided upstream: busycoq pull request 156 (never halts)",
 "text": ("Dennis Koshta's busycoq pull request <a href=\"https://github.com/ccz181078/busycoq/pull/156\">156</a> (opened 12 December 2026, open, not merged) compiles here with Coq 8.20.1 on the BB6 branch (b1156ea) in 10 s, closed under the global context, and coqchk accepts it. It proves by a return calculus for a gap queue and a descent on paired unit runs that "
  "1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA never halts."),
 "rests": "coq", "machines": [x["m"] for x in P.values()]}
save(f"{R}/recent.d/2026-12-12-busycoq-pr-156.json", rec)
print("ok")
