#!/usr/bin/env python3
"""Record busycoq PRs 147-149 (compiled 10 Dec 2026 at BB6 e4a955c)."""
import json, os, re
R = "/home/user/busy-beaver-explorer/holdouts"
DATE, NICE, BASE = "2026-12-10", "10 December 2026", "e4a955c"
P = {
 147: dict(m="1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC", claim="nonhalting", secs=165, chk=None,
   file="verify/M_1RB1LD_1RC1RF_1LA1RD_1RE0LB_HHH0RA_0LA1RC.v", thm="nonhalt : ~ halts tm c0", lines=11896,
   how="It is the proof of pull request 146 (for this machine's twin 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD) adapted to this table: the tape is a list of tokens with an odometer (the base-4 countdown), the odometer cycle, a 6-cycle drain and a third-stage rule are proved against the machine, and block lengths are tracked symbolically as base-3 power towers with residues modulo powers of 2, 3 and 5. A checked entry run of 207,463 accelerated steps reaches a configuration with five counters satisfying an invariant <code>InvM5</code>, and fifteen checked symbolic runs show that every such configuration makes progress to another one, so the machine never halts."),
 148: dict(m="1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD", claim="nonhalting", secs=183, chk=None,
   file="verify/M_1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_HHH1RD.v", thm="nonhalt : ~ halts tm c0", lines=11909,
   how="It uses the engine of pull request 146 (base-4 countdown odometer, symbolic block lengths as base-3 towers with residues modulo powers of 2, 3 and 5): a checked entry run of 263,397 accelerated steps reaches a five-counter configuration satisfying an invariant <code>InvM5</code>, and fifteen checked symbolic runs show that every such configuration makes progress to another one, so the machine never halts. Pull request 149 proves its twin the same way."),
 149: dict(m="1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB", claim="nonhalting", secs=180, chk=None,
   file="verify/M_1RB1RF_1LC1RD_1RA1LD_1RE0LA_HHH0RC_0LC1RB.v", thm="nonhalt : ~ halts tm c0", lines=11906,
   how="It uses the engine of pull request 146 (base-4 countdown odometer, symbolic block lengths as base-3 towers with residues modulo powers of 2, 3 and 5): a checked entry run of 263,397 accelerated steps reaches a five-counter configuration satisfying an invariant <code>InvM5</code>, and fifteen checked symbolic runs show that every such configuration makes progress to another one, so the machine never halts. Pull request 148 proves its twin 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD the same way."),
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
            f"(Alex Havrilla, 9 December 2026; open, not merged) contains <code>{x['file']}</code>, whose theorem <code>{x['thm']}</code> "
            f"we compiled on {NICE} with Coq 8.20.1 on busycoq's BB6 branch ({BASE}): {x['secs']} s, <code>Print Assumptions</code> "
            f"says closed under the global context{chk_words(x)}, and <code>tm</code> is this machine. {x['how']} "
            "It is their proof, not one written in this repository; everything else on this page is what this repository found on its own.")
    v = s["verdict"]
    v[0] = re.sub(r"^<b>The question is open([^<]*)\.</b>", lambda m: "<b>From this repository's own work alone, the question is open" + m[1] + ".</b>", v[0])
    s["verdict"] = [head] + v
    s["intro"][0] = re.sub(r"^Nobody knows whether this six-state, two-symbol Turing machine halts when started on a blank tape: it is one of the holdouts left open by the bbchallenge project\.",
        f"This six-state, two-symbol Turing machine was one of the holdouts left open by the bbchallenge project. On 9 December 2026 an outside Rocq proof settled it: {verb(x['claim'])}.", s["intro"][0])
    assert not s["intro"][0].startswith("Nobody"), M
    lede = s["explainer"]["lede"]
    lede = re.sub(r"^Nobody knows( yet)?\.", (("It halts" if x['claim']=="halts" else "It never halts") + ": an outside Rocq proof settles it (see the ledger). What follows is what this repository found on its own."), lede)
    assert not lede.startswith("Nobody"), M
    s["explainer"]["lede"] = lede
    s["asof"] = f"Status as of {NICE}."
    s["summary"] = s["summary"].rstrip() + f" Decided outside: busycoq PR {n} (Rocq, compiled here) proves {verb(x['claim'])}."
    s["decision"] = x["claim"]; s["decision_level"] = "outside"
    s.pop("halting_odds", None)
    save(sp, s)
    rp = f"{R}/{M}/README.md"; t = open(rp).read()
    sec = (f"\n## Decided upstream ({NICE}): {'halts' if x['claim']=='halts' else 'never halts'}\n\n"
           f"[busycoq pull request {n}]({url}) (Alex Havrilla, open) proves `{x['thm']}` ({x['lines']:,} lines).\n"
           f"Compiled here on {NICE} (Coq 8.20.1, BB6 {BASE}, {x['secs']} s, closed under the global context"
           + (f"; coqchk OK, {x['chk']} s" if x['chk'] else "") + "). "
           + re.sub(r"<code>(.*?)</code>", r"`\1`", x['how']).replace("&middot;", "·").replace("<sup>", "^").replace("</sup>", "") + "\n")
    i = t.index("\n## What it does")
    t = t[:i] + "\n" + sec + t[i:]
    open(rp, "w").write(t)
# external.json
ep = f"{R}/external.json"; e = json.load(open(ep))
titles = {147: "does not halt", 148: "does not halt", 149: "does not halt"}
for n, x in P.items():
    e["prs"][str(n)] = {"title": f"Prove {x['m']} {titles[n]}", "author": "Alex Havrilla", "date": "2026-12-09"}
    ent = e["machines"].setdefault(x["m"], {})
    comp = {"coq": "8.20.1", "base": BASE, "date": NICE, "seconds": x["secs"], "theorem": x["thm"], "axioms": []}
    if x["chk"]: comp["coqchk"] = True
    ent.setdefault("prs", []).append({"n": n, "claim": x["claim"], "file": x["file"], "compiled": comp})
e["asof"] = NICE
with open(ep, "w") as f: f.write(json.dumps(e, indent=1, ensure_ascii=False))
# recent.d
rec = {"date": DATE, "prs": [], "kind": "halts",
 "title": "Three more holdouts decided upstream: busycoq pull requests 147 to 149 (all never halt)",
 "text": ("Alex Havrilla's busycoq pull requests 147 to 149 (opened 9 December 2026, open, not merged) compile here with Coq 8.20.1 on the BB6 branch (e4a955c), closed under the global context. They reuse the engine of pull request 146 (an invariant on the base-4 countdown, with block lengths as base-3 towers and residues modulo powers of 2, 3 and 5) and prove that "
  "1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC (<a href=\"https://github.com/ccz181078/busycoq/pull/147\">147</a>, the twin of 146's machine), 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD (<a href=\"https://github.com/ccz181078/busycoq/pull/148\">148</a>) and its twin 1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB (<a href=\"https://github.com/ccz181078/busycoq/pull/149\">149</a>) never halt."),
 "rests": "coq", "machines": [x["m"] for x in P.values()]}
save(f"{R}/recent.d/2026-12-10-busycoq-prs-147-149.json", rec)
print("ok")
