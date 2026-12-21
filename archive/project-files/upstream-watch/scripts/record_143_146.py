#!/usr/bin/env python3
"""Record busycoq PRs 143-146 (compiled 9 Dec 2026 at BB6 e4a955c) and the e4a955c merge of #130/#138."""
import json, os, re
R = "/home/user/busy-beaver-explorer/holdouts"
DATE, NICE, BASE = "2026-12-09", "9 December 2026", "e4a955c"
P = {
 143: dict(m="1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC", claim="nonhalting", secs=104, chk=139,
   file="verify/M_1RB0LA_1RCHHH_1RD1RA_0RE1LC_1LF0RF_1LD0RC.v", thm="nonhalt : ~ halts tm c0", lines=18581,
   how="The proof keeps the tape in a compressed form (stacks of binary-coded block counts), runs a checked macro simulator on it (a mixed-radix carry adder for the counter and a one-pass ripple transducer for the sweeps), and closes the run with a checked cycle theorem: a safety checker shows that a macro configuration reached from blank tape comes back shifted, with all the counts it needs still large enough, so the run repeats forever. The same engine is used for pull request 145."),
 144: dict(m="1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---", claim="halts", secs=254, chk=None,
   file="verify/M_1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RDHHH.v", thm="halt : halts tm c0", lines=8287,
   how="The proof keeps the tape as run-length blocks with a base-3/2 digit algebra for the carries between them, proves each accelerated step (single and multiple carries, sweeps, drains, fused right-moving super-steps) sound against the machine, and then evaluates 1,736,693 accelerated steps from blank tape with <code>vm_compute</code> to reach the halting configuration. This repository's own runs had gone 8.83&middot;10<sup>12</sup> steps without a halt, so the halt comes later than that; the proof does not state the step count."),
 145: dict(m="1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---", claim="nonhalting", secs=124, chk=235,
   file="verify/M_1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LDHHH.v", thm="nonhalt : ~ halts tm c0", lines=21958,
   how="The proof uses the same engine as pull request 143: a compressed tape of binary-coded block counts, a checked macro simulator (mixed-radix carry adder and one-pass ripple transducer), and a checked cycle theorem showing that a macro configuration reached from blank tape returns shifted with its counts still large enough, so the run repeats forever."),
 146: dict(m="1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD", claim="nonhalting", secs=138, chk=1096,
   file="verify/M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RD.v", thm="nonhalt : ~ halts tm c0", lines=11900,
   how="The proof writes the tape as a list of tokens with an odometer (the base-4 countdown), proves the odometer cycle, a 6-cycle drain and a third-stage rule against the machine, and tracks the block lengths symbolically as base-3 power towers with their residues modulo powers of 2, 3 and 5. A checked entry run of 207,463 accelerated steps reaches a configuration with five counters that satisfies an invariant <code>InvM5</code>; fifteen checked symbolic runs (one for each value 3 to 17 of a small parameter) show that every such configuration makes progress to another one, so the machine never halts."),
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
            f"(Alex Havrilla, {NICE}; open, not merged) contains <code>{x['file']}</code>, whose theorem <code>{x['thm']}</code> "
            f"we compiled on {NICE} with Coq 8.20.1 on busycoq's BB6 branch ({BASE}): {x['secs']} s, <code>Print Assumptions</code> "
            f"says closed under the global context{chk_words(x)}, and <code>tm</code> is this machine. {x['how']} "
            "It is their proof, not one written in this repository; everything else on this page is what this repository found on its own.")
    v = s["verdict"]
    v[0] = re.sub(r"^<b>The question is open([^<]*)\.</b>", lambda m: "<b>From this repository's own work alone, the question is open" + m[1] + ".</b>", v[0])
    s["verdict"] = [head] + v
    s["intro"][0] = re.sub(r"^Nobody knows whether this six-state, two-symbol Turing machine halts when started on a blank tape: it is one of the holdouts left open by the bbchallenge project\.",
        f"This six-state, two-symbol Turing machine was one of the holdouts left open by the bbchallenge project. On {NICE} an outside Rocq proof settled it: {verb(x['claim'])}.", s["intro"][0])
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
titles = {143: "does not halt", 144: "halts", 145: "does not halt", 146: "does not halt"}
for n, x in P.items():
    e["prs"][str(n)] = {"title": f"Prove {x['m']} {titles[n]}", "author": "Alex Havrilla", "date": DATE}
    ent = e["machines"].setdefault(x["m"], {})
    comp = {"coq": "8.20.1", "base": BASE, "date": NICE, "seconds": x["secs"], "theorem": x["thm"], "axioms": []}
    if x["chk"]: comp["coqchk"] = True
    ent.setdefault("prs", []).append({"n": n, "claim": x["claim"], "file": x["file"], "compiled": comp})
for M, pr, mod in (("1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---", 130, "TM1"), ("1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---", 138, "TM2")):
    e["machines"][M]["merged"] = {"where": "busycoq, BB6 branch", "commit": "e4a955c", "date": DATE, "claim": "nonhalting", "pr": pr,
        "files": ["verify/PR130_138_NestedBouncer.v"], "revised": True, "native": False,
        "note": "The maintainer replaced our proof by one shared simplified file for #130 and #138 (1,464 lines); the commit credits the arithmetic invariant to fractal-geometry-explorer.",
        "rechecked": {"coq": "8.20.1", "head": "e4a955c", "date": DATE, "seconds": 55, "theorem": f"PR130_138_NestedBouncer.{mod}.nonhalt", "axioms": []}}
e["asof"] = NICE
with open(ep, "w") as f: f.write(json.dumps(e, indent=1, ensure_ascii=False))
# recent.d
rec = {"date": DATE, "prs": [], "kind": "halts",
 "title": "Four more holdouts decided upstream: busycoq pull requests 143 to 146 (one halts, three never halt)",
 "text": ("Alex Havrilla's busycoq pull requests 143 to 146 (opened 9 December 2026, open, not merged) all compile here with Coq 8.20.1 on the BB6 branch (e4a955c), closed under the global context. "
  "<a href=\"https://github.com/ccz181078/busycoq/pull/144\">144</a> proves that 1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD--- halts, by a checked run of 1,736,693 accelerated steps (beyond the 8.83&middot;10<sup>12</sup> steps this repository had run). "
  "<a href=\"https://github.com/ccz181078/busycoq/pull/143\">143</a> and <a href=\"https://github.com/ccz181078/busycoq/pull/145\">145</a> share one engine (compressed carry-adder macro simulation closed by a checked shifted cycle) and prove that 1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC and 1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD--- never halt; "
  "<a href=\"https://github.com/ccz181078/busycoq/pull/146\">146</a> proves that 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD never halts with a symbolic invariant on its base-4 countdown. "
  "Also on 9 December busycoq's maintainer merged a shared, simplified version of this repository's proofs of 1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB--- and 1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA--- (pull requests 130 and 138; BB6 e4a955c, rechecked here)."),
 "rests": "coq", "machines": [x["m"] for x in P.values()] + ["1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---", "1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---"]}
save(f"{R}/recent.d/2026-12-09-busycoq-prs-143-146.json", rec)
print("ok")
