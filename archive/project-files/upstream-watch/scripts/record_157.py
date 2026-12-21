#!/usr/bin/env python3
"""Record busycoq PR 157 (sennemmi; compiled 17 Dec 2026, library = BB6 1db1e73)."""
import json, re
R = "/home/user/busy-beaver-explorer/holdouts"
DATE, NICE, BASE, N = "2026-12-17", "17 December 2026", "1db1e73", 157
URL = f"https://github.com/ccz181078/busycoq/pull/{N}"
CORE = "verify/M_1RBHHH_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD.v"
HOW_CORE = ('It abstracts the tape as a form: a left word, one of four control letters and a right word over bits; an invariant <code>Inv</code> on forms is closed under the machine '
            '(<code>closure</code>: every form in <code>Inv</code> steps to another form in <code>Inv</code>), and the blank tape reaches such a form. '
            'The file header says it was translated from the author\'s Lean 4 proof, with the one classical case split made constructive.')
HOW_SIB = ('Its proof is short: the machine is the mirror image of <code>1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD</code> with its states renamed, so it reuses that proof\'s closed invariant '
           '(<code>Perm (flip tm)</code>, then the blank tape reaches an invariant form in at most 1,500 steps).')
P = [
 dict(m="1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD", file=CORE, secs=21, chk=1, lines=1798, how=HOW_CORE, label="closed invariant on forms (left word, control letter, right word), closure lemma; translated from a Lean 4 proof"),
 dict(m="1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---", file="verify/M_1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LEHHH.v", secs=3, chk=1, lines=121, how=HOW_SIB, label="mirror and state renaming of 1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD, reusing its closed invariant on forms"),
 dict(m="1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---", file="verify/M_1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LDHHH.v", secs=1, chk=1, lines=69, how=HOW_SIB, label="mirror and state renaming of 1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD, reusing its closed invariant on forms"),
]
THM = "nonhalt : ~ halts tm c0"
def save(p, d):
    with open(p, "w") as f: f.write(json.dumps(d, indent=1, ensure_ascii=False) + "\n")
for x in P:
    M = x["m"]; sp = f"{R}/{M}/status.json"; s = json.load(open(sp))
    head = (f"<b>Decided by an outside Rocq proof: it never halts.</b> <a href=\"{URL}\">Busycoq pull request {N}</a> "
            f"(sennemmi, {NICE}; open, not merged) contains <code>{x['file']}</code>, whose theorem <code>{THM}</code> "
            f"we compiled on {NICE} with Coq 8.20.1 against busycoq's BB6 branch ({BASE}): {x['secs']} s, <code>Print Assumptions</code> "
            f"says closed under the global context, <code>coqchk</code> accepts it, and <code>tm</code> is this machine. {x['how']} "
            "It is their proof, not one written in this repository; everything else on this page is what this repository found on its own.")
    v = s["verdict"]
    v[0] = re.sub(r"^<b>The question is open([^<]*)\.</b>", lambda m: "<b>From this repository's own work alone, the question is open" + m[1] + ".</b>", v[0])
    assert v[0].startswith("<b>From this"), M
    s["verdict"] = [head] + v
    s["intro"][0] = re.sub(r"^Nobody knows whether this six-state, two-symbol Turing machine halts when started on a blank tape: it is one of the holdouts left open by the bbchallenge project\.",
        f"This six-state, two-symbol Turing machine was one of the holdouts left open by the bbchallenge project. On {NICE} an outside Rocq proof settled it: it never halts.", s["intro"][0])
    assert not s["intro"][0].startswith("Nobody"), M
    lede = re.sub(r"^Nobody knows yet, but ", "It never halts: an outside Rocq proof settles it (see the ledger). Independently of that proof, ", s["explainer"]["lede"])
    assert not lede.startswith("Nobody"), M
    s["explainer"]["lede"] = lede
    s["asof"] = f"Status as of {NICE}."
    s["summary"] = s["summary"].rstrip() + f" Decided outside: busycoq PR {N} (Rocq, compiled here) proves it never halts."
    s["decision"] = "nonhalting"; s["decision_level"] = "outside"
    s.pop("halting_odds", None)
    save(sp, s)
    rp = f"{R}/{M}/README.md"; t = open(rp).read()
    sec = (f"\n## Decided upstream ({NICE}): never halts\n\n"
           f"[busycoq pull request {N}]({URL}) (sennemmi, open) proves `{THM}` in `{x['file']}` ({x['lines']:,} lines).\n"
           f"Compiled here on {NICE} (Coq 8.20.1, BB6 {BASE}, {x['secs']} s, closed under the global context; coqchk OK, {x['chk']} s). "
           + re.sub(r"<code>(.*?)</code>", r"`\1`", x['how']) + "\n")
    i = t.index("\n## What it does") if "\n## What it does" in t else t.index("\n## ")
    t = t[:i] + "\n" + sec + t[i:]
    open(rp, "w").write(t)
ep = f"{R}/external.json"; e = json.load(open(ep))
e["prs"][str(N)] = {"title": "Nonhalt of " + ", ".join(x["m"] for x in P[:2]) + ", and " + P[2]["m"], "author": "sennemmi", "date": DATE}
for x in P:
    ent = e["machines"].setdefault(x["m"], {})
    comp = {"coq": "8.20.1", "base": BASE, "date": NICE, "seconds": x["secs"], "theorem": THM, "axioms": [], "coqchk": True}
    ent.setdefault("prs", []).append({"n": N, "claim": "nonhalting", "file": x["file"], "compiled": comp})
e["asof"] = NICE
with open(ep, "w") as f: f.write(json.dumps(e, indent=1, ensure_ascii=False))
mp = f"{R}/benchmark/methods.json"; mj = json.load(open(mp))
for x in P:
    mj[x["m"]] = ["N2", "high", f"N2: busycoq PR {N} (sennemmi): {x['label']}"]
save(mp, mj)
rec = {"date": DATE, "prs": [], "kind": "nonhalting",
 "title": f"Three more holdouts decided upstream: busycoq pull request {N} (never halt)",
 "text": (f"sennemmi's busycoq pull request <a href=\"{URL}\">{N}</a> (opened {NICE}, open, not merged) compiles here with Coq 8.20.1 against the BB6 branch ({BASE}), closed under the global context, and coqchk accepts all three files. "
  f"A closed invariant on forms (left word, control letter, right word) proves that {P[0]['m']} never halts (21 s); "
  f"{P[1]['m']} and {P[2]['m']} are its mirror images with states renamed and reuse that invariant (3 s and 1 s)."),
 "rests": "coq", "machines": [x["m"] for x in P]}
save(f"{R}/recent.d/{DATE}-busycoq-pr-{N}.json", rec)
print("ok")
