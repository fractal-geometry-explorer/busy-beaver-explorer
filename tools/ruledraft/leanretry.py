#!/usr/bin/env python3
"""Drop visit rules that Lean cannot check within the heartbeat budget.

    leanretry.py PROVE_DIR MACHINE...

For each machine, writes holdouts/M/lean/VisitRules.lean from PROVE_DIR/M.json,
compiles it, and on failure removes the rules whose theorems carry the errors,
up to four rounds. The surviving rules (and the coverage they keep) are written
back to PROVE_DIR/M.json, with the dropped rule names under "lean_dropped".
"""
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import autoprove  # noqa: E402


def failing_rules(log, path):
    lines = open(path).read().split("\n")
    bad = set()
    for ln in re.findall(r"VisitRules\.lean:(\d+):\d+: error", log):
        for i in range(int(ln) - 1, -1, -1):
            m = re.match(r"\s*theorem\s+(\S+)", lines[i]) if i < len(lines) else None
            if m:
                bad.add(m.group(1))
                break
    return bad


def retry(pdir, m, rounds=4):
    f = os.path.join(pdir, m + ".json")
    res = json.load(open(f))
    dropped = res.setdefault("lean_dropped", [])
    path = os.path.join(autoprove.REPO, "holdouts", m, "lean", "VisitRules.lean")
    for _ in range(rounds):
        if not res["proved"]:
            break
        ok, log = autoprove.write_and_check(res, True, "set_option maxRecDepth 20000\n")
        if ok:
            break
        bad = failing_rules(log, path)
        keep = [p for p in res["proved"] if p["name"] not in bad]
        if not bad or len(keep) == len(res["proved"]):
            print("cannot locate failing rule", m, log[-400:])
            res["proved"] = []
            break
        dropped += sorted(bad)
        res["proved"] = keep
    else:
        ok = False
    res["covered"] = sum(p["count"] for p in res["proved"])
    res["cover"] = res["covered"] / res["pairs"] if res["pairs"] else 0
    if not res["proved"] and os.path.exists(path):
        os.remove(path)
    json.dump(res, open(f, "w"), indent=1)
    print(m, "rules", len(res["proved"]), "dropped", dropped, "covered", res["covered"], "/", res["pairs"])


if __name__ == "__main__":
    for m in sys.argv[2:]:
        retry(sys.argv[1], m)
