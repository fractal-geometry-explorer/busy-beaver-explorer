"""rank.py: the least-touched undecided machines, with their deepest run and their empty matrix cells.

usage: python3 holdouts/least-touched-audit/rank.py [N]        (N = 70 by default; run from the repository root,
                                                               in a clone with full history)

For every undecided machine of holdouts/families.json it counts the commits on main that touch its folder
(holdouts/<machine>/), takes the size of its README, and ranks by (commits, README size).  Machines whose work lives
in a top-level folder (bb6-...) have no commit in holdouts/<machine>/ and are left out.  "No family" means a family
id that starts with F (the 13 November groups that regroup.py kept as the rest), as in
notes/brainstorm-20-dec24-neglected.md.

The deepest run of a machine is the largest of: its runs in holdouts/accel_runs.json, the "no halt to 10^x steps"
details of pages/holdouts/negative-results.json, and the step counts in the "No halt ..." claims of its status.json.
Writes least_touched.json next to this file: the N least-touched no-family machines with these numbers and the ids
of the matrix techniques that have no entry for them.
"""
import collections
import json
import math
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
HOLD = os.path.dirname(HERE)
REPO = os.path.dirname(HOLD)


def commits():
    out = subprocess.run(["git", "log", "--name-only", "--pretty=format:@%h", "--", "holdouts"], cwd=REPO,
                         capture_output=True, text=True, check=True).stdout
    c = collections.Counter()
    seen = set()
    for line in out.splitlines():
        if line.startswith("@"):
            seen = set()
            continue
        p = line.strip().split("/")
        if len(p) > 2 and p[0] == "holdouts" and p[1].startswith("1RB") and p[1] not in seen:
            seen.add(p[1])
            c[p[1]] += 1
    return c


def status_depth(st):
    best = 0.0
    for cl in st.get("claims", []):
        t = cl.get("title", "") + " " + cl.get("text", "")
        if "no halt" not in t.lower():
            continue
        for m in re.finditer(r"(?:([0-9.]+)\s*(?:&middot;|&times;|\*|x)\s*)?10<sup>([0-9,]+)</sup>\s*(?:machine )?steps", t):
            best = max(best, math.log10(float(m.group(1)) if m.group(1) else 1) + float(m.group(2).replace(",", "")))
        for m in re.finditer(r"([0-9.]+)e([0-9]+) steps", t):
            best = max(best, math.log10(float(m.group(1))) + int(m.group(2)))
        for m in re.finditer(r"\b([0-9]{1,3}(?:,[0-9]{3})+) (?:machine )?steps", t):
            best = max(best, math.log10(int(m.group(1).replace(",", ""))))
    return best


def rows():
    c = commits()
    fam = json.load(open(os.path.join(HOLD, "families.json")))["machine"]
    nr = json.load(open(os.path.join(REPO, "pages", "holdouts", "negative-results.json")))
    techs = [t["id"] for t in nr["techniques"]]
    acc = collections.defaultdict(float)
    for r in json.load(open(os.path.join(HOLD, "accel_runs.json")))["runs"]:
        acc[r["machine"]] = max(acc[r["machine"]], r.get("log10") or 0)
    out = []
    for m, f in fam.items():
        d = os.path.join(HOLD, m)
        if not c.get(m) or not os.path.exists(os.path.join(d, "status.json")):
            continue
        st = json.load(open(os.path.join(d, "status.json")))
        cells = nr["machines"].get(m, {}).get("r", {})
        nrdep = max([float(x.group(1)) for v in cells.values() for x in [re.search(r"10\^([0-9.]+) steps", v[1])] if x],
                    default=0.0)
        odds = st.get("halting_odds", {})
        out.append(dict(machine=m, family=f, commits=c[m], readme_bytes=os.path.getsize(os.path.join(d, "README.md")),
                        deepest_log10=round(max(acc.get(m, 0), nrdep, status_depth(st)), 2),
                        route=odds.get("route"), target=odds.get("target"),
                        empty_cells=[t for t in techs if t not in cells]))
    out.sort(key=lambda r: (r["commits"], r["readme_bytes"]))
    return out


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 70
    allrows = rows()
    least = [r for r in allrows if r["family"].startswith("F")][:n]
    members = [r for r in allrows if r["family"].startswith("R")][:20]
    with open(os.path.join(HERE, "least_touched.json"), "w") as f:
        json.dump(dict(no_family=least, family_members=members), f, indent=1)
        f.write("\n")
    print(len(least), "machines;", sum(1 for r in least if r["deepest_log10"] < 12), "with no run past 10^12 steps")
