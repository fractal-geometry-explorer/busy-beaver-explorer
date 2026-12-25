"""Write holdouts/OUTSIDE_USAGE.md: for every open machine, which outside reduction exists, whether it was run here, and
whether our own work uses it.   usage: python3 tools/outside/usage.py"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import folders  # noqa: E402

MENTION = re.compile(r"deepmind|cryptids", re.I)
SKIP = {"OUTSIDE.md", "outside"}
TEXT = (".md", ".json", ".py", ".lean", ".c", ".cpp", ".v", ".html", ".txt")


def cites(d):
    """Does any file of ours in the machine's folder name DeepMind's work?"""
    for root, dirs, names in os.walk(d):
        dirs[:] = [x for x in dirs if x not in SKIP and x != "__pycache__"]
        for n in names:
            p = os.path.join(root, n)
            if n in SKIP or not n.endswith(TEXT) or os.path.getsize(p) > 3_000_000:
                continue
            with open(p, errors="replace") as f:
                if MENTION.search(f.read()):
                    return True
    return False


def rows(D):
    for m in sorted(D["open"]):
        if not any("Accelerations" in f["path"] for f in D["files"].get(m, [])):
            continue
        ours = D["reach"].get(m, (0,))[0]
        theirs = D["frontier"].get(m, {}).get("log10_reach") or 0
        deep = m in D["deep"].get("machines", D["deep"])
        run = D["runs"].get(m)
        ran = "deep" if deep or m in D["wordrun"] else "short" if run else "no"
        yield {"m": m, "map": m in D["maps"], "ran": ran, "own": m in D["ownmap"], "cites": cites(D["dir"][m]),
               "ours": ours, "theirs": theirs, "gap": theirs - ours}


def table(rs):
    out = ["| Machine | Runnable copy | Run here | Own proved map | Our deepest run | DeepMind's stated reach |",
           "|---|---|---|---|---|---|"]
    for r in rs:
        out.append(f"| `{r['m']}` | {'yes' if r['map'] else 'no'} | {r['ran']} | {'yes' if r['own'] else 'no'} | "
                   f"{folders.pretty(r['ours'])} | {folders.pretty(r['theirs']) if r['theirs'] else 'not given'} |")
    return out


def main():
    D = folders.data()
    R = list(rows(D))
    ignored = sorted((r for r in R if not (r["cites"] or r["own"] or r["ran"] != "no")), key=lambda r: -r["gap"])
    read_only = [r for r in R if r["ran"] == "no" and not r["own"] and r["cites"]]
    behind = sorted((r for r in R if r["gap"] > 1), key=lambda r: -r["gap"])
    out = ["# Which simulations and analyses use the outside reductions", "",
           "Made by `tools/outside/usage.py`. It covers the machines that are open here and have a DeepMind reduction. "
           "What each outside source says about one machine is in that machine's `OUTSIDE.md`.", "",
           f"- {len(R)} open machines have a DeepMind reduction.",
           f"- {sum(r['map'] for r in R)} of them have a runnable copy, `outside/dm_map.lean`, whose tapes match the direct run.",
           f"- {sum(r['ran'] == 'deep' for r in R)} reductions had long runs here before, {sum(r['ran'] == 'short' for r in R)} "
           "were run for the first time on 25 December 2026 (10 to 200 seconds each).",
           f"- {sum(r['own'] for r in R)} machines have a map we proved ourselves, which our analyses use instead.",
           f"- {len(ignored)} reductions are neither run, nor replaced by a map of ours, nor cited in our own notes; "
           f"{len(read_only)} more are cited but not run. For most of them the file proves its rules without a step "
           "function we could extract.",
           f"- On {len(behind)} machines DeepMind's stated reach is more than ten times ours. They do not say how it was "
           "reached, and running their published step functions does not reproduce the largest of these numbers.", "",
           "\"Run here: deep\" means 900 seconds of the step map (`holdouts/dm_stepmaps_deep.json`) or a word-run run; "
           "\"short\" is `tools/outside/runs.json`.", "",
           "## Still ignored: not run, not cited, no map of our own", "",
           f"Ordered by how much further DeepMind says it got. On the first {sum(r['gap'] > 1 for r in ignored)} that is "
           "more than ten times our depth, so those are the ones to start with.", ""] + table(ignored) + [
           "", "## Cited but not run", ""] + table(read_only) + [
           "", "## DeepMind's stated reach is more than ten times ours", ""] + table(behind)
    with open(os.path.join(folders.HOLD, "OUTSIDE_USAGE.md"), "w") as f:
        f.write("\n".join(out) + "\n")
    print("\n".join(out[4:10]))


if __name__ == "__main__":
    main()
