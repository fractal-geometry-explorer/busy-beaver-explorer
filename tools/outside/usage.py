"""Write holdouts/OUTSIDE_USAGE.md: for every open machine, which outside reduction exists, whether it was run here, and
whether our own work uses it.   usage: python3 tools/outside/usage.py"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import folders  # noqa: E402
import gen  # noqa: E402  (holdouts/gen.py, on the path through folders)
sys.path.insert(0, os.path.join(HERE, "jump"))
import run  # noqa: E402

MENTION = re.compile(r"deepmind|cryptids", re.I)
SKIP = {"OUTSIDE.md", "outside"}
ROUNDS = re.compile(r"(10<sup>\d+</sup>|10\^\d+|\d[\d,]*(?: million)?) (?:further |more )?"
                    r"(rounds|rebuilds|overflows|epochs|laps|resets|generations|sweeps|phases|turns|levels)\b")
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


def in_rounds(d):
    """The largest run of a model of ours that our notes count in rounds, overflows and so on, or ''. A text search."""
    p, best = os.path.join(d, "status.json"), (999, "")
    if os.path.exists(p):
        spec = folders.load(p)
        texts = [spec.get("summary", "")] + [c.get("title", "") + " | " + c.get("text", "") for c in spec.get("claims", [])
                                             if c.get("level") in ("trusted", "native", "kernel")]
        for num, unit in ROUNDS.findall(re.sub(r"&middot;|&nbsp;", " ", " ".join(texts))):
            k = re.fullmatch(r"10(?:<sup>|\^)(\d+)(?:</sup>)?", num)
            n = 10 ** int(k[1]) if k else int(num.split()[0].replace(",", "") or 0) * (10 ** 6 if "million" in num else 1)
            if n < 10 ** 12:
                best = max(best, (n, unit))
    return f"{best[0]:,} {best[1]}" if best[1] else ""


def rows(D):
    for m in sorted(D["open"]):
        if not any("Accelerations" in f["path"] for f in D["files"].get(m, [])):
            continue
        ours = max(D["reach"].get(m, (0,))[0], D["jump"].get(m, 0))
        x = D["depths"].get(m)
        model = folders.depth(x) if x and folders.depth(x) > ours else 0
        theirs = D["frontier"].get(m, {}).get("log10_reach") or 0
        deep = m in D["deep"].get("machines", D["deep"])
        run = D["runs"].get(m)
        ran = "deep" if deep or m in D["wordrun"] else "short" if run or m in D["counters"] else "no"
        yield {"m": m, "map": m in D["maps"] or m in D["counters"], "ran": ran, "own": m in D["ownmap"], "cites": cites(D["dir"][m]),
               "ours": ours, "rounds": in_rounds(D["dir"][m]), "theirs": theirs,
               "model": f"{x['found']} {x['unit']}" if model else "", "gap": theirs - min(max(ours, model), 1e15)}


def table(rs):
    out = ["| Machine | Runnable copy | Run here | Own proved map | Our deepest run in steps | Our models, not in the ledger | DeepMind's stated reach |",
           "|---|---|---|---|---|---|---|"]
    for r in rs:
        own = f" (studied in [`{gen.STUDIED[r['m']]}`](../{gen.STUDIED[r['m']]}/README.md))" if r["m"] in gen.STUDIED else ""
        out.append(f"| `{r['m']}`{own} | {'yes' if r['map'] else 'no'} | {r['ran']} | {'yes' if r['own'] else 'no'} | "
                   f"{folders.pretty(r['ours'])} | {r['model'] or r['rounds'] or '-'} | {folders.pretty(r['theirs']) if r['theirs'] else 'not given'} |")
    return out


def main():
    D = folders.data()
    D["jump"] = {m: run.score(r) for m, r in folders.load(folders.HERE, "jump", "results.json").items()}
    for m, r in folders.load(os.path.dirname(HERE), "tapememo", "results.json").items():
        D["jump"][m] = max(D["jump"].get(m, 0), r.get("log10_steps", 0))
    R = list(rows(D))
    ignored = sorted((r for r in R if not (r["cites"] or r["own"] or r["ran"] != "no")), key=lambda r: -r["gap"])
    read_only = [r for r in R if r["ran"] == "no" and not r["own"] and r["cites"]]
    behind = sorted((r for r in R if r["gap"] > 1), key=lambda r: -r["gap"])
    out = ["# Which simulations and analyses use the outside reductions", "",
           "Made by `tools/outside/usage.py`. It covers the machines that are open here and have a DeepMind reduction. "
           "What each outside source says about one machine is in that machine's `OUTSIDE.md`.", "",
           f"- {len(R)} open machines have a DeepMind reduction.",
           f"- {sum(r['map'] for r in R)} of them have a program that matches the direct run: "
           f"`outside/dm_map.lean` in their folder, or for {len(D['counters'])} one in `tools/outside/counters/`.",
           f"- {sum(r['ran'] == 'deep' for r in R)} reductions had long runs here before, {sum(r['ran'] == 'short' for r in R)} "
           "were run for the first time on 25 December 2026 (10 to 400 seconds each).",
           f"- {sum(r['own'] for r in R)} machines have a map we proved ourselves, which our analyses use instead.",
           f"- {len(ignored)} reductions are neither run, nor replaced by a map of ours, nor cited in our own notes; "
           f"{len(read_only)} more are cited but not run. For most of them the named "
           f"rules leave out cases that are only inside the proofs, so they do not make a program.",
           f"- On {len(behind)} machines DeepMind's stated reach is more than ten times ours. They do not say how it "
           "was reached.",
           "- A gap in steps does not always mean that DeepMind got further. Some of our models run far past the step count "
           "in the table, but our notes count those runs in rounds, overflows and the like, or mark them as heuristic. The column "
           "\"not in the ledger\" gives such a run: from `tools/outside/our_depths.json`, checked by hand and counted in the "
           "comparison, or else the largest number of rounds found by a text search of the machine's page, which is not "
           "counted. Read the page before starting on a machine.",
           "- A machine that does not cite DeepMind is not a neglected one. The six marked \"studied in\" have a folder at the "
           "top level of the repository, and most of our work on them is there.", "",
           "\"Run here: deep\" means 900 seconds of the step map (`holdouts/dm_stepmaps_deep.json`) or a word-run run; "
           "\"short\" is `tools/outside/runs.json` or `tools/outside/counters/runs.json`.", "",
           "## Still ignored: not run, not cited, no map of our own", "",
           f"Ordered by how much further DeepMind says it got. On the first {sum(r['gap'] > 1 for r in ignored)} that is "
           "more than ten times our depth in steps. Those without a run in the column \"not in the ledger\" are the ones to start with.", ""] + table(ignored) + [
           "", "## Cited but not run", ""] + table(read_only) + [
           "", "## DeepMind's stated reach is more than ten times ours", ""] + table(behind)
    with open(os.path.join(folders.HOLD, "OUTSIDE_USAGE.md"), "w") as f:
        f.write("\n".join(out) + "\n")
    print("\n".join(out[4:10]))


if __name__ == "__main__":
    main()
