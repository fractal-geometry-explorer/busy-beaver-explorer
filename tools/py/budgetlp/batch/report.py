"""Write RESULTS.md from results.json (see run.py).

usage (from tools/py):  python3 -m budgetlp.batch.report results.json > RESULTS.md
"""
import json
import sys


def tick(x):
    return "yes" if x is True else ("no" if x is False else "not run")


def budget_line(t):
    b = t["budget"]
    sl = " ".join("%s·%s" % (c, v) if c not in ("1", "-1") else ("%s%s" % ("-" if c == "-1" else "+", v))
                  for v, c in sorted(b["slopes"].items()))
    offs = sorted(b["offsets"].items())
    live = [(k, c) for k, c in offs]
    return (sl or "0"), live


def main():
    R = json.load(open(sys.argv[1]))
    found = [r for r in R if r["status"] == "budget"]
    none = [r for r in R if r["status"] == "none"]
    other = [r for r in R if r["status"] not in ("budget", "none")]
    out = []
    w = out.append
    w("| Machine | Map | Rules (halting cases) | Export checked: our run / Lean | Result | Moduli tried |")
    w("| :--- | :--- | ---: | :--- | :--- | :--- |")
    for r in R:
        if r["status"] in ("budget", "none"):
            tries = r.get("tries", [])
            if r["status"] == "budget":
                t = [x for x in tries if x["result"] == "budget"][0]
                res = "**potential at modulus %d**" % t["N"]
            else:
                per = [x for x in tries if "bad_rules_excluded_alone" in x]
                res = "none"
                if per and r["bad_rules"] > 1:
                    res += " (%d of %d halting cases excluded one at a time)" % (
                        len(per[0]["bad_rules_excluded_alone"]), r["bad_rules"])
            mods = ", ".join("%d%s" % (x["N"], "" if x["result"] in ("none", "budget") else " (skipped)")
                             for x in tries)
            w("| `%s` | `%s` in `%s` from `%s` | %d (%d) | %s / %s | %s | %s |" % (
                r["machine"], r["entry"], r["file"], r["start"], r["rules"], r["bad_rules"],
                tick(r["rules_vs_map"][0]), tick(r.get("lean_vs_map", [None])[0]), res, mods))
        else:
            w("| `%s` | `%s` from `%s` | | | %s: %s | |" % (r["machine"], r["entry"], r.get("start", ""),
                                                         r["status"], r.get("why", "")[:120]))
    w("")
    w("%d maps: %d with a potential, %d without, %d not run." % (len(R), len(found), len(none), len(other)))
    for r in found:
        t = [x for x in r["tries"] if x["result"] == "budget"][0]
        w("")
        w("### `%s`, `%s` (modulus %d)" % (r["machine"], r["entry"], t["N"]))
        w("")
        w("Counters by shape: " + "; ".join("%s: %s" % (s, ", ".join(v)) for s, v in r["shapes"].items()) + ".")
        w("Start of the potential: orbit step %d. Exact check: %s. Holds on all %d recorded orbit states: %s. "
          "Holds from step 0: %s." % (r["init_step"], tick(t["verified_exact"]), r["orbit_steps"],
                                      tick(t["orbit_violation"] is None), tick(t["holds_from_start"])))
        w("")
        w("```")
        w(t["budget_str"])
        w("```")
    w("")
    w("## Why there is no potential (the conflict `explain` reports at the first modulus)")
    w("")
    for r in none:
        ex = [l.strip() for l in r.get("explain", []) if l.strip() and "Farkas weights" not in l
              and "minimal total" not in l]
        w("- `%s` `%s`: %s" % (r["machine"], r["entry"], "; ".join(" ".join(l.split()) for l in ex[:5]) or "n/a"))
    print("\n".join(out))


if __name__ == "__main__":
    main()
