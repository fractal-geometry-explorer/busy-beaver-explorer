#!/usr/bin/env python3
"""report.py   RESULTS.md from results/*.json: one row per spec, and a list of everything that needs a look"""
import glob, json, os

here = os.path.dirname(os.path.abspath(__file__))
rows, flags, outside = [], [], []
for p in sorted(glob.glob(os.path.join(here, "results", "*.json"))):
    for m, r in json.load(open(p)).items():
        o, f = r.get("orbit") or {}, r.get("fuzz") or {}
        spec = r.get("spec", os.path.basename(p))
        if "error" in r:
            flags.append(f"`{m}` ({spec}): harness error, not tested")
            rows.append(f"| `{m}` | {r.get('theorem', '')} | error | | |")
            continue
        end = o.get("end", "not run")
        stalled = "wait" in o and o.get("matched", 0) > 3 and o["wait"] > 1000 * max(1, o.get("max_gap", 0))
        if o.get("mismatch"):
            flags.append(f"`{m}` ({spec}): orbit MISMATCH: {o['mismatch']}")
        if stalled:
            flags.append(f"`{m}` ({spec}): the raw run did not reach map step {o['seeking_k']} in {o['wait']} steps, "
                         f"though no earlier wait was over {o['max_gap']}")
        orbit = (f"{o.get('matched', 0)} states to map step {o.get('last_k')}, {o.get('raw_steps', 0):,} raw steps, {end}"
                 if o else "not run")
        if f:
            fz = f"{f['inside_ok']} steps, {f['inside_halt']} halts"
            if f.get("costs"):
                fz += f", step counts on {f['costs']}"
            bad = f"{len(f['mismatches'])} / {len(f['unconfirmed'])}"
            for x in f["mismatches"]:
                flags.append(f"`{m}` ({spec}): fuzz MISMATCH: {x}")
            for x in f["unconfirmed"][:3]:
                flags.append(f"`{m}` ({spec}): unconfirmed: {x}")
            if f.get("outside_differ"):
                outside.append(f"`{m}` ({spec}): {f['outside_differ']} of {f['outside']}")
        else:
            fz, bad = "not run", ""
        rows.append(f"| `{m}` | {r.get('theorem', '')} | {orbit} | {fz} | {bad} |")

out = ["# Results", "",
       f"{len(rows)} specs. Columns: the orbit from the start against the raw run; fuzzed states inside the lemma's hypothesis "
       "that the raw run confirmed; mismatches / unconfirmed (raw run did not arrive within the per-state budget).", "",
       "| machine | lemma | orbit | fuzz confirmed | mismatch / unconfirmed |", "|---|---|---|---|---|"] + rows
out += ["", "## Needs a look", ""] + ([f"- {x}" for x in flags] or ["Nothing."])
out += ["", "## Outside the hypothesis", "",
        "States outside the lemma's hypothesis where the map's value and the raw run differ. The lemma does not speak "
        "there, so these are not errors; they show that the hypothesis is needed.", ""] + [f"- {x}" for x in outside]
# the run lemmas of whole folders (rules.py)
rules = {}
rrows, rflags = [], []
for p in sorted(glob.glob(os.path.join(here, "results_rules", "*.json"))):
    r = json.load(open(p))
    m = os.path.basename(os.path.dirname(r["dir"]))
    rules[m] = r
    sk = ", ".join(f"{v} {k}" for k, v in sorted(r["skipped"].items())) or "none"
    rrows.append(f"| `{m}` | {r['lemmas']} | {r['instances']} | {r['confirmed']} | {r['exact']} | {r.get('halts', 0)} | "
                 f"{len(r['mismatches'])} / {len(r['unconfirmed'])} | {sk} |")
    for x in r["mismatches"]:
        rflags.append(f"`{m}`: rule MISMATCH: {x}")
    for x in r["unconfirmed"][:3]:
        rflags.append(f"`{m}`: rule unconfirmed: {x}")
for p in sorted(glob.glob(os.path.join(here, "results_rules", "*.txt"))):
    if not os.path.exists(p[:-4] + ".json"):
        rflags.append(f"`{os.path.basename(p)[:-4]}`: rules.py did not finish (build failure or time limit)")
if rrows:
    tot = lambda k: sum(r.get(k, 0) for r in rules.values())
    i = out.index("## Needs a look")
    out[i + 2:i + 2] = [f"- {x}" for x in rflags] + ([""] if rflags else [])
    if rflags and out[i + 2 + len(rflags) + 1:i + 2 + len(rflags) + 2] == ["Nothing."]:
        del out[i + 2 + len(rflags) + 1]
    out += ["", "## Run lemmas, folder by folder (rules.py)", "",
            f"{len(rrows)} folders: {tot('lemmas')} lemmas, {tot('instances')} random instances, {tot('confirmed')} confirmed "
            f"({tot('exact')} with the exact step count, {tot('halts')} halts), "
            f"{sum(len(r['mismatches']) for r in rules.values())} mismatches, "
            f"{sum(len(r['unconfirmed']) for r in rules.values())} unconfirmed.", "",
            "| machine | lemmas | instances | confirmed | exact count | halts | mismatch / unconfirmed | run lemmas not tested |",
            "|---|---|---|---|---|---|---|---|"] + rrows

# coverage of the orbit tier of holdouts/one_lemma_away.json
import importlib.util
have = {}
for sp in sorted(glob.glob(os.path.join(here, "specs", "*.py"))):
    q = importlib.util.spec_from_file_location("s", sp); mod = importlib.util.module_from_spec(q); q.loader.exec_module(mod)
    have.setdefault(mod.MACHINE, []).append(os.path.basename(sp))
entries = [e for e in json.load(open(os.path.join(here, "..", "..", "holdouts", "one_lemma_away.json")))["entries"] if e["tier"] == "orbit"]
out += ["", "## Coverage of the orbit tier", "",
        "Every entry of the orbit tier of `holdouts/one_lemma_away.json`, with the specs that test its machines.", ""]
full = part = none = 0
for e in entries:
    got = [m for m in e["machines"] if m in have]
    full += len(got) == len(e["machines"]); none += not got; part += 0 < len(got) < len(e["machines"])
    out.append(f"- **{e['title']}**")
    for m in e["machines"]:
        rl = f"{rules[m]['lemmas']} run lemmas" if m in rules and rules[m]["lemmas"] else ""
        out.append(f"  - `{m}`: " + "; ".join(x for x in [", ".join(have[m]) if m in have else "no spec", rl] if x))
out.insert(out.index("## Coverage of the orbit tier") + 3,
           f"{len(entries)} entries: {full} with a spec for every machine, {part} for some, {none} for none.")
print("coverage:", len(entries), "entries;", full, "full,", part, "partial,", none, "none")
open(os.path.join(here, "RESULTS.md"), "w").write("\n".join(out) + "\n")
print(len(rows), "rows;", len(flags), "flags")
for x in flags:
    print("  ", x[:300])
