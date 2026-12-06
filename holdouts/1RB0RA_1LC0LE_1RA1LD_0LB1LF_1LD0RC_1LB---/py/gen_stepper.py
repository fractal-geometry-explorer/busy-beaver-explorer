"""Write pages/holdouts/<machine>/stepper.js, the step-through panel of the explainer page, from py/stepper_src.js:
fills in the 32 tape ends and the 66 tape-end runs (data/tails.json) and a map from Lean names to their lines.
python3 holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py/gen_stepper.py   (then node py/check_stepper.js)"""
import os, re, json
HERE = os.path.dirname(os.path.abspath(__file__))
M = os.path.basename(os.path.dirname(HERE))
OUT = os.path.join(HERE, "../../../pages/holdouts", M, "stepper.js")

d = json.load(open(os.path.join(HERE, "../data/tails.json")))
runs = [[r["i"], r["b"], r["c"][0][0], r["c"][1], r["sig"], r["n"], r["Fs"], r["j"]] for r in d["runs"]]
thm = {}
ld = os.path.join(HERE, "../lean")
for fn in sorted(os.listdir(ld)):
    if not fn.endswith(".lean") or "Rules" in fn:          # generated rule files: not linked
        continue
    for k, line in enumerate(open(os.path.join(ld, fn)), 1):
        m = re.match(r"(?:theorem|def|abbrev|inductive|lemma)\s+(\S+)", line)
        if m and m.group(1) not in thm:
            thm[m.group(1)] = f"{fn}#L{k}"
src = open(os.path.join(HERE, "stepper_src.js")).read()
js = lambda x: json.dumps(x, separators=(",", ":"), ensure_ascii=False)
for key, val in (("TAILS", d["tails"]), ("RUNS", runs), ("THM", thm)):
    src = src.replace(f"/*@{key}@*/null", js(val))
assert "/*@" not in src
open(OUT, "w").write(src)
print(f"wrote {os.path.relpath(OUT)}: {len(src)} bytes, {len(thm)} Lean names")
