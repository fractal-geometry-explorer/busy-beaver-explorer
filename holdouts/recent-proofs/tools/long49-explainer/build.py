"""Build pages/holdouts/long49-gears.html from page.html.in, style.css.in, fit.js and gear_rows.json.

gear_rows.json: the 20 open machines with full >= 0.5 in ../gear-screen/results/ranking.txt, plus Long49 and
Long49b (calibration), with their best hub and letters. Regenerate it with `python3 build.py --rows`.
"""
import json, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "../../../.."))
OUT = os.path.join(ROOT, "pages/holdouts/long49-gears.html")
CAL = ("1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---", "1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---")

def rows():
    out = []
    for line in open(os.path.join(HERE, "../gear-screen/results/ranking.txt")):
        f = line.split()
        if len(f) < 6: continue
        if not ((f[2] == "open" and float(f[0]) >= 0.5) or f[3] in CAL): continue
        letters = [{"c": int(c), "p": int(p), "w": [w for w in ws.split(",") if w]}
                   for _, c, p, ws in re.findall(r"\[n(\d+) c(\d+) p(\d+):([^\]]*)\]", line)]
        out.append({"full": float(f[0]), "cov": float(f[1]), "st": f[2], "tm": f[3], "mir": f[4], "hub": f[5], "letters": letters})
    return out

if __name__ == "__main__":
    if "--rows" in sys.argv:
        json.dump(rows(), open(os.path.join(HERE, "gear_rows.json"), "w"))
    page = open(os.path.join(HERE, "page.html.in")).read()
    page = page.replace("/*STYLE*/", open(os.path.join(HERE, "style.css.in")).read().rstrip("\n"))
    page = page.replace("/*FIT*/", open(os.path.join(HERE, "fit.js")).read().rstrip("\n"))
    page = page.replace("/*ROWS*/", open(os.path.join(HERE, "gear_rows.json")).read().strip())
    open(OUT, "w").write(page)
    print("wrote", OUT, len(page), "bytes")
