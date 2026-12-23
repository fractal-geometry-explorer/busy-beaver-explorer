"""Sort machines by sea coverage and defect count (holdouts/F11_SEAS.md, part 3).

usage: python3 tools/seas/defect_table.py SNAPDIR > holdouts/f11_defects.json
       python3 tools/seas/defect_table.py --markdown holdouts/f11_defects.json

SNAPDIR holds one MACHINE.snap per machine, written by
    tools/seas/turnsat MACHINE 10500000000 $(python3 -c "print(*[round(10**(6+k/15)) for k in range(61)])")
Only snapshots from 10^8 steps on are used for the class. Classes:
  1  sea covers >= 97% of the tape (median) and no snapshot has more than 31 defects
  2  sea covers >= 97% and the defect count grows, with exponent below 0.35
  3  sea covers less, defect exponent at most 0.3 (a sea with a few wide irregular zones)
  4  the defect count grows like the tape length (or there is no sea)
"""
import glob
import json
import os
import statistics
import sys

from defects import analyse


def summary(path):
    d = analyse(path)
    rows = d["rows"]
    late = [r for r in rows if r["step"] >= 10 ** 8]
    sea = statistics.median(r["sea"] for r in late)
    dmax = max(r["defects"] for r in rows)
    de = d["defect_exponent"]
    if sea >= 0.97:
        cls = 1 if dmax <= 31 else 2 if de < 0.35 else 4
    else:
        cls = 3 if de <= 0.3 else 4
    dec = {r["step"]: r["defects"] for r in rows if r["side"] == "S" and r["step"] in (10 ** 6, 10 ** 7, 10 ** 8, 10 ** 9, 10 ** 10)}
    last = [r for r in rows if r["side"] == "S"][-1]
    return {"machine": os.path.basename(path).removesuffix(".snap"), "class": cls, "sea_words": d["sea_words"],
            "sea_median": round(sea, 3), "sea_min": min(r["sea"] for r in late),
            "defects_at_decades": [dec[k] for k in sorted(dec)], "defects_min": min(r["defects"] for r in late),
            "defects_max": max(r["defects"] for r in late), "defects_max_all": dmax, "defect_exponent": de,
            "length_exponent": d["length_exponent"], "length": last["len"], "widest_defect": last["widest"],
            "snapshots": len(rows)}


def markdown(rows):
    out = ["| class | machine | sea words | sea share | defects at 10^6 … 10^10 | range from 10^8 | exponent | tape |",
           "|---|---|---|---|---|---|---|---|"]
    for r in sorted(rows, key=lambda r: (r["class"], r["defect_exponent"], r["machine"])):
        out.append(f"| {r['class']} | `{r['machine']}` | {' '.join(r['sea_words'])} | {100 * r['sea_median']:.0f}% | "
                   f"{', '.join(f'{x:,}' for x in r['defects_at_decades'])} | {r['defects_min']:,} to {r['defects_max']:,} | "
                   f"{r['defect_exponent']:.2f} | {r['length']:,} |")
    return "\n".join(out)


if __name__ == "__main__":
    if sys.argv[1] == "--markdown":
        print(markdown(json.load(open(sys.argv[2]))))
    else:
        print(json.dumps([summary(p) for p in sorted(glob.glob(os.path.join(sys.argv[1], "*.snap")))], indent=1))
