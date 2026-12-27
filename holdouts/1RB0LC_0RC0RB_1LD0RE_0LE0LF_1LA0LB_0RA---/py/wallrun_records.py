"""Write the result of the lazy Lean run (gen_wallrun.py, lean/WallRunFar.lean) into the records of the forty F05
machines: a claim, the verdict, the summary and the page fact in status.json, a section of README.md, and WallRun.lean
in lean/check.sh.  Running it again changes nothing.

usage: python3 wallrun_records.py
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
HOLD = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
import frames  # noqa: E402
import gen_wallrun as gw  # noqa: E402

SELF = "holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---"
MARK = ("<!-- F05 lazy run -->", "<!-- end F05 lazy run -->")
FAR, KER = f"10<sup>{gw.FAR}</sup>", f"10<sup>{gw.KER}</sup>"
ASOF = "Status as of 27 December 2026."

CLAIM = {
    "level": "native", "tag": "F05-lazy",
    "title": f"No halt in the first {FAR} steps",
    "text": f"Lean proves it for all 40 machines of the family by one run on block lists that are kept <em>lazily</em>: each "
            f"block carries the change that the blocks after it still have to undergo, so a visit costs one operation "
            f"however long the list is. Every move of that run is proved to be a run of the machine "
            f"(<code>move_spec</code>). The {FAR} steps are one evaluation by compiled code (<code>native_decide</code>, about "
            f"two minutes); 10<sup>100</sup> steps take a second, and {KER} steps are checked by Lean's kernel alone.",
    "where": "<code>wall_far</code>, <code>lean/WallRunFar.lean</code>; <code>wall_native</code>, <code>wall_kernel</code>, "
             "<code>lean/WallRun.lean</code>; <code>tools/lean/TM/WallBlocks.lean</code>"}
VERDICT = (f"<b>Proved bound.</b> Lean shows no halt in the first {FAR} steps: a run on block lists, proved correct, "
           f"in which a whole visit is one operation (<code>native_decide</code>).")
FACT = {"level": "native", "value": f"{FAR} steps", "text": "No halt, proved in Lean (compiled code)."}
DEEP = f" Deepest run so far: no halt in {FAR} steps (proved in Lean)."


def readme(m):
    return f"""{MARK[0]}

## No halt in 10^{gw.FAR} steps (Lean, 27 December 2026)

`tools/lean/TM/WallBlocks.lean` follows the table of all 40 machines of family F05 on lists of blocks, and proves every
move. A visit changes every block of the list, but here a block only carries the change that the blocks after it still
have to undergo, together with the number of further visits that are certainly clean. So a visit is one operation on the
first block, however long the list is. `lean/WallRun.lean` carries this over to this machine's own table and start state
(`step_wall`, `init_wall`, `bound_of_wall`; written by `{SELF}/py/gen_wallrun.py`).

- `wall_kernel`: no halt in 10^{gw.KER} steps, checked by Lean's kernel alone.
- `wall_native`: no halt in 10^100 steps (`native_decide`, about a second).
- `wall_far` in `lean/WallRunFar.lean`: no halt in 10^{gw.FAR} steps (`native_decide` with compiled code,
  `lean/check_wall_far.sh`, about two minutes; not part of `check.sh`).

This is a bound only. Whether two drifts ever nearly cancel later on, which a halt needs, stays open.

{MARK[1]}
"""


def status(m):
    path = os.path.join(HOLD, m, "status.json")
    raw = open(path).read()
    s = json.loads(raw)
    cl = [c for c in s["claims"] if c.get("tag") != "F05-lazy"]
    at = max(i for i, c in enumerate(cl) if c.get("tag") in ("F05", "F05-front")) + 1
    s["claims"] = cl[:at] + [CLAIM] + cl[at:]
    v = [x for x in s["verdict"] if not x.startswith("<b>Proved bound.</b>")]
    s["verdict"] = v[:1] + [VERDICT] + v[1:]
    s["summary"] = re.sub(r" Deepest run so far: .*$", "", s["summary"]) + DEEP
    f = [x for x in s["explainer"]["facts"] if not (x["level"] == "native" and x["value"].startswith("10<sup>"))]
    s["explainer"]["facts"] = f + [FACT]
    s["asof"] = ASOF
    c = f"holdouts/{m}/lean/check_wall_far.sh     # 10^{gw.FAR} steps, about two minutes"
    s["check"] = [x for x in s["check"] if "check_wall_far.sh" not in x] + [c]
    out = json.dumps(s, indent=1, ensure_ascii="\\u" in raw) + ("\n" if raw.endswith("\n") else "")
    open(path, "w").write(out)


def text(m):
    path = os.path.join(HOLD, m, "README.md")
    t = open(path).read()
    if MARK[0] in t:
        a, b = t.index(MARK[0]), t.index(MARK[1]) + len(MARK[1]) + 1
        t = t[:a] + readme(m) + t[b:]
    else:
        end = "<!-- end F05 front -->\n"
        k = t.index(end) + len(end)
        t = t[:k] + "\n" + readme(m) + t[k:]
    open(path, "w").write(t)
    path = os.path.join(HOLD, m, "lean", "check.sh")
    t = open(path).read().rstrip("\n")
    if "WallRun.lean" not in t:
        assert t.split("\n")[-1].startswith("../../../tools/lean/check.sh . "), path
        open(path, "w").write(t + " WallRun.lean\n")


if __name__ == "__main__":
    for row in frames.FAMILY:
        status(row[0])
        text(row[0])
    print("wrote", len(frames.FAMILY), "machines")
