#!/usr/bin/env python3
"""Record cryptids #105 (merged d2b8e4c, 12 Dec 2026): Lean NonHalt proofs for the four Long56 machines."""
import json
R = "/home/user/busy-beaver-explorer/holdouts"
MS = ["1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE", "1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE",
      "1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA", "1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE"]
p = f"{R}/external.json"; e = json.load(open(p))
for M in MS:
    assert "deepmind" not in e["machines"][M], M
    e["machines"][M]["deepmind"] = {"kind": "nonhalting", "path": f"NonHalt/M_{M.replace('---', 'HHH')}.lean", "here": "none", "pr": 105, "commit": "d85817e",
        "date": "12 December 2026", "main": {"commit": "d2b8e4c", "merge": "d2b8e4c", "date": "12 December 2026", "identical": True},
        "note": "Alex Gu: the earlier StackReduction file promoted to a full proof (is_not_halt), with the same visit rules and word invariant as busycoq Long56.v; no sorry or native_decide in the file. Not compiled here (no Lean/Mathlib in this container)."}
e["asof"] = "12 December 2026"
open(p, "w").write(json.dumps(e, indent=1, ensure_ascii=False))
for M in MS:
    rp = f"{R}/{M}/README.md"; t = open(rp).read()
    i = t.index("\n## What it does")
    t = t[:i] + ("\n\nDeepMind's cryptids also proves it in Lean (pull request 105, merged 12 December 2026 as main d2b8e4c: "
                 f"`BusyBeaver/BB6/NonHalt/M_{M.replace('---', 'HHH')}.lean`, theorem `is_not_halt`), a second, independent formal proof. Not compiled here (no Lean toolchain in this container).\n") + t[i:]
    open(rp, "w").write(t)
rec = {"date": "2026-12-12", "prs": [], "kind": "nonhalting", "title": "DeepMind's cryptids proves the four Long56 machines never halt in Lean",
 "text": ("Alex Gu's cryptids pull request 105 (merged 12 December 2026, main d2b8e4c) turns the stack reductions of " + ", ".join(MS) +
          " into full Lean proofs that they never halt. All four were already decided here by busycoq's Long56.v; this is a second formal proof in another prover. Not compiled here."),
 "rests": "lean", "machines": MS}
open(f"{R}/recent.d/2026-12-12-cryptids-105.json", "w").write(json.dumps(rec, indent=1, ensure_ascii=False) + "\n")
print("ok")
