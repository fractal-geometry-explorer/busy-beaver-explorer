#!/usr/bin/env python3
"""The draft rule table read off the accelerated run instead of the direct one (a heuristic, not a proof).

    python3 deepview.py MACHINE [--probe 20] [--budget 60] [--max-events 4000]

`ruledraft.py` reads 10^9 direct steps, which for a counter whose phases double or grow by 3/2 shows only a few
phases.  Here `rleaccel_rec` (block size and back symbol chosen by its probe, proved cycle jumps, affine and Collatz
rules) runs the machine far further, and each time the head faces the blank end of the tape the macro tape (runs of
K-cell blocks) is taken as the token list: one token per run, the block its word and the run length its exponent.
Consecutive same-side tapes are compared exactly as in ruledraft.py, and phase starts (changes of a kind not seen in
the last four) are compared again one level up, where laws such as x → (3x + 1)/2 by residue show up.
"""
import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "py", "bbtools"))
sys.set_int_max_str_digits(0)

import ruledraft  # noqa: E402
import rleaccel_rec  # noqa: E402

def events(m, probe_s=20, budget=60, max_events=4000):
    t0 = time.time()
    ranked = rleaccel_rec.probe(m, probe_s)
    s = ranked[0]
    lab = rleaccel_rec.label(s)
    k = s.k
    evs = []
    blocks = {}
    prev_edge = None
    while time.time() - t0 < budget and len(evs) < max_events and s.halted is None and s.nonhalt is None \
            and s.overflow is None:
        s.run(s.nmacro + 1)
        L, R = s.stacks()
        edge = None
        if s.d == 1 and len(R) == 1:
            edge = "R"
        elif s.d == -1 and len(L) == 1:
            edge = "L"
        if edge is None or edge == prev_edge:
            prev_edge = edge
            continue
        prev_edge = edge
        runs = L[1:] + list(reversed(R[1:]))
        toks = []
        for b, c in runs:
            w = format(b, "0%db" % k)
            if w not in blocks:
                blocks[w] = len(blocks)
            toks.append((blocks[w], c))
        evs.append({"side": edge, "step": s.steps, "state": "ABCDEFGH"[s.state()], "toks": toks})
    info = {"setting": lab, "macro": s.nmacro, "log10steps": len(str(max(1, s.steps))) - 1,
            "end": "HALT" if s.halted is not None else (s.nonhalt or s.overflow or "budget"),
            "seconds": round(time.time() - t0, 1)}
    return evs, blocks, info


def deep(m, probe_s=20, budget=60, max_events=4000):
    evs, blocks, info = events(m, probe_s, budget, max_events)
    res = {"machine": m, "deep": info, "events_used": len(evs)}
    if len(evs) < 20:
        res["verdict"] = "too few events"
        return res
    inv = {i: w for w, i in blocks.items()}
    # name blocks by how often they occur in the last tape, then the rest
    names = {}
    letters = "abcdefghijklmnopqrstuvwxyz"
    for i in sorted(inv):
        names[i] = letters[i] if i < 26 else "w%d" % i
    res["vocab"] = {names[i]: inv[i] for i in sorted(inv)[:26]}
    res["first_event_log10step"] = len(str(evs[0]["step"])) - 1
    res["last_event_log10step"] = len(str(evs[-1]["step"])) - 1
    toks = [e["toks"] for e in evs]
    res["tokens_first_last"] = [len(toks[0]), len(toks[-1])]
    res["sides"] = {s: sum(1 for e in evs if e["side"] == s) for s in "LR"}
    kinds, seq = ruledraft.kinds_of(evs, toks, names)
    st, rules = ruledraft.table(kinds, seq, toks, names)
    res.update(st)
    res["rules"] = rules
    res["tape_last"] = ruledraft.tokstr(toks[-1], names, 40)
    ph = {}
    for side in "LR":
        idxs = ruledraft.phases(seq, side)
        if len(idxs) >= 4:
            pe = [evs[i] for i in idxs]
            pt = [toks[i] for i in idxs]
            k2, s2 = ruledraft.kinds_of(pe, pt, names)
            st2, r2 = ruledraft.table(k2, s2, pt, names, top=8)
            st2["phases"] = len(idxs)
            ph[side] = {"stats": st2, "rules": r2}
    res["phase_level"] = ph
    res["literal_frac"] = 0.0
    res["verdict"] = ruledraft.verdict(res)
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("machine")
    ap.add_argument("--probe", type=float, default=20)
    ap.add_argument("--budget", type=float, default=60)
    ap.add_argument("--max-events", type=int, default=4000)
    ap.add_argument("--json")
    a = ap.parse_args()
    r = deep(a.machine, a.probe, a.budget, a.max_events)
    if a.json:
        with open(a.json, "w") as f:
            json.dump(r, f, indent=1, default=str)
    print(json.dumps({k: v for k, v in r.items() if k not in ("rules", "phase_level")}, default=str))
    for ru in r.get("rules", [])[:8]:
        print(ru["count"], ru["side"], ru["states"], ru["moved"], ru["rewrite"], ru["laws"])
    for s, p in r.get("phase_level", {}).items():
        print("phase", s, p["stats"])
        for ru in p["rules"][:6]:
            print("  ", ru["count"], ru["states"], ru["moved"], ru["rewrite"], ru["laws"])


if __name__ == "__main__":
    main()
