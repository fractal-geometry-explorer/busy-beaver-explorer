#!/usr/bin/env python3
"""Build decided.json: the positive-control benchmark of decided BB(6) holdouts.

Sources (all in this repository):
  holdouts/*/status.json and bb6-*/status.json  -> machines decided here or upstream ("decision")
  holdouts/external.json                         -> upstream proof (busycoq PR, merged or open), tracker class
  holdouts/STACK_REDUCTION_TO_DECISION.md        -> the 39 stack-reduced machines and their method letters
  holdouts/benchmark/methods.json                -> hand labels of the method for every other machine
  BB6_holdouts_608.txt (holdouts/ or the shared folder) -> bbchallenge ids

Usage: python3 holdouts/benchmark/build.py   (writes holdouts/benchmark/decided.json)
"""
import glob, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
HOLD = os.path.dirname(HERE)
ROOT = os.path.dirname(HOLD)

METHODS = {
    "H1": "accelerated exact run to the halt (macro simulator, era skips, closed-form drains)",
    "H2": "level tower carried by residues (symbolic run lengths, residues mod 2^k/3^k)",
    "H3": "longitudinal segment rules (Skelet-1 style moving wall)",
    "N1": "cycle at some level: translated cycler, exact bouncer, or reduced orbit repeating with shifted/scaled counts",
    "N2": "closed invariant on a block/stack/counter abstraction (pair-stacks, BEC, counters, closed sets of symbolic tapes)",
    "N3": "residue shield: a congruence invariant rules out the halting branch",
    "N4": "regular or pushdown language on (re-tokenised) tapes: FAR, CTL, n-gram CPS, DFA transducers, pushdown automata, contracts",
    "N5": "special structure: fractal in bouncer (GF(2) identities), bouncer with fixed crystals",
}


def ids608():
    for p in (os.path.join(HOLD, "BB6_holdouts_608.txt"), "/mnt/project-files/BB6_holdouts_608.txt"):
        if os.path.exists(p):
            out = {}
            for line in open(p):
                f = line.split()
                if len(f) >= 2 and f[0].isdigit():
                    out[f[1]] = int(f[0])
            return out
    return {}


def strip(s):
    s = re.sub(r"<sup>(.*?)</sup>", r"^\1", s or "")  # 10<sup>7</sup> -> 10^7, not 107
    return re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", s)).strip()


def main():
    ext = json.load(open(os.path.join(HOLD, "external.json")))
    em, prs = ext["machines"], ext["prs"]
    hand = {k: v for k, v in json.load(open(os.path.join(HERE, "methods.json"))).items() if not k.startswith("_")}
    on515 = set(open(os.path.join(HOLD, "BB6_holdouts_515.txt")).read().split())
    ids = ids608()

    stack = {}
    t = open(os.path.join(HOLD, "STACK_REDUCTION_TO_DECISION.md")).read()
    prev = None
    for m, v, where, meth in re.findall(r"^\| `([^`]+)` \| ([HN]) \| ([^|]*)\| ([^\n]*)\|$", t, re.M):
        if meth.strip().startswith("same as the row above") and prev:
            meth = prev + " (same as the row above in STACK_REDUCTION_TO_DECISION.md)"
        prev = meth.strip()
        code = re.search(r"\b([HN]\d)\b", meth) or (re.search(r"\(([HN]\d)-type", meth))
        stack[m] = dict(verdict="halts" if v == "H" else "nonhalting", where=where.strip(),
                        method=code.group(1) if code else None, note=meth.strip())

    dec = {}
    for f in glob.glob(os.path.join(HOLD, "1RB*/status.json")) + glob.glob(os.path.join(ROOT, "bb6-*/status.json")):
        s = json.load(open(f))
        if s.get("decision") in ("halts", "nonhalting"):
            dec[s["machine"]] = (s, os.path.relpath(os.path.dirname(f), ROOT))

    rows, missing = [], []
    allm = set(dec) | set(stack) | {m for m in hand if m not in dec and m in em}
    for m in sorted(allm):
        s, folder = dec.get(m, (None, None))
        e = em.get(m, {})
        verdict = s["decision"] if s else None
        sources = []
        if m in stack:
            sources.append("STACK_REDUCTION_TO_DECISION.md")
            if verdict and verdict != stack[m]["verdict"]:
                sys.exit(f"verdict mismatch for {m}")
            verdict = verdict or stack[m]["verdict"]
        if m in hand and not s:
            # decided by a proof not yet recorded in status.json (e.g. our own open busycoq PR)
            verdict = "halts" if hand[m][0].startswith("H") else "nonhalting"
            sources.append("methods.json (not marked decided in status.json)")
        if m in hand:
            method, conf, note = hand[m]
        elif m in stack and stack[m]["method"]:
            method, conf, note = stack[m]["method"], "high", stack[m]["note"]
        elif m in stack:
            method, conf, note = "E", "high", stack[m]["note"] + " decided as a member of an equivalence class"
        else:
            missing.append(m)
            continue
        if method[0] != verdict[0].upper() and method != "E":
            sys.exit(f"method {method} contradicts verdict {verdict} for {m}")
        proof = []
        if e.get("merged"):
            proof.append(f"busycoq PR {e['merged'].get('pr')} (merged)")
        for p in e.get("prs", []):
            tag = f"busycoq PR {p['n']}"
            if not any(x.startswith(tag + " ") for x in proof):
                proof.append(tag + (" (compiled here)" if p.get("compiled") else ""))
        if e.get("pending_pr"):
            proof.append(f"busycoq PR {e['pending_pr']['pr']} (open)")
        if m in stack:
            proof.append(stack[m]["where"])
        if s and s.get("decision_level") in ("trusted", "native", "kernel", "coq"):
            proof.append(f"this repository ({s['decision_level']})")
        rows.append(dict(
            machine=m,
            id=ids.get(m),
            verdict=verdict,
            method=method,
            method_conf=conf,
            method_note=note,
            behaviour=(e.get("tracker") or {}).get("class"),
            on_608=m in ids,
            on_515=m in on515,
            stack_reduced=m in stack or "dm_stack" in e,
            equivalence_used=bool(s and any("Eqv" in str(x) for x in [e.get("merged"), e.get("prs")])),
            proof=proof,
            folder=folder,
            summary=strip((s or {}).get("summary") or (s or {}).get("family"))[:400] or None,
        ))
    if missing:
        sys.exit("no method label for: " + " ".join(missing))

    counts = {}
    for r in rows:
        counts.setdefault(r["method"], {"halts": 0, "nonhalting": 0})[r["verdict"]] += 1
    out = dict(
        _about="Positive-control benchmark: BB(6) holdouts that are decided, grouped by the kind of argument that "
               "decided them. Built by holdouts/benchmark/build.py; see holdouts/benchmark/README.md.",
        methods=METHODS,
        counts=dict(sorted(counts.items())),
        total=len(rows),
        machines=rows,
    )
    with open(os.path.join(HERE, "decided.json"), "w") as f:
        json.dump(out, f, indent=1, ensure_ascii=False)
        f.write("\n")
    print(f"{len(rows)} machines;", ", ".join(f"{k}: {v['halts']}H/{v['nonhalting']}N" for k, v in sorted(counts.items())))


if __name__ == "__main__":
    main()
