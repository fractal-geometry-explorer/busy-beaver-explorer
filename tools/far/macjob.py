#!/usr/bin/env python3
"""macsweep as a longrun job (notes/long-runs.md): one shard of a machine list, resumable from $LR_CKPT.

    python3 macjob.py LIST SHARD NSHARDS [--vocab-dir NAME=DIR ...] [--vocab-json FILE] [--warm N] [--steps 1e8]
                      [--force] [--timeout 8]

Every --vocab-dir gives one token alphabet per machine (the `vocab` of DIR/MACHINE.json), and --vocab-json a file
{alphabet name: {machine: [words]}}; with neither, the vocabulary
is picked by ruledraft from a run of --steps steps (alphabet name "picked"). Results: $LR_CKPT/state.pkl and, at the
end, results.json (machine -> alphabet name -> macsweep result).
"""
import argparse, json, os, sys, time
os.environ.setdefault("RULEDRAFT", os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault("MACBIN", os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault("EVSNAP", os.path.join(os.path.dirname(os.path.abspath(__file__)), "evsnap_bin"))
import longrun
import macsweep as S

ap = argparse.ArgumentParser()
ap.add_argument("list"); ap.add_argument("shard", type=int); ap.add_argument("nshards", type=int)
ap.add_argument("--vocab-dir", action="append", default=[]); ap.add_argument("--vocab-json"); ap.add_argument("--steps", type=float, default=1e8)
ap.add_argument("--force", action="store_true"); ap.add_argument("--timeout", type=float, default=8)
ap.add_argument("--warm", type=float, action="append", default=[], help="also run with a warm start after this many steps (repeatable)")
a = ap.parse_args()
S.build()
VOC = {}                                   # alphabet name -> machine -> words
if a.vocab_json:
    VOC = json.load(open(a.vocab_json))
for nd in a.vocab_dir:
    name, d = nd.split("=", 1)
    VOC[name] = {os.path.basename(f)[:-5]: list((json.load(open(f)).get("vocab") or {}).values())
                 for f in __import__("glob").glob(os.path.join(d, "*.json"))}
ms = [l.split()[0] for l in open(a.list) if l.strip() and not l.startswith("#")]
ms = [m for i, m in enumerate(ms) if i % a.nshards == a.shard]
st = longrun.load(default={"res": {}})
last = time.time()
for i, m in enumerate(ms):
    if m in st["res"]:
        continue
    r = {}
    if VOC:
        for name, tab in VOC.items():
            if m not in tab:
                continue
            vocab = tab[m]
            r[name] = S.one(m, vocab, False, a.timeout)
            for w in a.warm:
                r["%s@warm%g" % (name, w)] = S.one(m, vocab, False, a.timeout, w)
    else:
        vocab = S.pick_vocab(m, a.steps)
        halted = vocab is None
        if halted and a.force:
            vocab = ["1", "10", "110", "100"]
        r["picked"] = S.one(m, vocab, False, a.timeout) if vocab is not None else {"machine": m, "halted": True}
        if not halted:                      # a warm start makes no sense on a run that halts inside the warm-up
            for w in a.warm:
                r["picked@warm%g" % w] = S.one(m, vocab, False, a.timeout, w)
    st["res"][m] = r
    if time.time() - last > 90 or i == len(ms) - 1:
        hits = sum(1 for x in st["res"].values() for y in x.values() if y.get("far") or y.get("repwl"))
        longrun.save(st, progress="%d/%d machines, %d closures" % (len(st["res"]), len(ms), hits))
        last = time.time()
hits = sum(1 for x in st["res"].values() for y in x.values() if y.get("far") or y.get("repwl"))
longrun.atomic_write("results.json", json.dumps(st["res"], indent=1).encode())
longrun.save(st, progress="done %d/%d machines, %d closures" % (len(st["res"]), len(ms), hits))
