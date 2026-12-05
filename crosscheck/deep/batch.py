"""Run compare.py on a work list, as a longrun job (checkpoint: the results so far).

usage: python3 batch.py WORKLIST [--rsim-seconds S] [--direct-max N] [--engine-seconds S]
WORKLIST lines: "accel MACHINE RUN [rsim=S] [engine=S]" or "reg MACHINE [rsim=S] [engine=S]".  Results: $LR_CKPT/results.json (also printed).
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.getcwd())
import compare  # noqa: E402

try:
    import longrun
except ImportError:
    longrun = None


def main(argv):
    sys.set_int_max_str_digits(0)
    items = [l.split() for l in open(argv[0]) if l.strip() and not l.startswith("#")]
    opt = {argv[i]: argv[i + 1] for i in range(1, len(argv) - 1) if argv[i].startswith("--")}
    st = longrun.load(default={"done": {}}) if longrun else {"done": {}}
    for it in items:
        key = " ".join(it)
        if key in st["done"]:
            continue
        o = dict(opt)
        for x in it[2:]:
            if "=" in x:                          # per-item limits, e.g. rsim=600 engine=600
                k, v = x.split("=", 1)
                o["--%s-seconds" % k] = v
        if it[0] == "reg":
            o["--reg"] = "1"
        else:
            o["--run"] = it[2]
        t0 = time.time()
        try:
            res = compare.compare(it[1], o)
        except Exception as e:
            res = {"machine": it[1], "error": repr(e)[:500]}
        res["wall_s"] = round(time.time() - t0)
        st["done"][key] = res
        print(json.dumps(res), flush=True)
        if longrun:
            longrun.atomic_write("results.json", json.dumps(st["done"], indent=0).encode())
            longrun.save(st, progress="%d/%d items" % (len(st["done"]), len(items)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
