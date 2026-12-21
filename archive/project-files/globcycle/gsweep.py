"""longrun job: GlobSim (globcycle.py) over a list of machines, 4 workers; results in $LR_CKPT/state (pickle)."""
import json, math, os, signal, sys, time
from multiprocessing import Pool
import longrun
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

def work(task):
    m, ka, secs, sample = task
    sys.set_int_max_str_digits(0)
    import globcycle
    def alarm(*a):
        raise TimeoutError()
    signal.signal(signal.SIGALRM, alarm)
    signal.alarm(int(secs * 3 + 60))
    k, b, w = ka.partition("b")
    back = (int(w) if w else 1) if b else 0
    t0 = time.time()
    out = {"m": m, "K": ka, "sample": sample, "task": list(task)}
    try:
        s = globcycle.GlobSim(m, int(k), back=back, sample=sample)
        s.grun(10 ** 18, deadline=t0 + secs)
        out.update(macro=s.nmacro, log10=round(math.log10(max(s.steps, 1)), 2), gtries=s.gtries,
                   verdict="HALT" if s.halted else (s.nonhalt or s.overflow or "open"))
        if s.gproved is not None:
            out["rule"] = repr(s.gproved[:8])
            out["where"] = s.gwhere
            out["verified"] = globcycle.verify_hit(s)
    except TimeoutError:
        out["verdict"] = "timeout"
    except Exception as e:
        out["verdict"] = "error: %r" % (e,)
    signal.alarm(0)
    out["secs"] = round(time.time() - t0, 1)
    return out

if __name__ == "__main__":
    if "--verify" in sys.argv:
        st = longrun.load(default={"done": {}})
        print("ok", len(st["done"])); sys.exit(0)
    tasks = [tuple(json.loads(l)) for l in open(os.path.join(HERE, "tasks.jsonl"))]
    st = longrun.load(default={"done": {}})
    todo = [t for t in tasks if json.dumps(t) not in st["done"]]
    last = time.time()
    with Pool(4) as pool:
        it = pool.imap_unordered(work, todo)
        for r in it:
            key = json.dumps(r["task"])
            st["done"][key] = r
            if time.time() - last > 120:
                hits = sum(1 for v in st["done"].values() if "global" in str(v.get("verdict")))
                longrun.save(st, progress="%d/%d done, %d global cycles" % (len(st["done"]), len(tasks), hits))
                last = time.time()
    hits = sum(1 for v in st["done"].values() if "global" in str(v.get("verdict")))
    longrun.save(st, progress="%d/%d done, %d global cycles" % (len(st["done"]), len(tasks), hits))
    with open(os.path.join(os.environ.get("LR_CKPT", "."), "results.json.tmp"), "w") as f:
        json.dump(st["done"], f, indent=0)
    os.replace(os.path.join(os.environ.get("LR_CKPT", "."), "results.json.tmp"), os.path.join(os.environ.get("LR_CKPT", "."), "results.json"))
