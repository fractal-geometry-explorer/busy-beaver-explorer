"""Restartable queue of piecewise.search tasks, for the longrun tool (notes/long-runs.md).

Each task is one (machine, depth, modulus) search. Finished tasks are kept in $LR_CKPT/state.json (replaced
atomically), so a relaunch only redoes the tasks that were still running. A task that was started in four
chunks without finishing is recorded as "did not finish" and not tried again.

  python3 -u -m budgetlp.batch.longsearch [--time-limit 2400] [-j 3]
"""
import argparse
import json
import multiprocessing as mp
import os
import time

A = "1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD"
B = "1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE"
C = "1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE"
# (machine, depth, modulus); depth 0 = one potential per shape, 1 = one piece per rule, 2 = per pair of rules
TASKS = ([(A, 0, n) for n in (4, 6, 8, 12)] + [(B, 0, n) for n in (3, 4)] + [(C, 0, n) for n in (2, 3)] +
         [(A, 1, n) for n in (2, 3, 4)] + [(B, 1, 2), (A, 2, 1), (C, 1, 1), (B, 0, 6), (C, 0, 4), (A, 2, 2)])


def key(t):
    return "%s|d%d|N%d" % t


def one(args):
    t, T = args
    from .piecewise import search
    from .specs import SPECS
    spec = [s for s in SPECS if s["m"] == t[0] and s["entry"] == "next"][0]
    t0 = time.time()
    try:
        r = search(spec, t[1], [t[2]], T, log=lambda *x: None)
        e = r["tries"][0]
        e.update(pieces=r["pieces"], transitions=r["rules"], init_step=r["init_step"])
    except Exception as ex:  # noqa: BLE001
        e = {"result": "error: %r" % (ex,)}
    e["task_seconds"] = round(time.time() - t0, 1)
    return key(t), e


def save(ck, st):
    p = os.path.join(ck, "state.json")
    with open(p + ".tmp", "w") as f:
        json.dump(st, f, indent=1)
        f.flush()
        os.fsync(f.fileno())
    os.replace(p + ".tmp", p)
    done = sum(1 for k in st["done"])
    hits = [k for k, e in st["done"].items() if e.get("result") in ("budget", "conjunction")]
    q = os.path.join(ck, "PROGRESS")
    open(q + ".tmp", "w").write("%d of %d tasks done, %d potentials found\n" % (done, len(TASKS), len(hits)))
    os.replace(q + ".tmp", q)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--time-limit", type=float, default=2400)
    ap.add_argument("-j", type=int, default=3)
    a = ap.parse_args()
    ck = os.environ.get("LR_CKPT", "longsearch-ckpt")
    os.makedirs(ck, exist_ok=True)
    p = os.path.join(ck, "state.json")
    st = json.load(open(p)) if os.path.exists(p) else {"done": {}, "started": {}}
    todo = []
    for t in TASKS:
        k = key(t)
        if k in st["done"]:
            continue
        if st["started"].get(k, 0) >= 4:
            st["done"][k] = {"result": "did not finish within four chunks"}
            continue
        todo.append(t)
    save(ck, st)
    with mp.Pool(a.j, maxtasksperchild=1) as pool:
        its = []
        for t in todo:
            its.append(pool.apply_async(one, ((t, a.time_limit),)))
        # mark a task as started when a worker could have picked it up: conservatively, the first j now
        pending = list(zip(todo, its))
        running = set()
        while pending:
            for t, _ in pending[:a.j]:
                if key(t) not in running:
                    running.add(key(t))
                    st["started"][key(t)] = st["started"].get(key(t), 0) + 1
                    save(ck, st)
            for t, it in list(pending):
                if it.ready():
                    k, e = it.get()
                    st["done"][k] = e
                    pending.remove((t, it))
                    save(ck, st)
                    print(k, e.get("result"), e.get("task_seconds"), flush=True)
            time.sleep(5)
    save(ck, st)


if __name__ == "__main__":
    main()
