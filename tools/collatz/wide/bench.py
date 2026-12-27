"""Compile a random program of controlled adjacent swaps and check it end to end.

    python3 bench.py --slots 64 --swaps 8 --spacing 12 --checks 8

Prints one JSON line: the cost of each swap in Collatz steps (= advice bits), the
total seed length, and how many runs of the real map were checked.
"""

import argparse
import json
import random
import sys
import time

from wide import Compiler, check_run


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--slots", type=int, required=True)
    ap.add_argument("--swaps", type=int, default=8)
    ap.add_argument("--spacing", type=int, default=12)
    ap.add_argument("--chunk", type=int, default=14)
    ap.add_argument("--checks", type=int, default=8)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--depth", type=int, default=1)
    ap.add_argument("--verbose", action="store_true")
    args = ap.parse_args(argv)

    rng = random.Random(args.seed)
    comp = Compiler(w=args.slots, S=args.spacing, kst=args.chunk, seed=args.seed, depth=args.depth)
    prog = [rng.randrange(args.slots - 1) for _ in range(args.swaps)]
    t0 = time.time()
    for i in prog:
        comp.controlled_swap(i)
        if args.verbose:
            print(comp.stats[-1], "K", comp.K, file=sys.stderr, flush=True)
    K_body = comp.K
    comp.finish()
    t1 = time.time()
    for _ in range(args.checks):
        bits = [rng.randrange(2) for _ in range(comp.nbits)]
        check_run(comp, bits, rng.randrange(args.slots))
    t2 = time.time()
    per = [st["total"] for st in comp.stats]
    phases = {k: sum(st[k] for st in comp.stats) / len(comp.stats)
              for k in ("local_merge", "approach", "lemma2", "switch_launch", "merge")}
    out = dict(
        slots=args.slots, spacing=args.spacing, chunk=args.chunk, swaps=args.swaps,
        depth=args.depth, seed_bits=comp.K + 6, final_merge=comp.K - K_body, steps_per_swap=sum(per) / len(per), max_swap=max(per),
        phase_means=phases, retries=sum(st["retries"] for st in comp.stats),
        checks=args.checks, compile_s=round(t1 - t0, 1), check_s=round(t2 - t1, 1),
        max_offset_bits=max(r.n.bit_length() for r in comp.all_recs()),
    )
    print(json.dumps(out), flush=True)


if __name__ == "__main__":
    main()
