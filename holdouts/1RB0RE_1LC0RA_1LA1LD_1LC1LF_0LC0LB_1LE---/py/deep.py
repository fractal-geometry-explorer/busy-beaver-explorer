"""Deep run of the total phase map phiG (lean/MapG.lean) of 1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE--- and its
three same-table twins, by divide and conquer on the low base-3 digits of M.

Each phase is M -> (8M + c)/3 with c and the next tail depending only on (M mod 3, tail) (phiG is affine in the
wall).  The table entry for a key is phiG at a small M of that residue, checked against the plain machine.  The
residues of the first n phases depend only on M mod 3^n, so n phases compose to M -> (8^n M + C)/3^n, computed on
the low digits recursively; the full number is touched once per block.

usage: python3 deep.py ORBIT PHASES [BLOCK]     (longrun: checkpoints in $LR_CKPT)
"""
import os, sys, json, time, hashlib
import gmpy2
from gmpy2 import mpz
sys.setrecursionlimit(10000)
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from phig import phiG, nextps, norm
from phimap import phi as phi_old

ORBITS = {"103424": (9, ()), "17454": (11, (6,)), "58362": (15, ()), "104936": (5, ())}
TABLE = {}
STATS = {"keys": 0, "local_keys": [], "local_uses": 0, "first_local": None, "max_tail_cells": 0, "max_blocks": 0}


class Stop(Exception):
    pass


def entry(r, T):
    key = (r, T)
    e = TABLE.get(key)
    if e is None:
        base = 3 * (12 + 3 * sum(T) + 3 * len(T)) + r
        g = phiG(base, T)
        x = nextps(base, T)
        if g[0] == "halt":
            assert x[0] == "halt", (key, g, x)
            e = ("halt",)
        elif g[0] == "ps":
            assert x[0] != "halt" and norm(g[1], g[2]) == norm(*x[:2]), (key, g, x)
            M2, T2 = norm(g[1], g[2])
            e = (3 * M2 - 8 * base, T2, phi_old(base, T) is None)
            if e[2]:
                STATS["local_keys"].append([r, list(T)])
        else:
            e = ("fail", g)
        TABLE[key] = e
        STATS["keys"] += 1
    return e


def compose(Ml, T, n, idx):
    """M_n = (8^n M + C)/3^n for every M = Ml mod 3^n; returns (C, T_n).  idx: phase index of the first step."""
    if n <= 48:
        C = mpz(0)
        p3 = mpz(1)
        M = Ml
        for i in range(n):
            r = int(M % 3)
            e = entry(r, T)
            if e[0] in ("halt", "fail"):
                raise Stop((e[0], idx + i, r, T, e))
            c, T2, loc = e
            if loc:
                STATS["local_uses"] += 1
                if STATS["first_local"] is None:
                    STATS["first_local"] = [idx + i, r, list(T)]
            C = 8 * C + c * p3
            p3 *= 3
            M = (8 * M + c) // 3
            T = T2
            cells = sum(T) + len(T)
            if cells > STATS["max_tail_cells"]:
                STATS["max_tail_cells"] = cells
                STATS["max_tail"] = [idx + i + 1, list(T)]
            if len(T) > STATS["max_blocks"]:
                STATS["max_blocks"] = len(T)
        return C, T
    h = n // 2
    C1, T1 = compose(Ml % (mpz(3) ** h), T, h, idx)
    p3h = mpz(3) ** h
    Mh = (mpz(8) ** h * Ml + C1)
    assert Mh % p3h == 0
    Mh //= p3h
    C2, T2 = compose(Mh % (mpz(3) ** (n - h)), T1, n - h, idx + h)
    return mpz(8) ** (n - h) * C1 + p3h * C2, T2


def save(ck, state):
    tmp = os.path.join(ck, "state.bin.tmp")
    with open(tmp, "wb") as f:
        f.write(gmpy2.to_binary(state["M"]))
    os.replace(tmp, os.path.join(ck, "M.bin"))
    meta = {k: v for k, v in state.items() if k != "M"}
    meta["stats"] = STATS
    meta["M_bits"] = int(state["M"].bit_length())
    meta["M_sha"] = hashlib.sha256(gmpy2.to_binary(state["M"])).hexdigest()[:16]
    tmp = os.path.join(ck, "meta.json.tmp")
    with open(tmp, "w") as f:
        json.dump(meta, f)
    os.replace(tmp, os.path.join(ck, "meta.json"))
    tmp = os.path.join(ck, "PROGRESS.tmp")
    with open(tmp, "w") as f:
        f.write(f"phase {state['phase']} bits {meta['M_bits']} tail {state['T']} local_uses {STATS['local_uses']}\n")
    os.replace(tmp, os.path.join(ck, "PROGRESS"))
    tmp = os.path.join(ck, "COMMIT.tmp")
    with open(tmp, "w") as f:
        f.write(str(state["phase"]))
    os.replace(tmp, os.path.join(ck, "COMMIT"))


def main():
    orbit, total = sys.argv[1], int(float(sys.argv[2]))
    block = int(float(sys.argv[3])) if len(sys.argv) > 3 else 1 << 20
    ck = os.environ.get("LR_CKPT", os.path.join(HERE, "ck_" + orbit))
    os.makedirs(ck, exist_ok=True)
    deadline = float(os.environ.get("LR_DEADLINE", "inf"))
    mp = os.path.join(ck, "meta.json")
    if os.path.exists(mp):
        meta = json.load(open(mp))
        M = gmpy2.from_binary(open(os.path.join(ck, "M.bin"), "rb").read())
        assert hashlib.sha256(gmpy2.to_binary(M)).hexdigest()[:16] == meta["M_sha"]
        state = {"M": M, "T": tuple(meta["T"]), "phase": meta["phase"], "orbit": orbit}
        STATS.update(meta["stats"])
        if meta.get("done"):
            return 0
    else:
        M0, T0 = ORBITS[orbit]
        state = {"M": mpz(M0), "T": T0, "phase": 0, "orbit": orbit}
    while state["phase"] < total:
        n = min(block, total - state["phase"])
        t0 = time.time()
        try:
            C, T2 = compose(state["M"] % (mpz(3) ** n), state["T"], n, state["phase"])
        except Stop as s:
            state["stop"] = [str(x) for x in s.args[0]]
            state["done"] = True
            save(ck, state)
            print("STOP", s.args[0])
            return 0
        M = mpz(8) ** n * state["M"] + C
        p = mpz(3) ** n
        assert M % p == 0
        state["M"], state["T"], state["phase"] = M // p, T2, state["phase"] + n
        save(ck, state)
        print(f"phase {state['phase']} bits {state['M'].bit_length()} tail {state['T']} "
              f"local_uses {STATS['local_uses']} keys {STATS['keys']} ({time.time() - t0:.1f}s)", flush=True)
        if time.time() > deadline - 600:
            return 10
    state["done"] = True
    save(ck, state)
    return 0


if __name__ == "__main__":
    sys.exit(main())
