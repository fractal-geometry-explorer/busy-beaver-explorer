"""Extend a finished deep.py orbit (3e8 phases) to TARGET phases, keeping only M mod 3^(TARGET - phase).

The residues of the next n phases depend only on M mod 3^n (Adic.lean orbG_shift), so phases up to TARGET need
only M_k mod 3^(TARGET-k).  Exact division keeps this: ((8^n M + C)/3^n) mod 3^(R-n) is determined by M mod 3^R.
The stored number shrinks once 3^(TARGET-k) is smaller than M_k, which caps the state (peak ~1.5 bits x remaining).
The cost: the run cannot be continued past TARGET without recomputing.

usage: python3 deep2.py ORBIT SEED_DIR TARGET [BLOCK]
SEED_DIR: a deep.py checkpoint folder (meta.json, M.bin), read-only.  Stops at halt / fail entries like deep.py.
"""
import os, sys, json, time, hashlib
import gmpy2
from gmpy2 import mpz
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import deep
from deep import compose, Stop, STATS, save


def main():
    orbit, seed, K = sys.argv[1], sys.argv[2], int(float(sys.argv[3]))
    block = int(float(sys.argv[4])) if len(sys.argv) > 4 else int(5e7)
    ck = os.environ.get("LR_CKPT", os.path.join(HERE, "ck2_" + orbit))
    os.makedirs(ck, exist_ok=True)
    deadline = float(os.environ.get("LR_DEADLINE", "inf"))
    src = ck if os.path.exists(os.path.join(ck, "meta.json")) else seed  # longrun: seed is gen 0 (--seed-ckpt)
    meta = json.load(open(os.path.join(src, "meta.json")))
    M = gmpy2.from_binary(open(os.path.join(src, "M.bin"), "rb").read())
    assert hashlib.sha256(gmpy2.to_binary(M)).hexdigest()[:16] == meta["M_sha"]
    assert meta["orbit"] == orbit
    STATS.update(meta["stats"])
    if "stop" in meta or (meta.get("done") and meta.get("target") == K):
        print("finished", meta.get("phase"), meta.get("stop"));
        return 0
    state = {"M": M, "T": tuple(meta["T"]), "phase": meta["phase"], "orbit": orbit, "target": K,
             "mod3": "M is M_phase mod 3^(target-phase)"}
    while state["phase"] < K:
        n = min(block, K - state["phase"])
        t0 = time.time()
        R = K - state["phase"]
        try:
            C, T2 = compose(state["M"] % (mpz(3) ** n), state["T"], n, state["phase"])
        except Stop as s:
            state["stop"] = [str(x) for x in s.args[0]]
            state["done"] = True
            save(ck, state)
            print("STOP", s.args[0], flush=True)
            return 0
        Mx = mpz(8) ** n * state["M"] + C
        p = mpz(3) ** n
        assert Mx % p == 0
        Mx //= p
        Mx %= mpz(3) ** (R - n)
        state["M"], state["T"], state["phase"] = Mx, T2, state["phase"] + n
        save(ck, state)
        print(f"phase {state['phase']} bits {Mx.bit_length()} tail {state['T']} "
              f"local_uses {STATS['local_uses']} keys {STATS['keys']} ({time.time() - t0:.1f}s)", flush=True)
        if time.time() > deadline - 900:
            return 10
    state["done"] = True
    save(ck, state)
    return 0


if __name__ == "__main__":
    sys.exit(main())
