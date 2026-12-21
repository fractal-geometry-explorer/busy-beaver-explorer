"""Quick checks for the wide compiler: python3 test_wide.py (about 20 s)."""

import itertools
import random

import ord_demo
import wide
from wide import Compiler, F, check_run, pack, seed_from_y


def test_switch_table():
    for x, y in ((74, 17), (75, 16), (76, 17)):
        n, e, u = wide.run_steps(x, 0, 7)
        assert (n, e, u) == (y, 0, 3)


def test_prefix():
    for b, c in wide.PREFIX:
        for q in range(50):
            assert wide.T_steps(64 * q + b, 6) == 9 * q + c


def test_exhaustive_small():
    """4 labels, 5 swaps: every control setting, F(x) says whether the token ends at label 0."""
    rng = random.Random(2)
    comp = Compiler(w=4, S=10, seed=2)
    prog = [rng.randrange(3) for _ in range(5)]
    for i in prog:
        comp.controlled_swap(i)
    comp.readout(0, [1, 2, 3])
    for bits in itertools.product((0, 1), repeat=len(prog)):
        tok = 0
        for i, b in zip(prog, bits):
            if b and tok in (i, i + 1):
                tok = 2 * i + 1 - tok
        _, y, K = pack(comp, list(bits))
        x = seed_from_y(y, K)
        assert x.bit_length() == K + 6
        assert F(x) == (tok == 0)


def test_trajectory_16():
    """16 labels: the real trajectory passes through the token's record at every instruction."""
    rng = random.Random(3)
    comp = Compiler(w=16, S=10, seed=3)
    for _ in range(6):
        comp.controlled_swap(rng.randrange(15))
    for _ in range(6):
        bits = [rng.randrange(2) for _ in range(comp.nbits)]
        assert check_run(comp, bits, rng.randrange(16)) == 6


def test_transpositions_16():
    """Walk mode: transpositions of non-adjacent labels, one merge each."""
    rng = random.Random(5)
    comp = Compiler(w=16, S=8, seed=5)
    pairs = []
    for _ in range(5):
        i = rng.randrange(14)
        j = rng.randrange(i + 1, min(16, i + 6))
        comp.controlled_transposition(i, j)
        pairs.append((i, j))
    for _ in range(6):
        bits = [rng.randrange(2) for _ in range(comp.nbits)]
        assert check_run(comp, bits, rng.randrange(16)) == 5


def test_tamper_detected():
    """Flipping a control bit while the token is in the active pair must be caught."""
    comp = Compiler(w=6, S=10, seed=4)
    comp.controlled_swap(2)
    comp.controlled_swap(3)
    real_pack = wide.pack

    def bad_pack(c, bits, start_label=0, keep=()):
        return real_pack(c, [1 - b for b in bits], start_label, keep)

    wide.pack = bad_pack
    try:
        check_run(comp, [1, 1], start_label=2)
    except AssertionError:
        pass
    else:
        raise AssertionError("tampering went unnoticed")
    finally:
        wide.pack = real_pack


def test_ord_n2():
    res = ord_demo.main(["--n", "2", "--spacing", "8"])
    assert res["correct"] == res["instances"] == 8


if __name__ == "__main__":
    for name, fn in list(globals().items()):
        if name.startswith("test_"):
            fn()
            print("ok", name)
