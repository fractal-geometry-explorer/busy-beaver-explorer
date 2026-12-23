#!/usr/bin/env python3
"""Validation of the few-slot tooling against the draft's own constants and against exact arithmetic.

  python3 test_fewslot.py        (about a minute)
"""
import random
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from ladder import (APPENDIX_B, Encoding, compose, partial, perm_mul, prefix_ok, realized, run, run_program,
                    switch_ok)
from groups import cycle_type, differences, group_order, inv, mul
from search import build_scan, run_scan, window_for


def test_appendix_b():
    e = Encoding.standard(12)
    for name, (k, s, C, g) in APPENDIX_B.items():
        assert realized(e, k, s, C) == g, name
        w = window_for(e, k, s)
        assert w[0] <= C <= w[1]
    A, B = APPENDIX_B["A"][3], APPENDIX_B["B"][3]
    AB = perm_mul(A, B)
    p = list(range(12))
    for _ in range(21):
        p = perm_mul(p, AB)
    assert sorted(cycle_type(AB)) == [2, 3, 7]
    assert [i for i in range(12) if p[i] != i] == [10, 11]
    try:
        assert group_order([A, B], 12) == 479001600
    except ImportError:
        print("  (sympy missing: S12 order check skipped)")


def test_compose_and_programs():
    e = Encoding.standard(12)
    rng = random.Random(1)
    for _ in range(60):
        word = [rng.choice("AB") for _ in range(rng.randint(1, 10))]
        blocks = [APPENDIX_B[c][:3] for c in word]
        p = list(range(12))
        for c in word:
            p = perm_mul(p, APPENDIX_B[c][3])
        assert realized(e, *compose(blocks)) == p
        st = rng.randrange(12)
        assert run_program(e, blocks, st) == p[st]


def test_switch_and_prefix():
    assert switch_ok(74, 7)
    assert [run(x, 7)[:2] for x in (74, 75, 76)] == [(17, 3), (16, 3), (17, 3)]
    assert all(prefix_ok(q) for q in range(1, 3000))
    # the seven-step switch is the shortest with equal odd counts on all three inputs
    for k in range(1, 7):
        for x in range(1 << k):
            if switch_ok(x, k):
                assert len({run(x + d, k)[1] for d in range(3)}) > 1


def test_window_complete_small():
    for n, c in [(3, 1), (3, 2), (4, 1)]:
        e = Encoding.standard(n, c)
        for k in range(1, 9):
            for s in range(k + 1):
                w = window_for(e, k, s)
                for C in range(-4 * 3 ** k, 4 * 3 ** k + 1):
                    if realized(e, k, s, C) is not None:
                        assert w and w[0] <= C <= w[1], (n, c, k, s, C)


def test_scan_matches_exact():
    build_scan()
    rng = random.Random(7)
    encs = [Encoding.standard(5), Encoding.standard(5, 2), Encoding.standard(4, -3),
            Encoding((1, 2, 5, 1, 7), (0, 1, 2, 3, 4)), Encoding((1, 1, 1, 1, 1), (0, 2, 3, 5, 6))]
    checked = nhits = 0
    for enc in encs:
        for _ in range(6):
            k = rng.randint(6, 40)
            s = rng.randint(max(0, k // 2 - 4), min(k, k // 2 + 4))
            lo = rng.randint(-3000, 1000)
            hi = lo + 3000
            hits, hist, count = run_scan(enc, k, s, lo, hi)
            assert count == hi - lo + 1
            exact = {}
            pre = [0] * (enc.n + 1)
            for C in range(lo, hi + 1):
                g = realized(enc, k, s, C)
                if g is not None:
                    exact[C] = g
                # prefix of valid, distinct slots (as scan.c counts it)
                par = partial(enc, k, s, C)
                used, m = set(), 0
                for d in par:
                    if d is None or d in used:
                        break
                    used.add(d)
                    m += 1
                pre[m] += 1
            assert dict(hits) == exact, (enc, k, s, lo)
            nhits += len(hits)
            assert hist == pre, (enc, k, s, lo, hist, pre)
            checked += count
    print(f"  scan.c agrees with exact arithmetic on {checked} (encoding, k, s, C) cases, {nhits} of them hits")
    assert nhits > 0


def test_scan_complete_windows():
    """Complete windows at small k: scan.c finds exactly the blocks that exact arithmetic finds."""
    build_scan()
    total = 0
    for enc in [Encoding.standard(4), Encoding.standard(4, 2), Encoding.standard(5), Encoding((1, 2, 1, 4), (0, 1, 2, 3))]:
        for k in range(4, 13):
            for s in range(k + 1):
                w = window_for(enc, k, s)
                if w is None or w[1] - w[0] > 200000:
                    continue
                hits, _, _ = run_scan(enc, k, s, w[0], w[1])
                exact = {C: g for C in range(w[0], w[1] + 1) if (g := realized(enc, k, s, C)) is not None}
                assert dict(hits) == exact, (enc, k, s)
                total += len(exact)
    print(f"  {total} blocks found identically by scan.c and by exact search")
    assert total > 10


def test_two_forms():
    """Blocks between two slot forms: the window bound (brute force) and scan.c (complete windows) against exact
    arithmetic."""
    build_scan()
    pairs = [(Encoding.standard(4), Encoding.standard(4, 2)), (Encoding.standard(4, 2), Encoding.standard(4)),
             (Encoding.standard(3), Encoding((1, 1, 1), (0, 2, 4))), (Encoding((1, 1, 1), (0, 2, 4)), Encoding.standard(3, 5))]
    total = 0
    for e, t in pairs:
        for k in range(3, 10):
            for s in range(k + 1):
                w = window_for(e, k, s, t)
                for C in range(-4 * 3 ** k // 9, 4 * 3 ** k // 9 + 1):
                    if realized(e, k, s, C, t) is not None:
                        assert w and w[0] <= C <= w[1], (e, t, k, s, C)
                if w and w[1] - w[0] < 200000:
                    hits, _, _ = run_scan(e, k, s, w[0], w[1], t)
                    exact = {C: g for C in range(w[0], w[1] + 1) if (g := realized(e, k, s, C, t)) is not None}
                    assert dict(hits) == exact, (e, t, k, s)
                    total += len(exact)
    assert total > 0
    print(f"  two-form blocks: {total} found identically")


def test_dp_compiler():
    """The exact compiler over frames (and forms) is never worse than greedy, and its seeds run correctly."""
    from itertools import permutations
    from compile import compile_dp, compile_program, evaluate_source, load_forms, load_library
    from groups import cycle_type
    path = HERE / "results" / "w5_c1_lib.jsonl"
    libs = load_forms([path])
    enc, lib = load_library([path])
    rng = random.Random(2)
    P = list(permutations(range(5)))
    fives = [p for p in P if cycle_type(p) == (5,)]
    for _ in range(3):
        prog = []
        for _ in range(8):
            a = rng.choice(P)
            prog.append((rng.randrange(4), a, mul(a, rng.choice(fives))))
        greedy = sum(c[1][0] for c in compile_program(prog, lib, 5)[0])
        chunks, pi, form, cost = compile_dp(prog, libs, 5, enc)
        assert cost <= greedy and cost == sum(c[1][0] for c in chunks)
        for _ in range(4):
            bits = [rng.randint(0, 1) for _ in range(4)]
            blocks = [c1 if bits[v] else c0 for v, c0, c1, _, _ in chunks]
            L0 = rng.randrange(5)
            assert run_program(enc, blocks, L0) == pi[evaluate_source(prog, bits, 5)[L0]]


def test_swaps_8_slots():
    """Controlled adjacent swaps on 8 slots compile with the exact compiler and run correctly (PLAN.md section 8)."""
    from compile import compile_dp, evaluate_source, load_forms
    from groups import ident
    n = 8
    libs = load_forms([HERE / "results" / "w8_c1_lib.jsonl"])
    enc = Encoding.standard(n)
    rng = random.Random(4)
    prog = []
    for _ in range(8):
        i = rng.randrange(n - 1)
        b = list(range(n))
        b[i], b[i + 1] = b[i + 1], b[i]
        prog.append((rng.randrange(4), ident(n), tuple(b)))
    chunks, pi, form, cost = compile_dp(prog, libs, n, enc)
    for _ in range(6):
        bits = [rng.randint(0, 1) for _ in range(4)]
        blocks = [c1 if bits[v] else c0 for v, c0, c1, _, _ in chunks]
        L0 = rng.randrange(n)
        assert run_program(enc, blocks, L0) == pi[evaluate_source(prog, bits, n)[L0]]
    print(f"  8 slots: {cost / len(prog):.1f} steps per controlled adjacent swap")


def test_controlled_program_end_to_end():
    """Two blocks with equal (k, s) packed under input bits, run from one integer seed, read out by odd count."""
    e = Encoding.standard(12)
    A = APPENDIX_B["A"]
    # identity at (54, 28)? use A^2 vs A^2-shaped words instead: pair (AB, BA) both have k = 116, s = 61
    AB = compose([APPENDIX_B["A"][:3], APPENDIX_B["B"][:3]])
    BA = compose([APPENDIX_B["B"][:3], APPENDIX_B["A"][:3]])
    assert AB[:2] == BA[:2]
    gAB = realized(e, *AB)
    gBA = realized(e, *BA)
    rng = random.Random(3)
    for _ in range(30):
        bits = [rng.randint(0, 1) for _ in range(rng.randint(1, 6))]
        blocks = [AB if x else BA for x in bits]
        p = list(range(12))
        for x in bits:
            p = perm_mul(p, gAB if x else gBA)
        st = rng.randrange(12)
        assert run_program(e, blocks, st) == p[st]


def test_barrington_F_end_to_end():
    """AND of 4 bits as a 16-instruction Barrington program on the 5-slot pilot library, packed into one integer x
    with the readout chunk and the six-step prefix; F(x) = T^{bitlength(x)}(x) mod 2 is computed directly."""
    from compile import F, barrington_and, compile_program, load_library, seed_for_F
    enc, lib = load_library([HERE / "results" / "n5_c1_lib.jsonl"])
    target = (1, 2, 3, 4, 0)
    prog = barrington_and([0, 1, 2, 3], target)
    chunks, pi = compile_program(prog, lib, 5)
    yes, no = pi[target[0]], pi[0]
    for v in range(16):
        bits = [(v >> i) & 1 for i in range(4)]
        blocks = [c1 if bits[var] else c0 for var, c0, c1 in chunks]
        x = seed_for_F(enc, blocks, 0, yes, no)
        assert F(x) == int(all(bits)), bits
    print(f"  AND of 4 bits: {sum(c[1][0] for c in chunks)} program steps, seeds of {x.bit_length()} bits, "
          f"F(x) correct on all 16 inputs")


def test_widths_end_to_end():
    """Width 4: arbitrary permutation programs. Width 6: Barrington's AND of 4 bits on 5 of the 6 slots, F(x)
    computed directly. Both on the libraries of PLAN.md section 7."""
    from itertools import permutations
    from compile import (F, barrington_and, compile_program, evaluate_source, load_library, seed_for_F)
    rng = random.Random(1)
    enc, lib = load_library([HERE / "results" / "w4_c1_lib.jsonl"])
    P = list(permutations(range(4)))
    for _ in range(10):
        prog = [(rng.randrange(4), rng.choice(P), rng.choice(P)) for _ in range(10)]
        chunks, pi = compile_program(prog, lib, 4)
        for _ in range(4):
            bits = [rng.randint(0, 1) for _ in range(4)]
            blocks = [c1 if bits[v] else c0 for v, c0, c1 in chunks]
            L0 = rng.randrange(4)
            assert run_program(enc, blocks, L0) == pi[evaluate_source(prog, bits, 4)[L0]]
    enc, lib = load_library([HERE / "results" / "w6_c1_lib.jsonl"])
    target = (1, 2, 3, 4, 0)
    ext = lambda p: tuple(p) + (5,)
    prog = [(v, ext(a), ext(b)) for v, a, b in barrington_and([0, 1, 2, 3], target)]
    chunks, pi = compile_program(prog, lib, 6)
    for v in range(16):
        bits = [(v >> i) & 1 for i in range(4)]
        blocks = [c1 if bits[var] else c0 for var, c0, c1 in chunks]
        assert F(seed_for_F(enc, blocks, 0, pi[target[0]], pi[0])) == int(all(bits))


def test_frame_rule():
    """The compiler rule in groups.py: sigma1^{-1} o sigma0 = pi (beta^{-1} alpha) pi^{-1}, new frame sigma0 pi alpha^{-1}."""
    from itertools import permutations
    rng = random.Random(5)
    P = list(permutations(range(5)))
    for _ in range(200):
        alpha, beta, pi, s0 = (rng.choice(P) for _ in range(4))
        # maps composed right to left; mul(p, q) = q o p
        want = mul(mul(inv(pi), mul(alpha, inv(beta))), pi)  # pi o beta^{-1} o alpha o pi^{-1}
        s1 = mul(inv(want), s0)  # s1^{-1} o s0 = want  =>  s1 = s0 o want^{-1}
        assert mul(s0, inv(s1)) == want
        frame0 = mul(mul(inv(alpha), pi), s0)  # s0 o pi o alpha^{-1}
        frame1 = mul(mul(inv(beta), pi), s1)
        assert frame0 == frame1
        assert want in differences([s0, s1])


def test_residue_scan():
    """exact.py / rscan.c: complete block lists by residue agree with both exact enumerations (by residue in
    Python and by C over complete windows), and a fresh scan reproduces the stored 5-slot list up to k = 22."""
    import json
    import exact
    exact.cmd_selftest(None)
    enc = Encoding.standard(5)
    stored = {}
    for line in open(HERE / "results" / "exact" / "w5_c1.jsonl"):
        d = json.loads(line)
        if d["type"] == "hit" and d["k"] <= 22:
            stored[(d["k"], d["s"], tuple(d["g"]))] = (d["C"], d["count"])
    fresh = {}
    for k in range(1, 23):
        for rec in exact.records(enc, enc, False, k, exact.scan_k(enc, enc, k, jobs=2)):
            if rec["type"] == "hit":
                fresh[(k, rec["s"], tuple(rec["g"]))] = (rec["C"], rec["count"])
    assert fresh == stored and len(stored) > 50


def test_exact_values():
    """The optimality statements of PLAN.md section 9, recomputed from the stored complete lists."""
    from widths import measures
    ex = HERE / "results" / "exact"
    got = {(r["b"]): (r["exact_through"], r["ctl"], r["gen"], r["all"], r["b5"])
           for r in measures(sorted(ex.glob("w*.jsonl")))}
    want = {(1,) * 2: (30, 7, 7, 7, None), (1,) * 3: (30, 11, 12, 14, None), (1,) * 4: (30, 14, 15, 21, None),
            (1,) * 5: (30, 18, 19, 28, 27), (1,) * 6: (35, 21, 23, 35, 33), (1,) * 7: (37, 28, 28, None, None),
            (1,) * 8: (34, 28, 29, None, None), (2,) * 5: (30, 16, 19, 28, 26),
            (1, 1, 1, 2, 2): (30, 15, 20, 26, 26), (1, 1, 1, 1, 2): (30, 14, 19, 26, 26)}
    assert got == want, got
    import json
    rows = json.loads((ex / "offsets12_5slots.json").read_text())
    assert len(rows) == 32 and all(r["exact_through"] >= 28 for r in rows)
    assert min(r["b5"] for r in rows if r["b5"]) == 26 and min(r["ctl"] for r in rows) == 12


def test_section10():
    """PLAN.md section 10: 25 steps on one form, 24 with two alternating forms, and a 24-step-chunk program run.
    Also rscan_any.c (targets left open) against multiform's pair lists for three source forms."""
    import subprocess
    import allpairs
    subprocess.run(["gcc", "-O3", "-march=native", "-o", allpairs.EXE, str(HERE / "rscan_any.c")], check=True)
    import json as _json
    stored = {}
    for line in open(HERE / "results" / "sweep" / "forms12_pairs.jsonl"):
        d = _json.loads(line)
        stored[(tuple(d["b"]), tuple(d["B"]))] = {q: k for q, k in d["diff"].items()
                                                  if cycle_type(tuple(int(c) for c in q)) == (5,) and k <= 22}
    for b in ((1, 1, 1, 1, 2), (2, 2, 2, 2, 2), (1, 2, 1, 2, 2)):
        got = allpairs.one((b, [1, 2], 22))["diff"]
        for (src, B), want in stored.items():
            if src == b:
                assert got.get(",".join(map(str, B)), {}) == want, (b, B)
    import itertools
    import json
    from compile import F, barrington_and, compile_dp, load_forms, seed_for_F
    from multiform import analyze
    from widths import measures
    sw = HERE / "results" / "sweep"
    got = {r["b"]: (r["exact_through"], r["b5"]) for r in measures(sorted(sw.glob("w5_o*.jsonl")))}
    assert got == {(0, 2, -1, -5, -10): (27, 25), (0, 2, 2, 2, -1): (27, 25), (0, 1, -1, -1, -10): (27, 25)}, got
    rows = [json.loads(l) for l in open(sw / "cycles7_k25.jsonl")]
    assert min(r["b5"] for r in rows if r["b5"]) == 25 and sum(r["b5"] == 25 for r in rows) == 3
    uni = [json.loads(l) for l in open(sw / "uniform_k28.jsonl")]
    assert len(uni) == 41 and sorted(r["b"][0] for r in uni if r["perms"] > 1) == [1, 2]
    r12 = analyze(sw / "forms12_pairs.jsonl")
    assert r12["five_cycles"]["K"] == 25 and r12["five_cycles"]["single_form_K"] == 26
    r93 = analyze(sw / "forms93_pairs_k24.jsonl")
    assert r93["five_cycles"]["K"] == 24
    assert {(0, 2, -1, -5, -10), (1, 1, 1, 1, 2)} <= set(r93["five_cycles"]["closed_set"])
    summ = json.loads((sw / "closed23_summary.json").read_text())
    assert all(v["closed_set_at_23"] == 0 and v["targets_all_scanned"] for v in summ.values())
    libs = load_forms([sw / "w5_o02-1-5-10.jsonl", HERE / "results" / "exact" / "w5_o11112.jsonl",
                       sw / "w5_formAtoB.jsonl", sw / "w5_formBtoA.jsonl"])
    libs = {key: {ks: v for ks, v in lib.items() if ks[0] <= 24} for key, lib in libs.items()}
    A = Encoding((0, 2, -1, -5, -10), tuple(range(5)))
    target = (1, 2, 3, 4, 0)
    chunks, pi, form, cost = compile_dp(barrington_and([0, 1, 2, 3], target), libs, 5, A)
    assert cost == 351 and max(c[1][0] for c in chunks) <= 24
    for bits in itertools.product([0, 1], repeat=4):
        blocks = [c1 if bits[v] else c0 for v, c0, c1, _, _ in chunks]
        x = seed_for_F(A, blocks, 0, pi[target[0]], pi[0], end_enc=form)
        assert F(x) == int(all(bits))


if __name__ == "__main__":
    for name, fn in list(globals().items()):
        if name.startswith("test_"):
            print(name)
            fn()
    print("all passed")
