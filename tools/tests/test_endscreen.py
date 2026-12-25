"""tools/endscreen: the block simulator against cell by cell, and the two screens on machines whose answer is known."""
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
TOOL = os.path.join(HERE, "..", "endscreen")
sys.path.insert(0, TOOL)
import report  # noqa: E402
import run  # noqa: E402

EXE = os.path.join(tempfile.mkdtemp(), "endscreen")
subprocess.run(["g++", "-O3", "-o", EXE, os.path.join(TOOL, "endscreen.cpp")], check=True)

CYCLE436 = "1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC"
TWINS = ["1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE", "1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE"]
SWEEPERS = ["1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA", "1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA"]
COUNTER = "1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA"


def out(*a):
    return subprocess.run([EXE, *a], check=True, capture_output=True, text=True).stdout


def plain_visits(m, steps, end):
    """the definition of a visit, on a dictionary tape"""
    t, h, s, lo, hi, away, ext, res = {}, 0, 0, 0, 0, False, 0, []
    for k in range(1, steps + 1):
        a = m[s * 7 + 3 * t.get(h, 0):][:3]
        if a == "---":
            break
        t[h] = int(a[0])
        h += 1 if a[1] == "R" else -1
        s = ord(a[2]) - 65
        lo, hi = min(lo, h), max(hi, h)
        d = h - lo if end == "L" else hi - h
        if d < 6:
            if away:
                res.append((k, -lo if end == "L" else hi, ext, "ABCDEF"[s]))
            away, ext = False, 0
        else:
            ext = max(ext, d)
            away = away or d > 14
    return res


def test_simulator():
    for m in [CYCLE436, COUNTER, *TWINS]:
        for end in "LR":
            fast, slow = (out("log", m, "3e6", end, *x).splitlines()[:-1] for x in ([], ["slow"]))
            assert fast == slow and len(fast) > 5, (m, end)
            short = [tuple(x.split()[:4]) for x in out("log", m, "2e5", end).splitlines()[:-1]]
            assert short == [tuple(map(str, v)) for v in plain_visits(m, 200000, end)], (m, end)


def test_halt():
    bb5 = "1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA_------"
    assert out("log", bb5, "1e9", "L").splitlines()[-1].split()[:2] == ["halt", "47176869"]


def test_repeat():
    r = json.loads(out("repeat", CYCLE436, "1e9"))
    left = {end: w for end, w, _, _ in report.repeats(r)}["L"]
    assert left["period"] == 436 and left["cells"] == 256


def test_shadow():
    def hits(ms):
        (table, starts), = run.table_sets(ms).items()
        r = json.loads(out("shadow", "3e8", "2", table, *sorted(starts)))
        return {(p["end"]) for p, hit in report.shadows(r) if hit}
    assert hits(TWINS) == {"L"}        # agree at the left end only because of a real link
    assert hits(SWEEPERS) == set()     # agree, but so do unrelated tapes


def test_tailpair():
    exe = os.path.join(os.path.dirname(EXE), "tailpair")
    subprocess.run(["g++", "-O2", "-o", exe, os.path.join(TOOL, "tailpair.cpp")], check=True)

    def find(ms, steps="1e6"):
        (table, starts), = run.table_sets(ms).items()
        o = subprocess.run([exe, table, *sorted(starts), steps, "4", "5"], check=True, capture_output=True, text=True).stdout
        return [x for x in o.splitlines() if "HALT TOGETHER" in x]
    ray = ["1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE", "1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD"]
    assert find(ray) == ["L HALT TOGETHER steps 1005 3095 context 5 pairs 9"]
    assert find(TWINS) == []           # not provable this way: the right end needs more memory


def test_endgame():
    exe = os.path.join(os.path.dirname(EXE), "endgame")
    subprocess.run(["g++", "-O2", "-std=c++17", "-o", exe, os.path.join(TOOL, "endgame.cpp")], check=True)

    def verdict(*a):
        return subprocess.run([exe, *a], check=True, capture_output=True, text=True).stdout.split(": ")[1].split()[:2]
    assert verdict("1RB0LC_1LC1RD_1RF1LA_1LB0RD_1LC---_0RD0LD", "R", "16", "5", "20") == ["SAFE", "n=0"]
    assert verdict("1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA_------", "L", "24", "6", "20")[0] == "loses"   # it halts after 47,176,870 steps
    sibling = "1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB"
    assert verdict(sibling, "L", "40", "9", "20", "below") == ["loses", "n=6"]


if __name__ == "__main__":
    for f in (test_simulator, test_halt, test_repeat, test_shadow, test_tailpair, test_endgame):
        f()
        print(f.__name__, "ok")
