#!/usr/bin/env python3
"""mkqueue.py: build (and optionally register) the huntq job for the board's orbit entries.

    python3 tools/sweep/gmp/huntq/mkqueue.py OUTDIR [--exclude MACHINE ...] [--init JOB --owner THREAD]

Picks every machine of a tier-"orbit" entry of holdouts/one_lemma_away.json that has a gmpmap module in
tools/sweep/maps/, minus the exclusions in EXCLUDE below (maps with their own hunt or a deeper dedicated run).
Writes OUTDIR/src (gmpmap.c, gmpdecl.h, huntq.py, queue.json, one SLUG.gmb per map) and OUTDIR/seed (the newest
checkpoint of each map: the newest generation of its 10 December `<machine>-gmpmap` longrun job, else the
November sweep's /mnt/project-files/map-sweep/ckpt/SLUG.json, else none, i.e. a fresh start).  With --init it
registers the longrun job with that seed.
"""
import glob
import json
import os
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
GMP = os.path.dirname(HERE)
SWEEP = os.path.dirname(GMP)
REPO = os.path.dirname(os.path.dirname(SWEEP))
sys.path.insert(0, GMP)
import gmc  # noqa: E402

JOBS = "/mnt/project-files/jobs"
SWEEPCK = "/mnt/project-files/map-sweep/ckpt"
LONGRUN = "/mnt/project-files/tools/longrun/longrun.py"

EXCLUDE = {
    # Antihydra: its own residue walk (tools/sweep/residue.py) and the community's runs are far deeper.
    "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA": "Antihydra: dedicated residue runs are deeper",
    # The zigzag pass map: halt hunt in its own thread ("Continue the 1RB0RC_1LC1RE halt hunt").
    "1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD": "own halt-hunt thread",
    # emap: the module's run is still behind c/emap.c (RUNS.md).
    "1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB": "c/emap.c run is deeper",
    # Dedicated C or residue runs far deeper than a fresh gmpmap start (tools/sweep/RESULTS.md); their
    # checkpoints are in other formats. Converting them into gmpmap checkpoints would let them join the queue.
    "1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE": "c/fast.c at 1e11 operations",
    "1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC": "c/odo.c at 1e11 operations",
    "1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE": "redmaps.c re1 at 1.5e7 map steps",
    "1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE": "redmaps.c re0 at 5e7 map steps",
    "1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE": "redmaps.c rb at 4e7 rounds",
    "1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD": "redmaps.c rc at 4e7 rounds",
    "1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC": "residue.py at 4.3e9 steps",
    "1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA": "residue.py at 4.3e9 steps",
    "1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE": "doubling_phases.c at ~1e12 phases",
    "1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE": "doubling_phases.c at ~1e12 phases",
    "1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE": "doubling_phases.c at ~1e12 phases",
    "1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE": "doubling_phases.c at ~1e12 phases",
    "1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD": "psq.c at 1e12 phases",
    # Round 4 starts with fuel 2.2e22 and cannot halt before it is spent; the module has no accel.
    "1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB": "round 4 cannot halt before ~1e22 applications",
}


def slug_of(machine):
    return "m_" + machine.replace("---", "ZZZ")


def newest_ckpt(machine, slug):
    best = None
    for g in sorted(glob.glob(os.path.join(JOBS, machine + "-gmpmap", "gen", "*"))):
        f = os.path.join(g, slug + ".json")
        if os.path.exists(f):
            best = f
    if best:
        return best
    f = os.path.join(SWEEPCK, slug + ".json")
    return f if os.path.exists(f) else None


def main(argv):
    if not argv:
        print(__doc__)
        return 2
    out = argv[0]
    excl = dict(EXCLUDE)
    job = owner = None
    it = iter(argv[1:])
    for x in it:
        if x == "--exclude":
            excl[next(it)] = "excluded on the command line"
        elif x == "--init":
            job = next(it)
        elif x == "--owner":
            owner = next(it)
        else:
            raise SystemExit("unknown option " + x)
    board = json.load(open(os.path.join(REPO, "holdouts", "one_lemma_away.json")))
    have = {f[:-3] for f in os.listdir(os.path.join(SWEEP, "maps")) if f.startswith("m_")}
    maps, skipped = [], []
    for e in board["entries"]:
        if e["tier"] != "orbit":
            continue
        for m in e["machines"]:
            s = slug_of(m)
            if s not in have:
                continue
            if m in excl:
                skipped.append((m, excl[m]))
            elif s not in maps:
                maps.append(s)
    src, seed = os.path.join(out, "src"), os.path.join(out, "seed")
    os.makedirs(src, exist_ok=True)
    os.makedirs(seed, exist_ok=True)
    for f in ("gmpmap.c", "gmpdecl.h"):
        shutil.copy(os.path.join(GMP, f), src)
    shutil.copy(os.path.join(HERE, "huntq.py"), src)
    for s in maps:
        gmc.compile_slug(s, os.path.join(src, s + ".gmb"))
        c = newest_ckpt(s[2:].replace("ZZZ", "---"), s)
        print("%-50s seed %s" % (s, c or "(fresh start)"))
        if c:
            shutil.copy(c, os.path.join(seed, s + ".json"))
    q = {"slice_s": 900, "workers": 2, "nice": 19, "bits_cap": 40000000, "every_s": 300, "quiet": True,
         "maps": maps}
    with open(os.path.join(src, "queue.json"), "w") as f:
        json.dump(q, f, indent=1)
    for m, why in skipped:
        print("skipped %s: %s" % (m, why))
    print("%d maps queued" % len(maps))
    if job:
        if not owner:
            raise SystemExit("--owner is required with --init")
        cmd = [sys.executable, LONGRUN, "init", job,
               "--title", "Background halt-hunt queue over the board's orbit-entry maps (huntq, %d maps, gmpmap)" % len(maps),
               "--machine", "(queue of %d)" % len(maps), "--owner", owner,
               "--build", "cc -O2 -o gmpmap gmpmap.c -l:libgmp.so.10",
               "--run", "python3 huntq.py", "--verify", "python3 huntq.py --verify",
               "--publish-every-s", "1800", "--keep", "2", "--seed-ckpt", seed]
        for f in sorted(os.listdir(src)):
            cmd += ["--src", os.path.join(src, f)]
        return subprocess.run(cmd).returncode
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
