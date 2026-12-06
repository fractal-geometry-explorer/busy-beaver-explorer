"""gmpjob.py: register a map run with the project's longrun tool (checkpointed chunks that survive machine restarts).

    python3 tools/sweep/gmp/gmpjob.py SLUG [--steps N | --seconds S | --bits B] [--seed CKPT.json] --owner "THREAD"
        [--longrun PATH] [--job ID] [--dry-run]

Compiles maps/SLUG.py with gmc.py and registers job ID (default "<machine>-gmpmap") whose src/ holds gmpmap.c,
gmpdecl.h and SLUG.gmb; each chunk builds gmpmap and runs `gmpmap SLUG.gmb run TARGET`, which resumes from
$LR_CKPT/SLUG.json.  --seed adopts an existing engine.py or gmpmap checkpoint (the JSON is the same), e.g. one of
/mnt/project-files/map-sweep/ckpt/m_*.json.  Then launch chunks as long-runs.md says:

    python3 /mnt/project-files/tools/longrun/longrun.py run ID --who "THREAD"
"""
import os
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
SWEEP = os.path.dirname(HERE)
sys.path.insert(0, SWEEP)
sys.path.insert(0, HERE)
import engine  # noqa: E402
import gmc  # noqa: E402

LONGRUN = "/mnt/project-files/tools/longrun/longrun.py"


def main(argv):
    if not argv or argv[0].startswith("-"):
        print(__doc__)
        return 2
    slug = argv[0]
    target, seed, owner, job, lr, dry = [], None, None, None, LONGRUN, False
    it = iter(argv[1:])
    for x in it:
        if x in ("--steps", "--seconds", "--bits"):
            target += [x, next(it)]
        elif x == "--seed":
            seed = next(it)
        elif x == "--owner":
            owner = next(it)
        elif x == "--job":
            job = next(it)
        elif x == "--longrun":
            lr = next(it)
        elif x == "--dry-run":
            dry = True
        else:
            raise SystemExit("unknown option %s" % x)
    if not owner:
        raise SystemExit("--owner is required (the thread that reports the result)")
    if not target:
        raise SystemExit("give a finish line: --steps N, --seconds S or --bits B")
    m = engine.load(slug)
    job = job or m.MACHINE + "-gmpmap"
    d = tempfile.mkdtemp(prefix="gmpjob_")
    try:
        gmb = os.path.join(d, slug + ".gmb")
        gmc.compile_slug(slug, gmb)
        cmd = [sys.executable, lr, "init", job,
               "--title", "%s map %s on gmpmap (tools/sweep/gmp) to %s" % (m.LEAN.split(":")[0], slug, " ".join(target)),
               "--machine", m.MACHINE, "--owner", owner,
               "--src", os.path.join(HERE, "gmpmap.c"), "--src", os.path.join(HERE, "gmpdecl.h"), "--src", gmb,
               "--build", "cc -O2 -o gmpmap gmpmap.c -l:libgmp.so.10",
               "--run", "./gmpmap %s.gmb run %s" % (slug, " ".join(shlex.quote(t) for t in target)),
               "--verify", "./gmpmap %s.gmb check" % slug]
        if seed:
            sd = os.path.join(d, "seed")
            os.makedirs(sd)
            shutil.copy(seed, os.path.join(sd, slug + ".json"))
            cmd += ["--seed-ckpt", sd]
        print(" ".join(shlex.quote(c) for c in cmd))
        if dry:
            return 0
        return subprocess.run(cmd).returncode
    finally:
        shutil.rmtree(d, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
