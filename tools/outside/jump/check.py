"""Compare the jump finder with Lean's own run of the same program.

usage: python3 tools/outside/jump/check.py [-j N] [--steps N] [--landings N] [MACHINE...]     (default: every machine)

The jump finder prints the state after each jump, with the exact number of single steps made so far. DeepMind's step
function, compiled by Lean and running on Lean's own runtime, then makes that many steps from the start, and the two
states are compared object by object. Landings after more than --steps steps are not compared. The states after 10, 100
and 1,000 steps are compared too, so that a machine without jumps in reach is not left out.
"""
import json
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import build  # noqa: E402

LEANC = os.path.join(os.path.dirname(build.LEAN), "leanc")
PLAIN = ["10", "100", "1000"]
MAIN = r"""
#include <lean/lean.h>
int printf(const char*, ...);
int scanf(const char*, ...);
extern lean_object* initialize_m(uint8_t);
extern void lean_initialize_runtime_module(void);
extern lean_object* l_dmStep(lean_object*);
@START@
static void dump(lean_object* o) {
  if (lean_is_scalar(o)) { printf("%zu ", lean_unbox(o)); return; }
  if (!lean_is_ctor(o)) { printf("? "); return; }
  unsigned n = lean_ctor_num_objs(o), w = lean_object_byte_size(o) / 8 - 1;
  printf("(%u ", lean_ptr_tag(o));
  for (unsigned i = 0; i < n; i++) dump(lean_ctor_get(o, i));
  for (unsigned i = n; i < w; i++) printf("#%zu ", *(size_t*)(lean_to_ctor(o)->m_objs + i));
}
int main(void) {
  lean_initialize_runtime_module(); initialize_m(1);
  lean_object* s = (lean_object*)@S@; lean_inc(s);
  unsigned long at = 0, t;
  while (scanf("%lu", &t) == 1) {
    for (; at < t; at++) {
      lean_object* r = l_dmStep(s);
      if (lean_is_scalar(r)) { printf("STOP %lu\n", at); return 0; }
      s = lean_ctor_get(r, 0); lean_inc(s); lean_dec(r);
    }
    printf("AT %lu ", t); dump(s); printf("\n");
  }
}
"""


def check(machine, steps, landings, seconds=20):
    with tempfile.TemporaryDirectory() as d:
        exe = os.path.join(d, "jump")
        try:
            build.build(machine, exe)
            runs = [["--dump-jumps", str(landings), "--dump-steps", str(steps)]] + [["--plain", "--dump-move", n] for n in PLAIN]
            out = "".join(subprocess.run([exe, "--seconds", str(seconds)] + r, capture_output=True, text=True, timeout=10 * seconds).stdout
                          for r in runs)
            want, jumps = {}, out[:out.index("RESULT")].count("AT ")
            for x in out.split("\n"):
                if x.startswith("AT "):
                    _, t, s = x.split(" ", 2)
                    want[int(t)] = s.strip()
            if not want:
                return {"compared": 0}
            text = build.compile_lean(machine, d)
            fn = bool(re.search(r"\bl_dmStart\(", text))
            with open(os.path.join(d, "main.c"), "w") as f:
                f.write(MAIN.replace("@START@", f"extern lean_object* l_dmStart{'(void)' if fn else ''};").replace("@S@", "l_dmStart()" if fn else "l_dmStart"))
            subprocess.run([LEANC, "-O2", "-o", "plain", "m.c", "main.c"], cwd=d, check=True, capture_output=True, timeout=600)
            out = subprocess.run(["bash", "-c", "ulimit -s unlimited; exec ./plain"], cwd=d, input="\n".join(map(str, sorted(want))),
                                 capture_output=True, text=True, timeout=900).stdout
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as e:
            return {"error": type(e).__name__}
    got = {}
    for x in out.split("\n"):
        if x.startswith("AT "):
            _, t, s = x.split(" ", 2)
            got[int(t)] = s.strip()
    bad = [t for t in want if got.get(t) != want[t]]
    return {"compared": len(want), "after_jumps": jumps, "bad": len(bad), "first_bad": min(bad, default=None), "last_step": max(want)}


def main(argv):
    jobs, steps, landings = 4, 1000000, 300
    while argv[:1] and argv[0].startswith("-"):
        if argv[0] == "-j":
            jobs = int(argv[1])
        elif argv[0] == "--steps":
            steps = int(argv[1])
        elif argv[0] == "--landings":
            landings = int(argv[1])
        argv = argv[2:]
    with open(os.path.join(os.path.dirname(HERE), "maps.json")) as f:
        ms = argv or list(json.load(f)["machines"])
    build.engine()
    total = bad = 0
    with ThreadPoolExecutor(jobs) as ex:
        for m, r in zip(ms, ex.map(lambda m: check(m, steps, landings), ms)):
            print(m, json.dumps(r), flush=True)
            total += r.get("compared", 0)
            bad += r.get("bad", 0) + ("error" in r)
    print(f"{total} landings compared, {bad} failed")
    return bad > 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
