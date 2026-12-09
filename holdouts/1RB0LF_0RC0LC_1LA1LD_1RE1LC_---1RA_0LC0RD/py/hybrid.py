"""Exact long run of the wall model: fast passes in C (c/wallsim.c), irregular passes (left end 111111 and the
birth of a wall, merging walls) by bbtools.symtm in Python.
usage: python3 py/hybrid.py TARGET_STEPS [LOG_SECONDS] [CHECKFILE]
CHECKFILE: a dump from c/dump.c; the run is compared with it (every record time it passes)."""
import sys, os, time, subprocess, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from model import State, TAIL, WIDX, generic_pass, from_string, memo_pass

BIN = "/tmp/m09wallsim"
if not os.path.exists(BIN):
    subprocess.check_call(["gcc", "-O2", "-o", BIN, os.path.join(HERE, "..", "c", "wallsim.c")])
E = lambda x: x if x else "-"
D = lambda x: "" if x == "-" else x


def start_state():
    from longrun import first_record
    t, s0 = first_record(400)
    return from_string(s0), t


class Fast:
    def __init__(self):
        self.p = subprocess.Popen([BIN], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)

    def run(self, st, t, maxp):
        K = len(st.lit) - 1
        parts = [str(maxp), E(st.lam), str(K)]
        for k in range(K, 0, -1):
            parts += [E(st.lit[k]), str(st.n[k])]
        parts += [str(st.n[0]), str(t)]
        self.p.stdin.write(" ".join(parts) + "\n"); self.p.stdin.flush()
        out = self.p.stdout.readline().split()
        done, depth, lam, K2 = int(out[0]), int(out[1]), D(out[2]), int(out[3])
        lit = [None] * (K2 + 1); n = [0] * (K2 + 1)
        i = 4
        for k in range(K2, 0, -1):
            lit[k] = D(out[i]); n[k] = int(out[i + 1]); i += 2
        n[0] = int(out[i]); t2 = int(out[i + 1])
        return State(lam, n, lit, TAIL), t2, done


def main():
    target = int(float(sys.argv[1])); logsec = float(sys.argv[2]) if len(sys.argv) > 2 else 60
    check = None
    if len(sys.argv) > 3:
        check = [l.split() for l in open(sys.argv[3])]
    st, t = start_state()
    fast = Fast()
    passes = 0; gen = collections.Counter(); comp = collections.Counter(); last = time.time(); t0 = time.time()
    maxwalls = 0; ci = 0
    import signal
    def _stop(*a):
        raise KeyboardInterrupt
    signal.signal(signal.SIGTERM, _stop)
    try:
      while t < target:
          if check is not None:
              while ci < len(check) and int(check[ci][0]) < t:
                  ci += 1
              if ci < len(check) and int(check[ci][0]) == t:
                  assert st.string() == check[ci][2], ("MISMATCH", t)
          if st.tail == TAIL and check is None:
              st2, t2, done = fast.run(st, t, 10 ** 12)
              st, t = st2, t2; passes += done
              if t >= target:
                  break
          elif st.tail == TAIL and check is not None:
              st2, t2, done = fast.run(st, t, 1)
              if done:
                  st, t = st2, t2; passes += 1
                  continue
          # one generic pass
          if st.tail != TAIL:
              kind = "birth"
          elif any(l not in WIDX for l in st.lit[1:]):
              kind = "compound"
          else:
              kind = "left end " + st.lam
          for l in st.lit[1:]:
              if l not in WIDX:
                  if l not in comp:
                      print(f"new compound wall {l} at step {t:.4e} pass {passes}", flush=True)
                  comp[l] += 1
          r = memo_pass(st)
          if r is None:
              st, k = generic_pass(st)
          else:
              st, k = r; gen["memo"] += 1
          t += k; passes += 1; gen[kind] += 1
          maxwalls = max(maxwalls, len(st.lit) - 1)
          if time.time() - last > logsec:
              last = time.time()
              print(f"[{last-t0:.0f}s] pass {passes} step {t:.4e} walls {len(st.lit)-1} {st}", flush=True)
    except KeyboardInterrupt:
        print("stopped (time limit)")
    print(f"END pass {passes} step {t} ({t:.4e}) walls {len(st.lit)-1} max {maxwalls}")
    print("state", st)
    print("generic passes:", dict(gen))
    print("distinct compound wall literals:", len(comp))
    for l, c in comp.most_common():
        print("  ", l, c)
    if check is not None:
        print("checked against", ci, "dump lines")


if __name__ == "__main__":
    main()
