"""Run 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB--- one whole cycle at a time.

After its start-up the machine keeps coming back to the same form (decode/NOTES.md, "The frontier"):

    0^inf (1110)^189 1101 B> 001110 (0010)^633 0 0 Y          (the start form; Y is the rest of the nest)

One cycle is 94 rounds, which nestsim.py takes in one jump, and then a stretch of exactly 10,218 steps that does
not look at Y.  This program takes the 94 rounds straight from the rules of nestsim.py (classes Top, Frontier,
Gate, Counter) without rebuilding the tape, and hands the tape to the general simulator (NestSim, which walks
whatever the rules do not cover) whenever a cycle does not go through, until the start form is back.

    python3 py/cyclerun.py CYCLES            run CYCLES cycles (resumes from $LR_CKPT/state.pickle if it is there)
    python3 py/cyclerun.py --check N         N cycles here and in NestSim: same tape, same step count
    python3 py/cyclerun.py --front K CYCLES  follow only the first K gates (see below)

The whole nest cannot be followed for long: it gains a gate about every five cycles, at its far end.  But a visit
only ever carries something to the right (a tick goes in, and it always comes back unless the machine halts), so
the first gates do not depend on what lies behind them.  With --front K everything behind the K-th gate is
replaced by one block of 10^30 words that swallows what reaches it; whatever grows out of that block is cut off
again at each start form.  The front gates then move exactly as in the real run for as long as the real run does
not halt; the step counts printed in this mode mean nothing.

The cycle rules themselves are fitted, not proved: --check and nestsim.py --selftest are what stands behind them.
"""
import copy
import os
import pickle
import sys
import time

import nestsim
from blocksim import Halt, N_PROVED, RULE_ARGS, add_rule
from nestsim import Counter, Frontier, Gate, JOURNAL, KEEP, NestSim, Phase, Stuck, Top, same_tape, undo

BAR = 32 * (94 * 187 - 94 * 93) + 113 * 94     # the bar's 94 passes of one cycle: bar_pass with b = 187, 185, ...
WALK = 10218                                    # the stretch between the 94th round and the next start form
CHUNK = 400                                     # cycles taken on a throw-away copy between two safe points


FAKE = 10 ** 30                                 # --front: the block that stands for the rest of the nest
FRONT = [0]                                     # --front K: the number of gates kept


class Sink(Counter):
    """--front: the rest of the nest.  It takes any number of ticks and swallows a frontier that reaches it."""

    def __init__(self):
        Counter.__init__(self, FAKE, 0)

    def ticks(self, t):
        return 0


_marker = Frontier.ticks


def _marker_or_sink(self, t):
    if isinstance(self.x, Sink):
        nestsim.sv(self, __class__=Sink, n=FAKE, i=0)
        return 0
    return _marker(self, t)


def truncate(x, k):
    """The nest with everything behind its k-th gate, and everything grown from the stand-in block, cut off."""
    if isinstance(x, (Frontier, Phase)):
        x.x = truncate(x.x, k)
        return x
    if isinstance(x, Gate) and k > 0 and x.n < FAKE // 10:
        x.inner = truncate(x.inner, k - 1)
        return x
    return Sink()


def at_start(s):
    return s.state == "B" and len(s.L) == 4 and s.peek(s.R, 6) == "001110"


def shape(x, most=14):
    """The gate lengths from the front, with the frontier's place, for the progress line."""
    out = []
    while len(out) < most:
        if isinstance(x, Gate):
            out.append(str(x.n))
            x = x.inner
        elif isinstance(x, Frontier):
            out.append("marker")
            x = x.x
        elif isinstance(x, Phase):
            out.append(f"wait{x.k}")
            x = x.x
        else:
            out.append("end " + repr(x)[:24])
            break
    return " ".join(out)


def one_cycle(y):
    """94 rounds on the start form with nest y: (steps, the new nest).  Raises Stuck."""
    top = Top(Phase(2, Gate(633, 0, y)))
    steps = top.ticks(94)
    g = top.x
    if not (isinstance(g, Gate) and g.n == 634 and g.flag == 1):
        raise Stuck("the 94 rounds do not end in the usual form")
    return steps + BAR + WALK, g.inner


def fast(s, limit, t_end):
    """Whole cycles from the start form: (cycles done, why it stopped or None).  The tape of s is rewritten."""
    top = s.parse_nest([e[:] for e in s.R])
    if not (isinstance(top, Phase) and top.k == 2 and isinstance(top.x, Gate) and top.x.n == 633
            and top.x.flag == 0):
        return 0, "start form with another front"
    y = truncate(top.x.inner, FRONT[0]) if FRONT[0] else top.x.inner
    done, why = 0, None
    while done < limit and why is None and time.time() < t_end:
        n = min(CHUNK, limit - done)
        trial, steps = copy.deepcopy(y), 0
        KEEP[0] = False
        try:
            for _ in range(n):
                st, trial = one_cycle(trial)
                steps += st
            y = trial
            done += n
            s.steps += steps
        except Stuck:
            # somewhere in this chunk: again from the safe point, cycle by cycle, with the journal on
            KEEP[0] = True
            for _ in range(n):
                del JOURNAL[:]
                try:
                    st, y2 = one_cycle(y)
                except Stuck as e:
                    undo()
                    why = str(e)
                    break
                y = y2
                done += 1
                s.steps += st
        finally:
            KEEP[0] = True
    del s.R[:]
    s.write(s.R, Phase(2, Gate(633, 0, y)).tokens(), "R")
    return done, why


def check(n, start="A"):
    a = NestSim(state=start)
    while not (a.moves > 9000 and at_start(a)):
        a.move()
    b = copy.deepcopy(a)
    done, why = fast(b, n, time.time() + 10 ** 6)
    k = 0
    while k < done:
        a.move()
        k += at_start(a)
    ok = a.steps == b.steps and same_tape(a, b)
    print(f"{done} cycles (stopped: {why}): tape and step count", "equal" if ok else "DIFFERENT",
          f"at about 10^{digits(a.steps)} steps")
    return 0 if ok else 1


def digits(n):
    return (n.bit_length() * 30103) // 100000


def main():
    args = sys.argv[1:]
    start = args[-1] if args[-1] in "ABCDEF" else "A"
    if args[0] == "--check":
        return check(int(args[1]), start)
    if args[0] == "--front":
        FRONT[0] = int(args[1])
        Frontier.ticks = _marker_or_sink
        args = args[2:]
    target = int(float(args[0]))
    ckpt = os.environ.get("LR_CKPT")
    state_file = os.path.join(ckpt, "state.pickle") if ckpt else None
    deadline = float(os.environ.get("LR_DEADLINE", "inf")) - 90
    st = {"cycles": 0, "events": [], "halt": None}
    if state_file and os.path.exists(state_file):
        with open(state_file, "rb") as fh:
            st = pickle.load(fh)
        for rule in st.pop("rules"):
            add_rule(*rule)
        s = st.pop("sim")
    else:
        s = NestSim(state=start)
        while not (s.moves > 9000 and at_start(s)):
            s.move()
        st["first"] = s.steps

    def line():
        return f"cycles {st['cycles']} steps about 10^{digits(s.steps)} events {len(st['events'])} gates {shape_now()}"

    def shape_now():
        top = s.parse_nest([e[:] for e in s.R])
        return shape(top) if at_start(s) else "(between start forms)"

    def save():
        with open(state_file + ".tmp", "wb") as fh:
            pickle.dump(dict(st, sim=s, rules=RULE_ARGS[N_PROVED:]), fh, protocol=4)
            fh.flush()
            os.fsync(fh.fileno())
        os.rename(state_file + ".tmp", state_file)
        with open(os.path.join(ckpt, "EVENTS.tmp"), "w") as fh:
            fh.write("\n".join(st["events"]) + "\n")
        os.rename(os.path.join(ckpt, "EVENTS.tmp"), os.path.join(ckpt, "EVENTS"))
        with open(os.path.join(ckpt, "PROGRESS.tmp"), "w") as fh:
            fh.write(line()[:600] + "\n")
        os.rename(os.path.join(ckpt, "PROGRESS.tmp"), os.path.join(ckpt, "PROGRESS"))

    def event(text):
        st["events"].append(text)
        print(text, flush=True)

    saved_at = shown = time.time()
    s.log = None
    try:
        while st["cycles"] < target and time.time() < deadline:
            if at_start(s):
                done, why = fast(s, min(target - st["cycles"], 20 * CHUNK), deadline)
                st["cycles"] += done
                if why:
                    event(f"after cycle {st['cycles']}, about 10^{digits(s.steps)} steps: {why}; gates {shape_now()}")
                now = time.time()
                if now - shown > 120:
                    shown = now
                    print(line(), file=sys.stderr, flush=True)
                if state_file and now - saved_at > 240:
                    save()
                    saved_at = time.time()
                if not why:
                    continue
            # the general simulator, to the next start form
            s.move()
            while not at_start(s):
                s.move()
                if state_file and time.time() - saved_at > 240:
                    save()
                    saved_at = time.time()
                if time.time() > deadline:
                    break
            else:
                st["cycles"] += 1
                if st["events"] and not st["events"][-1].startswith("back"):
                    event(f"back at the start form, cycle {st['cycles']}: gates {shape_now()}")
    except Halt:
        st["halt"] = s.steps + 1
        event(f"HALT after cycle {st['cycles']} at step {s.steps + 1}")
    if state_file:
        save()
    print(line())
    print(f"jump cut short / bar walked in the general simulator: {sum(s.stuck.values())} / {sum(s.refused.values())}")
    if st["halt"]:
        return 0
    return 0 if st["cycles"] >= target else 10


if __name__ == "__main__":
    sys.exit(main())
