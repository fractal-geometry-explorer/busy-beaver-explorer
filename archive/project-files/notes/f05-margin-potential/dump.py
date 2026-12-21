"""Dump left-end block lists of an F05 machine (frame A, via fastdeep) to a pickle. usage: dump.py MACHINE EVENTS OUT"""
import sys, pickle, time
PY = "/home/user/busy-beaver-explorer/holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py"
sys.path.insert(0, PY)
import fastdeep
fastdeep.drop_steps()
m, n, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
t = time.time()
h, r = fastdeep.run_events(m, n)
fev = [(y, c) for (_, y, c) in h.fev]
pickle.dump({"machine": m, "top": h.top, "fev": fev, "result": r}, open(out, "wb"))
print(m, r, len(h.top), "F", len(fev), "reads1", sum(1 for y, c in fev if y == 1), "%.0fs" % (time.time() - t))
