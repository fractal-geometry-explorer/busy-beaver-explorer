import sys, pickle
sys.path.insert(0, "/mnt/project-files/notes/f05-margin-potential")
from jump import Jumper
m, pk, s, e = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
top = pickle.load(open(pk, "rb"))["top"]
J = Jumper(m, top[s], int(sys.argv[5]) if len(sys.argv) > 5 else len(top[s]) - 8)
J.event = s
jumps = 0
while J.event < e:
    k, r = J.step()
    if k == "jump":
        if J.event > e: break
        jumps += r
    t = top[J.event]
    q = next((j for j in range(min(len(t), len(J.l))) if t[j] != J.l[j]), min(len(t), len(J.l)))
    if q < J.trust:
        print("MISMATCH at event", J.event, "agree", q, "trust", J.trust); break
print("ok to", J.event, "jumped", jumps, "trust", J.trust, "len", len(J.l), "log", J.log[-5:])
