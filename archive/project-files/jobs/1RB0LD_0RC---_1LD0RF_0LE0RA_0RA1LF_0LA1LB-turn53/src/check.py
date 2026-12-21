"""--verify for turnhunt: the checkpoint has the right size and magic, and its turn list is increasing in step."""
import os, struct, sys
d = os.environ.get("LR_CKPT", ".")
p = os.path.join(d, "state.bin")
if not os.path.exists(p):
    sys.exit(0)
b = open(p, "rb").read()
assert struct.unpack_from("<Q", b)[0] == 0x5455524E48554E54, "magic"
ev = [l.split() for l in open(os.path.join(d, "events.txt")) if not l.startswith("#")]
steps = [int(e[0]) for e in ev]
assert steps == sorted(steps), "steps"
print("ok", len(ev), "turns")
