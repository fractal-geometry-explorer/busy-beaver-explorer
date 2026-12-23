#!/usr/bin/env python3
"""Compare the near-end orbit (c/nearend.cpp) with the E events recorded by the exact jump runs (c/jump.cpp).

    g++ -O2 -fopenmp -o nearend c/nearend.cpp
    python3 py/nearend_check.py ./nearend A data/jump-events-A.txt
    python3 py/nearend_check.py ./nearend D data/jump-events-D.txt

Every recorded event (E reads the last 1: during a crossing or not, and the 16 letters nearest the head) must be
the orbit's event at the same place in the sequence.  The orbit knows nothing about list step numbers or the zone
beyond its nearest letters, so only the order and content of the events are compared.
"""
import re, subprocess, sys

exe, start, events = sys.argv[1:4]
kmax, far, parts, epochs = (sys.argv[4:8] + ["2500", "1500", "4", "200"][len(sys.argv) - 4:]) if len(sys.argv) > 4 else ["2500", "1500", "4", "200"]
rec = []
for line in open(events):
    m = re.match(r"list step (\d+): E reads the last 1, (during a crossing|no crossing), zone (\d+) letters, p \d, near (\d+)", line)
    if m:
        rec.append((int(m.group(1)), m.group(2), m.group(4)))
out = subprocess.run([exe, "events", epochs, kmax, far, parts], capture_output=True, text=True, env={"START": start}).stdout.splitlines()
orb = []
exact = 0
for line in out:
    if "from here on" in line:
        exact = len(orb)
    m = re.match(r"(back: )?E reads the last 1, (during a crossing|no crossing), near (\d+)", line)
    if m:
        orb.append((m.group(2), m.group(3), bool(m.group(1))))
bad = 0
for i, (step, kind, near) in enumerate(rec):
    if i >= len(orb) or orb[i][:2] != (kind, near):
        bad += 1
        print(f"MISMATCH at recorded event {i + 1} (list step {step}): recorded {kind}, {near}; orbit {orb[i][:2] if i < len(orb) else None}")
print(f"start {start}: {len(rec) - bad} of {len(rec)} recorded events agree (last at list step {rec[-1][0]}); "
      f"the first {exact} are from the exact start-up, the other {len(rec) - exact} from the near-end orbit; the orbit has {len(orb)} events")
for kind, near, back in orb[len(rec):len(rec) + 4]:
    print(f"  next, not yet reached by an exact run: {'(after a break) ' if back else ''}{kind}, near {near}")
for line in out:
    if "for every far part" in line or "DISAGREE" in line or "not determined" in line:
        print("  " + line)
sys.exit(1 if bad else 0)
