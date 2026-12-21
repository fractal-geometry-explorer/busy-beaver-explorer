# Vampire orbits O1, O3, O4: parked 5 Dec 2026 (before any run started)

The person parked the vampire family (O1 to O4) on 5 Dec 2026 at 08:47 UTC. No job was registered and nothing was run.

Findings before parking, for whoever resumes (leads-50-20261205 items 1, 4, 10):
- Engine: vampire-halt-run/vstream.c (the O2 run, which halted at pass 731,899,010,930; files HALT, log, counts here).
- vstream keeps X_j = n_j mod 2^(KT-j+1) in a file X.bin that peaks at about 0.37*KT bits:
  O1 (KT ~7.5e11) about 35 GB, O3/O4 (KT ~2e12) about 90 GB.
  That is far over the longrun 200 MB checkpoint guidance and the 10 GB project folder limit (7.5 GB used now),
  so these runs cannot be checkpointed to /mnt/project-files as is. They need a machine with large local disk
  (and ideally the item 6 speed-up), or a different state representation.
- O2's run took ~15 min per 2^32 passes on 4 threads (solve ~500 s + stream up to ~550 s).
