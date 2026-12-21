# Lead 26: closed-jump nonhalting certificates from blockjump (thread "Emit nonhalting certificates from blockjump")

Started 2026-12-06 05:30 UTC. Plan: a generic (any machine) finder `cj.py` that, at a configuration, builds the
blockjump hub + side towers with *no* step bound: hub config cycle, every block level cyclic with all returns checked,
and the side tower closing either finitely (no outward calls) or periodically over blank tape (a level's input
signature (width, stream, assumed returns) repeats). Emits a JSON certificate; `verify_cert.py` is an independent
short checker (no import of sideacc). Works standalone; does not modify sideacc.py/driver.py, so it should not clash
with the "make blockjump generic" thread. If that thread exposes a generic machine table I can hook into its run loop.
