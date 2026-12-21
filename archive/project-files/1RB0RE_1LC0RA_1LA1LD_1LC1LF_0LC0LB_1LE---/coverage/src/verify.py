"""Check a deep.py checkpoint: M.bin matches the digest in meta.json, and the tail is a list of naturals."""
import os, sys, json, hashlib, gmpy2
ck = os.environ["LR_CKPT"]
if not os.path.exists(os.path.join(ck, "meta.json")):
    sys.exit(0)
m = json.load(open(os.path.join(ck, "meta.json")))
b = open(os.path.join(ck, "M.bin"), "rb").read()
M = gmpy2.from_binary(b)
assert hashlib.sha256(gmpy2.to_binary(M)).hexdigest()[:16] == m["M_sha"]
assert M.bit_length() == m["M_bits"] and all(isinstance(t, int) and t >= 0 for t in m["T"])
print("ok", m["phase"], m["M_bits"])
