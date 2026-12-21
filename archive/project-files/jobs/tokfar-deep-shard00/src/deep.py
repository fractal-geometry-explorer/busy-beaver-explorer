# Deeper token-DFA search (lazy DFS, 300k nodes per job) for one shard of open holdouts; longrun checkpoint contract.
import sys, os, json, subprocess, time
shard = sys.argv[1]; NODES = sys.argv[2] if len(sys.argv) > 2 else '300000'
ck = os.environ.get('LR_CKPT', '/tmp/ck'); os.makedirs(ck, exist_ok=True)
deadline = float(os.environ.get('LR_DEADLINE', time.time() + 1e9))
res_path = os.path.join(ck, 'results.json')
res = json.load(open(res_path)) if os.path.exists(res_path) else {}
ms = [l.strip() for l in open(shard) if l.strip()]
schemes = [('cells', '1', '8'), ('zr', '1', '7'), ('zr', '2', '6'), ('or', '1', '7'), ('or', '2', '6'), ('rle', '2', '6')]
def save():
    tmp = res_path + '.tmp'; json.dump(res, open(tmp, 'w')); os.replace(tmp, res_path)
last = time.time()
for m in ms:
    for mir in (0, 1):
        for s, K, N in schemes:
            key = '%s|%d|%s%s' % (m, mir, s, K)
            if key in res: continue
            if time.time() > deadline - 240:
                save()
                while True: time.sleep(30)  # let the wrapper stop us at the deadline
            dfa = os.path.join(ck, 'closed_%s_%d_%s%s.dfa' % (m, mir, s, K))
            try:
                o = subprocess.run(['./tokfar', m, str(mir), s, K, N, '2000000', NODES, dfa], capture_output=True, text=True, timeout=600).stdout.strip()
            except subprocess.TimeoutExpired:
                o = 'TIMEOUT'
            res[key] = o
            if time.time() - last > 180: save(); last = time.time()
save(); sys.exit(0)
