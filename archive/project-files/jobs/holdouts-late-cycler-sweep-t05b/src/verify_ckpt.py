# --verify for the sweep job: results.tsv lines are well formed and every m*.bin state starts with the magic
import os, sys
d = os.environ.get('LR_CKPT', 'ckpt')
if os.path.exists(os.path.join(d, 'results.tsv')):
    for l in open(os.path.join(d, 'results.tsv')):
        f = l.rstrip('\n').split('\t')
        assert len(f) >= 3 and f[1].startswith('K='), l
for n in os.listdir(d):
    if n.startswith('m') and n.endswith('.bin'):
        assert open(os.path.join(d, n), 'rb').read(3) in (b'SW1', b'SWZ'), n
print('ok')
