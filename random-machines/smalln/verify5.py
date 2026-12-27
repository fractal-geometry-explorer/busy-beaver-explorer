"""longrun --verify: every finished task file in $LR_CKPT must parse and carry its header."""
import glob, os, sys
for p in glob.glob(os.path.join(os.environ.get('LR_CKPT', '.'), 'task_*.txt')):
    L = open(p).read().split('\n')
    assert L[0].startswith('# smalln N=5 S=47176870 detect_steps=2000 ngram=1 task_depth=4'), p
    assert any(l.startswith('class halt') for l in L), p
