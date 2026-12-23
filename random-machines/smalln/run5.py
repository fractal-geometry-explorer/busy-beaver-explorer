"""Driver for the N = 5 enumeration under the project's longrun tool (checkpoint contract: one finished
result file per task in $LR_CKPT, written atomically by smalln -o; a rerun skips finished tasks).
usage: run5.py part parts [tasks]     runs the tasks i < tasks (default 400) with i % parts == part"""
import os, subprocess, sys
part, parts = int(sys.argv[1]), int(sys.argv[2]); M = int(sys.argv[3]) if len(sys.argv) > 3 else 400
ck = os.environ.get('LR_CKPT', '.')
mine = [i for i in range(M) if i % parts == part]
for n, i in enumerate(mine):
    out = os.path.join(ck, 'task_%04d.txt' % i)
    if not os.path.exists(out):
        subprocess.run(['./smalln', '5', '-d', '-c', '2000', '-t', '4', '-i', str(i), '-m', str(M), '-o', out], check=True)
    tmp = os.path.join(ck, 'PROGRESS.tmp')
    open(tmp, 'w').write('%d of %d tasks done (part %d of %d)\n' % (n + 1, len(mine), part, parts))
    os.rename(tmp, os.path.join(ck, 'PROGRESS'))
