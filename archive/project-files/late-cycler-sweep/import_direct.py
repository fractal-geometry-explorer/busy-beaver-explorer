"""Hand a direct-mode sweep checkpoint back to longrun: copies /var/tmp/sweep-direct/<job>/ckpt into
/var/tmp/longrun/<job>/<stamp>-direct/last/ with a manifest whose seq is one above the newest generation on the
mount, so the next `longrun.py run <job>` on THIS machine restores it (local copies win ties and newer seqs).
Usage: python3 import_direct.py <job> [<job> ...]   (only while no direct run of that job is going)"""
import hashlib, json, os, shutil, sys, time, glob
J = '/mnt/project-files/jobs/'
for job in sys.argv[1:]:
    src = '/var/tmp/sweep-direct/%s/ckpt' % job
    seqs = [int(os.path.basename(d)[:8]) for d in glob.glob(J + job + '/gen/*')]
    seq = max(seqs + [-1]) + 1
    dst = '/var/tmp/longrun/%s/%s-direct' % (job, time.strftime('%Y%m%dT%H%M%SZ', time.gmtime()))
    os.makedirs(dst)
    shutil.copytree(src, dst + '/last')
    files = {}
    for root, _, names in os.walk(dst + '/last'):
        for n in names:
            p = os.path.join(root, n); rel = os.path.relpath(p, dst + '/last')
            if n.startswith('.') or n.endswith(('.tmp', '.part', '~')): continue
            files[rel] = dict(sha256=hashlib.sha256(open(p, 'rb').read()).hexdigest(), size=os.path.getsize(p))
    prog = open(src + '/PROGRESS').read().strip() if os.path.exists(src + '/PROGRESS') else ''
    json.dump(dict(seq=seq, files=files, progress=prog, t=time.time(), run_s=0.0), open(dst + '/last.json', 'w'))
    print(job, 'seq', seq, prog)
