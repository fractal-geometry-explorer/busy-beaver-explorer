# selftest.py : positive controls. Writes synthetic snapshot files whose tapes are Thue-Morse and Fibonacci words with
# end junk, and checks that detect.py finds a fixed point for both and validate.py a chain (s applied twice) for the Fibonacci phases.
import gzip, os, json, subprocess, sys
SNAPS=os.environ.setdefault('MORPH_SNAPS','/tmp/morph/snaps'); os.makedirs(SNAPS,exist_ok=True)
out=[]; st=0; t='0'
for k in range(12):
    t=t+''.join('1' if c=='0' else '0' for c in t)
    for e in range(3): out.append('%d A R 0 %s'%(st,'11'+t+'101'+'1'*e)); st+=1
f,g='0','01'
for k in range(16):
    f,g=g,g+f; out.append('%d B L 0 %s'%(st,'1'+g)); st+=1
with gzip.open(os.path.join(SNAPS,'SELFTEST.txt.gz'),'wt') as z: z.write('\n'.join(out)+'\n')
here=os.path.dirname(os.path.abspath(__file__))
d=json.loads(subprocess.run([sys.executable,os.path.join(here,'detect.py'),'SELFTEST'],capture_output=True,text=True,cwd=here).stdout)
fp={x['group'] for x in d['found'] if x['kind']=='fixedpoint' and x['cover']>0.99}
assert fp=={'AR','BL'}, fp
open('/tmp/selftest.jsonl','w').write(json.dumps(d)+'\n')
v=subprocess.run([sys.executable,os.path.join(here,'validate.py'),'/tmp/selftest.jsonl'],capture_output=True,text=True,cwd=here).stdout.split()
assert int(v[1])>=2, v[:2]
print('selftest ok: fixed points in', sorted(fp), '; Fibonacci phase chain of length', v[1])
