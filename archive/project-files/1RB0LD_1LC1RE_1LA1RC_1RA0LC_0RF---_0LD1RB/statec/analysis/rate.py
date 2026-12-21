import sys,os,json,glob,time,pickle
sys.path.insert(0,'/tmp/w/eng')
from driver2 import *
def dec(j): return ([(tuple(w),n) for w,n in j[0]],[(tuple(w),n) for w,n in j[1]],j[2],j[3])
st=json.load(open(sorted(glob.glob('/mnt/project-files/jobs/*statec-driver/gen/*/ckpt.json'))[-1]))
c=dec(st['cfg'])
t0=time.time(); n=0
while time.time()-t0<float(sys.argv[1]):
    res,cmds,c=drive2(c,100); n+=len(cmds)
    if res!='MAXCMDS': print(res); break
W=(1,0,1,1,1,1,1,1,1)
b=[x for w,x in c[1]+c[0] if x>=1000]
print('FARK',os.environ.get('FARK'),'cmds',n,'secs',time.time()-t0, 'size', size(c))
