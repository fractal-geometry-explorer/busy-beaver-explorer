import sys, subprocess
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py/bbtools')
import cjump_wide as cw
cjump=cw.cjump
tm=sys.argv[1]; mx=int(float(sys.argv[2]))
s,info=cjump.accel(tm,mx,600,verbose=0)
t=''.join(map(str,s.seg(s.lo,s.hi+1))).strip('0')
print(s.steps, info['jumps'], info['steps_exact'])
open('val_'+tm[:6]+'.txt','w').write(f"{s.steps} {s.head} {s.state}\n")
# direct
o=subprocess.run(['./snap',tm,str(s.steps),'1','1'],capture_output=True,text=True).stdout.split()
st,pos,tape=o[1],int(o[2]),o[3]
i=tape.index('|'); d=tape.replace('|','')
print('direct state',st,'cjump state',chr(65+s.state),'pos',pos,s.head)
print('tape equal:', d.strip('0')==t)
