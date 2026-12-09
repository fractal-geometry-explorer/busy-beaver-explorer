"""Region bits of the true run at visits (helper of verify_sweep.py; needs c/vsim.c compiled, path in VSIM)."""
# true-run R_fixed bit strings (nearest the block first) at visits from V0, using vsim output
import subprocess,sys
VSIM='./vsim'
def get(V0,NV,L0=None):
  out=subprocess.run([VSIM,str(V0),str(NV),'10','1','9310'],capture_output=True,text=True).stdout.split('\n')
  res=[]
  vis=None
  for l in out:
    if l.startswith('TAPE'):
      s=l.split()[1]
      res.append((vis,s))
    elif l.strip(): vis=int(l.split()[0])
  return res
if __name__=="__main__":
  rs=get(int(sys.argv[1]),int(sys.argv[2]))
  L0=min(len(s) for v,s in rs)
  for v,s in rs:
    Rf=s[:L0]  # from lo; fixed part
    bits=[int(Rf[i]) for i in range(L0-2,-1,-2)]  # x cells: R len odd, pairs (x,1) left->right ending at L0-1
    print(v,len(s),''.join(map(str,bits[:60])))
