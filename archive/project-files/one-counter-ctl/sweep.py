import subprocess,sys,json,itertools
from multiprocessing import Pool
B=int(sys.argv[3]) if len(sys.argv)>3 else 60
KS=[0,1,2,3,4,5,6,7]; NR=9
def run(args):
    out=subprocess.run(['./occ']+[str(a) for a in args],capture_output=True,text=True,timeout=600).stdout.strip()
    return out
def one(m):
    res={'machine':m,'proved':[],'cand':[],'cap':[],'n':0}
    for k in KS:
        for rl in range(NR):
            for rr in range(NR):
                res['n']+=1
                try: x=run([m,k,rl,rr,'X',B,5000000])
                except Exception as e: res['cap'].append([k,rl,rr,'timeoutX']); continue
                if x.startswith('HALT_X'): continue
                if x.startswith('CAP'): res['cap'].append([k,rl,rr,'X']); continue
                try: t=run([m,k,rl,rr,'T',B,5000000])
                except Exception: res['cap'].append([k,rl,rr,'timeoutT']); continue
                if t.startswith('PROVED'): res['proved'].append([k,rl,rr,t]); return res
                res['cand'].append([k,rl,rr,x,t])
    return res
if __name__=='__main__':
    ms=[l.strip() for l in open(sys.argv[1]) if l.strip()]
    with Pool(4) as p, open(sys.argv[2],'w') as f:
        for r in p.imap_unordered(one,ms):
            f.write(json.dumps(r)+'\n'); f.flush()
            print(r['machine'],len(r['proved']),len(r['cand']),len(r['cap']),flush=True)
