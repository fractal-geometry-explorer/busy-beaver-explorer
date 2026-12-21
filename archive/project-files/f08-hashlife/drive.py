import subprocess,sys,re,os,time
HERE=os.path.dirname(os.path.abspath(__file__))
def best_run(s,maxp=16):
    # longest periodic stretch (cells) of period p in s; return (cells,p,start,end)
    best=(0,0,0,0)
    n=len(s)
    for p in range(1,maxp+1):
        run=0;start=0
        for i in range(p,n):
            if s[i]==s[i-p]:
                run+=1
                if run+p>best[0]: best=(run+p,p,i-run-p+1,i+1)
            else: run=0
    return best
def analyse(m,T=10**7):
    out=subprocess.run([HERE+'/tapedump',m,str(T)],capture_output=True,text=True).stdout.split()
    if out[0]=='HALT': return ('HALT',out[1])
    hp=int(out[0]); s=out[2]
    L=s[:hp]; R=s[hp+1:]
    return ('ok',len(s),best_run(L),best_run(R))
if __name__=='__main__':
    for m in open(sys.argv[1]).read().split():
        print(m, analyse(m, int(sys.argv[2]) if len(sys.argv)>2 else 10**7), flush=True)
