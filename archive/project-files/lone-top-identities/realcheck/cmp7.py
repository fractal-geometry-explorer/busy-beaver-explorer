import sys, random, subprocess
P='/home/user/busy-beaver-explorer/holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/py'
sys.path.insert(0,P)
ARGV=list(sys.argv)
exec('def real'+open('/tmp/wt/cmp.py').read().split('def real')[1].split('def model')[0])
src=open(P+'/round_check.py').read().split('real = int')[0]
src=src.replace("st['T'] += 11 + 2 * K;","FL.append(K == M(n + 1) - 4 * (v - 2)); st['T'] += 11 + 2 * K;")
FL=[]; M={'FL':FL}; exec(src,M)
random.seed(int(ARGV[1])); stats={}
for t in range(int(ARGV[2])):
    I=random.randint(0,20); g1=10418+2*I+random.choice([0,0,2*random.randint(1,300)])
    W=M['norm']([[0,g1],[1,6],[0,random.choice([random.randint(7,60),random.randint(7,3000),random.randint(7,40000)])],[1,6],[0,random.randint(7,3000)],[1,6]])
    FL.clear()
    try: rw,steps=M['predict'](W); rk='W'
    except Exception as e: rk='FAIL'; rw=None; steps=[]
    ek,ew=real(W,1,300000000)
    key=(rk, ek, rw==ew if rk=='W' and ek=='W' else None, steps.count('overe')>0, any(FL))
    stats[key]=stats.get(key,0)+1
for k,v in sorted(stats.items(),key=str): print(k,v)
