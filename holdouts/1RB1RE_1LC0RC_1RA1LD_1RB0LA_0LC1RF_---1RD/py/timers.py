import sys,time
sys.path.insert(0,'.')
from xaccel import run
sys.set_int_max_str_digits(0)
D=int(sys.argv[1]); st={'prev_end':None,'ovf':0}
def nd(x): return len(str(x))-1
def cb(k,cs):
    e=cs[-1][0]
    if cs[0][0]=='aa':
        st['ovf']+=1
        mids=[n for w,n in cs[1:-1]]
        if st['ovf']%200==1 or st['ovf']<40:
            print('OVF',st['ovf'],'10^%d'%nd(k),'digits',len(cs)-2,'top',cs[-2],'zero blocks',sum(1 for n in mids if n==0),'min',min(mids) if mids else None,flush=True)
    if e!=st['prev_end'] and st['prev_end'] in ('aE4','bE4') and e not in ('aE4','bE4'):
        print('RESET at 10^%d'%nd(k),'overflow',st['ovf'],[(w,n if n<10**9 else '10^%d'%nd(n)) for w,n in cs[-5:]],flush=True)
    if st['prev_end'] not in (None,'aE4','bE4') and e in ('aE4','bE4'):
        print('  back to E4 at 10^%d'%nd(k),[(w,n if n<10**9 else '10^%d'%nd(n)) for w,n in cs[-4:]],flush=True)
    st['prev_end']=e
r=run([('<5>',2),('aE4',0)],301,10**D,cb)
print(r[0],'10^%d'%nd(r[1]),'overflows',st['ovf'])
