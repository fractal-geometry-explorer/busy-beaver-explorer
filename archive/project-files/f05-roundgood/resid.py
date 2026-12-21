import sys, json; sys.path.insert(0,'.')
import fast, frames
d=json.load(open('/mnt/project-files/f05-roundgood/1LC_event982.json'))
tail=d['list'][2:]
for m in sys.argv[1:]:
    fr,fa,st=frames.info(m)
    for b1 in (4,6,8,10,12,14):
        row=[]
        for r in range(2,20,2):
            res=[]
            for add in (0,16):
                h,out=fast.run_list(fa,[b1+add,r]+tail,10**500,events=3)
                res.append([x[2][:2] for x in h.top[:3]] if out=='events' else out)
            A,C=res
            ok = isinstance(A,list) and isinstance(C,list) and all(c[0]==a[0]+16 and c[1:]==a[1:] for a,c in zip(A,C))
            row.append("%d:%s"%(r,"ok" if ok else "PART"))
        print(m[-6:], "b1",b1," ".join(row), flush=True)
