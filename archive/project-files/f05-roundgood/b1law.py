import sys, json; sys.path.insert(0,'.')
import fast, frames
d=json.load(open('/mnt/project-files/f05-roundgood/1LC_event982.json')); tail=d['list'][2:]
for m in sys.argv[1:]:
    fr,fa,st=frames.info(m)
    print(m)
    for b1 in (4,6,8,10,12,14,16,20,30,40,41,100):
        row=[]
        for r in range(2,20,2):
            h,out=fast.run_list(fa,[b1,r]+tail,10**500,events=2)
            L=[x[2] for x in h.top]
            # find first list where block2 gone
            nb=[l[0] for l in L]
            new=L[0][0] if L[0][1]!=r-18 else None
            row.append("%d:%s"%(r, (str(L[0][0]-b1) if L[0][0]-b1>-50 else 'abs') if L[0][0]<10**6 or True else ''))
        print(" b1",b1," ".join(row).replace(str(tail[0]),'T'), flush=True)
