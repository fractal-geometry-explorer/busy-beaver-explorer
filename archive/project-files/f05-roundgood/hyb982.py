import sys, json, time; sys.path.insert(0,'.')
import fast, hybrid, frames
d=json.load(open('/mnt/project-files/f05-roundgood/1LC_event982.json'))
fr,fa,st=frames.info('1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---')
for add in (0,16):
    l=[d['list'][0]+add]+d['list'][1:]
    t=time.time()
    h,out=fast.run_list(fa,l,10**400,events=1,cls=hybrid.Hybrid)
    print("hybrid add",add,out,[x[2][:4] for x in h.top],"%.0fs"%(time.time()-t), "next(fast, A)", d['next'][:4] if add==0 else '', flush=True)
