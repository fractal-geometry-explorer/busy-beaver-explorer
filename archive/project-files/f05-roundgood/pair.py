import sys; sys.path.insert(0,'.')
import fast, frames
fr,fa,st=frames.info(sys.argv[1])
base=eval(sys.argv[2]); n=int(sys.argv[3])
for add in (0,16):
    l=[base[0]+add]+base[1:]
    h,out=fast.run_list(fa,l,10**60,events=n)
    print(add,out,[x[2][:5] for x in h.top[:n+1]], "F",len(h.fev))
