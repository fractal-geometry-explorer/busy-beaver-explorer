import fastx, time, sys, resource
t0=time.time()
try:
    for e,(cyc,a,new) in enumerate(fastx.events([26,13,9,6],int(sys.argv[1]))):
        t=(a^(a+1)).bit_length()-1
        print(e+1,f"cycles {cyc:.4e}",a.bit_length(),"bits",t,"trailing",len(new) if new else "HALT","digits",
              round(time.time()-t0),"s",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024,"MB",flush=True)
except fastx.Stuck as s: print("STUCK at level",s.args[0])
