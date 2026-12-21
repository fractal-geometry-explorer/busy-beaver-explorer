exec(open('/home/user/w/s3.py').read().split("for t in 'abcdwWf'")[0])
def tr(s,stop=lambda c:False,show=True):
    c=Config.parse(s); t=[]
    try: run(m,c,stop,max_moves=20000,trace=t,rotate=True); r='ok'
    except Exception as e: r=type(e).__name__+' '+str(e)
    if show:
      for ev in t:
        if ev[0]!='step': print('   ',ev[0],ev[1],'==>',ev[2])
    print(r,c,c.steps)
    return c
