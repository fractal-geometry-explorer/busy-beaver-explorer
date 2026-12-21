import sys; sys.path.insert(0,'.')
exec(open('/tmp/fm.py').read().split("states=[")[0])
for st in sys.argv[1:]:
    c=Config.parse(st)
    try:
        S.run(m,c,stop,max_moves=200000,rotate=True); print(st,'==>',c,'|',c.steps)
    except Exception as e: print(st,'EXC',type(e).__name__,e)
