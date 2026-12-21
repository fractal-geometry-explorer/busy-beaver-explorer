import sys
sys.argv=['x','1','10','60','130']
exec(open('absrun.py').read().split("seen={start.key()")[0])
import traceback
t=St(start.c,'B')
cnt=0
for trial in range(6):
    try:
        V(t,0,1); print('round ok'); break
    except Expand:
        tb=traceback.extract_tb(sys.exc_info()[2])
        f=sys.exc_info()[2]
        while f.tb_next: f=f.tb_next
        fr=f.tb_frame
        print('expand at i=',fr.f_locals.get('i'),'len',len(t.c),'n',fr.f_locals.get('n'))
        t=St(start.c+TOK['o']*(trial+1),'B')
t=St(start.c,'B')
try: V(t,0,1)
except Expand:
    import traceback; tb=sys.exc_info()[2]
    fs=[]
    while tb: fs.append((tb.tb_frame.f_code.co_name, tb.tb_lineno, tb.tb_frame.f_locals.get('i'), tb.tb_frame.f_locals.get('n'))); tb=tb.tb_next
    print(fs[-6:]); 
    print(''.join(map(str,t.c[100:])))
