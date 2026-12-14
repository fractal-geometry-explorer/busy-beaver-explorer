"""Event engine for the two base-4 wall counters (14 December 2026).

    1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---  (sea of 100, walls S0..S3)  engine: py/event_engine.py here
    1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA  (sea of 110, walls W0..W3)  engine: its own py/event_engine.py

A plain sweep (the carry reaches only standard digits, none with a small run) is base-4 addition plus a fixed
change of the runs, so N plain sweeps are applied at once in closed form, steps included.  Every other sweep is one
exact digits.py sweep (long carry chains of big-run digits are cut out and put back; their cost is read off two
extra symbolic sweeps).  event_driver.py adds period jumps for local cycles that repeat with a constant run drift.

usage: python3 event_hunt.py test  m1|m2 EVENTS     engine with and without period jumps against plain digits.py
                                                    sweeps from the sample at 3e7 steps (at every landing point)
       python3 event_hunt.py cross m1|m2            from 3e7 steps to the saved deep state (py/state_*.json of the
                                                    macro runs): same state, last run and step count?
       python3 event_hunt.py run   m1|m2 TARGET_CYCLES SECONDS   from the saved deep state; prints top events
"""
import os, sys, json, time, importlib.util
sys.set_int_max_str_digits(0)
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from event_driver import Run
DIRS={'m1':HERE, 'm2':os.path.join(HERE,'..','..','1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA','py')}
STATES={'m1':'state_2.88e90.json','m2':'state_4.79e63.json'}
def engine(which):
    spec=importlib.util.spec_from_file_location('event_engine_'+which, os.path.join(DIRS[which],'event_engine.py'))
    E=importlib.util.module_from_spec(spec); spec.loader.exec_module(E); return E
def sample(E, steps=3e7):
    last=None
    for step,cells in E.DG.direct_samples(E.S, steps): last=(step,cells)
    a=E.S.parse_cells(last[1]); return list(a[1]),a[2],a[3],last[0]
def lg(x): return x.bit_length()*0.30103
def main():
    cmd,which=sys.argv[1],sys.argv[2]; E=engine(which)
    if cmd=='test':
        D,L,end,T=sample(E); nev=int(float(sys.argv[3]))
        R0=Run(E,D,L,end,T,0,jumps=False); lands={}
        for _ in range(nev):
            r=R0.step()
            if r: print('STOP',r[0]); break
            lands[R0.sw]=(tuple(R0.D),R0.L,R0.T)
        R=Run(E,D,L,end,T,0)
        while not R.step(R0.sw): pass
        st=(False,D,L,end); TT=T; bad=0
        for i in range(1,R0.sw+1):
            r=E.S.sweep(st,carry=(E.CW,)); st=r[1]; TT+=r[2]
            if i in lands and lands[i]!=(tuple(st[1]),st[2],TT): bad+=1
        print(f'{len(lands)} landing points over {R0.sw} sweeps against plain sweeps: {bad} mismatches; '
              f'with period jumps ({R.pjumps} jumps, {R.pjump_periods} periods): '
              f'{"same end state" if (R.D,R.L,R.T)==(R0.D,R0.L,R0.T) else "DIFFERENT end state"}')
    elif cmd=='cross':
        js=json.load(open(os.path.join(DIRS[which],STATES[which]))); target=int(js['sweeps'])
        D,L,end,T=sample(E); R=Run(E,D,L,end,T,0); t=time.time()
        while not R.step(target): pass
        same=(R.T==int(js['steps']), [(w,str(x)) for w,x in R.D]==[tuple(x) for x in js['digits']], str(R.L)==js['last'])
        print(f'{time.time()-t:.0f} s, {R.events} exact events, {R.pjumps} period jumps: steps {same[0]}, digits {same[1]}, last run {same[2]}')
    elif cmd=='run':
        js=json.load(open(os.path.join(DIRS[which],STATES[which])))
        R=Run(E,[(w,int(x)) for w,x in js['digits']],int(js['last']),js['end'],int(js['steps']),0)
        target=int(float(sys.argv[3])); secs=float(sys.argv[4]); t=time.time(); cyc=0
        while cyc<target and time.time()-t<secs:
            r=R.step()
            if r: print('STOP',r[0]); break
            pre=R.pre[0]
            if which=='m1':
                n=len(pre); j=0
                while j<n and pre[n-1-j][0]=='S3': j+=1
                if n-1-j==0 or (n-1-j==1 and pre[1][0]=='S'): cyc+=1
            elif sum(w=='U' for w,_ in R.D)>sum(w=='U' for w,_ in pre)+1: cyc+=1
            if len(R.D)<len(pre):
                p=0
                while p<len(R.D) and R.D[p]==pre[p]: p+=1
                if p<=20: print(f'cycle {cyc} steps~10^{lg(R.T):.1f}: merge at index {p}:',
                                ' '.join('[%s]%s'%(x if x<10**9 else 'B',w) for w,x in pre[max(0,p-1):p+3]))
        print(f'end: cycle {cyc}, steps~10^{lg(R.T):.1f}, {len(R.D)} digits')
main()
