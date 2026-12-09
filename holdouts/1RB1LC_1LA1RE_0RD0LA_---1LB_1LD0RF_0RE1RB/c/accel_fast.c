// Direct stepping for py/accel.py (loaded with ctypes): runs 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB (or the machine
// passed) on a byte tape until a tick start at the base cell, an event (a new left end in state C), a right-end arrival,
// a halt or a step limit. The tape is a byte array; positions are array indices.
// stop reasons: 1 tick start at b (A reads 0 at b, moves right onto a 1), 2 new left end in state C,
// 3 head steps right past the last 1 (right-end arrival), 4 maxsteps, 5 halt, 6 near array edge
// out[0]=h out[1]=q out[2]=steps out[3]=left_steps (h0<b) out[4]=lo out[5]=hi out[6]=reason out[7]=last1
typedef long long ll;
static int T[6][2][3]; static int init=0;
static void setup(const char*m){for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+7*s+3*r; if(p[2]=='-'){T[s][r][2]=-1;continue;} T[s][r][0]=p[0]-'0'; T[s][r][1]=p[1]=='R'?1:-1; T[s][r][2]=p[2]-'A';}init=1;}
void frun(const char*m, unsigned char*tape, ll n, ll*io, ll maxsteps, ll b, int stop_tick, int stop_event, int stop_edge){
  if(!init) setup(m);
  ll h=io[0]; int q=(int)io[1]; ll lo=io[4], hi=io[5], last1=io[7]; ll st=0, ls=0; int reason=4;
  while(st<maxsteps){
    int r=tape[h]; int nq=T[q][r][2]; if(nq<0){reason=5;break;}
    int w=T[q][r][0], d=T[q][r][1]; ll h0=h;
    tape[h]=w; if(w && h>last1) last1=h;
    if(!w && r && h==last1){ while(last1>0 && !tape[last1]) last1--; }
    if(h0<b) ls++;
    h+=d; st++;
    if(h<lo){ lo=h; if(nq==2 && stop_event){q=nq; reason=2; break;} }
    if(h>hi) hi=h;
    if(stop_tick && q==0 && r==0 && h0==b && d==1 && tape[h]==1){q=nq; reason=1; break;}
    q=nq;
    if(stop_edge && d==1 && h>last1 && tape[h]==0 && h>=hi){reason=3;break;}
    if(h<2||h>n-3){reason=6;break;}
  }
  io[0]=h; io[1]=q; io[2]=st; io[3]=ls; io[4]=lo; io[5]=hi; io[6]=reason; io[7]=last1;
}
