// Direct stepping for py/nest.py (loaded with ctypes): a two-symbol six-state machine on a byte tape, with a tracker
// for nested anchors.
//
// A tick start at p: the head, in A, reads 0 at p and moves right onto a 1 (the step is counted, the stop is after it).
// Anchor nodes, in an order where children come before parents:
//   leaf i (type 0): occurs at every tick start at cell[i];
//   pair i (type 1, children x = cx[i], y = cy[i]): occurs when x occurs and y has occurred since the last time i
//   occurred (seen[i] = 1); y occurring sets seen[i].
// The run stops after the first step at which a node with stop[i] occurs (reason 1, io[8] = that node), at a new left
// end in state C (reason 2, if stop_event), at a step onto blank tape right of the last 1 (reason 3, if stop_edge),
// at a halt (5), at maxsteps (4), near the array edge (6).
// Measurements: for each j < nm, ml[j] += steps taken from a cell < mpl[j], mr[j] += steps taken from a cell > mpr[j].
// cnt[i] += occurrences of node i. Tick starts at cells that are no leaf are recorded in rec (last 4096, io[9] counts).
// occout: the nodes occurring at the stopping step.
// io: [0]=h [1]=q [2]=steps [4]=lo [5]=hi [6]=reason [7]=last1 [8]=stopping node [9]=recorded tick starts
#include <stdlib.h>
typedef long long ll;
static int T[6][2][3]; static int init=0;
static void setup(const char*m){for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+7*s+3*r; if(p[2]=='-'){T[s][r][2]=-1;continue;} T[s][r][0]=p[0]-'0'; T[s][r][1]=p[1]=='R'?1:-1; T[s][r][2]=p[2]-'A';}init=1;}
void nrun(const char*m, unsigned char*tape, ll n, ll*io, ll maxsteps,
          int nn, const int*type, const ll*cell, const int*cx, const int*cy, int*seen, const int*stop, ll*cnt,
          int nm, const ll*mpl, const ll*mpr, ll*ml, ll*mr, ll*rec, int stop_event, int stop_edge, int*occout){
  if(!init) setup(m);
  ll h=io[0]; int q=(int)io[1]; ll lo=io[4], hi=io[5], last1=io[7], nrec=io[9]; ll st=0; int reason=4; int who=-1;
  int *occ=(int*)malloc(sizeof(int)*(nn>0?nn:1));
  while(st<maxsteps){
    int r=tape[h]; int nq=T[q][r][2]; if(nq<0){reason=5;break;}
    int w=T[q][r][0], d=T[q][r][1]; ll h0=h;
    for(int j=0;j<nm;j++){ if(h0<mpl[j]) ml[j]++; if(h0>mpr[j]) mr[j]++; }
    tape[h]=w; if(w && h>last1) last1=h;
    if(!w && r && h==last1){ while(last1>0 && !tape[last1]) last1--; }
    h+=d; st++;
    int ev=0;
    if(h<lo){ lo=h; if(nq==2 && stop_event) ev=1; }
    if(h>hi) hi=h;
    int tk = (q==0 && r==0 && d==1 && tape[h]==1);
    q=nq;
    if(tk){
      int isleaf=0;
      for(int i=0;i<nn;i++){
        if(type[i]==0){ occ[i]=(cell[i]==h0); if(occ[i]) isleaf=1; }
        else { int o = occ[cx[i]] && seen[i]; if(o) seen[i]=0; if(occ[cy[i]]) seen[i]=1; occ[i]=o; }
        if(occ[i]){ cnt[i]++; if(stop[i] && who<0) who=i; }
      }
      if(!isleaf){ rec[nrec & 4095]=h0; nrec++; }
      if(who>=0){ for(int i=0;i<nn;i++) occout[i]=occ[i]; reason=1; break; }
    }
    if(ev){reason=2;break;}
    if(stop_edge && d==1 && h>last1 && tape[h]==0 && h>=hi){reason=3;break;}
    if(h<2||h>n-3){reason=6;break;}
  }
  free(occ);
  io[0]=h; io[1]=q; io[2]=st; io[4]=lo; io[5]=hi; io[6]=reason; io[7]=last1; io[8]=who; io[9]=nrec;
}
