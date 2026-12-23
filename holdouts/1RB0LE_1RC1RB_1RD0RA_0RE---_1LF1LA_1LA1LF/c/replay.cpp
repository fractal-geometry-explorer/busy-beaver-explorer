// replay.cpp: independent replay of the end of the run of 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF.
// Reads a saved list state, checks with the literal list program (lit.h) that `astep` fails on it and why, builds
// the tape of `cfg` (End.lean) and runs the machine's own table from it, one transition at a time, to the halt.
//   g++ -O2 -o replay replay.cpp && ./replay fail.bin 20000000000
#include "lit.h"
using namespace std;
static const char*TNF="1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF";
int main(int argc,char**argv){
  lit::AS a; long long ls; if(!lit::loadState(argv[1],a,ls)){ puts("cannot load"); return 2; }
  long long H=atoll(argv[2]);
  printf("list step %lld: kind %s, |w| %zu, |O| %zu, |s| %zu, p %d, r %d\n",ls,a.kind==0?"T":a.kind==1?"T2":"EO",a.w.size(),a.O.size(),a.s.size(),(int)a.p,(int)a.r);
  { lit::AS b; string why; bool ok=lit::astep(a,b,why); printf("literal astep: %s\n",ok?"some (the list program does NOT fail here)":("none: "+why).c_str()); }
  lit::L Lt,Rt; lit::cfg(a,Lt,Rt);
  size_t ML=(size_t)1<<27, MR=(size_t)1<<27; size_t SZ=ML+Lt.size()+Rt.size()+MR; vector<uint8_t> t(SZ,0); size_t h=ML+Lt.size();
  for(size_t i=0;i<Lt.size();i++) t[h-1-i]=Lt[i]; for(size_t i=0;i<Rt.size();i++) t[h+i]=Rt[i];
  long long ones=0; for(uint8_t v:t) ones+=v; size_t lo=h, hi=h, h0=h;
  printf("tape: %zu cells left of the head, %zu from the head on, %lld ones; state A\n",Lt.size(),Rt.size(),ones);
  int s=0; long long breaks=0;   // a break (lean/TwinE.lean of the slow twin): state D with a 1 under the head or one cell to its right
  for(long long i=0;i<H;i++){ int c=t[h]; const char*q=TNF+s*7+c*3;
    if(s==3 && (t[h]||t[h+1])){ breaks++; if(breaks<=3) printf("break %lld after %lld transitions: D> %d %d\n",breaks,i,(int)t[h],(int)t[h+1]); }
    if(q[0]=='-'){ printf("HALT: after %lld transitions the machine is in state %c reading %d, which has no transition (halting step number %lld from this tape); %lld ones on the tape; head %+ld from its start, visited %+ld .. %+ld\n",
        i,'A'+s,c,i+1,ones,(long)h-(long)h0,(long)lo-(long)h0,(long)hi-(long)h0); return 0; }
    int w=q[0]-'0'; ones+=w-c; t[h]=w; if(q[1]=='R') h++; else h--; s=q[2]-'A'; if(h<lo) lo=h; if(h>hi) hi=h;
    if(h<1||h>=SZ-1){ puts("tape end reached"); return 3; } }
  printf("no halt in %lld steps\n",H); return 1; }
