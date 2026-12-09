// The carry region R of 1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC with blocks B^inf to its left, every jump
// replaced by its normal return (Lean: Jump.lean `jump`), iterated with the hierarchical memo of py/accel/acc.cpp.
// Reports the number of carries (events) and jumps, and any halt.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 u128;
static int W[6][2],D[6][2],NS[6][2];
static const string RS="11101111111010111010111", RS2="11111011111010111010111010111";
static const string BW="111111111010", JW="101011101110";
enum {OK=0, EXIT=1, HALT=2, SPECIAL=3};
static long long simevents=0, simsteps=0;
static bool TOP=false; static long long topjumps=0;
string u2s(u128 v){ if(!v)return "0"; string s; while(v){s+=char('0'+(int)(v%10)); v/=10;} reverse(s.begin(),s.end()); return s;}
// one carry event on window x (cells right of x are the all-ones counter etc.)
int event(string &x){
  static vector<unsigned char> tape;
  int l=x.size(); int n=l+RS.size()+64;
  tape.assign(n,0);
  for(int i=0;i<l;i++)tape[i]=x[i]-'0';
  for(size_t i=0;i<RS.size();i++)tape[l+i]=RS[i]-'0';
  int bp=0; if(TOP){ // length of the B prefix, blocks aligned to end at l-10 (mod 12)
    int a=((l-10)%12+12)%12; bp=a; // cells [0,a) are a partial block: check them too
    for(int i=0;i<a;i++) if(tape[i]!=BW[12-a+i]-'0'){bp=0;break;}
    if(bp==a) while(bp+12<=l){ bool ok=true; for(int i=0;i<12;i++) if(tape[bp+i]!=BW[i]-'0'){ok=false;break;} if(!ok)break; bp+=12; }
  }
  int pos=l+RS.size(), hi=pos, st=1, arr=0, minpos=pos; long long t=0; int jumps=0;
  simevents++;
  while(1){
    if(TOP && st==2 && pos<=minpos && pos<=bp && pos>=12 && ((l-10-pos)%12==0) && tape[pos]==1){
      for(int i=0;i<12;i++) tape[pos-12+i]=JW[i]-'0'; tape[pos]=0; st=0; jumps++;
      // cells left of pos-12 are still B; the next minimum is pos-12
      bp=pos-12; minpos=pos-12; continue;
    }
    int r=tape[pos]; int ns=NS[st][r];
    if(ns<0){simsteps+=t; fprintf(stderr,"HALT inside an event at window cell %d of %d (top %d)\n",pos,l,(int)TOP); return HALT;}
    tape[pos]=W[st][r]; pos+=D[st][r]; st=ns; t++; if(pos<minpos)minpos=pos;
    if(pos<0){simsteps+=t; return EXIT;}
    if(pos>hi){hi=pos; if(st==1){ if(++arr==3)break; }}
    if(pos>=n-2){simsteps+=t; return SPECIAL;}
  }
  simsteps+=t;
  if(pos!=(int)(l+RS2.size())) return SPECIAL;
  for(size_t i=0;i<RS2.size();i++) if(tape[l+i]!=RS2[i]-'0') return SPECIAL;
  for(int i=0;i<l;i++) x[i]='0'+tape[i];
  topjumps+=jumps;
  return OK;
}
struct Res{ u128 c; string x; int st; };
static vector<unordered_map<string,Res>> memo; static size_t memobytes=0, memocap=4000000000ULL;
static const int L0=8;
Res G(int lev, const string &x0){
  auto it=memo[lev].find(x0); if(it!=memo[lev].end()) return it->second;
  Res R; R.c=0; R.x=x0;
  if(lev==0){
    while(1){ string y=R.x; int s=event(y); if(s!=OK){R.st=s;break;} R.x=y; R.c++; }
  } else {
    int lb=L0<<(lev-1); int la=x0.size()-lb;
    while(1){
      Res r=G(lev-1,R.x.substr(la));
      R.c+=r.c; R.x.replace(la,lb,r.x);
      if(r.st!=EXIT){R.st=r.st;break;}
      string y=R.x; int s=event(y);
      if(s!=OK){R.st=s;break;}
      R.x=y; R.c++;
    }
  }
  if(memocap && memobytes>memocap){ for(auto&m:memo) unordered_map<string,Res>().swap(m); memobytes=0; }
  memo[lev][x0]=R; memobytes += 3*x0.size()+160;
  return R;
}
int main(int argc,char**argv){
  const char*M="1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC";
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*g=M+7*s+3*r; if(g[0]=='-'){NS[s][r]=-1;continue;} W[s][r]=g[0]-'0';D[s][r]=g[1]=='R'?1:-1;NS[s][r]=g[2]-'A';}
  long long maxjumps=atoll(argv[1]); double maxsec=atof(argv[2]);
  if(getenv("MEMCAP")) memocap=(size_t)atoll(getenv("MEMCAP"));
  string R="1111101010"; u128 events=0;
  auto t0=chrono::steady_clock::now();
  int levels=1; memo.resize(40);
  long long lastj=-1;
  while(true){
    // window: R plus at least 96 cells of blocks, size L0<<(levels-1)
    // find R's left edge: the B prefix of the current tape
    while((L0<<(levels-1)) < (int)R.size()+96) levels++;
    int top=L0<<(levels-1);
    string x(top-R.size(),'0');
    for(int i=0;i<(int)x.size();i++) x[i]=BW[((i-(top-10))%12+12)%12];
    x+=R;
    // sanity: blocks aligned to end at |x|-10
    // run the top level until a jump has happened or the window needs to grow
    TOP=false;
    long long j0=topjumps;
    Res r; r.c=0; r.x=x; r.st=EXIT;
    int la=top-(L0<<(levels-2>0?levels-2:0));
    // top-level loop (as G but with TOP events and re-windowing after each top event)
    string cur=x; bool grow=false;
    while(!grow){
      if(levels>=2){ int lb=L0<<(levels-2); int a=top-lb; Res s=G(levels-2,cur.substr(a)); events+=s.c; cur.replace(a,lb,s.x);
        if(s.st==HALT){printf("HALT (sub-window) after %s events, %lld jumps\n",u2s(events).c_str(),topjumps);return 1;}
        if(s.st!=EXIT){printf("special %d in sub-window\n",s.st);return 2;} }
      TOP=true; string y=cur; int st=event(y); TOP=false;
      if(st==HALT){printf("HALT after %s events, %lld jumps\n",u2s(events).c_str(),topjumps);return 1;}
      if(st==EXIT){grow=true; levels++; break;}
      if(st!=OK){printf("special %d at top\n",st);return 2;}
      cur=y; events++; if(getenv("DBG")) fprintf(stderr,"top event %s levels %d jumps %lld\n",u2s(events).c_str(),levels,topjumps);
      // R = cur without its B prefix
      int l=cur.size(); int a=((l-10)%12+12)%12; int bp=a; bool okp=true; for(int i=0;i<a;i++) if(cur[i]!=BW[12-a+i]){okp=false;break;}
      if(okp) while(bp+12<=l && cur.compare(bp,12,BW)==0) bp+=12; else bp=0;
      if(bp<96+12){ R=cur.substr(bp); grow=true; levels++; }
      else R=cur.substr(bp);
      if(topjumps!=lastj && (topjumps<300 || topjumps%100==0)){ lastj=topjumps;
        double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
        printf("jumps %lld events %s (10^%.2f) Rlen %zu memo %zu MB sec %.0f\n",topjumps,u2s(events).c_str(),log10((double)events+1),R.size(),memobytes>>20,sec); fflush(stdout); }
      if(topjumps>=maxjumps) {printf("done\n");return 0;}
      if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>maxsec){printf("time\n");return 0;}
    }
  }
}
