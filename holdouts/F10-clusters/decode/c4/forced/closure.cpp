// Worklist closure of a window rule under the generation map F of 1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC.
// A rule is a set of windows of L neighbouring payoffs, written relative to M; payoffs >= M+B are one symbol ("large").
// All windows with no entry below M are allowed from the start. Every window found is placed into R random allowed
// sequences (extended left until L-1 entries >= M, so the join with the flat starting queue is allowed too), F is applied, and new
// windows of the output are added. When the list is used up, whole passes over all windows follow. DONE when PASSES
// passes in a row find nothing (looks closed; sampling, not a proof), when a payoff falls to M-FL or lower, when the
// tape leaves the normal shape, or at MAXW windows.
// usage: closure L B M FL R PASSES MAXW SEED MAXSEC   (MAXSEC 0: no limit).  Checkpoint contract of longrun: LR_CKPT, LR_DEADLINE.
#include "forced.h"
#include <unordered_map>
#include <string>
#include <chrono>
#include <ctime>
#include <cstring>
#include <unistd.h>
#include <csignal>
typedef unsigned long long u64; typedef unsigned u32;
static int L,B,M,FL,RR,PASSES,ZERO; static u64 MAXW,SEED; static u64 MASK; // node mask: L-1 symbols of 5 bits
static unordered_map<u64,u32> nx,pv; static vector<u64> W;
struct St{ u64 pos,pass,quiet,newpass,runs,dead,rng; int floor; int over; } st;
static vector<string> notes; static volatile sig_atomic_t term=0;
static u64 rnd(){ u64 z=(st.rng+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31); }
static bool allhigh(u64 k,int n){ for(int i=0;i<n;i++){ if((int)(k&31)<ZERO)return false; k>>=5; } return true; }
static bool addw(u64 w){ // w: L symbols, oldest in the high bits
  u64 a=w>>5; int s=w&31; u32&x=nx[a]; if(x>>s&1)return false; x|=1u<<s; u64 b=w&MASK; int t=(w>>(5*(L-1)))&31; pv[b]|=1u<<t; W.push_back(w); return true; }
static int freesym(){ u64 r=rnd(); int s=(r&3)?(r>>8)%3:(r>>8)%(B+1); return ZERO+min(s,B); }
static int pick(unordered_map<u64,u32>&T,u64 k){ auto it=T.find(k); u32 m=it==T.end()?0:it->second; bool h=allhigh(k,L-1);
  if(h&&(!m||rnd()%2))return freesym(); if(!m)return -1; if(rnd()%3==0)return __builtin_ctz(m); int c=__builtin_popcount(m),j=rnd()%c; while(j--)m&=m-1; return __builtin_ctz(m); }
static string dir;
static void wr(const char*n,const string&s){ string p=dir+"/"+n,t=p+".tmp"; FILE*f=fopen(t.c_str(),"wb"); if(!f||fwrite(s.data(),1,s.size(),f)!=s.size()||fflush(f)||fsync(fileno(f))||fclose(f)){perror("ckpt");exit(1);} rename(t.c_str(),p.c_str()); }
static string line(){ char b[400]; snprintf(b,400,"L %d B %d M %d: windows %zu, pos %llu, pass %llu, quiet %llu, new in pass %llu, runs %llu, dead %llu, floor %d%s",L,B,M,W.size(),st.pos,st.pass,st.quiet,st.newpass,st.runs,st.dead,st.floor,st.over==1?" CLOSED-LOOKING":st.over==2?" FLOOR BROKEN":st.over==3?" TOO MANY WINDOWS":""); return b; }
static void save(){ string s((char*)&st,sizeof st); u64 n=W.size(); s.append((char*)&n,8); s.append((char*)W.data(),8*n); u64 h=1469598103934665603ULL; for(u64 w:W){h^=w;h*=1099511628211ULL;} s.append((char*)&h,8); string t; for(auto&x:notes)t+=x+"\n"; if(dir.empty())return; wr("NOTES.txt",t); wr("PROGRESS",line()+"\n"); wr("state.bin",s); wr("COMMIT","ok\n"); }
static bool load(){ FILE*f=fopen((dir+"/state.bin").c_str(),"rb"); if(!f)return false; u64 n,h,g=1469598103934665603ULL; if(fread(&st,sizeof st,1,f)!=1||fread(&n,8,1,f)!=1)exit(1); vector<u64>V(n); if(n&&fread(V.data(),8,n,f)!=n)exit(1); if(fread(&h,8,1,f)!=1)exit(1); fclose(f); for(u64 w:V){g^=w;g*=1099511628211ULL;addw(w);} if(g!=h||W.size()!=n){fprintf(stderr,"bad checkpoint\n");exit(1);} f=fopen((dir+"/NOTES.txt").c_str(),"r"); char b[4000]; if(f){while(fgets(b,4000,f)){b[strcspn(b,"\n")]=0;notes.push_back(b);}fclose(f);} return true; }
static void note(const string&s){ notes.push_back(line()+" | "+s); puts(notes.back().c_str()); fflush(stdout); }
static bool process(u64 w){ // one random allowed sequence through w (w=~0: free start); returns false on a stop condition
  vector<int> S; if(w!=~0ULL) for(int i=L-1;i>=0;i--)S.push_back((w>>(5*i))&31); else for(int i=0;i<L;i++)S.push_back(freesym());
  vector<int> left; u64 k=0; for(int i=0;i<L-1;i++)k=k<<5|S[i]; int n=0; while(!allhigh(k,L-1)||n<4){ if(n++>70){st.dead++;return true;} int s=pick(pv,k); if(s<0){st.dead++;return true;} left.push_back(s); k=(k>>5)|((u64)s<<(5*(L-2))); }
  vector<int> A(left.rbegin(),left.rend()); A.insert(A.end(),S.begin(),S.end()); k=0; for(int i=L-1;i>=1;i--)k=k<<5|S[L-i]; k&=MASK;
  for(int i=0;i<18;i++){ int s=pick(nx,k); if(s<0){st.dead++;break;} A.push_back(s); k=(k<<5|s)&MASK; }
  vector<int> T,o; for(int s:A)T.push_back(s-ZERO>=B?M+B+(rnd()%2?rnd()%4:rnd()%22):M+s-ZERO); bool ok=runf(M,rnd()%10,T,o); st.runs++;
  int mn=1<<30; size_t e=ok?o.size():o.size()-1; for(size_t i=0;i<e;i++)mn=min(mn,o[i]-M);
  if(!ok||mn<=-FL||mn<st.floor){ st.floor=ok?min(st.floor,mn):-99; string x=ok?"new floor; input:":"NORMAL SHAPE LOST; input:"; for(int t:T)x+=" "+to_string(t-M); x+=" ; output:"; for(int t:o)x+=" "+to_string(t-M); note(x); if(!ok||mn<=-FL){st.over=2;return false;} }
  u64 q=0; for(size_t i=0;i<o.size();i++){ int s=ZERO+min(o[i]-M,B); q=(q<<5|s)&((MASK<<5)|31); if((int)i>=L-1&&!allhigh(q,L)&&addw(q))st.newpass++; } return true; }
int main(int c,char**v){ if(c<10){puts("usage: see source");return 1;} L=atoi(v[1]);B=atoi(v[2]);M=atoi(v[3]);FL=atoi(v[4]);RR=atoi(v[5]);PASSES=atoi(v[6]);MAXW=strtoull(v[7],0,10);SEED=strtoull(v[8],0,10);double maxs=atof(v[9]); ZERO=FL; if(L>12||L<2||FL+B>31||M-FL<2){puts("bad parameters");return 1;} MASK=(1ULL<<(5*(L-1)))-1;
  signal(SIGTERM,[](int){term=1;}); const char*d=getenv("LR_CKPT"); if(d)dir=d; const char*dl=getenv("LR_DEADLINE"); double dead=dl?atof(dl):0; auto now=[]{return (double)time(0);};
  memset(&st,0,sizeof st); if(dir.empty()||!load()){ memset(&st,0,sizeof st); st.rng=SEED*1000003; for(int i=0;i<20000;i++)if(!process(~0ULL))break; note("after 20000 free starts"); }
  double t0=now(),last=t0,lp=t0; u64 cn=0;
  while(!st.over){ if(st.pos>=W.size()){ // pass finished
      if(W.empty()){for(int i=0;i<20000&&process(~0ULL);i++);continue;}
      st.pass++; if(st.newpass==0)st.quiet++; else st.quiet=0; if(st.pass<6||st.pass%5==0||st.quiet)note("pass end"); st.newpass=0; st.pos=0; if(st.quiet>=(u64)PASSES){st.over=1;break;} for(int i=0;i<20000&&process(~0ULL);i++); continue; }
    u64 w=W[st.pos++]; for(int r=0;r<RR&&!st.over;r++)process(w); if(W.size()>MAXW)st.over=3;
    if(++cn%256==0){ double t=now(); if(t-last>=120){save();last=t;} if(!d&&t-lp>=15){puts(line().c_str());fflush(stdout);lp=t;} if(term||(dead&&t>dead-90)||(maxs>0&&t-t0>maxs)){save();puts(line().c_str());return 5;} } }
  note("END"); save(); return 0; }
