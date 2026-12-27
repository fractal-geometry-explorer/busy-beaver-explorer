// fastcfg.cpp: runcfg with seas crossed in one move.
//   fastcfg NSTEPS < file     each line "L R" (cells left of the head; cells from the head on, - for none), head in A.
//   prints "HALT cfg INDEX at STEP" for lines that halt within NSTEPS steps.
// The tape is two stacks of items, nearest the head on top: a bit, or a block (10)^k on the left, (01)^k on the right.
// A entering (01)^k leaves (10)^k behind it; D entering (10)^k on its last cell leaves (01)^k (PassRules.lean:
// carry_sea, left_sea).  Everything else is single steps.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
typedef long long ll;
static const int W[6][2]={{1,1},{1,0},{1,1},{1,0},{0,0},{0,0}};
static const int Dm[6][2]={{1,1},{1,1},{-1,1},{-1,-1},{1,-1},{1,0}};
static const int S[6][2]={{1,5},{2,0},{3,4},{4,4},{0,3},{1,-1}};
struct Stack{ std::vector<ll> v; // 0,1 bits; x>=2: block of x-1 units
  inline void pushbit(int b){ if(b==0 && !v.empty() && v.back()==1){ v.pop_back(); if(!v.empty()&&v.back()>=2) v.back()++; else v.push_back(2);} else v.push_back(b);} 
  inline void pushblock(ll k){ if(!v.empty()&&v.back()>=2) v.back()+=k; else v.push_back(k+1);} 
  inline bool topblock()const{ return !v.empty()&&v.back()>=2; }
  inline int pop(){ if(v.empty()) return 0; ll t=v.back(); if(t<2){ v.pop_back(); return (int)t;} if(t==2) v.back()=1; else { v.back()=t-1; v.push_back(1);} return 0; }
};

// ---- many ticks at once (the counter tick rule of passes.py counter) ----
// At a marker turn (E reads 0) with the cells after the head 1 (01)^w, w >= 1, followed by digits 00 01 / 00 11 /
// 00 10 on the pair grid with seas between them: k ticks move the head 2k cells right and add k to the digit
// values in base 3 (lowest first).  k is kept below the first carry out of the digits read, so nothing beyond
// them is touched.  Returns k (0 if the shape does not fit).
typedef __int128 big;
static void pbig(big x){ char b[64]; int n=0; if(x==0){putchar('0');return;} while(x>0){ b[n++]='0'+(int)(x%10); x/=10;} while(n--) putchar(b[n]); }
static ll bulkticks(Stack&L,Stack&R,ll&ticks,big&cost){
  size_t rn=R.v.size(); if(rn<2||R.v[rn-1]!=1||R.v[rn-2]<3) return 0;
  ll w0=R.v[rn-2]-1; R.v.pop_back(); R.v.pop_back();
  static int dv[40]; static ll sea[41]; int P=0; ll pw=1, val=0;
  // read digits
  while(P<38){
    // sea before the digit was already taken for P==0; for later digits take blocks
    ll ws=0; if(P>0){ while(R.topblock()){ ws+=R.v.back()-1; R.v.pop_back(); } }
    // a pair 00
    size_t n=R.v.size(); if(n<2||R.v[n-1]!=0||R.v[n-2]!=0){ if(ws) R.pushblock(ws); break; }
    // the value pair
    int x,y;
    if(n>=3&&R.v[n-3]>=2){ x=0;y=1; }               // 00 01 with the 01 merged into the next sea
    else if(n>=4&&R.v[n-3]==1&&R.v[n-4]==1){ x=1;y=1; } // unreachable form (1 then 1 unmerged before 0): kept for safety
    else { x=-1; y=-1; }
    // generic: pop the two 0s, then two cells
    R.v.pop_back(); R.v.pop_back(); int c1=R.pop(); int c2=R.pop(); (void)x; (void)y;
    int code = c1*2+c2; // 01->1 (a), 11->3 (b), 10->2 (c), 00->0 (z)
    if(code==0){ // z: put back, stop
      R.pushbit(c2); R.pushbit(c1); R.pushbit(0); R.pushbit(0); if(ws) R.pushblock(ws); break; }
    sea[P]=ws; dv[P]= code==1?0: code==3?1:2; val+=dv[P]*pw; pw*=3; P++;
  }
  ll k=0;
  if(P>0){ k=pw-1-val; if(k>w0) k=w0; if(k<0) k=0; }
  // add
  ll nv=val+k; for(int i=0;i<P;i++){ dv[i]=(int)(nv%3); nv/=3; }
  // push back, far to near
  for(int i=P-1;i>=0;i--){ int c1= dv[i]==0?0:1, c2= dv[i]==2?0:1; R.pushbit(c2); R.pushbit(c1); R.pushbit(0); R.pushbit(0); if(i>0&&sea[i]) R.pushblock(sea[i]); }
  if(w0-k>0) R.pushblock(w0-k);
  R.pushbit(1);
  if(k>0){ L.pushbit(0); if(k>1) L.pushblock(k-1); L.pushbit(1); ticks+=k;
    // steps: a tick with main sea w, j digits of value 2 passed and turn digit d (0 or 1) costs
    //   4 (w + seas before digits 2..j+1) + 8 j + (d ? 14 : 6)
    cost = (big)4*((big)k*w0 - (big)k*(k-1)/2);
    ll p3=1, S=0; // p3 = 3^j
    for(int j=0;j<P;j++){ if(j>0) S+=sea[j];
      for(int d=0;d<2;d++){ // x in [val, val+k) with x mod 3^(j+1) == d*3^j + 3^j-1
        ll m=p3*3, r=d*p3+p3-1; // count = floor((hi-r)/m) - floor((lo-1-r)/m) with floors toward -inf
        ll lo=val, hi=val+k-1; auto fl=[&](ll a){ return a>=0? a/m : -((-a+m-1)/m); };
        ll cnt=fl(hi-r)-fl(lo-1-r);
        cost += (big)cnt*(4*S+8*j+(d?14:6)); }
      p3*=3; }
  }
  return k;
}

static int peekcells(const Stack&R,int cur,char*out,int n){ // cells from the head on
  int k=0; out[k++]='0'+cur; for(int i=(int)R.v.size()-1;i>=0&&k<n;i--){ ll x=R.v[i]; if(x<2) out[k++]='0'+(int)x; else for(ll q=0;q<x-1&&k<n;q++){ out[k++]='0'; if(k<n) out[k++]='1'; } }
  while(k<n) out[k++]='0'; out[k]=0; return k; }
static const char* WORDS[]={"101","1000","10010","10011","11"}; static ll wcnt[2][6]; static big wfirst[2][6];

#include <unordered_set>
#include <string>
// The cells right of the head at a marker turn, cut into words, in two ways (runw):
//   naive: greedy carry words, where 000 (which turns the carry) counts as a word of 3 cells;
//   carry: the frame a carry keeps, where every word that starts with 00 is a digit of 4 cells, because the carry
//          turns on it until its value is 2 and then passes all 4 cells.
struct CutStat{ std::unordered_set<std::string> g2,g3,g5,g7; ll turns=0,withH=0; };
static CutStat cutst[2];
static void cutwords(const std::vector<char>&b,size_t n,bool carry,std::string&w){ w="^"; size_t p=0;
  while(p<n){ char c;
    if(b[p]==0){ if(b[p+1]==1){c='s';p+=2;} else if(carry){ c="zacb"[b[p+2]*2+b[p+3]]; p+=4; } else if(b[p+2]==0){c='t';p+=3;} else { c=b[p+3]?'b':'c'; p+=4; } }
    else { if(b[p+1]==1){c='H';p+=2;} else if(b[p+2]==1){c='m';p+=3;} else if(b[p+3]==0){c='x';p+=4;} else if(b[p+4]==0){c='y';p+=5;} else {c='Z';p+=5;} }
    w.push_back(c); }
  w.push_back('$'); }
static void wordstat(const Stack&R){ static std::vector<char> b; static std::string w; b.clear();
  for(int i=(int)R.v.size()-1;i>=0;i--){ ll x=R.v[i]; if(x<2) b.push_back((char)x); else { ll u=x-1; if(u>4) u=4; for(ll q=0;q<u;q++){ b.push_back(0); b.push_back(1);} } }
  while(!b.empty()&&b.back()==0) b.pop_back(); size_t n=b.size(); for(int i=0;i<6;i++) b.push_back(0);
  for(int k=0;k<2;k++){ CutStat&c=cutst[k]; cutwords(b,n,k==1,w); c.turns++; if(w.find('H')!=std::string::npos) c.withH++;
    for(size_t i=0;i+2<=w.size();i++) c.g2.insert(w.substr(i,2)); for(size_t i=0;i+3<=w.size();i++) c.g3.insert(w.substr(i,3));
    for(size_t i=0;i+5<=w.size();i++) c.g5.insert(w.substr(i,5)); for(size_t i=0;i+7<=w.size();i++) c.g7.insert(w.substr(i,7)); } }
static char Lb[4000000],Rb[4000000];
static void dump(const Stack&R){ for(int i=(int)R.v.size()-1;i>=0;i--){ ll t=R.v[i]; if(t<2) putchar('0'+(int)t); else for(ll j=0;j<t-1;j++){putchar('0');putchar('1');} } }
// Any run mode with a fifth argument (fastcfg runq START NSTEPS bulk): many counter ticks at once.  At a marker turn
//   whose right side is 1 (01)^w and grid digits, k ticks are one base-3 addition (bulkticks below); everything
//   else is played as before.  NSTEPS then limits only the steps played one by one; the step numbers printed are
//   exact totals.  Checked against the plain run by passes.py bulkcheck.
// fastcfg clean NSTEPS < file    for each line, the first marker turn (E reads 0) at which the tape is 0 (10)^m, the head,
//   then a clean digit list (seas (01)^k and digits 00 01 / 00 11 / 00 10 on one pair grid): "CLEAN cfg INDEX at STEP marker m".
// fastcfg resets K NSTEPS < file  for each line, its first K reset sweeps (E reads 0, only 0s to its left): step and
//   the cells right of the head.
// fastcfg run START NSTEPS  : the run from blank tape; at each reset sweep (E reads 0, nothing but 0s to its left)
//   prints the step and the cells right of the head.
// fastcfg runv START NSTEPS : the same run; at each reset sweep the step and the stack items right of the head, nearest first
//   (0 or 1: a cell; x >= 2: the block (01)^(x-1)).
// fastcfg runq START NSTEPS : the same run, one line per 1024 reset sweeps.
// fastcfg runw START NSTEPS : counts the carry words that start with 1 (read right after E read a 0, or in mid
// carry), and at power-of-two resets, for two ways to cut the right side at E-reads-0 turns into words (cutwords
// above; seas capped at 4 pairs), the number of word patterns and of turns with the halting word 11 in the cut.
// runq saves and resumes its state when $LR_CKPT is set (tools/longrun); $FAR_TARGET is the step count to stop at.
// fastcfg runh START NSTEPS : the same run; at each reset sweep the step and a 64-bit hash of the cells right of the head.
// fastcfg runb START NSTEPS : the same run; whenever a low digit of value 1 has run out (E reads 0 before 1 00 11),
//   with inner marker m, leftmost sea m+q and k walls, the ratio (m + 2*3^k)/(m+q+1); prints each new largest
//   ratio and the first 200 above 0.6.
// ---- save points for runq under the longrun wrapper: state in $LR_CKPT/state.txt, stop at $FAR_TARGET (steps, as a double) ----
#include <ctime>
#include <unistd.h>
static void putbig(FILE*f,big x){ fprintf(f,"%llu %llu\n",(unsigned long long)(x>>64),(unsigned long long)x); }
static void savestate(const char*d,int s,int cur,big T,ll ticks,ll nbulk,ll nz,const Stack&L,const Stack&R,const char*note){
  std::string a=std::string(d)+"/state.txt",b=a+".tmp"; FILE*f=fopen(b.c_str(),"w"); if(!f) return; fprintf(f,"%d %d\n",s,cur); putbig(f,T); fprintf(f,"%lld %lld %lld\n",ticks,nbulk,nz);
  for(const Stack*q:{&L,&R}){ fprintf(f,"%zu",q->v.size()); for(ll x:q->v) fprintf(f," %lld",x); fputc(10,f);} fprintf(f,"end\n"); fflush(f); fsync(fileno(f)); if(fclose(f)==0) rename(b.c_str(),a.c_str());
  a=std::string(d)+"/PROGRESS"; b=a+".tmp"; f=fopen(b.c_str(),"w"); if(!f) return; fprintf(f,"%s steps about %.6e resets %lld ticks %lld\n",note,(double)T,nz,ticks); fclose(f); rename(b.c_str(),a.c_str()); }
static bool loadstate(const char*d,int&s,int&cur,big&T,ll&ticks,ll&nbulk,ll&nz,Stack&L,Stack&R){
  FILE*f=fopen((std::string(d)+"/state.txt").c_str(),"r"); if(!f) return false; unsigned long long h,l; size_t n; char e[8]; bool ok=fscanf(f,"%d %d %llu %llu %lld %lld %lld",&s,&cur,&h,&l,&ticks,&nbulk,&nz)==7; T=((big)h<<64)|l;
  for(Stack*q:{&L,&R}){ ok=ok&&fscanf(f,"%zu",&n)==1; q->v.clear(); for(size_t i=0;ok&&i<n;i++){ ll x; ok=fscanf(f,"%lld",&x)==1; q->v.push_back(x);} } ok=ok&&fscanf(f,"%7s",e)==1&&!strcmp(e,"end"); fclose(f); if(!ok){ fprintf(stderr,"bad state file\n"); exit(3);} return true; }
static int runmode(int argc,char**v){ bool bulk=argc>4; bool wstat=v[1][3]=='w'; bool prevE=false; ll ticks=0,nbulk=0; big T=0; ll nb=0,nbad=0,nbig=0; double best=0; Stack L,R; int s=v[2][0]-'A'; ll lim=atoll(v[3]); int cur=0; ll t=0; ll nz=0; // nz: number of 1-carrying items on L
  const char*ckd= v[1][3]=='q'? getenv("LR_CKPT"):0; double target=getenv("FAR_TARGET")?atof(getenv("FAR_TARGET")):0; time_t lastck=time(0); ll loops=0; double every=getenv("FAR_EVERY")?atof(getenv("FAR_EVERY")):240;
  if(ckd&&loadstate(ckd,s,cur,T,ticks,nbulk,nz,L,R)){ printf("resumed at "); pbig(T); printf(" resets %lld\n",nz); }
  while(t<lim){ if(ckd&&(++loops&0xfffff)==0){ bool fin=target>0&&(double)(T+t)>=target; if(fin||difftime(time(0),lastck)>=every){ T+=t; t=0; savestate(ckd,s,cur,T,ticks,nbulk,nz,L,R,fin?"TARGET REACHED, no halt:":"no halt:"); lastck=time(0); } if(fin){ printf("TARGET reached, no halt to "); pbig(T); putchar(10); return 0; } }
    int nx=S[s][cur]; if(nx<0){ if(ckd) savestate(ckd,s,cur,T+t,ticks,nbulk,nz,L,R,"HALT:"); printf("HALT "); pbig(T+t); printf(" after %lld resets\n",nz); return 0; }
    if(s==4&&cur==0){ bool allz=true; for(size_t i=0;i<L.v.size();i++) if(L.v[i]!=0){allz=false;break;} if(allz){ L.v.clear(); if(v[1][3]==0){ printf("%lld ",t); dump(R); putchar(10); } else if(v[1][3]=='v'){ pbig(T+t); for(int i=(int)R.v.size()-1;i>=0;i--) printf(" %lld",R.v[i]); putchar(10); } else if(v[1][3]=='h'){ unsigned long long h=1469598103934665603ULL; size_t i0=0; while(i0<R.v.size()&&R.v[i0]==0) i0++; for(size_t i=i0;i<R.v.size();i++){ h^=(unsigned long long)R.v[i]+0x9e3779b97f4a7c15ULL; h*=1099511628211ULL; h^=h>>29; } pbig(T+t); printf(" %016llx %zu %lld\n",h,R.v.size(),(R.v.size()>=2&&R.v[R.v.size()-2]>=2)?R.v[R.v.size()-2]:0LL); } else { nz++; if(wstat&&(nz&(nz-1))==0&&nz>=64){ pbig(T+t); printf(" resets %lld turns %lld",nz,cutst[0].turns); for(int k=0;k<2;k++) printf(" | %s cut: with 11 %lld, patterns of 2 %zu 3 %zu 5 %zu 7 %zu",k?"carry":"naive",cutst[k].withH,cutst[k].g2.size(),cutst[k].g3.size(),cutst[k].g5.size(),cutst[k].g7.size()); putchar(10); fflush(stdout);} else if(!wstat&&((nz&(nz-1))==0||(nz&1048575)==0)){ pbig(T+t); printf(" resets %lld items %zu sea %lld ticks %lld bulk %lld\n",nz,R.v.size(),(R.v.size()>=2&&R.v[R.v.size()-2]>=2)?R.v[R.v.size()-2]:0LL,ticks,nbulk); fflush(stdout);} } } }
    if(s==4&&cur==0&&v[1][3]=='b'){ // a low digit of value b with width 0: inner marker m, inner sea q, k walls
      size_t rn=R.v.size();
      if(rn>=4&&R.v[rn-1]==1&&R.v[rn-2]==0&&R.v[rn-3]==2&&R.v[rn-4]==1){
        size_t n=L.v.size(), i=0; while(i<n&&L.v[i]==0) i++;
        ll m=0,q=0; bool ok=false;
        if(i<n&&L.v[i]>=2){ q=L.v[i]-1; i++; ok=true; if(i+1<n&&L.v[i]==0&&L.v[i+1]>=2){ m=q; q=L.v[i+1]-1; i+=2; } }
        int k=0; while(i+1<n){ if(L.v[i]==1&&L.v[i+1]==1){k++; i+=2;} else i++; }
        nb++; double adv=2; for(int j=0;j<k;j++) adv*=3; double ratio= ok? (m+adv)/(double)(m+q+1) : 0;
        if(!ok) nbad++;
        if(ratio>best){ best=ratio; printf("%lld m %lld q %lld walls %d ratio %.4f events %lld odd %lld\n",t,m,q,k,ratio,nb,nbad); fflush(stdout);} 
        else if(ratio>0.6){ nbig++; if(nbig<200) printf("big %lld m %lld q %lld walls %d ratio %.4f\n",t,m,q,k,ratio); }
      } }
    if(wstat&&s==4&&cur==0) wordstat(R);
    if(wstat&&s==0&&cur==1){ char b[8]; peekcells(R,cur,b,5); int wi=5; for(int i=0;i<5;i++) if(!strncmp(b,WORDS[i],strlen(WORDS[i]))){wi=i;break;}
      int cls= prevE?0:1; if(wcnt[cls][wi]==0) wfirst[cls][wi]=T+t; wcnt[cls][wi]++; }
    prevE=(s==4);
    if(bulk&&s==4&&cur==0){ big c=0; ll k=bulkticks(L,R,ticks,c); if(k>0){ nbulk++; T+=c; continue; } }
    int w=W[s][cur], d=Dm[s][cur]; s=nx; t++;
    if(d>0){ L.pushbit(w); if(s==0) while(R.topblock()){ ll k=R.v.back()-1; R.v.pop_back(); L.pushblock(k); t+=2*k; } cur=R.pop(); }
    else { R.pushbit(w); if(s==3) while(L.topblock()){ ll k=L.v.back()-1; L.v.pop_back(); R.pushblock(k); t+=2*k; } cur=L.pop(); }
  } if(wstat){ for(int c=0;c<2;c++) for(int i=0;i<6;i++){ printf("%s %s count %lld first at ",c?"mid-carry":"tick start",i<5?WORDS[i]:"other",wcnt[c][i]); pbig(wfirst[c][i]); putchar(10);} }
  if(v[1][3]=='b') printf("END events %lld odd %lld big %lld best %.4f\n",nb,nbad,nbig,best); return 0; }
int main(int c,char**v){ if(c>1&&!strncmp(v[1],"run",3)) return runmode(c,v); bool cleanmode=!strcmp(v[1],"clean"); bool resetmode=!strcmp(v[1],"resets"); int resetK=resetmode?atoi(v[2]):0; ll lim=atoll(v[cleanmode?2:resetmode?3:1]); ll idx=0,halts=0; int verbose=!cleanmode&&!resetmode&&c>2;
  while(scanf("%s %s",Lb,Rb)==2){ Stack L,R; int ll_=strlen(Lb); for(int i=0;i<ll_;i++) L.pushbit(Lb[i]-'0');
    int rl=strlen(Rb); if(Rb[0]=='-') rl=0; for(int i=rl-1;i>=1;i--) R.pushbit(Rb[i]-'0'); int cur= rl? Rb[0]-'0':0; int s=0; ll t=0; int nres=0;
    while(t<lim){ int nx=S[s][cur]; if(nx<0){ printf("HALT cfg %lld at %lld\n",idx,t); halts++; break; }
      if(resetmode&&s==4&&cur==0&&t>0){ bool allz=true; for(size_t i=0;i<L.v.size();i++) if(L.v[i]!=0){allz=false;break;}
        if(allz){ L.v.clear(); printf("RESET cfg %lld at %lld ",idx,t); dump(R); putchar(10); if(++nres>=resetK) break; } }
      if(cleanmode&&s==4&&cur==0){ // left pure 0 (10)^m and right a clean digit list?
        size_t n=L.v.size(), i=n; ll m=0; bool pure=true;
        if(i>0&&L.v[i-1]==1){ i--; m=1; if(i>0&&L.v[i-1]>=2){ m+=L.v[i-1]-1; i--; } }
        for(size_t j=0;j<i;j++) if(L.v[j]!=0){pure=false;break;}
        size_t rn=R.v.size();
        if(pure&&rn>=2&&R.v[rn-1]==1&&R.v[rn-2]>=2){ // expand the rest
          static std::vector<char> b; b.clear();
          for(int j=(int)rn-3;j>=0;j--){ ll x=R.v[j]; if(x<2) b.push_back((char)x); else for(ll q=0;q<x-1;q++){ b.push_back(0); b.push_back(1);} }
          while(!b.empty()&&b.back()==0) b.pop_back(); b.push_back(0); b.push_back(0); b.push_back(0); b.push_back(0);
          size_t p=0, e=b.size()-4; bool ok=true; int nd=0;
          while(p<e){ if(b[p]==0&&b[p+1]==1) p+=2; else if(b[p]==0&&b[p+1]==0&&(b[p+2]||b[p+3])){ p+=4; nd++; } else { ok=false; break; } }
          if(ok){ printf("CLEAN cfg %lld at %lld marker %lld digits %d\n",idx,t,m,nd); break; }
        } }
      int w=W[s][cur], d=Dm[s][cur]; s=nx; t++;
      if(d>0){ L.pushbit(w); if(s==0) while(R.topblock()){ ll k=R.v.back()-1; R.v.pop_back(); L.pushblock(k); t+=2*k; } cur=R.pop(); }
      else { R.pushbit(w); if(s==3) while(L.topblock()){ ll k=L.v.back()-1; L.v.pop_back(); R.pushblock(k); t+=2*k; } cur=L.pop(); }
    }
    if(verbose) printf("END cfg %lld t %lld items %zu %zu\n",idx,t,L.v.size(),R.v.size());
    idx++; }
  fprintf(stderr,"%lld configs, %lld halts\n",idx,halts); return 0; }
