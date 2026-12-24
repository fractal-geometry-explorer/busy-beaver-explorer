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
// fastcfg runq START NSTEPS : the same run, one line per 1024 reset sweeps.
// fastcfg runh START NSTEPS : the same run; at each reset sweep the step and a 64-bit hash of the cells right of the head.
// fastcfg runb START NSTEPS : the same run; whenever a low digit of value 1 has run out (E reads 0 before 1 00 11),
//   with inner marker m, leftmost sea m+q and k walls, the ratio (m + 2*3^k)/(m+q+1); prints each new largest
//   ratio and the first 200 above 0.6.
static int runmode(int argc,char**v){ bool bulk=argc>4; ll ticks=0,nbulk=0; big T=0; ll nb=0,nbad=0,nbig=0; double best=0; Stack L,R; int s=v[2][0]-'A'; ll lim=atoll(v[3]); int cur=0; ll t=0; ll nz=0; // nz: number of 1-carrying items on L
  while(t<lim){ int nx=S[s][cur]; if(nx<0){ printf("HALT "); pbig(T+t); printf(" after %lld resets\n",nz); return 0; }
    if(s==4&&cur==0){ bool allz=true; for(size_t i=0;i<L.v.size();i++) if(L.v[i]!=0){allz=false;break;} if(allz){ L.v.clear(); if(v[1][3]==0){ printf("%lld ",t); dump(R); putchar(10); } else if(v[1][3]=='h'){ unsigned long long h=1469598103934665603ULL; size_t i0=0; while(i0<R.v.size()&&R.v[i0]==0) i0++; for(size_t i=i0;i<R.v.size();i++){ h^=(unsigned long long)R.v[i]+0x9e3779b97f4a7c15ULL; h*=1099511628211ULL; h^=h>>29; } pbig(T+t); printf(" %016llx %zu %lld\n",h,R.v.size(),(R.v.size()>=2&&R.v[R.v.size()-2]>=2)?R.v[R.v.size()-2]:0LL); } else { nz++; if((nz&(nz-1))==0||(nz&1048575)==0){ pbig(T+t); printf(" resets %lld items %zu sea %lld ticks %lld bulk %lld\n",nz,R.v.size(),(R.v.size()>=2&&R.v[R.v.size()-2]>=2)?R.v[R.v.size()-2]:0LL,ticks,nbulk); fflush(stdout);} } } }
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
    if(bulk&&s==4&&cur==0){ big c=0; ll k=bulkticks(L,R,ticks,c); if(k>0){ nbulk++; T+=c; continue; } }
    int w=W[s][cur], d=Dm[s][cur]; s=nx; t++;
    if(d>0){ L.pushbit(w); if(s==0) while(R.topblock()){ ll k=R.v.back()-1; R.v.pop_back(); L.pushblock(k); t+=2*k; } cur=R.pop(); }
    else { R.pushbit(w); if(s==3) while(L.topblock()){ ll k=L.v.back()-1; L.v.pop_back(); R.pushblock(k); t+=2*k; } cur=L.pop(); }
  } if(v[1][3]=='b') printf("END events %lld odd %lld big %lld best %.4f\n",nb,nbad,nbig,best); return 0; }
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
