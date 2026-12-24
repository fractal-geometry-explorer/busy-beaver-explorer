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
static char Lb[4000000],Rb[4000000];
static void dump(const Stack&R){ for(int i=(int)R.v.size()-1;i>=0;i--){ ll t=R.v[i]; if(t<2) putchar('0'+(int)t); else for(ll j=0;j<t-1;j++){putchar('0');putchar('1');} } }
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
static int runmode(char**v){ ll nb=0,nbad=0,nbig=0; double best=0; Stack L,R; int s=v[2][0]-'A'; ll lim=atoll(v[3]); int cur=0; ll t=0; ll nz=0; // nz: number of 1-carrying items on L
  while(t<lim){ int nx=S[s][cur]; if(nx<0){ printf("HALT %lld\n",t); return 0; }
    if(s==4&&cur==0){ bool allz=true; for(size_t i=0;i<L.v.size();i++) if(L.v[i]!=0){allz=false;break;} if(allz){ L.v.clear(); if(v[1][3]==0){ printf("%lld ",t); dump(R); putchar(10); } else if(v[1][3]=='h'){ unsigned long long h=1469598103934665603ULL; size_t i0=0; while(i0<R.v.size()&&R.v[i0]==0) i0++; for(size_t i=i0;i<R.v.size();i++){ h^=(unsigned long long)R.v[i]+0x9e3779b97f4a7c15ULL; h*=1099511628211ULL; h^=h>>29; } printf("%lld %016llx %zu\n",t,h,R.v.size()); } else { nz++; if((nz&1023)==0){ printf("%lld resets %lld items %zu\n",t,nz,R.v.size()); fflush(stdout);} } } }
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
    int w=W[s][cur], d=Dm[s][cur]; s=nx; t++;
    if(d>0){ L.pushbit(w); if(s==0) while(R.topblock()){ ll k=R.v.back()-1; R.v.pop_back(); L.pushblock(k); t+=2*k; } cur=R.pop(); }
    else { R.pushbit(w); if(s==3) while(L.topblock()){ ll k=L.v.back()-1; L.v.pop_back(); R.pushblock(k); t+=2*k; } cur=L.pop(); }
  } if(v[1][3]=='b') printf("END events %lld odd %lld big %lld best %.4f\n",nb,nbad,nbig,best); return 0; }
int main(int c,char**v){ if(c>1&&!strncmp(v[1],"run",3)) return runmode(v); bool cleanmode=!strcmp(v[1],"clean"); bool resetmode=!strcmp(v[1],"resets"); int resetK=resetmode?atoi(v[2]):0; ll lim=atoll(v[cleanmode?2:resetmode?3:1]); ll idx=0,halts=0; int verbose=!cleanmode&&!resetmode&&c>2;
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
