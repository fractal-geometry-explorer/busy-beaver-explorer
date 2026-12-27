// Hit screen.  At a fixed cut of the tape, the part left of it is a "word"; a trip = head enters the word (state q) and leaves it
// (state q').  Per entry state the commonest answer is the ordinary tick, any other answer is a "hit".
// For the words of hits and of ordinary trips: put them in front of right sides seen at other trips (same entry state, same cut) and run.
// usage: hits MACHINE N mirror(0/1)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <map>
#include <set>
#include <string>
#include <algorithm>
using namespace std; typedef unsigned char u8; typedef long long ll;
int W[12],D[12],Q[12];
const int SZ=1<<22; static u8 T[SZ]; static u8 T2[1<<15];
struct Snap{ll t;int q,lo,hi;string tape;int out=-1;};   // tape cells lo..hi
static int runmix(const Snap&a,const Snap&b0,int cut,ll lim,int keep=1<<20){ Snap b=b0; if(cut+keep<b.hi){b.hi=max(cut+keep,b.lo);b.tape.resize(b.hi-b.lo+1);} // left of cut (incl) from a, right from b; 1 = halts
  const int C=1<<14; static int lo=C,hi=C; memset(T2+lo-2,0,hi-lo+5); 
  for(int i=a.lo;i<=cut;i++)T2[C+i-cut]=a.tape[i-a.lo]; for(int i=cut+1;i<=b.hi;i++)T2[C+i-cut]=b.tape[i-b.lo];
  lo=min(C,C+a.lo-cut);hi=max(C,C+b.hi-cut);int p=C,q=a.q;
  for(ll s=0;s<lim;s++){int k=2*q+T2[p];if(Q[k]<0)return 1;T2[p]=W[k];p+=D[k];q=Q[k];if(p<lo)lo=p;if(p>hi)hi=p;if(lo<8||hi>(1<<15)-8)return 0;}
  return 0;}
int main(int c,char**v){const char*m=v[1];ll N=atof(v[2]);int mir=atoi(v[3]);
 for(int i=0;i<12;i++){const char*s=m+(i/2)*7+(i%2)*3;if(s[0]=='-'){Q[i]=-1;continue;}W[i]=s[0]-'0';D[i]=(s[1]=='R')^mir?1:-1;Q[i]=s[2]-'A';}
 int O=SZ/2; vector<int> cr(SZ,0); int lo=O,hi=O,p=O,q=0; ll s;
 for(s=0;s<N;s++){int k=2*q+T[p];if(Q[k]<0){printf("%s HALT\n",m);return 0;}T[p]=W[k];if(D[k]<0)cr[p]++;p+=D[k];q=Q[k];if(p<lo)lo=p;if(p>hi)hi=p;if(lo<4||hi>SZ-4||hi-lo>6000){printf("%s %d wide\n",m,mir);return 0;}}
 // cuts: cr[x] = moves x->x-1, i.e. entries into word ending at x-1
 vector<int> ok;for(int x=lo+4;x<=hi-4;x++)if(cr[x]>=300)ok.push_back(x-1);
 vector<int> cuts;int nc=16;if((int)ok.size()<=nc)cuts=ok;else for(int i=0;i<nc;i++)cuts.push_back(ok[(ll)i*(ok.size()-1)/(nc-1)]);
 vector<int> id(SZ,-1);for(size_t i=0;i<cuts.size();i++)id[cuts[i]]=i;
 int n=cuts.size();vector<map<int,ll>> cnt(n);vector<map<int,vector<Snap>>> last(n);vector<Snap> cur(n);vector<ll> seen(n,0);
 memset(T,0,SZ);int L=lo,H=hi;lo=hi=p=O;q=0;unsigned r=1;
 for(s=0;s<N;s++){int k=2*q+T[p];T[p]=W[k];int np=p+D[k];q=Q[k];if(np<lo)lo=np;if(np>hi)hi=np;
  if(np<p){int j=id[np];if(j>=0){Snap&a=cur[j];a.t=s;a.q=q;a.lo=lo;a.hi=hi;a.tape.assign((char*)T+lo,hi-lo+1);a.out=-2;}}
  else{int j=id[p];if(j>=0&&cur[j].out==-2){Snap&a=cur[j];a.out=q;int key=a.q*6+q;ll z=++cnt[j][key];auto&l=last[j][key];const size_t K=24;
     if(l.size()<K)l.push_back(a);else{r=r*1103515245u+12345;ll x=((ll)(r>>4))%z;if(x<(ll)K)l[x]=a;}}}
  p=np;}
 for(int j=0;j<n;j++)for(int e=0;e<6;e++){ll tot=0,b=0;int bk=-1;for(auto&x:cnt[j])if(x.first/6==e){tot+=x.second;if(x.second>b)b=x.second,bk=x.first;}
  if(tot<300||bk<0)continue;ll exc=tot-b;if(exc<3||exc*20>tot)continue;
  auto&nor=last[j][bk];int hh=0,ht=0,nh=0,nt=0,real=0;set<string>cx,cn;ll tl=0;
  for(auto&x:last[j])if(x.first/6==e&&x.first!=bk)for(auto&a:x.second){tl=max(tl,a.t);string z;for(int i=1;i<=12;i++)z+=(cuts[j]+i<=a.hi&&a.tape[cuts[j]+i-a.lo])?'1':'0';cx.insert(z);
    for(int g=0;g<(int)nor.size();g+=6)for(int k=0;k<=24;k++){ht++;hh+=runmix(a,nor[g],cuts[j],20000,k==24?1<<20:k);}}
  for(auto&a:nor){string z;for(int i=1;i<=12;i++)z+=(cuts[j]+i<=a.hi&&a.tape[cuts[j]+i-a.lo])?'1':'0';cn.insert(z);for(int g=0;g<(int)nor.size();g+=6)for(int k=0;k<=24;k++){nt++;nh+=runmix(a,nor[g],cuts[j],20000,k==24?1<<20:k);}}
  printf("%s %d cut %d in %c out %c trips %lld hits %lld lasthit %.2g ctxhit %zu ctxnorm %zu haltH %d/%d haltN %d/%d\n",m,mir,cuts[j]-O,'A'+e,'A'+bk%6,tot,exc,(double)tl,cx.size(),cn.size(),hh,ht,nh,nt);}
}
