// phases PHASES [M0 TAIL...]: follow the run of 1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA phase by phase.
//
// A phase starts with the head in F on the blank left of the list 9 5 11 9 5 9 5 7, 11^M, TAIL (blocks of ones separated
// by single zeros). The next phase starts with M' = 8 (M - r)/6 + c, r = M mod 6, and a new tail; c and the new tail
// depend only on r and the old tail. Each table entry (tail, r) is computed when it is first needed, by direct runs from
// M = 30+r, 36+r and 42+r, which must give the same tail and values of M' that differ by 8; otherwise the program stops
// and prints SPECIAL (also when one of the runs halts). That the entry then holds for every larger M is not proved.
// M is a long integer in base 2^64; 20 phases are done with one division by 6^20.
//
// blank tape, this machine:        ./phases 10000000 7 17 5 7 13 7 4      (phase start at step 23,623)
// the same table started in C:     ./phases 10000000 9 17 5 15 2          (phase start at step 30,176)
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <unordered_map>
#include <algorithm>
using namespace std; typedef unsigned long long u64; typedef vector<int> V;
static const char*M="1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA";
int w[6][2],d[6][2],nx[6][2];
static unsigned char t[1<<22];
const V F={9,5,11,9,5,9,5,7};
struct R{int kind;long m;V tail;long steps;long vis;}; // kind 0 ok,1 halt,2 other,3 timeout
// run from phase start (F,11^m,tail) with head C on leftmost 1 (after LC), until next n0 visit
R run(long m,const V&tail){
  static long plo=1,phi=0; long base=1<<21; for(long i=plo;i<=phi;i++)t[i]=0;
  long p=base; auto put=[&](int k){for(int i=0;i<k;i++)t[p++]=1;p++;};
  for(int x:F)put(x);for(long i=0;i<m;i++)put(11);for(int x:tail)put(x);
  long lo=base,hi=p-1;p=base-1;int s=5;R r;r.vis=0;long lim=2000000000L;
  for(long i=0;i<lim;i++){int b=t[p];if(nx[s][b]<0){r.kind=1;r.steps=i+1;plo=lo-5;phi=hi+5;return r;}
    if(p<lo){lo=p; }
    if(p>hi)hi=p;
    t[p]=w[s][b];p+=d[s][b];s=nx[s][b];
    if(s==5&&p<lo){ r.vis++; long hp=p;while(!t[p])p++;
      // first block length
      int k=0;while(t[p+k])k++; if(k==5)p=hp;else{
        V l;long q=p;while(q<=hi){int c=0;while(t[q])c++,q++;if(q>hi&&!c)break;l.push_back(c);q++;}
        while(l.size()&&l.back()==0)l.pop_back();
        plo=lo-5;phi=hi+5;r.steps=i+1;
        bool ok=l.size()>F.size();for(size_t j=0;ok&&j<F.size();j++)ok=l[j]==F[j];
        if(!ok){r.kind=2;r.tail=l;return r;}
        size_t j=F.size();r.m=0;while(j<l.size()&&l[j]==11)j++,r.m++;r.tail=V(l.begin()+j,l.end());r.kind=0;return r;}
    }}
  plo=lo-5;phi=hi+5;r.kind=3;return r;}
void pv(const V&v,int mx=60){for(size_t i=0;i<v.size()&&(int)i<mx;i++)printf(" %d",v[i]);}
struct E{int kind;long c;int next;};
int main(int c,char**v){long P=atol(v[1]);const int B=30;long m0=7;V t0={17,5,7,13,7,4};if(c>2){m0=atol(v[2]);t0.clear();for(int i=3;i<c;i++)t0.push_back(atoi(v[i]));}
 for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=M+s*7+b*3;if(*p=='-'){nx[s][b]=-1;continue;}w[s][b]=p[0]-'0';d[s][b]=p[1]=='R'?1:-1;nx[s][b]=p[2]-'A';}
 vector<u64> N={(u64)m0};unordered_map<string,int> id;vector<V> tails;vector<vector<E>> tab;
 auto get=[&](const V&x){string k((char*)x.data(),x.size()*4);auto it=id.find(k);if(it!=id.end())return it->second;int i=tails.size();id[k]=i;tails.push_back(x);tab.push_back(vector<E>(6,{-1,0,0}));return i;};
 int cur=get(t0);long miss=0;static E H;
 auto look=[&](int rem)->E&{E&e0=tab[cur][rem];if(e0.kind>=0)return e0;miss++;long b=B/6;R a=run(6*b+rem,tails[cur]),a2=run(6*b+6+rem,tails[cur]),a3=run(6*b+12+rem,tails[cur]);
   if(a.kind||a2.kind||a3.kind||a.tail!=a2.tail||a2.tail!=a3.tail||a2.m!=a.m+8||a3.m!=a.m+16){printf("SPECIAL kinds %d %d %d rem %d tail",a.kind,a2.kind,a3.kind,rem);pv(tails[cur]);puts("");H.kind=9;return H;}
   E e;e.kind=0;e.c=a.m-8*b;e.next=get(a.tail);tab[cur][rem]=e;return tab[cur][rem];};size_t maxt=0;
 for(long ph=0;ph<P;ph++){
  if(tails[cur].size()>maxt){maxt=tails[cur].size();printf("phase %ld tail len %zu:",ph,maxt);pv(tails[cur]);puts("");}
  if(ph<20){printf("ph %ld M=%s%llu |",ph,N.size()>1?"..":"",N[0]);pv(tails[cur]);puts("");}
  if(N.size()==1&&N[0]<(u64)B+12){R r=run(N[0],tails[cur]);if(r.kind){printf("SMALL kind %d at phase %ld\n",r.kind,ph);pv(r.tail);puts("");return 0;}N[0]=r.m;cur=get(r.tail);continue;}
  // batch: M = 6^K Q + R, run K phases on R
  const int K=20;const u64 P6=3656158440062976ULL; if(N.size()>=3){
   u64 R=0;for(size_t i=N.size();i--;){unsigned __int128 x=((unsigned __int128)R<<64)|N[i];u64 qd=(u64)(x/P6);R=(u64)(x-(unsigned __int128)qd*P6);N[i]=qd;}
   __int128 r=R;for(int k=0;k<K;k++){int m6=(int)(((r%6)+6)%6);E&e=look(m6);if(e.kind)return 0;r=(r-m6)/6*8+e.c;cur=e.next;}
   unsigned __int128 cy=0;for(size_t i=0;i<N.size();i++){cy+=((unsigned __int128)N[i])<<60;N[i]=(u64)cy;cy>>=64;}if(cy)N.push_back((u64)cy);while(N.size()>1&&!N.back())N.pop_back();
   if(r>=0){unsigned __int128 a=r;for(size_t i=0;a;i++){if(i==N.size())N.push_back(0);unsigned __int128 z=(unsigned __int128)N[i]+(u64)a;N[i]=(u64)z;a=(a>>64)+(z>>64);}}else{u64 a=(u64)(-r);for(size_t i=0;a;i++){u64 o=N[i];N[i]-=a;a=o<a;}}
   ph+=K-1;}else{
  unsigned rem=0;for(size_t i=N.size();i--;){unsigned __int128 x=((unsigned __int128)rem<<64)|N[i];rem=(unsigned)(x%6);N[i]=(u64)(x/6);}
  E&e=look(rem);if(e.kind)return 0;
  unsigned __int128 cy=0; for(size_t i=0;i<N.size();i++){cy+=((unsigned __int128)N[i])<<3;N[i]=(u64)cy;cy>>=64;} if(cy)N.push_back((u64)cy);
  while(N.size()>1&&!N.back())N.pop_back();
  long cc=e.c; if(cc>=0){u64 a=cc;for(size_t i=0;a&&i<N.size();i++){N[i]+=a;a=N[i]<a;}if(a)N.push_back(1);}else{u64 a=-cc;for(size_t i=0;a&&i<N.size();i++){u64 o=N[i];N[i]-=a;a=o<a;}}
  cur=e.next;}
  static long nextp=1;if(ph>=nextp){nextp=ph<1000?ph*2:ph*13/10;printf("phase %ld M about 10^%.0f tails %zu table entries %ld maxtail %zu\n",ph+1,(double)(N.size()-1)*19.2659,tails.size(),miss,maxt);fflush(stdout);}
 }
 printf("end: %ld phases, no halt, M about 10^%.0f, %zu tails, %ld table entries, longest tail %zu\n",P,(double)(N.size()-1)*19.2659,tails.size(),miss,maxt);
}
