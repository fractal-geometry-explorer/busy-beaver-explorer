// Whose runs from blank tape can be followed side by side, although the tables differ?
//
//   couple LIST STEPS T KEEP       M runs from blank tape in state A, N (also mirrored) from blank tape in each state r.
//
// From equal tape and head, the next common tape and head within T steps of each machine is found, whatever the two states
// are; repeat for STEPS steps of M.  Pairs that survive KEEP steps are printed with the state pairs met.  An observation on
// a run, not a proof.  (For runs that leave the array of 200,000 cells the count stops early.)
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std; typedef unsigned long long u64;
struct Tab{signed char w[12],d[12],n[12];};
static Tab parse(const string&s,bool mir){Tab t;for(int k=0;k<12;k++){const char*p=&s[(k/2)*7+3*(k%2)];if(p[2]=='-'){t.n[k]=-1;t.w[k]=0;t.d[k]=1;}else{t.w[k]=p[0]-'0';t.d[k]=((p[1]=='R')!=mir)?1:-1;t.n[k]=p[2]-'A';}}return t;}
static u64 Z(long x){u64 y=x*0x9e3779b97f4a7c15ULL+12345;y=(y^(y>>30))*0xbf58476d1ce4e5b9ULL;y=(y^(y>>27))*0x94d049bb133111ebULL;return y^(y>>31);}
int T;long STEPS;
struct Und{long p;char v;};
// returns steps survived; first: coupling states set
static long couple(const Tab&M,const Tab&N,int r,vector<char>&tp,u64&rel,long&diffsteps,bool&halt){ long lo=100000,hi=100000,pos=100000,n=0;int a=0,b=r;rel=0;diffsteps=0;halt=false; vector<Und>um,un;vector<u64>h1(T+1),h2(T+1);vector<int>s1(T+1),s2(T+1);
 while(n<STEPS){ rel|=1ull<<(a*6+b); um.clear();un.clear(); int l1=0,l2=0; bool H1=false,H2=false;
  // fast path
  int k1=2*a+tp[pos],k2=2*b+tp[pos]; if(M.n[k1]>=0&&N.n[k2]>=0&&M.w[k1]==N.w[k2]&&M.d[k1]==N.d[k2]){tp[pos]=M.w[k1];pos+=M.d[k1];a=M.n[k1];b=N.n[k2];n++;if(pos<lo)lo=pos;if(pos>hi)hi=pos;if(pos<100||pos>199900)break;continue;}
  {long p=pos;int s=a;u64 t=0;for(int i=1;i<=T;i++){int k=2*s+tp[p];if(M.n[k]<0){H1=true;break;}um.push_back({p,tp[p]});if(tp[p]!=M.w[k])t^=Z(p);tp[p]=M.w[k];p+=M.d[k];s=M.n[k];h1[i]=t+Z(-p-7);s1[i]=s;l1=i;if(p<50||p>199950)break;}
   for(int i=um.size();i--;)tp[um[i].p]=um[i].v;}
  {long p=pos;int s=b;u64 t=0;for(int i=1;i<=T;i++){int k=2*s+tp[p];if(N.n[k]<0){H2=true;break;}un.push_back({p,tp[p]});if(tp[p]!=N.w[k])t^=Z(p);tp[p]=N.w[k];p+=N.d[k];s=N.n[k];h2[i]=t+Z(-p-7);s2[i]=s;l2=i;if(p<50||p>199950)break;}
   for(int i=un.size();i--;)tp[un[i].p]=un[i].v;}
  int bi=0,bj=0;for(int sum=2;sum<=l1+l2&&!bi;sum++)for(int i=max(1,sum-l2);i<=l1&&i<sum;i++)if(h1[i]==h2[sum-i]){bi=i;bj=sum-i;break;}
  if(!bi){ if(H1&&H2)halt=true; break;}
  for(int i=0;i<bi;i++){int k=2*a+tp[pos];tp[pos]=M.w[k];pos+=M.d[k];a=M.n[k];if(pos<lo)lo=pos;if(pos>hi)hi=pos;if(pos<100||pos>199900)goto end;} b=s2[bj]; n+=bi; diffsteps++;
 } end: for(long i=lo-T-2>0?lo-T-2:0;i<=hi+T+2&&i<200000;i++)tp[i]=0; return n; }
int main(int c,char**v){ifstream f(v[1]);STEPS=atof(v[2]);T=atoi(v[3]);long keep=atof(v[4]);vector<string>L;string l;while(f>>l)if(l.size()==41)L.push_back(l);int n=L.size();vector<Tab>X,Y;for(auto&s:L){X.push_back(parse(s,0));Y.push_back(parse(s,1));}
 atomic<int>nx{0};mutex mu;auto w=[&]{vector<char>tp(200000,0);for(int i;(i=nx++)<n;)for(int j=0;j<n;j++)for(int m=0;m<2;m++)for(int r=0;r<6;r++){if(i==j&&!m&&!r)continue;u64 rel;long d;bool h;long k=couple(X[i],m?Y[j]:X[j],r,tp,rel,d,h);if(k>=keep||h){string s;int cnt=0;for(int z=0;z<36;z++)if(rel>>z&1){s+=char('A'+z/6);s+=char('A'+z%6);s+=',';cnt++;}lock_guard<mutex>g(mu);printf("%s %s mir=%d start=%c steps=%ld detours=%ld halt=%d rel=%s\n",L[i].c_str(),L[j].c_str(),m,'A'+r,k,d,h,s.c_str());}}};
 vector<thread>t;for(int i=0;i<4;i++)t.emplace_back(w);for(auto&x:t)x.join();}
