// Is "the tape at the left end leads to a halt" a finite-automaton property?
// Tapes: blank to the left, head in state Q on the first bit of y, blank after y. Two prefixes are put in one class when
// every suffix of a test list gives the same answer (halt within LIM steps or not); the classes are explored breadth first
// into an automaton. It is then tested on 8,000 fresh random tapes, and each wrong answer adds the suffix that separates
// the two prefixes it had identified. Stops when all answers are right, at CAP states or after ROUNDS rounds.
// g++ -O2 -pthread -o leftend leftend.cpp && ./leftend C 20000 6 60 3000 25 SEED     (Q LIM SHORT RANDOM CAP ROUNDS SEED)
#include <bits/stdc++.h>
#include <thread>
using namespace std; const char*M="1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD"; int T[12][3]; typedef vector<unsigned char> TP; int Q0;
long run(TP&t,const string&s,long lim){int S=t.size();int Z=S/2,p=Z,q=Q0,lo=Z,hi=Z+s.size();for(size_t i=0;i<s.size();i++)t[Z+i]=s[i]-'0';long k,r=-1;for(k=0;k<lim&&p>4&&p<S-4;k++){if(p<lo)lo=p;if(p>hi)hi=p;int*y=T[2*q+t[p]];if(y[2]<0){r=k;break;}t[p]=y[0];p+=y[1];q=y[2];}fill(t.begin()+lo,t.begin()+min(hi+1,S),0);return r;}
template<class G>void par(size_t n,G f){vector<thread> th;for(int a=0;a<4;a++)th.emplace_back([=]{TP t(200000,0);for(size_t i=a;i<n;i+=4)f(i,t);});for(auto&x:th)x.join();}
int main(int c,char**v){Q0=v[1][0]-'A';long lim=atof(v[2]);int sl=atoi(v[3]),nr=atoi(v[4]),cap=atoi(v[5]);int rounds=atoi(v[6]);
 for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*x=M+7*i+3*b;T[2*i+b][0]=x[0]=='1';T[2*i+b][1]=x[1]=='R'?1:-1;T[2*i+b][2]=x[0]=='-'?-1:x[2]-'A';}
 mt19937 g(c>7?atoi(v[7]):4);auto rnd=[&](int n){string s;int zz=3+g()%30,run=g()%2;while((int)s.size()<n){int k=g()%zz;s+=k==0?"0":k==1&&run?"0111":k==2&&run?"01111":g()%2?"01":"011";}return s;};
 vector<string> S={""};for(int n=1;n<=sl;n++)for(int w=1;w<(1<<n);w+=2){string s;for(int i=n-1;i>=0;i--)s+='0'+(w>>i&1);S.push_back(s);}for(int i=0;i<nr;i++)S.push_back(rnd(8+g()%30).substr(g()%3));
 for(int rd=0;rd<rounds;rd++){
  vector<string> rep={""},sg(1);map<string,int> id;vector<array<int,2>> d;auto sig=[&](vector<string>&w){vector<string> r(w.size());par(w.size(),[&](size_t i,TP&t){string z;for(auto&x:S)z+=char('0'+(run(t,w[i]+x,lim)>=0));r[i]=z;});return r;};
  sg=sig(rep);id[sg[0]]=0;string prof;for(size_t lo=0;lo<rep.size()&&(int)rep.size()<cap;){size_t hi=rep.size();vector<string> w;for(size_t i=lo;i<hi;i++)for(char b:{'0','1'})w.push_back(rep[i]+b);auto r=sig(w);d.resize(hi);for(size_t j=0;j<w.size();j++){auto z=id.find(r[j]);int k;if(z==id.end()){k=rep.size();id[r[j]]=k;rep.push_back(w[j]);sg.push_back(r[j]);}else k=z->second;d[lo+j/2][j%2]=k;}prof+="+"+to_string(rep.size()-hi);lo=hi;}
  bool cl=(int)rep.size()<cap;printf("round %d contexts %zu states %zu %s %s\n",rd,S.size(),rep.size(),cl?"closed":"CAP",prof.c_str());fflush(stdout);if(!cl)return 0;
  // fresh tests
  int nt=8000;vector<string> W;for(int i=0;i<nt;i++)W.push_back(string(g()%2?"0":"")+rnd(20+g()%150));vector<char> P(nt),A(nt);vector<long> H(nt);par(nt,[&](size_t i,TP&t){int st=0;for(char ch:W[i])st=d[st][ch-'0'];P[i]=sg[st][0]=='1';H[i]=run(t,W[i],lim*10);});
  long a[4]={};long late=0;vector<string> add;for(int i=0;i<nt;i++){bool h=H[i]>=0;a[P[i]*2+h]++;if(h&&H[i]>lim)late++;if(P[i]!=h&&add.size()<12){ // binary search for the distinguishing suffix
     TP t(200000,0);int lo=0,hi=W[i].size();int st=0;vector<int> sts={0};for(char ch:W[i])sts.push_back(st=d[st][ch-'0']);auto val=[&](int j){return run(t,rep[sts[j]]+W[i].substr(j),lim)>=0;};bool v0=val(0),v1=val(hi);if(v0==v1)continue;while(hi-lo>1){int m=(lo+hi)/2;(val(m)==v0?lo:hi)=m;}add.push_back(W[i].substr(hi));}}
  printf("  fresh long tapes: safe ok %ld, missed halts %ld, false halts %ld, halt ok %ld; halts after more than the step limit %ld\n",a[0],a[1],a[2],a[3],late);fflush(stdout);
  if(add.empty())return 0;
  for(auto&x:add)S.push_back(x);
 }}
