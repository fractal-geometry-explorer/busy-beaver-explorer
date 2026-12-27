// Search for a signal that makes the left half halt (README, "Can the left half halt at all?").
//
//   halting_signal_search SEED WINDOW GENERATIONS        (1 12 2000: a halt after 41 generations, 2 seconds a generation)
//
// Splitting: 20,000 left halves are fed random tokens; the half whose rarest WINDOW-cell word is the rarest so far is kept
// and split, the rest is sampled at random.  Prints the first five signals that halt.
#include <bits/stdc++.h>
using namespace std;typedef vector<char> T;
static const int W[6][2]={{1,0},{0,0},{1,1},{1,0},{0,1},{1,-1}},D[6][2]={{1,-1},{-1,1},{-1,-1},{1,1},{-1,-1},{1,0}},X[6][2]={{1,4},{2,5},{3,2},{0,3},{0,0},{3,0}};
int enter(T&t,int q){int p=0;for(long n=0;;n++){if(p<0)return q;if(n>3000000)return -2;if(p+2>=(int)t.size())t.resize(p+20,0);int b=t[p];if(W[q][b]<0)return -1;int d=D[q][b],x=X[q][b];t[p]=W[q][b];p-=d;q=x;}}
// token: 1 = cD dA then eF eA ; 0 = eF eA. returns 0 ok,1 odd,2 halt
int tok(T&t,int b){int q[4]={2,3,4,4},e[4]={3,0,5,0};for(int a=b?0:2;a<4;a++){int r=enter(t,q[a]);if(r==-2)return 1;if(r<0)return 2;if(r!=e[a])return 1;}return 0;}
int main(int c,char**v){mt19937_64 r(atoi(v[1]));const int WL=atoi(v[2]);const int P=20000,G=atoi(v[3]);vector<double> cnt(1u<<WL,0);double tot=0;struct I{T t;string h;double s;};
 auto each=[&](const T&u,auto f){int L=u.size();while(L&&!u[L-1])L--;unsigned x=0,m=(1u<<WL)-1;for(int k=L+3;k>=0;k--){x=(x<<1|(k<(int)u.size()?u[k]:0))&m;f(x);}};
 vector<I> pop(P);for(auto&p:pop){p.t.assign(24,0);p.t[0]=1;}
 long halts=0,odd=0;map<int,long> runs;size_t bestrun=0;
 for(int g=1;g<=G;g++){vector<I> nx;nx.reserve(P);
  for(auto&p:pop){for(int j=0;j<2;j++){I q=p;string h;int bad=0;int n=1+r()%4;for(int i=0;i<n&&!bad;i++){int b=r()&1;q.h+='0'+b;bad=tok(q.t,b);}
    if(bad==2){halts++;if(halts<=5){printf("HALT gen %d len %zu signal %s\n",g,q.h.size(),q.h.c_str());fflush(stdout);}if(halts>5)return 0;continue;}if(bad){odd++;continue;}
    int o=0;for(char b:q.t){o=b?o+1:0;if((size_t)o>bestrun){bestrun=o;printf("gen %d run %d\n",g,o);fflush(stdout);}}
    // drop settled cells beyond 400 from left end
    int L=q.t.size();while(L&&!q.t[L-1])L--;q.t.resize(L+24,0);if(L>600)continue;
    nx.push_back(move(q));}}
  for(auto&q:nx)each(q.t,[&](unsigned x){cnt[x]++;tot++;});
  for(auto&q:nx){double b=0;int L=q.t.size();each(q.t,[&](unsigned x){b=max(b,-log(cnt[x]/tot));});q.s=b+0.5*(r()%1000)/1000.;}
  // keep half by score, half random
  sort(nx.begin(),nx.end(),[](const I&a,const I&b){return a.s>b.s;});
  vector<I> k;size_t half=min(nx.size(),(size_t)P/2);for(size_t i=0;i<half;i++)k.push_back(move(nx[i]));vector<size_t> idx;for(size_t i=half;i<nx.size();i++)idx.push_back(i);shuffle(idx.begin(),idx.end(),r);for(size_t i=0;i<idx.size()&&k.size()<(size_t)P;i++)k.push_back(move(nx[idx[i]]));
  // fresh blood
  for(int i=0;i<P/20&&i<(int)k.size();i++){size_t j=r()%k.size();k[j].t.assign(24,0);k[j].t[0]=1;k[j].h="";}
  pop=move(k);if(g%50==0){long s=0;for(double x:cnt)s+=x>0;printf("gen %d pop %zu odd %ld seen %ld\n",g,pop.size(),odd,s);fflush(stdout);}}
}
