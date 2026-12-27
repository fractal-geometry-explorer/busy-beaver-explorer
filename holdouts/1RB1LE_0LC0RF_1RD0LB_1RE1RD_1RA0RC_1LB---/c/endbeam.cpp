/* endbeam.cpp: the tail of the right end (py/endlayer.py) with a free parity bit per round trip, searched for a halt.
 *
 *   g++ -O3 -march=native -std=c++17 -o endbeam endbeam.cpp -lpthread
 *   endbeam search TABLE WIDTH LEVELS SEED LAMBDA     beam search; prints the bits of the first halt
 *                                                     (0 60000 160 1 2: a halt after 95 bits, half a minute on 4 cores)
 *   endbeam rate TABLE EFFORT SEED LEVEL...           multilevel splitting: how often random bits lead to a halt
 *   endbeam bfs TABLE LIMIT                           every bit sequence, breadth first
 *
 * A tail is a string of pairs (group size, gap + 1), gap + 1 = 0 for the last group; `split` is that of endlayer.py.  The round
 * trip G runs the machine on four single 1s and the tail; it agrees with endlayer.py on the first 2,473 tails (README.md).
 * `score` reads the tail as letters s = 0010, c = 1010 and defects D = 10, T = 101, d = 00, t = 001, and is small when three
 * defects stand close together away from the end.  Adding LAMBDA times Gumbel noise makes the beam a random sample. */
#include <bits/stdc++.h>
#include <thread>
using namespace std;typedef unsigned long long u64;typedef unsigned char u8;
// the two different tables: 0 = this machine (and its two renamings), 1 = 1RB0LE_1RC0RE_... (and its two relatives)
static const char*MA[]={"1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---","1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---"};static const int AST[]={4,2};
struct M{int W[12],V[12],S[12],a;M(int k){a=AST[k];for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*p=MA[k]+7*q+3*b;int i=2*q+b;if(p[2]=='-'){S[i]=-1;continue;}W[i]=p[0]-'0';V[i]=p[1]=='R'?1:-1;S[i]=p[2]-'A';}}
 // tail t (pairs m,s+1) -> out; 0 ok, 1 halt, 2 other
 int G(const string&t,string&out)const{static thread_local vector<u8>T(1<<20,0);static const char*pre="1000100010001000";const int B=24;int e=B;memset(&T[0],0,B);
  for(const char*p=pre;*p;p++)T[e++]=*p=='1';int off=e;
  for(size_t i=0;i<t.size();i+=2){int m=(u8)t[i],s=(u8)t[i+1];T[e++]=1;for(int j=1;j<m;j++){T[e++]=0;T[e++]=1;}if(s)for(int j=1;j<s;j++)T[e++]=0;}
  int hi=e;memset(&T[hi],0,64);int p=B,q=a;bool w=false;u8*A=&T[0];int lim=off-9;
  for(;;){int i=2*q+A[p];if(S[i]<0)return 1;A[p]=W[i];p+=V[i];q=S[i];if(p>off)w=true;else if(w&&p<lim)break;if(p>=hi-2){if(hi+64>(1<<20))return 2;A[hi+62]=A[hi+63]=0;hi++;A[hi+60]=0;}}
  while(hi>off&&!A[hi-1])hi--;out.clear();int x=off-1;if(!A[x])return 2;
  while(x<hi){int m=1;x++;while(x+1<hi&&!A[x]&&A[x+1]){m++;x+=2;}int z=0;while(x<hi&&!A[x]){z++;x++;}if(m>255||z>250)return 2;out.push_back(m);out.push_back(x>=hi?0:z+1);}
  return 0;}
};
static bool reg(const string&u,size_t i){return u[i+1]==4&&(u[i]&1);}
static string split(const string&U,int y){size_t i=0;string u;if(y){if(U.size()>2&&reg(U,0))i=2,u=U;else{u=string("\1\4",2)+U;}}else u=U;
 while(i+2<u.size()&&reg(u,i)&&reg(u,i+2))i+=4;return u.substr(min(i,u.size()));}
static string fmt(const string&t){string r;for(size_t i=0;i<t.size();i+=2){int m=(u8)t[i],s=(u8)t[i+1];r+=to_string(m);if(s==0)r+="$";else if(s!=4)r+="_"+to_string(s-1);r+=" ";}if(!r.empty())r.pop_back();return r;}
static const char*SYM="scDTdt";static const char*PC[]={"0010","1010","10","101","00","001"};static int LEN[]={4,4,2,3,2,3};static int CO[]={0,0,10,10,11,11};
static void cells(const string&t,string&r){r.clear();for(size_t i=0;i<t.size();i+=2){int m=(u8)t[i],s=(u8)t[i+1];r+='1';for(int j=1;j<m;j++)r+="01";for(int j=1;j<s;j++)r+='0';}}
static bool par(const string&s0,string&r){const char*s=s0.data()+2;int n=(int)s0.size()-2;if(n<0){r="|";return true;}static thread_local vector<int>b;static thread_local vector<char>x;b.assign(n+1,1e9);x.assign(n+1,0);for(const char*e:{"","1","11","011","0011","01","0"}){int l=strlen(e);if(l<=n&&!memcmp(s+n-l,e,l)){b[n-l]=l;x[n-l]=9;}}
 for(int i=n-1;i>=0;i--)for(int k=0;k<6;k++){int l=LEN[k];if(i+l<=n&&!memcmp(s+i,PC[k],l)&&b[i+l]<100000000){int c=b[i+l]+100*CO[k];if(c<b[i]||(c==b[i]&&x[i]==2)){b[i]=c;x[i]=k;}}}
 if(b[0]>100000000)return false;r.clear();int i=0;while(x[i]!=9){r+=SYM[(int)x[i]];i+=LEN[(int)x[i]];}r+='|';return true;}
static double score(const string&t){static thread_local string s,w;cells(t,s);if(!par(s,w))return 60;int bar=w.size()-1;vector<int>p;for(int i=0;i<bar;i++)if(w[i]!='s'&&w[i]!='c')p.push_back(i);
 // interior defects weigh more; value of a cluster of 3 (or more) = sum of gaps; distance to end helps
 double best=50;int n=p.size();for(int i=0;i<n;i++){int de=bar-p[i];double endpen=0;
   if(i+1<n){double g=p[i+1]-p[i]-1;if(i+2<n){double h=p[i+2]-p[i+1]-1;double e3=bar-p[i+2]-1;endpen=e3<5?(5-e3)*3:0;best=min(best,g+h+endpen+0.3*p[i]);}
     double e2=bar-p[i+1]-1;endpen=e2<5?(5-e2)*3:0;best=min(best,18+g+endpen+0.3*p[i]);}
   else{endpen=de<6?(6-de)*2:0;best=min(best,34+endpen);}}
 return best;}
static int beam(int c,char**v){int tb=atoi(v[1]);M mc(tb);size_t W=atoll(v[2]);int LV=atoi(v[3]);unsigned sd=atoi(v[4]);double lam=atof(v[5]);
 auto H=[](const string&s){u64 h=0x9E3779B97F4A7C15ull^s.size();for(u8 x:s){h=(h^x)*0xD6E8FEB86659FD93ull;h^=h>>32;}return h;};
 vector<vector<pair<int,char>>>back;vector<string>F{string("\2\0",2)};unordered_set<u64>seen;const int nt=4;
 for(int d=0;d<LV;d++){struct C{double sc;int par;char b;string t;};vector<vector<C>>N(nt);atomic<int>hx(-1);vector<thread>th;
  for(int k=0;k<nt;k++)th.emplace_back([&,k]{mt19937_64 R(sd*1000003ull+d*17+k);string o;uniform_real_distribution<double>U(1e-9,1);for(size_t i=k;i<F.size();i+=nt){int r=mc.G(F[i],o);if(r==1){hx=i;continue;}if(r)continue;for(int y=0;y<2;y++){string t=split(o,y);if(t.size()>140)continue;if(seen.count(H(t)))continue;double sc=score(t)-lam*log(-log(U(R)));N[k].push_back({sc,(int)i,(char)y,std::move(t)});}}});
  for(auto&t:th)t.join();
  if(hx>=0){int i=hx;string bits;printf("HALT depth %d tail %s\n",d,fmt(F[i]).c_str());vector<string>path;for(int l=(int)back.size()-1;l>=0;l--){bits+=char('0'+back[l][i].second);i=back[l][i].first;}reverse(bits.begin(),bits.end());printf("bits %s\n",bits.c_str());return 0;}
  vector<C>A;for(auto&n:N)for(auto&x:n)A.push_back(std::move(x));N.clear();
  sort(A.begin(),A.end(),[](const C&a,const C&b){return a.sc<b.sc;});vector<string>G;back.emplace_back();for(auto&x:A){if(G.size()>=W)break;if(seen.insert(H(x.t)).second){back.back().push_back({x.par,x.b});G.push_back(std::move(x.t));}}
  F.swap(G);if(d%20==19){double m=0;for(size_t i=0;i<min<size_t>(100,F.size());i++)m+=score(F[i])/100;printf("level %d size %zu top score %.1f e.g. %s\n",d+1,F.size(),m,fmt(F[0]).c_str());fflush(stdout);}
 }}
static int rate(int c,char**v){M mc(atoi(v[1]));size_t E0=atoll(v[2]),E=E0;unsigned sd=atoi(v[3]);vector<double>L;for(int i=4;i<c;i++)L.push_back(atof(v[i]));const int nt=4;
 // state is "regenerated" when the tail is 2$. Stage 0: from 2$, steps per cycle and P(reach level 0 before regeneration)
 const string R0("\2\0",2);vector<string>P{R0};double logp=0;double cyc=0;
 for(size_t l=0;l<=L.size();l++){bool last=l==L.size();E=last?E0*20:E0;vector<vector<string>>N(nt);vector<u64>hit(nt),stp(nt),halt(nt);vector<thread>th;
  for(int k=0;k<nt;k++)th.emplace_back([&,k]{mt19937_64 R(sd*7919ull+l*101+k);string t,o;for(size_t e=k;e<E;e+=nt){t=P[R()%P.size()];for(;;){int r=mc.G(t,o);stp[k]++;if(r==1){halt[k]++;hit[k]++;break;}if(r||o.size()>400)break;t=split(o,R()&1);if(t==R0)break;if(!last&&score(t)<=L[l]){hit[k]++;N[k].push_back(t);break;}}}});
  for(auto&t:th)t.join();u64 h=0,s=0,ha=0;for(int k=0;k<nt;k++)h+=hit[k],s+=stp[k],ha+=halt[k];double p=double(h)/E;
  printf("level %s p=%.3e hits %llu halts %llu mean steps %.1f\n",last?"HALT":to_string(L[l]).c_str(),p,h,ha,double(s)/E);fflush(stdout);
  if(!h){puts("extinct");return 0;}logp+=log10(p);if(!last){P.clear();for(auto&n:N)for(auto&t:n)P.push_back(t);if(P.empty())return 0;}}
 // cycle length
 {mt19937_64 R(sd);string t=R0,o;u64 n=0,rn=0;for(;n<3000000;n++){if(mc.G(t,o))break;t=split(o,R()&1);rn+=t==R0;}cyc=double(n)/rn;}
 printf("P(halt per cycle)=10^%.2f, cycle %.2f round trips, rate per round trip 10^%.2f\n",logp,cyc,logp-log10(cyc));}
static int bfs(int c,char**v){M mc(atoi(v[1]));size_t N=atoll(v[2]);unordered_set<string>S;vector<string>F{string("\2\0",2)};S.insert(F[0]);string o;int d=0;
 while(!F.empty()&&S.size()<N){vector<string>H;for(auto&t:F){if(int r=mc.G(t,o)){printf("%s after %d bits: %s\n",r==1?"HALT":"outside the model",d,fmt(t).c_str());return 1;}for(int y=0;y<2;y++){string u=split(o,y);if(S.insert(u).second)H.push_back(u);}}F.swap(H);d++;}
 printf("%zu tails, all sequences of up to %d bits, no halt\n",S.size(),d);return 0;}
int main(int c,char**v){string m=c>1?v[1]:"";if(m=="search"&&c==7)return beam(c-1,v+1);if(m=="rate"&&c>5)return rate(c-1,v+1);if(m=="bfs"&&c==4)return bfs(c-1,v+1);fputs("see the comment at the top\n",stderr);return 2;}
