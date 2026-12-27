// Whole rounds (growth + stall) of 1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA in one step each.
//
// Checkpoint: 0^inf Z (110)^n 01 A> 0^inf. The zone Z is written as runs of ones separated by single 0s, "x^c" = c runs of length x;
// its last run includes the first two ones of the body, and the first 110 of the body is the end of that run.
// A round is computed by direct simulation from a small tape: n and every long run or long repeat in Z are replaced by a small number
// with the same remainder mod m (3m for run lengths), one more simulation per replaced number gives the slope, and a last simulation with
// all numbers raised together must match the linear prediction, else m is doubled. Results are cached. The extrapolation is checked, not proved.
//
//   g++ -O2 -o round_map round_map.cpp -lgmpxx -lgmp
//   ./round_map real SECONDS "6 3" 35 [ROUNDS [PRINT]]   the real run (its first checkpoint with n >= 30 is "6 3", n = 35, step 14,664)
//   ./round_map rand SEED SECONDS                        n mod 4 as the round before leaves it, the rest of n drawn at random
//   ./round_map check SEED SECONDS                       compares rounds with a direct simulation of the full tape
#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;typedef long long ll;
static const char*M="1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA";struct Tr{signed char w,d,n;};static Tr TT[6][2];
struct It{ll x,c;bool operator==(const It&o)const{return x==o.x&&c==o.c;}};typedef vector<It> Z;
static vector<unsigned char> T(1<<21);ll simst=0,sims=0,reach=0; /* reach: cells of the zone the last simulation read */
int sim(const Z&z,ll n,Z&o,ll&n2){sims++;size_t len=0;for(auto&i:z)len+=(i.x+1)*i.c;if(len*3+n*12+4000>T.size())return 3;const int lo0=2000;fill(T.begin(),T.begin()+lo0+len+n*7+2000+len*2,0);int p=lo0;for(auto&i:z)for(ll k=0;k<i.c;k++){for(ll j=0;j<i.x;j++)T[p++]=1;T[p++]=0;}
 p-=3; /* the last 110 belongs to the body */ for(ll i=0;i<n;i++){T[p++]=1;T[p++]=1;T[p++]=0;}T[p++]=0;T[p++]=1;int hi=p,lo=lo0,s=0;
 for(ll k=0;k<400000000;k++){const Tr&t=TT[s][T[p]];if(t.n<0){simst+=k;reach=lo0+(ll)len-lo;return 1;}T[p]=t.w;p+=t.d;s=t.n;if(p<lo){lo=p;if(p<10)return 2;}
  if(p>hi){hi=p;if((size_t)hi+10>T.size())return 3;if(s==0&&T[p-1]==1&&T[p-2]==0){int e=p-2,u=0;while(e-3>=lo&&!T[e-1]&&T[e-2]&&T[e-3])e-=3,u++;if(u>=8){simst+=k;reach=lo0+(ll)len-lo;o.clear();int a=lo;while(a<e&&!T[a])a++;ll r=0;auto add=[&](ll x){if(o.size()&&o.back().x==x)o.back().c++;else o.push_back({x,1});};for(int i=a;i<e;i++){if(T[i])r++;else{add(r);r=0;}}add(r+2);n2=u;return 0;}}}}
 return 2;}
struct Res{int e;Z o;ll n2;struct V{int kind,idx;ll base,step;vector<ll> dx,dc;ll dn;};vector<V> v;};
struct KH{size_t operator()(const string&s)const{return hash<string>()(s);}};unordered_map<string,Res> cache;unordered_map<string,int> modk;ll hits=0,miss=0,maxm=8;
string str(const Z&z){string s;for(auto&i:z){s+=to_string(i.x);if(i.c>1)s+="^"+to_string(i.c);s+=" ";}return s;}
static ll md(const mpz_class&n,ll m){return mpz_fdiv_ui(n.get_mpz_t(),m);}
// one round; returns 0 ok 1 halt else error
int round1(Z&z,mpz_class&n,string*why=nullptr){
 for(ll m=8;m<=512;m*=2){Z b=z;struct V{int kind,idx;ll base,step;};vector<V> vs;size_t len=0;for(size_t i=0;i<z.size();i++){if(z[i].c>=16+m){ll b0=16+(z[i].c-16)%m;b[i].c=b0;vs.push_back({0,(int)i,b0,m});}if(z[i].x>=20+3*m){ll b0=20+(z[i].x-20)%(3*m);b[i].x=b0;vs.push_back({1,(int)i,b0,3*m});}len+=(b[i].x+1)*b[i].c;}
  ll nb=32+8*(len/16);nb=(nb+m-1)/m*m;ll n0=nb+md(n,m);if(n<(long)(n0+m)){n0=n.get_si();/*small body: direct*/}
  string key=str(b)+"|"+to_string(md(n,m))+"|"+to_string(m);for(auto&q:vs)key+=","+to_string(q.kind)+":"+to_string(q.idx);
  auto it=cache.find(key);if(it==cache.end()){auto mk=modk.find(key);if(mk!=modk.end())continue;miss++;Res R;R.e=sim(b,n0,R.o,R.n2);if(R.e==2||R.e==3){if(why)*why="sim error "+to_string(R.e)+" "+str(b);return R.e;}bool ok=true;
    vector<Res::V> rv;vs.push_back({2,-1,n0,m});for(auto&q:vs){Z b2=b;ll nn=n0;if(q.kind==0)b2[q.idx].c+=q.step;else if(q.kind==1)b2[q.idx].x+=q.step;else nn+=q.step;Z o;ll n2=0;ll extra=0;int e=sim(b2,nn+extra,o,n2);if(e!=R.e){ok=false;break;}Res::V r{q.kind,q.idx,q.base,q.step,{},{},0};if(e==0){if(o.size()!=R.o.size()){ok=false;break;}for(size_t i=0;i<o.size()&&ok;i++){r.dx.push_back(o[i].x-R.o[i].x);r.dc.push_back(o[i].c-R.o[i].c);}r.dn=n2-R.n2;}rv.push_back(r);}
    if(ok){Z b2=b;ll nn=n0;for(size_t j=0;j<vs.size();j++){auto&q=vs[j];ll f=2+(j%2);if(q.kind==0)b2[q.idx].c+=f*q.step;else if(q.kind==1)b2[q.idx].x+=f*q.step;else nn+=f*q.step;}Z o;ll n2=0;int e=sim(b2,nn,o,n2);if(e!=R.e)ok=false;else if(e==0){Z p=R.o;ll pn=R.n2;for(size_t j=0;j<rv.size();j++){ll f=2+(j%2);for(size_t i=0;i<p.size();i++)p[i].x+=f*rv[j].dx[i],p[i].c+=f*rv[j].dc[i];pn+=f*rv[j].dn;}if(!(p==o)||pn!=n2)ok=false;}}
    if(!ok){modk[key]=1;maxm=max(maxm,m*2);continue;}R.v=rv;if(cache.size()>3000000)cache.clear();it=cache.emplace(key,R).first;}else hits++;
  const Res&R=it->second;if(R.e==1)return 1;Z o=R.o;mpz_class nn((long)R.n2);for(auto&q:R.v){if(q.kind==2){mpz_class f=(n-(long)q.base)/(long)q.step;nn+=f*(long)q.dn;for(size_t i=0;i<o.size();i++){if(q.dx[i]||q.dc[i]){if(why)*why="zone depends on n";return 5;}}}else{ll f=((q.kind==0?z[q.idx].c:z[q.idx].x)-q.base)/q.step;for(size_t i=0;i<o.size();i++)o[i].x+=f*q.dx[i],o[i].c+=f*q.dc[i];nn+=(long)(f*q.dn);}}
  z=o;n=nn;return 0;}
 if(why)*why="modulus too large";return 4;}
int main(int c,char**v){for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*s=M+7*i+3*b;TT[i][b]=s[2]=='-'?Tr{1,1,-1}:Tr{(signed char)(s[0]-'0'),(signed char)(s[1]=='R'?1:-1),(signed char)(s[2]-'A')};}
 auto t0=clock();auto Tm=[&]{return (clock()-t0)/1e6;};string mode=v[1];map<int,ll> er;
 if(mode=="check"){mt19937_64 g(atoi(v[2]));double TL=atof(v[3]);Z z{{3,1}};ll ok=0,bad=0,ext=0;while(Tm()<TL){ll len=0;bool lg=false;for(auto&i:z){len+=(i.x+1)*i.c;lg|=i.c>=24||i.x>=44;}if(len>900){z={{3,1}};continue;}ll nn=80+len+g()%400;Z d;ll dn=0;Z a=z;int e=sim(z,nn,d,dn);mpz_class n((long)nn);int e2=round1(a,n);if(e==e2&&(e||(a==d&&n==(long)dn)))ok++,ext+=lg;else{bad++;printf("MISMATCH %s n=%lld\n",str(z).c_str(),nn);}z=d;if(e)z={{3,1}};}printf("direct simulation agrees in %lld rounds (%lld with a long block in the zone), disagrees in %lld\n",ok,ext,bad);return 0;}
 
 if(mode=="rand"){mt19937_64 g(atoi(v[2]));double TL=atof(v[3]);Z z{{3,1}};ll R=0;map<int,ll> ni;ll mxe=0;ll c=3;/* n mod 4 is fixed by the round before, the rest is random */while(Tm()<TL){mpz_class n((unsigned long)(((g()>>34)+(1<<28))/4*4+c));Z old=z;string w;int e=round1(z,n,&w);R++;c=e?3:mpz_class(n%4).get_si();if(e==1){printf("HALT after %lld rounds: zone %s n mod 512 = %ld\n",R,str(old).c_str(),n.get_si()%512);fflush(stdout);er[1]++;z={{3,1}};}else if(e){if(er[e]++<5)printf("err %d %s zone %s\n",e,w.c_str(),str(old).substr(0,200).c_str());z={{3,1}};}int k=0;for(auto&i:z)if(i.x!=2)k+=i.c,mxe=max(mxe,i.x);else mxe=max(mxe,i.c);ni[k]++;}
  printf("rounds %lld hits %lld miss %lld cache %zu maxmod %lld biggest %lld |",R,hits,miss,cache.size(),maxm,mxe);for(auto&x:er)printf(" e%d:%lld",x.first,x.second);printf(" | non-2:");for(auto&x:ni)printf(" %d:%.2g",x.first,x.second/(double)R);puts("");}
 else{Z z{{3,1}};/* start given as runs then n */double TL=atof(v[2]);z.clear();{stringstream s(v[3]);string t;while(s>>t){size_t p=t.find('^');z.push_back({atoll(t.c_str()),p==string::npos?1:atoll(t.c_str()+p+1)});}}mpz_class n(v[4]);ll lim=c>5?atoll(v[5]):1ll<<60,pr=c>6?atoll(v[6]):0;ll R=0;while(Tm()<TL&&R<lim){if(R<pr){gmp_printf("%lld: %s n=%Zd\n",R,str(z).c_str(),n.get_mpz_t());}string w;int e=round1(z,n,&w);if(e){printf("%s at round %lld zone %s\n %s\n",e==1?"*** HALT ***":"stop",R,str(z).substr(0,300).c_str(),w.c_str());break;}R++;}
  printf("rounds %lld bits of n %zu hits %lld miss %lld maxmod %lld zone %s %.0fs\n",R,mpz_sizeinbase(n.get_mpz_t(),2),hits,miss,maxm,str(z).substr(0,200).c_str(),Tm());}}
