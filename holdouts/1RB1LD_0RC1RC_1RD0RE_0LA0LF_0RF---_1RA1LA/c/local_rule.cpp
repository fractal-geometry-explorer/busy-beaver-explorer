// Is "every K neighbouring blocks look like blocks that occur" enough to exclude a halt? (No for K = 4 and 5.)
// 1. learn the K-block pieces of zones from a random exact walk; 2. until T1, build random zones from the pieces, run one round, add the pieces
// of the result; 3. for T2 seconds, change zones step by step towards long trips (MODE 3), always obeying the rule, and print those that halt.
//   g++ -O2 -o local_rule local_rule.cpp && ./local_rule K 14 SEED T1 T2 /dev/null 3        (block lengths above 14 count modulo 3)
#include <bits/stdc++.h>
using namespace std;
static const char*M="1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA";
int W[6][2],D[6][2],NX[6][2];static unsigned char T[1<<16];
// returns 0 ok,1 halt,2 other
static long mxt=0;static double rich=0;
int rnd(const string&Z,int n,string&Z2,int&n2){memset(T,0,sizeof T);int lo=8192,p=lo;for(char c:Z)T[p++]=c-'0';for(int i=0;i<n;i++){T[p++]=1;T[p++]=1;T[p++]=0;}T[p++]=0;T[p++]=1;int hi=p,s=0,R=p;while(R>lo&&!T[R])R--;long la=0;mxt=0;rich=0;
 for(long k=0;k<20000000;k++){int b=T[p];if(NX[s][b]<0)return 1;T[p]=W[s][b];if(W[s][b]){if(p>R)R=p;}else if(p==R){while(R>lo&&!T[R])R--;}p+=D[s][b];s=NX[s][b];if(p<lo)lo=p;if(p>65000||p<5)return 2;
  if(p>R&&(s==4||(s==2&&T[p-1]))){if(k-la>mxt)mxt=k-la;la=k;}
  if(p>hi){hi=p;if(s==0&&T[p-1]==1&&T[p-2]==0){int e=p-2,u=0;while(e-3>=lo&&!T[e-1]&&T[e-2]&&T[e-3])e-=3,u++;if(u>=8){int a=lo;while(a<e&&!T[a])a++;Z2.assign(T+a,T+e);for(char&c:Z2)c+='0';n2=u;return 0;}}}}
 return 2;}
void init(){for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*s=M+7*i+3*b;NX[i][b]=s[2]=='-'?-1:s[2]-'A';W[i][b]=s[0]-'0';D[i][b]=s[1]=='R'?1:-1;}}
string runs(const string&Z){string s=Z+"110",o;int r=0,prev=-1,c=0;auto fl=[&]{if(c){o+=to_string(prev);if(c>1)o+="^"+to_string(c);o+=" ";}};for(char ch:s){if(ch=='1')r++;else{if(r==prev)c++;else{fl();prev=r;c=1;}r=0;}}fl();return o;}
typedef unsigned long long u;typedef vector<int> V;int K,CP;int cl(int x){return x<=CP?x:CP-2+(x-CP-1)%3;}
unordered_map<u,vector<int>> nx;u mk;size_t nf=0;u push(u c,int a){return (c<<5|a)&mk;}
int addw(V r){for(int i=0;i<K;i++)r.push_back(2);u c=mk;int n=0;for(int x:r){int a=cl(x);auto&v=nx[c];if(find(v.begin(),v.end(),a)==v.end())v.push_back(a),n++,nf++;c=push(c,a);}return n;}
bool ok(V r){for(int i=0;i<K;i++)r.push_back(2);u c=mk;for(int x:r){auto z=nx.find(c);if(z==nx.end())return false;int a=cl(x);if(find(z->second.begin(),z->second.end(),a)==z->second.end())return false;c=push(c,a);}return true;}
V pr(const string&Z0){string Z=Z0+"110";V r;int k=0;for(char ch:Z)if(ch=='1')k++;else r.push_back(k),k=0;if(k)r.push_back(k);while(r.size()&&r.back()==2)r.pop_back();return r;}
string mkz(const V&r){string z;for(int x:r)z+=string(x,'1')+"0";if(r.back()>=2)z.resize(z.size()-3);else z="";return z;}string sh(const V&r){string s;for(int x:r)s+=to_string(x)+" ";return s;}
int main(int c,char**v){init();K=atoi(v[1]);CP=atoi(v[2]);mt19937 g(atoi(v[3]));double T1=atof(v[4]),T2=atof(v[5]);int sm=atoi(v[7]);mk=(1ull<<5*(K-1))-1;auto t0=clock();auto T=[&]{return (clock()-t0)/1e6;};
 vector<V> pool;{string Z="1",Z2;int n2;mt19937 h(1);while(T()<10){int e=rnd(Z,40+(h()&7)+8*(Z.size()/24),Z2,n2);if(e){puts("halt or error in the exact walk");return 1;}Z=Z2;if(Z.size()>300){Z="1";continue;}V r=pr(Z);if(r.empty()||r[0]==1)continue;addw(r);if(r.size()<30)pool.push_back(r);}}
 printf("K%d cap%d factors after 10 s of the exact walk %zu\n",K,CP,nf);T1+=10;
 u two=0;for(int i=0;i<K-1;i++)two=two<<5|2;
 auto gen=[&](V&r){r.clear();u cx=mk;int L=2+g()%14;for(int i=0;i<60;i++){auto&S=nx[cx];if(S.empty())return false;if(cx==two&&(i>L||g()%3==0))break;int a=S[g()%S.size()];if(i>L)for(int x:S)if(x==2)a=2;int x=a;if(a>=CP-2&&g()%4==0)x+=3*(1+g()%2);r.push_back(x);cx=push(cx,a);}while(r.size()&&r.back()==2)r.pop_back();return r.size()>0;};
 long N=0,H=0,nn=0;double p2=T1/4;auto run=[&](const V&r,int rr,V&o){string z=mkz(r),Z2;int n2;int e=rnd(z,16+rr+8*(z.size()/24),Z2,n2);if(e==0)o=pr(Z2);return e;};
 V r,o;while(T()<T1){if(g()%3==0&&pool.size()){r=pool[g()%pool.size()];if(g()%2){size_t j=g()%r.size();r[j]+=g()%2?3:-3;if(r[j]<0||r[0]<=0||!ok(r))continue;}}else if(!gen(r))continue;if(r[0]<=0||r.back()<3)continue;size_t ln=0;for(int x:r)ln+=x+1;if(ln>260)continue;int rr=g()&7;int e=run(r,rr,o);N++;if(e==1){H++;if(H<4){printf("HALT %sr%d\n",sh(r).c_str(),rr);}continue;}if(e)continue;int k=addw(o);nn+=k;if(k&&o.size()<40)pool.push_back(o);
   if(T()>p2){printf(" t%.0f rounds %ld new %ld factors %zu halts %ld\n",T(),N,nn,nf,H);nn=0;p2+=T1/4;}}
 ofstream of(v[6]);for(auto&x:nx)for(int a:x.second){for(int i=K-2;i>=0;i--)of<<(x.first>>5*i&31)<<' ';of<<a<<"\n";}
 long tr=0,ha=0,nw=0;double te=T()+T2,gb=0;while(T()<te){V cur;int cr=0;double cs=-1;for(int k=0;k<3000&&T()<te;k++){V n=cur;int rr=cr;if(n.empty()){if(!gen(n))continue;rr=g()&7;}else{if(g()%4==0)rr=g()&7;int m=1+g()%2;while(m--){int op=g()%6;size_t i=g()%n.size();if(op==0)n[i]=2+g()%17;else if(op==1&&n.size()>1)n.erase(n.begin()+i);else if(op==2)n.insert(n.begin()+i,2+g()%(g()%2?3:15));else if(op==3)n[i]+=g()%2?3:-3;else if(op==4){size_t j=g()%n.size();if(j<i)swap(i,j);V cp(n.begin()+i,n.begin()+min(j+1,i+4));n.insert(n.begin()+i,cp.begin(),cp.end());}else{V q;if(gen(q)){size_t a=g()%n.size(),b=g()%q.size();n.resize(a);n.insert(n.end(),q.begin()+b,q.end());}}if(n.empty())break;}}
   while(n.size()&&n.back()==2)n.pop_back();if(n.empty()||n.size()>30||n[0]<=0)continue;bool g0=true;size_t ln=0;for(int x:n){if(x<0)g0=false;ln+=x+1;}if(!g0||ln>260||n.back()<3||!ok(n))continue;tr++;int e=run(n,rr,o);if(e==1){ha++;if(ha<=4)printf("MCHALT %sr%d\n",sh(n).c_str(),rr);break;}if(e)continue;nw+=addw(o);int a=0,b=0;for(int x:o)x==2?b++:a++;double sc=sm==2?4*log(mxt+1.0):sm==3?mxt/400.0:sm==4?mxt/(ln+40.0):sm==0?a-0.3*b:sm==1?a:-0.0+b*0.1;gb=max(gb,sc);if(sc>=cs||g()%1000<exp(-(cs-sc)/0.7)*1000){cur=n;cr=rr;cs=sc;}}}
 printf("best %.1f; K%d adaptive rounds %ld halts %ld new factors %ld total %zu\n",gb,K,tr,ha,nw,nf);}
