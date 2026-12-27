// The far end of the word of table T45, phase end by phase end (README.md, "The word is the count, written in blocks").
//   farend follow WORD OUT EVENTS KEY MIN   follow WORD (a file of 0s and 1s) while at least MIN cells are known; one line per
//                                           phase end: number, cells known, answers to both kinds of cleanup, last KEY cells
//   farend random SEED SECONDS              one phase end on made-up words: halts against the fewest bits of any suffix
#include <bits/stdc++.h>
#include <sys/resource.h>
using namespace std; typedef unsigned __int128 u128; typedef long long ll;
// table of 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE
static const int TW[12]={1,0,0,0,1,1,0,-1,1,0,1,1}, TD[12]={1,1,-1,1,-1,-1,-1,0,-1,-1,1,-1}, TS[12]={1,0,2,4,4,3,4,-1,5,2,0,4};
struct Num{ u128 v; int bits; bool exact; }; // exact value, or v mod 2^bits
struct Halt{ string s; };
struct Ctx{ string w; vector<int> j,x,pos; int nL; string E; ll NE; vector<int> c; vector<ll> cap; vector<char> ex; vector<u128> val; };
static map<string,ll> endN;
static int rawcall(string&w,int st,size_t&far){ ll p=0; ll s=0; while(p>=0){ if((size_t)p>=w.size()) w.append(64,'\0');
  if((size_t)p>far)far=p; int i=2*st+w[p]; if(TS[i]<0) throw Halt{"halt in the end"}; w[p]=TW[i]; p+=TD[i]; st=TS[i]; if(++s>3000000LL) throw Halt{"long end"}; } return st; }
static ll nend(const string&E){ auto it=endN.find(E); if(it!=endN.end()) return it->second; string w=E; ll n=0; size_t f=0; while(rawcall(w,1,f)==4)n++; endN[E]=n; return n; }
static void setup(Ctx&C){ string&w=C.w; size_t i=0,n=w.size(); C.j.clear();C.x.clear();C.pos.clear();
  while(i+3<n&&w[i]==1){ size_t e=i+2; while(e<n&&w[e])e++; if(e>=n)break; ll r=e-i-2; if(r%2==0)break; C.pos.push_back(i); C.j.push_back((r+1)/2); C.x.push_back(w[i+1]); i=e+1; }
  C.pos.push_back(i); C.nL=C.j.size(); C.E=w.substr(i); C.NE=nend(C.E); C.c.assign(C.nL+1,0); C.cap.assign(C.nL+1,0); C.ex.assign(C.nL+1,0); C.val.assign(C.nL+1,0);
  Num N{(u128)C.NE,0,true}; C.ex[C.nL]=1; C.val[C.nL]=N.v;
  for(int k=C.nL-1;k>=0;k--){ int j=C.j[k]; if(!N.exact&&N.bits<j-1) throw Halt{"window"}; if(j>100) throw Halt{"big letter"}; u128 m=(u128)1<<(j-1); u128 c=N.v&(m-1); int e=(c==m-1);
    C.c[k]=0; // class kept as cap below
    // child capacity after the skip, when this letter gets all its N_k calls
    if(j-1>40) throw Halt{"huge letter"};
    C.cap[k]=(ll)c+(ll)(2-e)*(ll)m;
    u128 v=C.x[k]+2*(N.v>>(j-1))+2*e;
    if(N.exact){ N.v=v; if(v>>100){ N.exact=false; N.bits=100; N.v&=(((u128)1<<100)-1);} }
    else { N.bits=N.bits-(j-1)+1; if(N.bits>100)N.bits=100; N.v=v&(((u128)1<<N.bits)-1); }
    C.ex[k]=N.exact; C.val[k]=N.exact?N.v:0; } }
struct Node{ int k; bool live=false; ll left=0; /*plain calls still allowed before the overflow*/ bool full=false; string cells; };
static Ctx*G; static vector<Node> ND; static size_t FAR;
// A node not yet woken has received all its plain calls except `left`.
static int ncall(int k,int st);
static int sim(int k,int st){ Node&nd=ND[k]; if(k==G->nL) return rawcall(nd.cells,st,FAR);
  string&w=nd.cells; int n=w.size(),p=0; while(p>=0){ if(p==n){ st=ncall(k+1,st); p--; continue;} int i=2*st+w[p]; if(TS[i]<0) throw Halt{"halt in letter "+to_string(k)}; w[p]=TW[i]; p+=TD[i]; st=TS[i]; } return st; }
static void wake(int k){ Node&nd=ND[k]; nd.live=true; Ctx&C=*G;
  // received so far: N_k - left
  if(k==C.nL){ nd.cells=C.E; ll n=C.NE-nd.left; for(ll i=0;i<n;i++) if(rawcall(nd.cells,1,FAR)!=4) throw Halt{"end plain"}; return; }
  nd.cells.assign(C.w,C.pos[k],C.pos[k+1]-C.pos[k]); int j=C.j[k]; ll m=1LL<<(j-1); Node&ch=ND[k+1]; ch.live=false;
  if(C.ex[k]){ u128 n=C.val[k]-nd.left; ll sk; if(n>6){ u128 s=n-4-(n&1); u128 done=(u128)m*(s>>1); if(done>C.val[k+1]) throw Halt{"cap"}; u128 l=C.val[k+1]-done; ch.left=(ll)l; ll r=(ll)(n-s); for(ll i=0;i<r;i++) if(sim(k,1)!=4) throw Halt{"plain"}; }
     else { if(C.val[k+1]>(((u128)1)<<60)) throw Halt{"cap2"}; ch.left=(ll)C.val[k+1]; for(ll i=0;i<(ll)n;i++) if(sim(k,1)!=4) throw Halt{"plain"}; } }
  else { // n = N_k - left; N_k = x + 2q + 2e; skip s = 2(q-3) calls (left small), child left = c + 3m
    int e=0; ll cap=C.cap[k]; ll c=cap%m; if(cap/m==1) e=1; ll r=C.x[k]+6+2*e-nd.left; if(r<0) throw Halt{"left too big"}; ch.left=c+3*m; for(ll i=0;i<r;i++) if(sim(k,1)!=4) throw Halt{"plain"}; } }
static int ncall(int k,int st){ Node&nd=ND[k]; if(!nd.live){ if(st==1&&nd.left>0){ nd.left--; return 4;} wake(k);} return sim(k,st); }
static string event(Ctx&C,const char*tail,string&ans){ G=&C; ND.assign(C.nL+1,Node()); for(int i=0;i<=C.nL;i++)ND[i].k=i; ND[0].left=0; ans=""; for(const char*p=tail;*p;p++) ans+=char('A'+ncall(0,*p-'A'));
  string o; for(int k=0;k<=C.nL;k++){ if(!ND[k].live) wake(k); o+=ND[k].cells; } while(o.size()&&!o.back())o.pop_back(); return o; }
static size_t cut(const string&x,size_t p){ vector<vector<size_t>> B; for(size_t s=p;s<min(p+12,x.size());s++){ if(s&&x[s-1])continue; size_t i=s; vector<size_t> st{s}; while(i+3<x.size()&&x[i]==1&&st.size()<60){ size_t e=i+2; while(e<x.size()&&x[e])e++; if(e>=x.size()||(e-i-2)%2==0)break; i=e+1; st.push_back(i);} B.push_back(st);} if(B.empty())return x.size();
  size_t m=0; for(auto&b:B)m=max(m,b.size()); vector<vector<size_t>> S; for(auto&b:B) if(b.size()+3>=m||b.size()>=50)S.push_back(b);
  for(size_t q:S[0]){ bool ok=true; for(auto&b:S) if(!binary_search(b.begin(),b.end(),q)){ok=false;break;} if(ok)return q; } return x.size(); }
static int go(int argc,char**argv){ ifstream f(argv[1]); string s; f>>s; for(auto&c:s)c-='0'; FILE*o=fopen(argv[2],"w"); ll maxe=atoll(argv[3]); size_t key=atoi(argv[4]); size_t minlen=atoi(argv[5]); bool dump=argc>6; string E=s,last; time_t t0=time(0);
  for(ll ev=0;ev<maxe&&E.size()>minlen;ev++){ Ctx C; C.w=E; string a1,a2,x1,x2; try{ setup(C); x1=event(C,"BEAA",a1); x2=event(C,"BEAAA",a2);}catch(Halt&h){ fprintf(o,"%lld STOP %s len %zu\n",ev,h.s.c_str(),E.size()); fprintf(stderr,"%lld %s\n",ev,h.s.c_str()); break; }
    size_t m=0; while(m<x1.size()&&m<x2.size()&&x1[x1.size()-1-m]==x2[x2.size()-1-m])m++; size_t q=cut(x1,x1.size()-m); string y=x1.substr(q);
    // key: last `key` cells of E from a letter boundary
    size_t kb=C.pos[0]; for(int k=0;k<=C.nL;k++) if(E.size()-C.pos[k]>=key) kb=C.pos[k]; string K=E.substr(kb); for(auto&c:K)c+='0'; fprintf(o,"%lld %zu %s %s %s\n",ev,E.size(),a1.c_str(),a2.c_str(),K.c_str());
    if(dump){ string z=y; for(auto&c:z)c+='0'; printf("%s\n",z.c_str()); }
    if(ev%200==0){ fflush(o); fprintf(stderr,"%lld len %zu %lds ends %zu\n",ev,E.size(),(long)(time(0)-t0),endN.size()); }
    E=y; }
  fclose(o); return 0; }
int follow(int c,char**v){ // big stack
  struct A{int c;char**v;}; static A a{c,v}; pthread_attr_t at; pthread_attr_init(&at); pthread_attr_setstacksize(&at,(size_t)4<<30); pthread_t th; pthread_create(&th,&at,[](void*p)->void*{A*a=(A*)p; go(a->c,a->v); return 0;},&a); pthread_join(th,0); return 0; }
static void batch(int seed,int secs){ mt19937_64 g(seed); auto U=[&](int n){return (int)(g()%n);}; map<int,array<ll,2>> T; time_t t0=time(0); string A("\0\1\0\1\0\1\1\1\0\1\0\0\1",13);
  auto bits=[](const char*s){ string r; for(;*s;s++) r+=char(*s-'0'); return r; };
  map<string,ll> why; 
  while(time(0)-t0<secs) for(int rep=0;rep<200;rep++){ string s; int mn=999; // young letters, digits, end
    int ny=5+U(30); string y; for(int i=0;i<ny;i++){ static const int J[]={1,1,1,1,1,1,2,2,2,2,3,3,3,4,4,5,6,7,8}; int j=J[U(19)]; y+=char(1); y+=char(U(2)); y+=string(2*j-1,char(1)); y+=char(0);} 
    string d; int nd=U(26); for(int i=0;i<nd;i++) d+= U(2)?bits("1110"):bits("1011101010");
    s=y+d+string(1,1)+string(1,char(U(2)))+bits("01010110101"); for(int k=U(4);k--;) s+=A; for(int k=U(8);k--;) s+=bits("001");
    Ctx C; C.w=s; int h=0; try{ setup(C); for(int k=0;k<=ny&&k<=C.nL;k++){ int b=0; u128 v=C.ex[k]?C.val[k]:(((u128)1)<<100); while(v){b++;v>>=1;} mn=min(mn,b);} if(mn==0||mn>30) continue; string a; event(C,U(2)?"BEAA":"BEAAA",a);} catch(Halt&e){ if(e.s.substr(0,4)=="halt")h=1; else {why[e.s]++; continue;} }
    T[mn][0]++; T[mn][1]+=h; if(h&&mn>=3&&T[mn][1]<4){ for(auto&c:s)c+='0'; printf("ex %d %s\n",mn,s.c_str()); } }
  for(auto&t:T) printf("min bits %d: tries %lld halts %lld\n",t.first,t.second[0],t.second[1]); for(auto&x:why) printf("%s %lld\n",x.first.c_str(),x.second); }
static int rnd(int c,char**v){ static int a[2]={atoi(v[1]),atoi(v[2])}; pthread_attr_t at; pthread_attr_init(&at); pthread_attr_setstacksize(&at,(size_t)1<<30); pthread_t th; pthread_create(&th,&at,[](void*)->void*{batch(a[0],a[1]);return 0;},0); pthread_join(th,0); return 0; }
int main(int c,char**v){ if(c<4) return 2; string m=v[1]; return m=="follow"? follow(c-1,v+1) : rnd(c-1,v+1); }
