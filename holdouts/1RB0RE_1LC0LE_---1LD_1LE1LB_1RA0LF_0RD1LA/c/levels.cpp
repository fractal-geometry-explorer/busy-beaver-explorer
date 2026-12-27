// Search for a closed set of lists, with levels as steps that start and return (follows closure.cpp).  A state is the head, the list on its
// left, the read part of the list on its right, and a node of a graph that says which tokens can follow.  To keep the number of states finite:
//   the graph of the strings remembers the last KS tokens;
//   when the left list has more than KL entries (zeros not counted), the lower part is put aside with the caller, and the upper part goes on as a
//   state of its own; when the head needs the lower part, the state is a return, and it is joined with every caller;
//   behind the first KR entries (or the first big one) the right list is cut and put into the graph;
//   sizes are made independent of each other: a lower bound from a short list, the remainder mod 60, and 5 w for w words in front of a number.
// Each of these only adds lists.  A set that closes would prove no halt for the lists in it; a FAIL HALT may be false.  It has not closed so far.
//   levels B K0 SECONDS MOVES WID KS KL KR < start strings      one digit each, KL and KR in hexadecimal; MOVES: steps before a state is widened
//   levels 150 3 40 1000 0 2 9 6      with the line "0 0 10 6 0 0 5 $"; PROV=1 prints the way to each halt (trail_test.cpp runs it for real)
// Other settings are environment variables (LN, L6, L5: lower bounds; MD: modulus; BR: bits of case splits before a state is widened).
#include <bits/stdc++.h>
using namespace std; typedef int I;
const int NV=18; struct It{short k; I c; short t[NV];}; typedef vector<It> V;
struct Halt{}; struct Read{}; struct ReadL{}; struct Split{int kind,x,y;}; // 0 low x, 1 mod x y, 2 cmp x y
struct Stuck{const char*w;};
static bool z(const It&a){for(int i=0;i<NV;i++)if(a.t[i])return false;return true;}
static int fv(const It&a){for(int i=0;i<NV;i++)if(a.t[i])return i;return -1;}
static It mk(I k,I c){It a;memset(&a,0,sizeof a);a.k=k;a.c=c;return a;}
static It num(I c){ if(c==5||c==6)return mk(c,1); return mk(0,c);}
static It fix(It a){ if(a.k==0){ if(!z(a)){if(a.c<7)throw Split{0,fv(a),0};} else if(a.c==5||a.c==6)return mk(a.c,1);} else if(a.c<1&&!z(a))throw Split{0,fv(a),0}; return a;}
static void chk(long c,long t){ if(c>100000000||c<-100000000||t>30000||t<-30000)throw Stuck{"overflow"}; }
static It lin(It a,I c,const short*t,I m){ chk((long)a.c+c,0); a.c+=c; if(t)for(int i=0;i<NV;i++)if(t[i]){ long v=a.t[i]+(long)m*t[i]; chk(0,v); a.t[i]=v;} return a;}
// lists: back() is next to the head
static void pu(V&l,const It&a){ if(a.k){ if(a.c==0&&z(a))return; if(l.size()&&l.back().k==a.k){l.back()=lin(l.back(),a.c,a.t,1);return;} } l.push_back(a);}
static It pop(V&l,bool end){ if(l.empty()){ if(end)return mk(0,0); throw Read{};} It&a=l.back(); if(!a.k){It b=a;l.pop_back();return b;} if(a.c<1)throw Split{0,fv(a),0}; It b=mk(0,a.k); a.c--; if(a.c==0&&z(a))l.pop_back(); return b;}
static void bu(V&l,I k,bool end,const short*t=0,I m=0){ It a=pop(l,end); pu(l,fix(lin(a,k,t,m)));}
static bool Z(const V&p,int i){ int n=(int)p.size()-1-i; return n>=0&&p[n].k==0&&p[n].c==0&&z(p[n]); }
static bool is(const It&a,I k,I c){return a.k==k&&a.c==c&&z(a);}
static It half(const It&a){ It h=mk(0,a.c/2); for(int i=0;i<NV;i++){ if(a.t[i]&1)throw Split{1,i,2}; h.t[i]=a.t[i]/2;} return h;}
// true when b <= a
static bool le(const It&b,const It&a){ int P=-1,M=-1; I c=a.c-b.c; for(int i=0;i<NV;i++){I d=a.t[i]-b.t[i]; if(d>0&&P<0)P=i; if(d<0&&M<0)M=i;} if(P>=0&&M>=0)throw Split{2,P,M}; if(P>=0){if(c>=0)return true; throw Split{0,P,0};} if(M>=0){if(c<=0)return false; throw Split{0,M,0};} return c>=0; }
struct St{ char q; V l,p; };
static It popL(V&l,bool lend){ if(l.empty()&&!lend)throw ReadL{}; return pop(l,true);}
static void buL(V&l,I k,bool lend,const short*t=0,I m=0){ if(l.empty()&&!lend)throw ReadL{}; bu(l,k,true,t,m);}
static void step(St&s,bool end,bool lend){ V&l=s.l;V&p=s.p; 
  for(auto&a:l)if(a.k&&a.c<1)throw Split{0,fv(a),0}; for(auto&a:p)if(a.k&&a.c<1)throw Split{0,fv(a),0};
  int L=l.size(),P=p.size();
  if(l.empty()&&!lend)throw ReadL{};
  if(s.q=='A'){
    if(L>2&&is(l[L-1],0,1)&&is(l[L-2],6,1)&&l[L-3].k==5&&(l[L-3].c>1||!z(l[L-3]))){
      if(!P&&!end)throw Read{};
      if(P&&p[P-1].k==6){ int i=0; while(i<P&&(p[P-1-i].k==6||is(p[P-1-i],0,4)))i++;
        if(P<i+3&&!end){ bool all=true; for(int j=i;j<P;j++)all&=Z(p,j); if(all)throw Read{}; }
        if(P>=i+3&&Z(p,i)&&Z(p,i+1)&&!Z(p,i+2)){ It m=half(l[L-3]); m.k=6; int h=P-1-i; bool ok=true; It u=m,T=m; 
          if(i>1){ if(p[h+1].k!=6)ok=false; else { T=p[h+1]; if(le(T,m))u=T; } }
          if(ok&&(u.c||!z(u))){ V f(p.begin()+h+1,p.end()); p.resize(h-1); bu(p,5*u.c,end,u.t,5); p.push_back(mk(0,0));p.push_back(mk(0,0));
            if(i==1){ pu(p,lin(f[0],u.c,u.t,1)); } else { pu(p,lin(f[0],-u.c,u.t,-1)); for(size_t j=1;j<f.size();j++)pu(p,f[j]); It d=lin(lin(mk(6,0),u.c,u.t,1),u.c,u.t,1); pu(p,d); }
            It five=lin(l[L-3],-2*u.c,u.t,-2); It b=l[L-2],o=l[L-1]; l.resize(L-3); pu(l,five); pu(l,b); l.push_back(o); return; } } } }
    if(!P&&!end)throw Read{};
    if(P&&!Z(p,0)&&L&&is(l[L-1],0,1)){ It a=p.back();p.pop_back(); It o=l.back();l.pop_back(); pu(l,a); l.push_back(o); return; }
    It a=pop(p,end); if(!is(a,0,0)){ buL(l,a.c-1,lend,a.t,1); l.push_back(mk(0,1)); return; }
    It b=pop(p,end); if(is(b,0,0)){ buL(l,1,lend); bu(p,1,end); s.q='C'; return; }
    buL(l,1,lend); pu(p,fix(lin(b,-1,0,0))); p.push_back(mk(0,0)); s.q='E'; return; }
  if(s.q=='C'){
    if(L>1&&l[L-1].k==6&&l[L-2].k==5&&(l[L-2].c>1||!z(l[L-2]))){ It m=half(l[L-2]); if(m.c||!z(m)){ bu(p,5*m.c,end,m.t,5); It w=lin(l[L-1],m.c,m.t,1),f=lin(l[L-2],-2*m.c,m.t,-2); l.resize(L-2); pu(l,f); pu(l,w); return; } }
    if(L&&l[L-1].k==6&&(l[L-1].c>1||!z(l[L-1]))){ It w=l[L-1]; V r(l.begin(),l.end()-1); It c=popL(r,lend); if(c.c>=2){ pu(r,fix(lin(c,-1,0,0))); bu(p,1,end); p.push_back(mk(0,0));p.push_back(mk(0,0)); w.c--; pu(p,w); p.push_back(mk(0,4)); l=r; return; } }
    if(L>1&&is(l[L-1],5,1)&&l[L-2].k==6){ if(!P&&!end)throw Read{}; if(P&&is(p[P-1],0,4)){ V r(l.begin(),l.end()-2); It w=l[L-2]; It c=popL(r,lend); if(c.c>=2){ pu(r,fix(lin(c,-1,0,0))); p.pop_back(); w.c++; pu(p,w); p.push_back(mk(0,4)); l=r; return; } } }
    It a=popL(l,lend); bool c0=z(a); if(!c0||a.c>=7){ for(int i=0;i<NV;i++)if(a.t[i]%12)throw Split{1,i,12/__gcd(12,a.t[i]%12)}; if(!c0&&a.c<7)throw Split{0,fv(a),0};
      I r1=(a.c-1)%6+1,n=(a.c-r1)/6; It f=mk(5,n-1); for(int i=0;i<NV;i++)f.t[i]=a.t[i]/6; if(f.c<0)throw Split{0,fv(a),0}; pu(l,num(r1)); bu(p,1,end); pu(p,f); p.push_back(mk(0,4)); return; }
    switch(a.c){ case 0:throw Halt{}; case 1:bu(p,2,end);s.q='E';return; case 2:bu(p,3,end);return; case 3:buL(l,2,lend);bu(p,1,end);p.push_back(mk(0,0));s.q='E';return;
      case 4:buL(l,1,lend);bu(p,2,end);p.push_back(mk(0,1));s.q='A';return; case 5:buL(l,1,lend);bu(p,2,end);for(int i=0;i<3;i++)p.push_back(mk(0,0));s.q='E';return;
      default:buL(l,1,lend);bu(p,1,end);for(int i=0;i<5;i++)p.push_back(mk(0,0));s.q='E';return; } }
  It a=popL(l,lend); if(z(a)&&a.c<=2){ buL(l,1,lend); if(a.c==0)s.q='A'; else if(a.c==1){bu(p,1,end);s.q='A';} else {p.push_back(mk(0,0));p.push_back(mk(0,0));} return; }
  pu(l,fix(lin(a,-2,0,0))); p.push_back(mk(0,1)); s.q='A'; }
static void sub(V&l,int x,const vector<pair<int,I>>&t,I c){ V o; for(auto a:l){ I b=a.t[x]; if(b){ a.t[x]=0; chk((long)a.c+(long)b*c,0); a.c+=b*c; for(auto&y:t){ chk(0,a.t[y.first]+(long)b*y.second); a.t[y.first]+=b*y.second; } if(!a.k&&z(a)&&(a.c==5||a.c==6))a=mk(a.c,1);} pu(o,a);} l.swap(o); }
static void start(St&s){ pu(s.p,mk(5,1)); s.p.push_back(mk(0,4)); pu(s.p,mk(6,1)); for(int i=0;i<3;i++)s.p.push_back(mk(0,0)); s.l.assign(1,mk(0,1)); s.q='E'; }
static bool home(St&s){ V&p=s.p; int n=p.size(); if(s.q!='E'||s.l.size()!=1||!is(s.l[0],0,1)||n<6||!Z(p,0)||!Z(p,1)||!Z(p,2)||!is(p[n-4],6,1)||!is(p[n-5],0,4)||p[n-6].k!=5||p[n-6].c<1)return false; It f=p[n-6]; p.resize(n-6); f.c--; pu(p,f); return true; }
// all drain or build visits at once
static bool macro(V&p){ int P=p.size(),i=0; while(i<P&&(p[P-1-i].k==6||is(p[P-1-i],0,4)))i++; if(!i||P<i+3||!Z(p,i)||!Z(p,i+1)||p[P-i].k!=6||p[P-1].k!=6)return false; int h=P-1-i; It w=p[P-i];
  if(i==1){ p.resize(h-1); bu(p,15*w.c,true,w.t,15); p.push_back(mk(0,0));p.push_back(mk(0,0)); return true; }
  It n=mk(0,w.c/3); for(int j=0;j<NV;j++){ if(w.t[j]%3)throw Split{1,j,3}; n.t[j]=w.t[j]/3; } if(!n.c&&z(n))return false; It a=p[P-1]; V f(p.begin()+h+2,p.end()-1); p.resize(h-1); bu(p,15*n.c,true,n.t,15); p.push_back(mk(0,0));p.push_back(mk(0,0)); pu(p,mk(6,w.c%3)); for(auto&x:f)pu(p,x); pu(p,lin(lin(a,n.c,n.t,1),n.c,n.t,1)); return true; }
static string sh(const V&l){ string s; for(int i=l.size()-1;i>=0;i--){ const It&a=l[i]; if(a.k){s+=to_string(a.k)+"^";} s+=to_string(a.c); for(int j=0;j<NV;j++)if(a.t[j])s+="+"+(a.t[j]>1?to_string(a.t[j]):"")+char('a'+j); s+=" ";} return s; }
// tokens: 0..17 numbers (5,6 one of a row), 20 '66', 21 W, 22 F0, 23 F1, 24 N, 25 $
enum{T66=20,TW,TF0,TF1,TN,TE}; static const char*TM[]={"66","W","F0","F1","N","$"}; int TH=18;
static int tok(const It&a){ bool c0=z(a); if(!c0&&a.c<(a.k==0?TH:a.k==6?3:2))throw Split{0,fv(a),0}; if(!a.k)return a.c<TH&&c0?a.c:TN; if(a.k==6)return !c0||a.c>=3?TW:a.c==2?T66:6; for(int i=0;i<NV;i++)if(a.t[i]&1)throw Split{1,i,2}; return c0&&a.c==1?5:TF0+(a.c&1); }
static int kd(int t){return t==6||t==T66||t==TW?6:t==5||t==TF0||t==TF1?5:0;}
static int join(int a,int b){ if(kd(a)==6){int n=(a==6?1:a==T66?2:3)+(b==6?1:b==T66?2:3); return n==2?T66:TW;} int n=(a==5?1:a==TF0?2:3)+(b==5?1:b==TF0?2:3); return TF0+(n&1); }
static string ts(const vector<int>&w){string s;for(int t:w)s+=(t<20?to_string(t):string(TM[t-20]))+" ";return s;}
typedef vector<int> Wd;
struct Node{ map<int,int> ch; vector<int> wst; vector<pair<int,int>> wrw; Wd key; }; deque<Node> N(1);  // trie of strings
struct Fr{ Wd f; }; // front string
struct Job{ St s; int nd; int mv; int src; int nn=0; int ent=-1; int pv=-1; float br=0; bool lend=true; shared_ptr<vector<string>> h; }; vector<Job> jobs; struct Rw{Wd u;int nd;}; vector<Rw> rws;
set<Wd> fronts,sig; struct PQ{ deque<pair<int,int>> a,b; size_t size(){return a.size()+b.size();} bool empty(){return !size();} pair<int,int> front(){return a.size()?a.front():b.front();} void pop_front(){ if(a.size())a.pop_front(); else b.pop_front(); } void push_back(pair<int,int> x); } qread; // (job,token)
vector<string> names; long long moves=0,leaves=0,nfail=0; int B,K0; long MM; map<string,int> fails; struct SK{ vector<Job> a,b; size_t size(){return a.size()+b.size();} bool empty(){return !size();} void push_back(const Job&j){ (j.lend?a:b).push_back(j); } Job take(){ vector<Job>&v=a.size()?a:b; Job j=std::move(v.back()); v.pop_back(); return j; } } stk;
vector<int> srcof;
void PQ::push_back(pair<int,int> x){ (jobs[x.first].lend?a:b).push_back(x); }
static int fresh(const St&s){ bool u[NV]={0}; for(auto&a:s.l)for(int i=0;i<NV;i++)u[i]|=a.t[i]!=0; for(auto&a:s.p)for(int i=0;i<NV;i++)u[i]|=a.t[i]!=0; for(int i=0;i<NV;i++)if(!u[i])return i; throw Stuck{"variables"}; }
// graph of the strings: a node is the last KS tokens (a string shorter than that starts behind a number: mark -1); node 0 is the place behind a number
int KS=3,KL=6,KR=6; bool grew=false; size_t maxlen=0; long long nedge=0; map<Wd,int> nid;
static int nodeof(const Wd&k){ auto it=nid.find(k); if(it!=nid.end())return it->second; int id=N.size(); N.push_back({}); N[id].key=k; nid[k]=id; return id; }
static int nxt(int a,int t){ if(t==TN||t==TE)return 0; Wd k=N[a].key; if(a==0)k={-1}; k.push_back(t); while((int)k.size()>KS)k.erase(k.begin()); return nodeof(k); }
static deque<array<int,3>> ew; // (from, last token still open or -1, node b): what follows b also follows this place
static void addedge(int a,int t);
static set<array<int,3>> pseen; static void follow1(int a,int last,int b,int t);
static void addedge(int a,int t){ if(N[a].ch.count(t))return; int x=nxt(a,t); N[a].ch[t]=x; nedge++; grew=true; for(int j:N[a].wst)qread.push_back({j,t}); auto w=N[a].wrw; for(auto&r:w)ew.push_back({r.first,r.second,a}); }
static void follow(int a,int last,int b){ if(last<0&&a==b)return; if(!pseen.insert({a,last,b}).second)return; N[b].wrw.push_back({a,last}); ew.push_back({a,last,b}); }
static void follow1(int a,int last,int b,int t){ int tb=N[b].ch[t]; if(last>=0){ if(kd(t)&&kd(t)==kd(last))t=join(last,t); else { addedge(a,last); a=nxt(a,last); } } addedge(a,t); if(t!=TN&&t!=TE)follow(nxt(a,t),-1,tb); }
static void settle(){ while(ew.size()){ auto e=ew.front(); ew.pop_front(); vector<int> ts_; for(auto&c:N[e[2]].ch)ts_.push_back(c.first); for(int t:ts_)follow1(e[0],e[1],e[2],t); } }
// the tokens w behind place a, then whatever follows node nd (-1: the end)
static void feed(int a,const Wd&w,int nd){ int n=w.size(); for(int i=0;i<n;i++){ if(i==n-1&&nd>=0&&w[i]!=TN&&w[i]!=TE&&kd(w[i])){ follow(a,w[i],nd); settle(); return; } addedge(a,w[i]); a=nxt(a,w[i]); } if(nd==-1)addedge(a,TE); else follow(a,-1,nd); settle(); }
static void addsig(const Wd&w){ int a=0; for(int t:w){ addedge(a,t); a=nxt(a,t); } settle(); }
static bool HI=getenv("HIST"); static void trail(int pv); static void fail(const string&w,const Job&j){ if(fails[w]<2)trail(j.pv);  if(HI&&j.h&&fails[w]<2)for(auto&x:*j.h)printf("    %s\n",x.c_str()); nfail++; if(fails[w]++<2)printf("FAIL %s from [%s] : %c %s| %s tail %d\n",w.c_str(),names[j.src].c_str(),j.s.q,sh(j.s.l).c_str(),sh(j.s.p).c_str(),j.nd),fflush(stdout); }
static void addfront(const Wd&f){ if(!fronts.insert(f).second)return; for(int r=0;r<12;r++){ Job j; j.nd=0;j.mv=0; V x; if(f.size()){ It k=mk(6,K0); k.t[1]=1; x.push_back(k); for(size_t i=1;i<f.size();i++)pu(x,f[i]==T66?mk(6,2):num(f[i])); } x.push_back(mk(0,0));x.push_back(mk(0,0)); It n=mk(0,B+r); n.t[0]=12; x.push_back(n); reverse(x.begin(),x.end()); j.s.p=x; j.s.q='H'; names.push_back("front "+ts(f)+"r"+to_string(r)); j.src=names.size()-1; stk.push_back(j);} }
// front string of a list that is a phase start with a big number, or false
static bool phase(V&p,Wd&f,int&at){ int P=p.size(),i=0; while(i<P&&(p[P-1-i].k==6||is(p[P-1-i],0,4)))i++; if(P<i+3||!Z(p,i)||!Z(p,i+1))return false; It&n=p[P-3-i]; if(n.k||n.c<B)return false; if(i){ if(p[P-1].k!=6||p[P-1].c<K0)return false; for(int j=1;j<i;j++)if(!z(p[P-1-j])||p[P-1-j].c>(p[P-1-j].k?2:4))return false; }
  f.clear(); if(i)f.push_back(TW); for(int j=1;j<i;j++)f.push_back(p[P-1-j].k==6?(p[P-1-j].c==2?T66:6):4); at=P-4-i; return true; }
// forget how the sizes depend on each other: each becomes a number of its own, with a lower bound from a short list and its remainder
int WID=2; static vector<I> envl(const char*n,vector<I> d){ const char*e=getenv(n); if(!e)return d; vector<I> o; istringstream is(e); I x; while(is>>x)o.push_back(x); return o; }
static vector<I> Ln=envl("LN",{18,30,45,60,90,120,200}),L6=envl("L6",{1,2,3,4,5,6,8,10,14,20,30}),L5=envl("L5",{1,2,3,4,5,6,8,10,14,18,26}); static int C0=60,C6=4,C5=4; static bool REL=!getenv("NOREL"); static int MD=getenv("MD")?atoi(getenv("MD")):60;
static void widen(St&s){ int v=0; auto lev=[](I c,const vector<I>&q){ I L=-1; for(I x:q)if(x<=c)L=x; return L<0?c:L; };
  auto f=[&](It&a){ if(z(a)&&a.c<(a.k==6?C6:a.k==5?C5:C0))return; int g=z(a)&&a.k==5?2:0; for(int i=0;i<NV;i++)g=__gcd(g,(int)a.t[i]); if(!a.k)g=__gcd(g,MD); else g=a.k==5?__gcd(g,2):1; I L=lev(a.c,!a.k?Ln:a.k==6?L6:L5); It b=mk(a.k,L+(a.c-L)%g); if(v>=NV)throw Stuck{"variables"}; b.t[v++]=g; a=b; };
  auto row=[&](V&l,int dir){ int n=l.size(); vector<char> done(n,0); if(REL)for(int i=0;i<n;i++){ if(l[i].k!=6||z(l[i]))continue; int a=i+dir,b=i+2*dir,m=i+3*dir; if(m<0||m>=n||!is(l[a],0,0)||!is(l[b],0,0)||l[m].k)continue; It w=l[i],&N=l[m]; I L=lev(w.c,L6); It r=lin(N,-5*(w.c-L),w.t,-5); bool ok=r.c>=0; for(int x=0;x<NV;x++)if(r.t[x]<0)ok=false; if(!ok)continue; f(l[i]); int vr=v-1; if(!z(r)||r.c>=C0){ f(r); } r.t[vr]+=5; l[m]=r; done[i]=done[m]=1; } for(int i=0;i<n;i++)if(!done[i])f(l[i]); };
  row(s.l,1); row(s.p,-1); }
static unordered_set<string> seenr; long long ndup=0; static string pack(const V&l,signed char*m,int&n){ string o; for(auto&a:l){ o+=(char)a.k; o.append((const char*)&a.c,4); for(int i=0;i<NV;i++)if(a.t[i]){ if(m[i]<0)m[i]=n++; } vector<pair<int,int>> v; for(int i=0;i<NV;i++)if(a.t[i])v.push_back({m[i],a.t[i]}); sort(v.begin(),v.end()); for(auto&x:v){o+=(char)(100+x.first); o.append((const char*)&x.second,2);} o+=(char)99; } return o; }
static bool canon(const Job&j,string&k){ signed char m[NV]; memset(m,-1,sizeof m); int n=0; k=string(1,j.s.q)+to_string(j.ent)+(j.lend?"e":"o")+to_string(j.nd)+":"+pack(j.s.l,m,n)+"|"+pack(j.s.p,m,n); return true; }
static bool DBG=getenv("DBG");
struct Ret{St s;int nd;int pv;}; struct Ent{ vector<pair<V,Job>> callers; set<string> ckeys,rkeys; vector<Ret> rets; }; deque<Ent> ents; unordered_map<string,int> entid; long long ncaller=0,ncall=0,nret=0;
static bool PV=getenv("PROV"); static void mark(Job&j,const char*w,string extra); static void waiting(Job&j,bool now); static float BR=getenv("BR")?atof(getenv("BR")):8; static int T0=getenv("T0")?atoi(getenv("T0")):150; static void splitjob(const Job&j,Split s){ if(j.mv>1&&j.mv<=MM){ bool big=j.br>BR; if(!big)for(const V*l:{&j.s.l,&j.s.p})for(auto&a:*l)for(int i=0;i<NV;i++)if(a.t[i]>T0)big=true; if(big){ Job q=j; try{ waiting(q,true); return; }catch(Split r){ q.mv=MM+1; splitjob(q,r); return; }catch(Stuck e){ fail(e.w,q); return; } } } auto br=[&](int x,vector<pair<int,I>> t,I c){ Job k=j; k.br+=s.kind==1?log2f(s.y):0.5; try{ sub(k.s.l,x,t,c); sub(k.s.p,x,t,c); }catch(Stuck e){ Job q=j; try{ waiting(q,true); }catch(Split s){ if(q.mv==1){fail(e.w,q);return;} splitjob(q,s); }catch(Stuck e){ fail(e.w,q); } return; } stk.push_back(k); };
  if(s.kind==0){br(s.x,{},0);br(s.x,{{s.x,1}},1);} else if(s.kind==1){for(int i=0;i<s.y;i++)br(s.x,{{s.x,s.y}},i);} else {br(s.y,{{s.x,1},{s.y,1}},0);br(s.x,{{s.x,1},{s.y,1}},1);} }
// the deep part D of the left list under a returned state; the variables of both are made different
static void back(const V&D,const Job&c,const Ret&r){ Job j=c; int v=0; map<int,int> m; auto ren=[&](V l){ m.clear(); for(auto&a:l){ It b=mk(a.k,a.c); for(int i=0;i<NV;i++)if(a.t[i]){ if(!m.count(i)){ if(v>=NV)throw Stuck{"variables"}; m[i]=v++; } b.t[m[i]]=a.t[i]; } a=b; } return l; };
  try{ V d=ren(D); St t=r.s; V both=t.l; both.insert(both.end(),t.p.begin(),t.p.end()); both=ren(both); V top(both.begin(),both.begin()+t.l.size()); t.p.assign(both.begin()+t.l.size(),both.end()); for(auto&a:top)pu(d,a); t.l=d; j.s=t; j.nd=r.nd; j.mv=c.mv+1; j.pv=r.pv; mark(j,"back to"," (caller "+to_string(c.pv)+")"); if(j.lend&&home(j.s)){ j.s.q='H'; j.s.l.clear(); if(j.nd==-1)while(j.s.p.size()&&is(j.s.p[0],0,0))j.s.p.erase(j.s.p.begin()); } stk.push_back(j); }catch(Stuck e){fail(e.w,j);} }
static string ts2(const Wd&w){string s;for(int t:w)s+=t<0?"^ ":(t<20?to_string(t):string(TM[t-20]))+" ";return s;}
static vector<pair<int,string>> prov; static void mark(Job&j,const char*w,string extra){ if(!PV)return; prov.push_back({j.pv,string(w)+" e"+to_string(j.ent)+" "+j.s.q+" "+sh(j.s.l)+(j.lend?"| ":"..| ")+sh(j.s.p)+" tail "+(j.nd<0?"end":ts2(N[j.nd].key))+extra}); j.pv=prov.size()-1; }
static void trail(int pv){ for(int i=0;pv>=0&&i<60;i++){ printf("  <- %s\n",prov[pv].second.c_str()); pv=prov[pv].first; } }
static void waitjob(const Job&j){ string key; canon(j,key); if(!seenr.insert(key).second){ndup++;return;} jobs.push_back(j); int id=jobs.size()-1; N[j.nd].wst.push_back(id); for(auto&c:N[j.nd].ch)qread.push_back({id,c.first}); }
static bool isN(const It&a){ return !a.k&&(a.c>=TH||!z(a)); }
// a state whose head stands in front of a new number with any string behind it: what happens until the head needs the deep part of l
static int KX=getenv("KX")?atoi(getenv("KX")):14, BN=getenv("BN")?atoi(getenv("BN")):60, BW=getenv("BW")?atoi(getenv("BW")):8; static bool isbig(const It&a){ return a.c>=(a.k?BW:BN); }
static bool BL=getenv("BL"); static int keep(const V&l,int K,bool lf=false){ int n=l.size(),q=0,r=-1; for(int i=0;i<n&&q<(lf&&!BL?K:KX);i++){ if(Z(l,i))continue; q++; if((!lf||BL)&&isbig(l[n-1-i]))return i+1; if(q==K)r=i+1; } return r<0?n+1:r; }
static bool cuts(const V&l){ return (int)l.size()>keep(l,KL,true); }
static void put(Job j,bool now){ j.br=0; mark(j,"put","");  if(!now){waitjob(j);return;} string key; canon(j,key); key+="!"; if(!seenr.insert(key).second){ndup++;return;} stk.push_back(j); }
static void call(Job j,bool now){ V D; int cut=(int)j.s.l.size()-keep(j.s.l,KL,true); if(cut<0)cut=0; if(cut>0){ D.assign(j.s.l.begin(),j.s.l.begin()+cut); j.s.l.erase(j.s.l.begin(),j.s.l.begin()+cut); }
  mark(j,"call",""); Job e=j; e.h=nullptr; if(cut>0)e.lend=false; e.ent=-2; string k; canon(e,k); auto it=entid.find(k); int id; bool nw=it==entid.end(); if(nw){ id=ents.size(); ents.push_back({}); entid[k]=id; } else id=it->second;
  Job c=j; c.s.p.clear(); c.s.l.clear(); c.h=nullptr; ncall++; int ch=id;
  auto addcaller=[&](int en,const V&d,const Job&cj){ Job kc=cj; kc.s.l=d; kc.s.q='x'; kc.nd=0; string ck; canon(kc,ck); if(!ents[en].ckeys.insert(ck).second)return; ncaller++; ents[en].callers.push_back({d,cj}); vector<Ret> rs=ents[en].rets; for(auto&r:rs)back(d,cj,r); };
  while((int)D.size()>keep(D,KL,true)){ int kk_=keep(D,KL,true); V d1(D.end()-kk_,D.end()); D.resize(D.size()-kk_); Job x=c; x.lend=false; Job kx=x; kx.s.l=d1; kx.s.q='x'; kx.nd=0; kx.ent=-9; string kk; canon(kx,kk); int xi; auto ix=entid.find(kk); if(ix==entid.end()){ xi=ents.size(); ents.push_back({}); entid[kk]=xi; } else xi=ix->second; x.ent=xi; addcaller(ch,d1,x); ch=xi; }
  addcaller(ch,D,c);
  if(nw){ e.ent=id; e.mv=1; put(e,now); if(getenv("WS"))printf("ENT %d [%s] %c %s| %s\n",id,names[j.src].c_str(),e.s.q,sh(e.s.l).c_str(),sh(e.s.p).c_str()); } }
static void cutp(Job&j){ V&p=j.s.p; int n=p.size(); int K=keep(p,KR); if(n<K||(n==K&&!(j.nd!=0&&tok(p[0])==TN)))return; Wd t,k; for(int i=n-1;i>=0;i--)t.push_back(tok(p[i])); int a=-1; k.clear(); for(int i=0;i<K;i++){ if(t[i]==TN){a=0;k={-1};} else { a=1; k.push_back(t[i]); while((int)k.size()>KS)k.erase(k.begin()); } }
  if(a)a=nodeof(k); Wd w(t.begin()+K,t.end()); feed(a,w,j.nd); p.erase(p.begin(),p.begin()+(n-K)); j.nd=a; }
static void ret(Job& j){ cutp(j); widen(j.s); V&p=j.s.p;
  Job k=j; k.ent=-3; string key; canon(k,key); Ent&E=ents[j.ent]; if(!E.rkeys.insert(key).second)return; nret++; mark(j,"returns",""); Ret r{j.s,j.nd,j.pv}; E.rets.push_back(r); if(getenv("WS"))printf("RET %d %c %s| %s tail %s\n",j.ent,j.s.q,sh(j.s.l).c_str(),sh(p).c_str(),j.nd<0?"end":ts2(N[j.nd].key).c_str()); auto cs=E.callers; for(auto&c:cs)back(c.first,c.second,r); }
static void waiting(Job& j,bool now){ if(PV)mark(j,now?"long":"read",""); if(j.nn>=WID||now){ cutp(j); widen(j.s); if(cuts(j.s.l)){ call(j,now); return; } } j.mv=1; put(j,now); }
static int WH=getenv("WH")?atoi(getenv("WH")):0; static bool WH2=getenv("WH2"); static void run(Job j){ if(DBG)fprintf(stderr,"RUN %s nd %d mv %d %c %s| %s\n",names[j.src].c_str(),j.nd,j.mv,j.s.q,sh(j.s.l).c_str(),sh(j.s.p).c_str());
  for(;;){ if(j.mv>MM){ try{ waiting(j,true); }catch(Split s){ j.mv=MM+1; splitjob(j,s); }catch(Stuck e){ fail(e.w,j); } return; }
    bool end=j.nd==-1; static St save; save.q=j.s.q; save.l=j.s.l; save.p=j.s.p; if(HI){ auto n=make_shared<vector<string>>(); if(j.h)*n=*j.h; if(n->size()>150)n->erase(n->begin()); n->push_back(string(1,j.s.q)+" "+sh(j.s.l)+"| "+sh(j.s.p)+(j.lend?" E":" o")+to_string(j.ent)); j.h=n; }
    try{ 
      if(j.s.q=='H'){ // at the left end
        if(j.mv&&macro(j.s.p)){ j.mv++; continue; }
        Wd f; int at; if(j.mv&&phase(j.s.p,f,at)){ 
          Wd w; for(int i=at;i>=0;i--)w.push_back(tok(j.s.p[i])); leaves++; addfront(f); if(w.size()||j.nd)feed(0,w,j.nd); return; }
        start(j.s); j.mv++; continue; }
      step(j.s,end,j.lend); j.mv++; moves++; if(j.lend&&home(j.s)){ if(end)while(j.s.p.size()&&is(j.s.p[0],0,0))j.s.p.erase(j.s.p.begin()); j.s.q='H'; j.s.l.clear(); if(j.mv>=WH){ string key; if(WH2){ try{ waiting(j,true); }catch(Split s){ j.mv=MM+1; splitjob(j,s); }catch(Stuck e){ fail(e.w,j); } return; } canon(j,key); key+="h"; if(!seenr.insert(key).second){ndup++;return;} } }
    }catch(Split s){ j.s=save; splitjob(j,s); return;
    }catch(ReadL){ j.s=save; try{ ret(j); }catch(Split s){ splitjob(j,s); }catch(Stuck e){ fail(e.w,j); } return;
    }catch(Read){ j.s=save; try{ waiting(j,false); }catch(Split s){ splitjob(j,s); }catch(Stuck e){ fail(e.w,j); } return; }
    catch(Halt){ j.s=save; fail("HALT",j); return; }
    catch(Stuck e){ j.s=save; if(j.mv<=1){ bool big=false; for(const V*l:{&j.s.l,&j.s.p})for(auto&a:*l)for(int i=0;i<NV;i++)if(a.t[i]>12)big=true; if(!big){fail(e.w,j);return;} } try{ waiting(j,true); }catch(Split s){ j.mv=MM+1; splitjob(j,s); }catch(Stuck e){ fail(e.w,j); } return; }
  } }
long long cross[20]; static void resume(int id,int t){ Job j=jobs[id]; int nx=N[j.nd].ch[t]; j.nd=nx; V&p=j.s.p; V a; 
  try{ if(t==TE)j.nd=-1; else if(t<TH)a.push_back(num(t)); else if(t==T66)a.push_back(mk(6,2)); else { It x=t==TW?mk(6,3):t==TN?mk(0,TH):mk(5,2+(t==TF1)); int v=fresh(j.s); x.t[v]=t==TF0||t==TF1?2:1; a.push_back(x); if(t==TN){j.nd=0; if(++j.nn<20)cross[j.nn]++; if(j.nn==6&&cross[6]<4)printf("DEEP from [%s] %c %s| %s\n",names[j.src].c_str(),j.s.q,sh(j.s.l).c_str(),sh(j.s.p).c_str());} } }catch(Stuck e){fail(e.w,j);return;}
  if(a.size()){ V o=a; for(auto&x:p)pu(o,x); p=o; } stk.push_back(j); }
int main(int c,char**a){ B=atoi(a[1]);K0=atoi(a[2]); double sec=atof(a[3]); MM=atol(a[4]); if(c>5)WID=atoi(a[5]); if(c>6)KS=atoi(a[6]); if(c>7)KL=strtol(a[7],0,16); if(c>8)KR=strtol(a[8],0,16); string ln; auto t0=clock(),last=t0; addfront({});
  while(getline(cin,ln)){ istringstream is(ln); string s; Wd w; while(is>>s){ int t=-1; for(int i=0;i<6;i++)if(s==TM[i])t=20+i; w.push_back(t<0?stoi(s):t);} if(w.size())addsig(w); }
  long it=0; while(stk.size()||qread.size()){ if(stk.size()){run(stk.take());} else { auto x=qread.front();qread.pop_front(); resume(x.first,x.second);} 
    if(!(++it&1023)&&(clock()-last)/1e6>sec/10){ last=clock(); fprintf(stderr,"%.0f s moves %lld leaves %lld edges %lld nodes %zu fronts %zu waiting %zu todo %zu fails %lld dup %lld\n",(last-t0)/1e6,moves,leaves,nedge,N.size(),fronts.size(),jobs.size(),qread.size(),nfail,ndup); fprintf(stderr,"    stack %zu + %zu\n",stk.a.size(),stk.b.size()); for(int q=0;q<14&&(int)stk.a.size()>q;q++){ auto&j=stk.a[stk.a.size()-1-q]; fprintf(stderr,"      [%s] e%d mv %d %c %s| %s\n",names[j.src].c_str(),j.ent,j.mv,j.s.q,sh(j.s.l).c_str(),sh(j.s.p).c_str()); } fprintf(stderr,"    entries %zu calls %lld callers %lld returns %lld\n",ents.size(),ncall,ncaller,nret); if((last-t0)/1e6>sec)break; } }
  printf("%s B %d K0 %d: moves %lld leaves %lld edges %lld nodes %zu fronts %zu waiting %zu\n",stk.empty()&&qread.empty()?(nfail?"DONE WITH FAILURES":"CLOSED"):"open",B,K0,moves,leaves,nedge,N.size(),fronts.size(),jobs.size()); for(auto&f:fails)printf("  %s %d\n",f.first.c_str(),f.second);
  printf("entries %zu calls %lld callers %lld returns %lld\n",ents.size(),ncall,ncaller,nret); printf("numbers read:");for(int i=1;i<12;i++)printf(" %lld",cross[i]);puts(""); ofstream o("sigma.txt"); if(getenv("DUMP")){ ofstream w("wait.txt"); for(size_t i=0;i<jobs.size();i+=1+jobs.size()/200000){ auto&j=jobs[i]; w<<"e"<<j.ent<<" "<<(j.lend?"|| ":"")<<j.s.q<<" "<<sh(j.s.l)<<"| "<<sh(j.s.p)<<"~ "<<ts2(N[j.nd].key)<<"\n"; } } for(auto&n:N)for(auto&e:n.ch)o<<ts2(n.key)<<": "<<ts2({e.first})<<"\n"; for(auto&f:fronts)cout<<"front "<<ts(f)<<"\n"; }
