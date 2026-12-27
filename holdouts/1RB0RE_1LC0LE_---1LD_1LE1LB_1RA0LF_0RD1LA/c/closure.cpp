// Exhaustive search for a set of lists that the phases do not leave.  A state is a front (a row of K >= K0 words and a fixed string),
// 0 0 N with N >= B, and behind N a string of the set S, a number >= 18, again a string of S, and so on.  Sizes are sums of variables;
// every question about them is answered in every way, and the list behind is read one token at a time, in every way that S allows.
// At the next phase start the new strings go into S.  It ends when nothing is new, or prints FAIL HALT with the state in front of a halt.
// When a phase reads on behind the WIDEN-th number, the sizes read so far are made independent of each other (this only adds lists).
//   echo '0 0 10 6 0 0 5 $' | closure B K0 SECONDS MAXMOVES WIDEN         S grows during the run, all open states are kept
//   PART=p/4 FRONTS=file closure B K0 SECONDS MAXMOVES WIDEN < strings     one pass with S fixed, new strings go to pend.p
// Tokens: numbers below 18, 5 and 6 for one, 66 for two words, W for three or more, F0/F1 for an even/odd row of 5s, N, $ for the end.
#include <bits/stdc++.h>
using namespace std; typedef int I;
const int NV=18; struct It{short k; I c; short t[NV];}; typedef vector<It> V;
struct Halt{}; struct Read{}; struct Split{int kind,x,y;}; // 0 low x, 1 mod x y, 2 cmp x y
struct Stuck{const char*w;};
static bool z(const It&a){for(int i=0;i<NV;i++)if(a.t[i])return false;return true;}
static int fv(const It&a){for(int i=0;i<NV;i++)if(a.t[i])return i;return -1;}
static It mk(I k,I c){It a;memset(&a,0,sizeof a);a.k=k;a.c=c;return a;}
static It num(I c){ if(c==5||c==6)return mk(c,1); return mk(0,c);}
static It fix(It a){ if(a.k==0){ if(!z(a)){if(a.c<7)throw Split{0,fv(a),0};} else if(a.c==5||a.c==6)return mk(a.c,1);} else if(a.c<1&&!z(a))throw Split{0,fv(a),0}; return a;}
static It lin(It a,I c,const short*t,I m){ a.c+=c; if(t)for(int i=0;i<NV;i++)a.t[i]+=m*t[i]; return a;}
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
static void step(St&s,bool end){ V&l=s.l;V&p=s.p; 
  for(auto&a:l)if(a.k&&a.c<1)throw Split{0,fv(a),0}; for(auto&a:p)if(a.k&&a.c<1)throw Split{0,fv(a),0};
  int L=l.size(),P=p.size();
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
    It a=pop(p,end); if(!is(a,0,0)){ bu(l,a.c-1,true,a.t,1); l.push_back(mk(0,1)); return; }
    It b=pop(p,end); if(is(b,0,0)){ bu(l,1,true); bu(p,1,end); s.q='C'; return; }
    bu(l,1,true); pu(p,fix(lin(b,-1,0,0))); p.push_back(mk(0,0)); s.q='E'; return; }
  if(s.q=='C'){
    if(L>1&&l[L-1].k==6&&l[L-2].k==5&&(l[L-2].c>1||!z(l[L-2]))){ It m=half(l[L-2]); if(m.c||!z(m)){ bu(p,5*m.c,end,m.t,5); It w=lin(l[L-1],m.c,m.t,1),f=lin(l[L-2],-2*m.c,m.t,-2); l.resize(L-2); pu(l,f); pu(l,w); return; } }
    if(L&&l[L-1].k==6&&(l[L-1].c>1||!z(l[L-1]))){ It w=l[L-1]; V r(l.begin(),l.end()-1); It c=pop(r,true); if(c.c>=2){ pu(r,fix(lin(c,-1,0,0))); bu(p,1,end); p.push_back(mk(0,0));p.push_back(mk(0,0)); w.c--; pu(p,w); p.push_back(mk(0,4)); l=r; return; } }
    if(L>1&&is(l[L-1],5,1)&&l[L-2].k==6){ if(!P&&!end)throw Read{}; if(P&&is(p[P-1],0,4)){ V r(l.begin(),l.end()-2); It w=l[L-2]; It c=pop(r,true); if(c.c>=2){ pu(r,fix(lin(c,-1,0,0))); p.pop_back(); w.c++; pu(p,w); p.push_back(mk(0,4)); l=r; return; } } }
    It a=pop(l,true); bool c0=z(a); if(!c0||a.c>=7){ for(int i=0;i<NV;i++)if(a.t[i]%12)throw Split{1,i,12/__gcd(12,a.t[i]%12)}; if(!c0&&a.c<7)throw Split{0,fv(a),0};
      I r1=(a.c-1)%6+1,n=(a.c-r1)/6; It f=mk(5,n-1); for(int i=0;i<NV;i++)f.t[i]=a.t[i]/6; if(f.c<0)throw Split{0,fv(a),0}; pu(l,num(r1)); bu(p,1,end); pu(p,f); p.push_back(mk(0,4)); return; }
    switch(a.c){ case 0:throw Halt{}; case 1:bu(p,2,end);s.q='E';return; case 2:bu(p,3,end);return; case 3:bu(l,2,true);bu(p,1,end);p.push_back(mk(0,0));s.q='E';return;
      case 4:bu(l,1,true);bu(p,2,end);p.push_back(mk(0,1));s.q='A';return; case 5:bu(l,1,true);bu(p,2,end);for(int i=0;i<3;i++)p.push_back(mk(0,0));s.q='E';return;
      default:bu(l,1,true);bu(p,1,end);for(int i=0;i<5;i++)p.push_back(mk(0,0));s.q='E';return; } }
  It a=pop(l,true); if(z(a)&&a.c<=2){ bu(l,1,true); if(a.c==0)s.q='A'; else if(a.c==1){bu(p,1,end);s.q='A';} else {p.push_back(mk(0,0));p.push_back(mk(0,0));} return; }
  pu(l,fix(lin(a,-2,0,0))); p.push_back(mk(0,1)); s.q='A'; }
static void sub(V&l,int x,const vector<pair<int,I>>&t,I c){ V o; for(auto a:l){ I b=a.t[x]; if(b){ a.t[x]=0; a.c+=b*c; for(auto&y:t)a.t[y.first]+=b*y.second; if(!a.k&&z(a)&&(a.c==5||a.c==6))a=mk(a.c,1);} pu(o,a);} l.swap(o); }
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
struct Node{ map<int,int> ch; vector<int> wst; vector<int> wrw; }; vector<Node> N(1);  // trie of strings
struct Fr{ Wd f; }; // front string
struct Job{ St s; int nd; int mv; int src; int nn=0; }; vector<Job> jobs; struct Rw{Wd u;int nd;}; vector<Rw> rws;
set<Wd> fronts,sig; deque<pair<int,int>> qread; // (job,token)
vector<string> names; long long moves=0,leaves=0,nfail=0; int B,K0; long MM; map<string,int> fails; vector<Job> stk;
vector<int> srcof;
static int fresh(const St&s){ bool u[NV]={0}; for(auto&a:s.l)for(int i=0;i<NV;i++)u[i]|=a.t[i]!=0; for(auto&a:s.p)for(int i=0;i<NV;i++)u[i]|=a.t[i]!=0; for(int i=0;i<NV;i++)if(!u[i])return i; throw Stuck{"variables"}; }
static void addsig(Wd w);
static void rest(const Wd&u,int nd,Wd&suf,vector<Wd>&out){ for(auto&c:N[nd].ch){ suf.push_back(c.first); if(c.first==TN||c.first==TE)out.push_back(suf); else rest(u,c.second,suf,out); suf.pop_back(); } }
static Wd glue(Wd u,const Wd&v){ size_t i=0; if(u.size()&&v.size()&&kd(u.back())&&kd(u.back())==kd(v[0])){u.back()=join(u.back(),v[0]);i=1;} for(;i<v.size();i++)u.push_back(v[i]); if(u.back()==TE){u.pop_back(); while(u.size()&&u.back()==0)u.pop_back(); u.push_back(TE);} return u; }
static size_t maxlen=0; bool grew=false;
bool SNAP=false; set<Wd> pend; set<Wd> pfr; static void addsig(Wd w){ if(SNAP){ if(!sig.count(w))pend.insert(w); return; } if(!sig.insert(w).second)return; maxlen=max(maxlen,w.size()); grew=true; int nd=0; vector<int> path; for(size_t i=0;i<w.size();i++){ path.push_back(nd); auto it=N[nd].ch.find(w[i]); int nx; if(it==N[nd].ch.end()){ nx=N.size(); N.push_back({}); N[nd].ch[w[i]]=nx; for(int j:N[nd].wst)qread.push_back({j,w[i]}); } else nx=it->second; nd=nx; }
  for(size_t i=0;i<path.size();i++){ auto wr=N[path[i]].wrw; for(int r:wr){ Wd v(w.begin()+i,w.end()); addsig(glue(rws[r].u,v)); } } }
static void addrw(const Wd&u,int nd){ static set<pair<Wd,int>> seen; if(!seen.insert({u,nd}).second)return; if(!SNAP)rws.push_back({u,nd}); if(!SNAP)N[nd].wrw.push_back(rws.size()-1); vector<Wd> o; Wd s; rest(u,nd,s,o); for(auto&v:o)addsig(glue(u,v)); }
static void fail(const string&w,const Job&j){ nfail++; if(fails[w]++<2)printf("FAIL %s from [%s] : %c %s| %s tail %d\n",w.c_str(),names[j.src].c_str(),j.s.q,sh(j.s.l).c_str(),sh(j.s.p).c_str(),j.nd),fflush(stdout); }
static void addfront(const Wd&f){ if(SNAP){ if(!fronts.count(f))pfr.insert(f); return; } if(!fronts.insert(f).second)return; for(int r=0;r<12;r++){ Job j; j.nd=0;j.mv=0; V x; if(f.size()){ It k=mk(6,K0); k.t[1]=1; x.push_back(k); for(size_t i=1;i<f.size();i++)pu(x,f[i]==T66?mk(6,2):num(f[i])); } x.push_back(mk(0,0));x.push_back(mk(0,0)); It n=mk(0,B+r); n.t[0]=12; x.push_back(n); reverse(x.begin(),x.end()); j.s.p=x; j.s.q='H'; names.push_back("front "+ts(f)+"r"+to_string(r)); j.src=names.size()-1; stk.push_back(j);} }
// front string of a list that is a phase start with a big number, or false
static bool phase(V&p,Wd&f,int&at){ int P=p.size(),i=0; while(i<P&&(p[P-1-i].k==6||is(p[P-1-i],0,4)))i++; if(P<i+3||!Z(p,i)||!Z(p,i+1))return false; It&n=p[P-3-i]; if(n.k||n.c<B)return false; if(i){ if(p[P-1].k!=6||p[P-1].c<K0)return false; for(int j=1;j<i;j++)if(!z(p[P-1-j])||p[P-1-j].c>(p[P-1-j].k?2:4))return false; }
  f.clear(); if(i)f.push_back(TW); for(int j=1;j<i;j++)f.push_back(p[P-1-j].k==6?(p[P-1-j].c==2?T66:6):4); at=P-4-i; return true; }
// forget how the sizes depend on each other: each becomes a number of its own, with a lower bound from a short list and its remainder
int WID=2; static void widen(St&s){ int v=0; static const int Ln[]={18,120},L6[]={1,2,3,12},L5[]={1,2,8}; auto f=[&](It&a){ if(z(a)&&a.c<(a.k==6?12:a.k==5?20:1000))return; int g=z(a)&&a.k==5?2:0; for(int i=0;i<NV;i++)g=__gcd(g,(int)a.t[i]); if(!a.k){g=__gcd(g,12);} else g=a.k==5?__gcd(g,2):1; int L=-1; const int*q=!a.k?Ln:a.k==6?L6:L5; int n=!a.k?2:a.k==6?4:3; for(int i=0;i<n;i++)if(q[i]<=a.c)L=q[i]; if(L<0)L=a.c; It b=mk(a.k,L+(a.c-L)%g); if(v>=NV)throw Stuck{"variables"}; b.t[v++]=g; a=b; }; for(auto&a:s.l)f(a); for(auto&a:s.p)f(a); }
static unordered_set<string> seenr; long long ndup=0; static string pack(const V&l,signed char*m,int&n){ string o; for(auto&a:l){ o+=(char)a.k; o.append((const char*)&a.c,4); for(int i=0;i<NV;i++)if(a.t[i]){ if(m[i]<0)m[i]=n++; } vector<pair<int,int>> v; for(int i=0;i<NV;i++)if(a.t[i])v.push_back({m[i],a.t[i]}); sort(v.begin(),v.end()); for(auto&x:v){o+=(char)(100+x.first); o.append((const char*)&x.second,2);} o+=(char)99; } return o; }
static bool canon(const Job&j,string&k){ signed char m[NV]; memset(m,-1,sizeof m); int n=0; k=string(1,j.s.q)+to_string(j.nd)+":"+pack(j.s.l,m,n)+"|"+pack(j.s.p,m,n); return true; }
static bool DBG=getenv("DBG");
static void resume2(const Job&j0,int t);
static void run(Job j){ if(DBG)fprintf(stderr,"RUN %s nd %d mv %d %c %s| %s\n",names[j.src].c_str(),j.nd,j.mv,j.s.q,sh(j.s.l).c_str(),sh(j.s.p).c_str());
  for(;;){ if(j.mv>MM){fail("budget",j);return;}
    bool end=j.nd==-1; St save=j.s;
    try{
      if(j.s.q=='H'){ // at the left end
        if(j.mv&&macro(j.s.p)){ j.mv++; continue; }
        Wd f; int at; if(j.mv&&phase(j.s.p,f,at)){ // leaf
          vector<Wd> segs; Wd u; for(int i=at;i>=0;i--){ int t=tok(j.s.p[i]); u.push_back(t); if(t==TN){segs.push_back(u);u.clear();} }
          leaves++; addfront(f); for(auto&w:segs)addsig(w); if(end){u.push_back(TE); addsig(glue(Wd(),u));} else if(u.size()||j.nd)addrw(u,j.nd); return; }
        start(j.s); j.mv++; continue; }
      step(j.s,end); j.mv++; moves++; if(home(j.s)){ if(end)while(j.s.p.size()&&is(j.s.p[0],0,0))j.s.p.erase(j.s.p.begin()); j.s.q='H'; j.s.l.clear(); }
    }catch(Split s){ j.s=save; j.mv++; auto br=[&](int x,vector<pair<int,I>> t,I c){ Job k=j; sub(k.s.l,x,t,c); sub(k.s.p,x,t,c); stk.push_back(k); };
      if(s.kind==0){br(s.x,{},0);br(s.x,{{s.x,1}},1);} else if(s.kind==1){for(int i=0;i<s.y;i++)br(s.x,{{s.x,s.y}},i);} else {br(s.y,{{s.x,1},{s.y,1}},0);br(s.x,{{s.x,1},{s.y,1}},1);} return;
    }catch(Read){ j.s=save; string key; canon(j,key); if(!SNAP||j.nn>0){ if(!seenr.insert(key).second){ndup++;return;} } if(SNAP){ for(auto&c:N[j.nd].ch)resume2(j,c.first); return; } jobs.push_back(j); int id=jobs.size()-1; N[j.nd].wst.push_back(id); for(auto&c:N[j.nd].ch)qread.push_back({id,c.first}); return; }
    catch(Halt){ j.s=save; fail("HALT",j); return; }
    catch(Stuck e){ j.s=save; fail(e.w,j); return; }
  } }
long long cross[20]; static void resume2(const Job&j0,int t){ Job j=j0; int nx=N[j.nd].ch[t]; j.nd=nx; V&p=j.s.p; V a; 
  try{ if(t==TE)j.nd=-1; else if(t<TH)a.push_back(num(t)); else if(t==T66)a.push_back(mk(6,2)); else { It x=t==TW?mk(6,3):t==TN?mk(0,TH):mk(5,2+(t==TF1)); int v=fresh(j.s); x.t[v]=t==TF0||t==TF1?2:1; a.push_back(x); if(t==TN){j.nd=0; if(j.nn+1>=WID){ p.insert(p.begin(),a[0]); a.clear(); widen(j.s); static set<string> ws; string kk; canon(j,kk); if(getenv("WS")&&ws.insert(kk).second)printf("WS %zu [%s] %c %s| %s\n",ws.size(),names[j.src].c_str(),j.s.q,sh(j.s.l).c_str(),sh(j.s.p).c_str()); }if(++j.nn<20)cross[j.nn]++; if(j.nn==6&&cross[6]<4)printf("DEEP from [%s] %c %s| %s\n",names[j.src].c_str(),j.s.q,sh(j.s.l).c_str(),sh(j.s.p).c_str());} } }catch(Stuck e){fail(e.w,j);return;}
  if(a.size()){ V o=a; for(auto&x:p)pu(o,x); p=o; } stk.push_back(j); }
static void resume(int id,int t){ Job j=jobs[id]; resume2(j,t); }
int main(int c,char**a){ B=atoi(a[1]);K0=atoi(a[2]); double sec=atof(a[3]); MM=atol(a[4]); if(c>5)WID=atoi(a[5]); string ln; auto t0=clock(),last=t0; addfront({});
  while(getline(cin,ln)){ istringstream is(ln); string s; Wd w; while(is>>s){ int t=-1; for(int i=0;i<6;i++)if(s==TM[i])t=20+i; w.push_back(t<0?stoi(s):t);} if(w.size())addsig(w); }
  if(getenv("PART")){ int p,q; sscanf(getenv("PART"),"%d/%d",&p,&q); string fn=getenv("FRONTS"); ifstream ff(fn); while(getline(ff,ln)){ istringstream is(ln); string s; Wd w; while(is>>s){int t=-1; for(int i=0;i<6;i++)if(s==TM[i])t=20+i; w.push_back(t<0?stoi(s):t);} addfront(w);} 
    SNAP=true; vector<Job> roots=stk; stk.clear(); for(size_t i=p;i<roots.size();i+=q){ auto t1=clock(); long long m0=moves; stk.push_back(roots[i]); while(stk.size()){Job j=stk.back();stk.pop_back();run(j); if((clock()-t0)/1e6>sec){printf("TIME at root %zu of %zu [%s]\n",i,roots.size(),names[roots[i].src].c_str()); goto out;} } if(getenv("RT"))fprintf(stderr,"root %s moves %lld %.1f s\n",names[roots[i].src].c_str(),moves-m0,(clock()-t1)/1e6); }
    out: printf("part %d: moves %lld leaves %lld dup %lld fails %lld %.0f s\n",p,moves,leaves,ndup,nfail,(clock()-t0)/1e6); ofstream o(string("pend.")+to_string(p)); for(auto&w:pend)o<<"S "<<ts(w)<<"\n"; for(auto&f:pfr)o<<"F "<<ts(f)<<"\n"; return 0; }
  long it=0; while(stk.size()||qread.size()){ if(stk.size()){Job j=stk.back();stk.pop_back();run(j);} else { auto x=qread.front();qread.pop_front(); resume(x.first,x.second);} 
    if(!(++it&1023)&&(clock()-last)/1e6>sec/10){ last=clock(); fprintf(stderr,"%.0f s moves %lld leaves %lld strings %zu longest %zu fronts %zu waiting %zu todo %zu fails %lld dup %lld\n",(last-t0)/1e6,moves,leaves,sig.size(),maxlen,fronts.size(),jobs.size(),qread.size(),nfail,ndup); if((last-t0)/1e6>sec)break; } }
  printf("%s B %d K0 %d: moves %lld leaves %lld strings %zu longest %zu fronts %zu waiting %zu\n",stk.empty()&&qread.empty()?(nfail?"DONE WITH FAILURES":"CLOSED"):"open",B,K0,moves,leaves,sig.size(),maxlen,fronts.size(),jobs.size()); for(auto&f:fails)printf("  %s %d\n",f.first.c_str(),f.second);
  printf("numbers read:");for(int i=1;i<12;i++)printf(" %lld",cross[i]);puts(""); ofstream o("sigma.txt"); for(auto&w:sig)o<<ts(w)<<"\n"; for(auto&f:fronts)cout<<"front "<<ts(f)<<"\n"; }
