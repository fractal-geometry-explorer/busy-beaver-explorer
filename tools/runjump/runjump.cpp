// runjump: simulator on a tape of word runs with numbers of any size, with jumps over repeated rounds. See README.md.
//   g++ -O2 -std=c++17 -o runjump runjump.cpp -lgmpxx -lgmp
//   ./runjump MACHINE SECONDS [MODE] [MACRO_STEPS] [LEVELS]   MODE 0 progress lines, 1 every tape as runs, 2 every tape as cells
// Environment: INIT="Qs | word count ... | word count ..." start tape (state Q, s = 1 if the head enters the right half; each
//   half from the far end to the head, words read from the head outwards); RAW=file writes the tape at each jump over rounds
//   in that form; MAXJ=n stops after n such jumps; EV=n in mode 2 prints every n-th macro step and after every jump.
// Half tapes are lists of (word, count), nearest cell first. A jump repeats a stretch of the run that was just made, after
// checking that every step of it stays the same: each big count is followed as a linear form in the counts at the start,
// every use of "there are at least c copies" is kept as an inequality and every division as an integrality condition.
// Level l+1 looks for repeats between jumps of level l.
#include <gmpxx.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <map>
#include <unordered_map>
#include <numeric>
#include <ctime>
#include <sstream>
using std::string; using std::vector; typedef mpz_class Z; typedef mpq_class Q;
static int W[6][2],D[6][2],N[6][2];
static const int LMAX=16, JMAX=12, BIG=16, KBIG=4, WBIG=17, LV=4;
static const char* why=""; struct R{long p=0,q=1;}; static bool ovf=false;
static R mk(__int128 p,__int128 q){ if(q<0){p=-p;q=-q;} __int128 a=p<0?-p:p,b=q; while(b){__int128 t=a%b;a=b;b=t;} if(a==0)a=1; p/=a;q/=a; if(p>(1LL<<60)||-p>(1LL<<60)||q>(1LL<<60)){ovf=true;return R();} R r;r.p=(long)p;r.q=(long)q;return r;}
static R radd(R a,R b){return mk((__int128)a.p*b.q+(__int128)b.p*a.q,(__int128)a.q*b.q);} static R rmul(R a,R b){return mk((__int128)a.p*b.p,(__int128)a.q*b.q);}
typedef vector<R> Form; // empty = constant
static bool zero(const Form&f){for(auto&r:f)if(r.p)return false;return true;}
static Form lin(const Form&a,R x,const Form&b,R y){Form c(std::max(a.size(),b.size())); for(size_t i=0;i<c.size();i++)c[i]=radd(i<a.size()?rmul(a[i],x):R(),i<b.size()?rmul(b[i],y):R()); if(zero(c))c.clear(); return c;}
static const R ONE={1,1},MONE={-1,1},NIL={0,1};
struct Forms{Form f[LV]; bool any()const{for(int l=0;l<LV;l++)if(!f[l].empty())return true;return false;}};
static Forms flin(const Forms&a,R x,const Forms&b,R y){Forms c;for(int l=0;l<LV;l++)if(!a.f[l].empty()||!b.f[l].empty())c.f[l]=lin(a.f[l],x,b.f[l],y);return c;}
struct Item{string w;Z n;Forms F;};
struct Con{Q s;Forms F;};
struct Pf{bool on=false,bad=false;string shape;vector<Z> p0;vector<Forms> F0;long start=0,len=0;std::unordered_map<string,Con> con;vector<Form> mod;} pf[LV];
static int act=0; static void recount(){act=0;for(int l=0;l<LV;l++)act+=pf[l].on;}
static std::map<string,long> fails;
static string key(const Form&f){string s;for(auto&r:f){s.append((const char*)&r,sizeof r);}return s;}
static void addcon(int l,const Q&s,const Forms&F){ if(!pf[l].on||F.f[l].empty())return; auto k=key(F.f[l]); auto it=pf[l].con.find(k); if(it==pf[l].con.end())pf[l].con[k]={s,F}; else if(s<it->second.s)it->second={s,F}; }
static void need(const Item&i,long c){ if(act&&i.F.any()){ Q s(i.n-c); for(int l=0;l<LV;l++)addcon(l,s,i.F);} }
static void addmod(int l,const Form&g){ if(!pf[l].on)return; bool in=true; for(auto&r:g)if(r.q!=1)in=false; if(in)return; for(auto&m:pf[l].mod){ if(m.size()==g.size()){bool e=true;for(size_t i=0;i<g.size();i++)if(g[i].p!=m[i].p||g[i].q!=m[i].q){e=false;break;} if(e)return;} } pf[l].mod.push_back(g); }
static void gone(const Item&i,const char*c){ for(int l=0;l<LV;l++)if(!i.F.f[l].empty()&&pf[l].on&&!pf[l].bad){pf[l].bad=true;fails[string("L")+char(48+l)+" "+c]++;} }
struct Out{int kind;int q;string s;}; // kind 0 far 1 near 2 halt 3 loop
static std::unordered_map<string,Out> memo;
static const Out& sim(const string&s,int q,int side){
  string k=s+char('A'+q)+char('0'+side); auto it=memo.find(k); if(it!=memo.end())return it->second;
  string t=s; long p=0,n=t.size(); int st=q; Out o; long steps=0;
  while(true){ if(p<0){o={1,st,t};break;} if(p>=n){o={0,st,t};break;}
    int c=t[p]-'0'; if(N[st][c]<0){o={2,st,t};break;} t[p]='0'+W[st][c]; p+=(D[st][c]==(side?1:-1))?1:-1; st=N[st][c]; if(++steps>1000000){o={3,st,t};break;} }
  return memo.emplace(k,o).first->second; }
typedef vector<Item> Half; // back() is nearest
static bool constant(const string&w){for(char c:w)if(c!=w[0])return false;return true;}
static void pushch(Half&h,char c){ if(!h.empty()&&h.back().w.size()==1&&h.back().w[0]==c){h.back().n+=1;} else { if(h.empty()&&c=='0')return; Item i;i.w=string(1,c);i.n=1;h.push_back(i);} }
static void combine(Item&a,const Item&b){ a.n+=b.n; if(act)a.F=flin(a.F,ONE,b.F,ONE); }
static char popch(Half&h){ if(h.empty())return '0'; Item&i=h.back(); if(i.w.size()==1){char c=i.w[0]; if(i.n==1){gone(i,"run used up");h.pop_back();}else{ need(i,2);i.n-=1;} return c;}
  string w=i.w; if(i.n==1){gone(i,"word used up");h.pop_back();}else{need(i,3);i.n-=1; if(i.n==1){ gone(i,"word used up"); h.pop_back(); for(size_t k=w.size();k-->0;)pushch(h,w[k]); } }
  for(size_t k=w.size();k-->1;)pushch(h,w[k]); return w[0]; }
static char peek(const Half&h){return h.empty()?'0':h.back().w[0];}
static void pushrep(Half&h,string w,Item cnt){ // w not constant, primitive, cnt.n>=2
  size_t t=0,L=w.size();
  if(!h.empty()&&h.back().w==w){combine(h.back(),cnt);return;}
  while(!h.empty()&&peek(h)==w[t]){ popch(h); t++; if(t==L){cnt.n+=1;t=0;} if(!h.empty()&&t==0&&h.back().w==w)break; }
  if(t==0&&!h.empty()&&h.back().w==w){combine(h.back(),cnt);return;}
  string r=w.substr(t)+w.substr(0,t); cnt.w=r;
  if(!h.empty()&&h.back().w==r)combine(h.back(),cnt); else h.push_back(cnt);
  for(size_t k=t;k-->0;)pushch(h,w[k]); }
static void fold(Half&h){
  while(true){
    string s; size_t i=h.size(); while(i>0&&h[i-1].w.size()==1&&h[i-1].n<=BIG&&!h[i-1].F.any()&&s.size()<=48){ s.append(h[i-1].n.get_ui(),h[i-1].w[0]); i--; }
    if(i>0&&h[i-1].w.size()>1){ Item&c=h[i-1]; size_t L=c.w.size(); if(s.size()>=L&&s.compare(s.size()-L,L,c.w)==0){ s.resize(s.size()-L); c.n+=1; h.resize(i); for(size_t k=s.size();k-->0;)pushch(h,s[k]); continue; } }
    bool f=false; for(size_t L=2;L<=LMAX&&!f&&2*L<=s.size();L++) for(size_t p=s.size()-2*L+1;p-->0;){ if(s.compare(p,L,s,p+L,L)==0&&!constant(s.substr(p,L))){
        string w=s.substr(p,L),rest=s.substr(p+2*L),pre=s.substr(0,p); h.resize(i); for(size_t k=rest.size();k-->0;)pushch(h,rest[k]); Item c;c.n=2; pushrep(h,w,c); for(size_t k=pre.size();k-->0;)pushch(h,pre[k]); f=true;break;} }
    if(!f)return; } }
static void pushstr(Half&h,const string&s){for(size_t k=s.size();k-->0;)pushch(h,s[k]);fold(h);}
static void pushrun(Half&h,string w,Item cnt){
  size_t L=w.size(); for(size_t d=1;d<L;d++)if(L%d==0){bool ok=true;for(size_t k=d;k<L;k++)if(w[k]!=w[k-d]){ok=false;break;} if(ok){cnt.n*=L/d; if(cnt.F.any())cnt.F=flin(cnt.F,R{(long)(L/d),1},Forms(),NIL); w=w.substr(0,d);break;}}
  if(cnt.n==0){gone(cnt,"empty");return;}
  if(w.size()==1){ cnt.w=w; if(h.empty()&&w=="0")return; if(!h.empty()&&h.back().w==w)combine(h.back(),cnt); else h.push_back(cnt); fold(h); return; }
  if(cnt.n==1){ gone(cnt,"one"); pushstr(h,w); return; }
  pushrep(h,w,cnt); fold(h); }
static void norm(Half&h){ if(!h.empty()&&h.back().w.size()>1&&h.back().n==1){ gone(h.back(),"one left"); string w=h.back().w; h.pop_back(); pushstr(h,w);} else if(!h.empty()&&h.back().n==0)h.pop_back(); }
struct Cfg{Half h[2];int q,side;};
static int step0(Cfg&c){
  Half&h=c.h[c.side],&o=c.h[1-c.side]; if(h.empty()){Item i;i.w="0";i.n=1;h.push_back(i);}
  Item&t=h.back(); string s; const Out*first=nullptr;
  for(int j=1;j<=JMAX;j++){ if(t.n<j){gone(t,"short");break;} need(t,j); s+=t.w; if(s.size()>64)break; const Out&r=sim(s,c.q,c.side);
    if(r.kind>=2){ if(j==1)return r.kind==2?1:2; break; }
    if(j==1)first=&r;
    if(r.kind==1){ if(t.n==j){gone(t,"run used up");h.pop_back();}else{need(t,j+2);t.n-=j;norm(h);} string w=r.s; c.q=r.q; c.side=1-c.side; pushstr(h,w); return 0; }
    if(r.q==c.q){ Item e;Z m=t.n/j,rem=t.n%j; e.n=m; if(t.F.any()){ e.F=flin(t.F,R{1,j},Forms(),NIL); if(j>1)for(int l=0;l<LV;l++)addmod(l,e.F.f[l]); need(t,3*j);}
      if(rem==0)h.pop_back();else{t.n=rem;t.F=Forms();} string w(r.s.rbegin(),r.s.rend()); pushrun(o,w,e); if(rem!=0){norm(h);fold(h);} return 0; } }
  if(t.n==1){gone(t,"run used up");h.pop_back();}else{need(t,3);t.n-=1;} string w(first->s.rbegin(),first->s.rend()); c.q=first->q; pushstr(o,w); return 0; }
static int step(Cfg&c){int r=step0(c); norm(c.h[0]);norm(c.h[1]); return r;}
static bool isbig(const Item&i,int l){return i.w.size()==1?i.n>BIG:i.n>=(l?WBIG:KBIG);}
static string shape(const Cfg&c,int l,vector<const Item*>*v){ string s; s+=char('A'+c.q); s+=char('0'+c.side); for(int k=0;k<2;k++){s+='|';for(const Item&i:c.h[k]){s+=i.w; if(isbig(i,l)){s+='*';if(v)v->push_back(&i);}else{s+='^';s+=std::to_string(i.n.get_ui());} s+=' ';}} return s;}
static string num(const Z&n){string z=n.get_str(); return z.size()>14?z.substr(0,5)+"~e"+std::to_string(z.size()-1):z;}
static string one(string w,const Z&n){string s=w.size()>1?"("+w+")":w; if(n!=1)s+="^"+num(n); return s+" ";}
static string show(const Cfg&c){ string s; for(const Item&i:c.h[0])s+=one(string(i.w.rbegin(),i.w.rend()),i.n); s+=c.side?string(1,char('A'+c.q))+"> ":string("<")+char('A'+c.q)+" "; for(size_t k=c.h[1].size();k-->0;)s+=one(c.h[1][k].w,c.h[1][k].n); return s;}
static string flat(const Cfg&c){ string s; for(const Item&i:c.h[0]){string w(i.w.rbegin(),i.w.rend());for(unsigned long k=0;k<i.n.get_ui();k++)s+=w;} s+=c.side?"[":"]"; s+=char('A'+c.q); for(size_t k=c.h[1].size();k-->0;){const Item&i=c.h[1][k];for(unsigned long j=0;j<i.n.get_ui();j++)s+=i.w;} return s;}
static void stop(Cfg&c,int l){ if(!pf[l].on)return; pf[l].on=pf[l].bad=false;pf[l].con.clear();pf[l].mod.clear();pf[l].F0.clear(); for(int k=0;k<2;k++)for(Item&i:c.h[k])i.F.f[l].clear(); for(int m=0;m<LV;m++)if(m!=l&&pf[m].on){for(auto&x:pf[m].con)x.second.F.f[l].clear();for(auto&x:pf[m].F0)x.f[l].clear();} recount(); }
static Q val(const Form&f,const vector<Z>&d){Q s=0;for(size_t i=0;i<f.size();i++)if(f[i].p){Q c(Z(f[i].p),Z(f[i].q));s+=c*d[i];}return s;}
static long getb(){static long b=getenv("BK")?atol(getenv("BK")):2000;return b;}
int main(int ac,char**av){ if(ac<3){fprintf(stderr,"usage: runjump MACHINE SECONDS [MODE] [MACRO_STEPS] [LEVELS]\n");return 2;} const char*T=av[1]; double secs=atof(av[2]); int mode=ac>3?atoi(av[3]):0; long lim=ac>4?atol(av[4]):0; int LU=ac>5?atoi(av[5]):LV;
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*x=T+q*7+b*3;if(x[0]=='-')N[q][b]=-1;else{W[q][b]=x[0]-'0';D[q][b]=x[1]=='R'?1:-1;N[q][b]=x[2]-'A';}}
  Cfg c;c.q=0;c.side=1; FILE*rawf=getenv("RAW")?fopen(getenv("RAW"),"w"):0; long maxj=getenv("MAXJ")?atol(getenv("MAXJ")):0;
  if(const char*in=getenv("INIT")){ std::istringstream ss(in); string a,b; ss>>a; c.q=a[0]-'A';c.side=a[1]-'0'; int k=-1; while(ss>>a){ if(a=="|"){k++;continue;} ss>>b; Item i;i.w=a;i.n=Z(b);c.h[k].push_back(i);} } struct H{long first;int second;long lastf;}; std::unordered_map<string,H> hist[LV]; long t=0,jumps[LV]={0}; clock_t t0=clock(); size_t maxit=0; double nextp=1;
  bool after=false; const long EV=getenv("EV")?atol(getenv("EV")):97;
  while(true){
    if(mode==2&&(t%EV==0||after)){Z z=0;for(int k=0;k<2;k++)for(auto&i:c.h[k])z+=i.n*i.w.size(); if(z<3000000)printf("%s\n",flat(c).c_str()); else break;} after=false;
    if(mode==1)printf("%ld %s\n",t,show(c).c_str());
    size_t it=c.h[0].size()+c.h[1].size(); if(it>maxit)maxit=it;
    for(int l=0;l<LU;l++)if(pf[l].on&&pf[l].bad){{H&z=hist[l][pf[l].shape];z.second++;z.lastf=t;}stop(c,l);}
    for(int l=0;l<LU;l++){ // event at level l
      vector<const Item*> v; string s=shape(c,l,&v); bool jumped=false; Pf&P=pf[l];
      if(P.on){
        if(ovf){ovf=false;{H&z=hist[l][P.shape];z.second++;z.lastf=t;}fails["overflow"]++;stop(c,l);}
        else if(s==P.shape&&t>P.start){
          size_t K=v.size(); vector<Z> d(K); bool ok=K>0,res=true; for(size_t i=0;i<K&&ok;i++){ const Form&f=v[i]->F.f[l]; for(size_t j=0;j<std::max(K,f.size());j++){R r=j<f.size()?f[j]:R(); if(r.q!=1||r.p!=(i==j?1:0))ok=false;} d[i]=v[i]->n-P.p0[i]; for(int m=l+1;m<LV;m++)if(pf[m].on&&!pf[m].bad&&!lin(v[i]->F.f[m],ONE,P.F0[i].f[m],MONE).empty()){pf[m].bad=true;fails["shift depends on outer"]++;} }
          if(ok)for(auto&g:P.mod)if(val(g,d).get_den()!=1)res=false;
          if(!ok){fails["forms"]++;{H&z=hist[l][P.shape];z.second++;z.lastf=t;}stop(c,l);}
          else if(!res){ if(t-P.start>20*P.len+50){fails["residue"]++;{H&z=hist[l][P.shape];z.second++;z.lastf=t;}stop(c,l);} }
          else { // all inequalities: s_i + n*delta_i >= 0
            for(size_t i=0;i<K;i++)if(d[i]<0){ Con x; x.s=Q(P.p0[i]-(v[i]->w.size()==1?BIG+1:l?WBIG:KBIG)); x.F=P.F0[i]; Form e(K);e[i]=ONE; x.F.f[l]=e; if(x.s<0)x.s=0; else addcon(l,x.s,x.F); if(x.s==0)addcon(l,x.s,x.F); }
            bool any=false; Q best; const Con*bc=nullptr; R br; vector<std::pair<const Con*,R>> dec; 
            for(auto&kc:P.con){ Q e=val(kc.second.F.f[l],d); if(e<0){ if(!e.get_num().fits_slong_p()||!e.get_den().fits_slong_p()){any=true;best=0;bc=&kc.second;br=ONE;ovf=true;break;} R r=mk(-(__int128)e.get_den().get_si(),e.get_num().get_si()); dec.push_back({&kc.second,r}); Q b=kc.second.s/(-e); if(!any||b<best){any=true;best=b;bc=&kc.second;br=r;} } }
            if(!any){printf("NO DECREASE: level %d, runs for ever? %s\n",l,show(c).c_str());return 0;}
            Z n; mpz_fdiv_q(n.get_mpz_t(),best.get_num_mpz_t(),best.get_den_mpz_t()); if(n<0)n=0;
            bool jump=n>=1&&!ovf;
            if(jump){ bool outer=false; for(int m=l+1;m<LV;m++)outer|=pf[m].on;
              if(outer){ Forms nf=flin(bc->F,br,Forms(),NIL); nf.f[l].clear();
                for(int m=l+1;m<LV;m++)if(pf[m].on){ addmod(m,nf.f[m]); Item x; x.n=n;x.F=nf; need(x,1);
                  for(auto&dc:dec)if(dc.first!=bc){ Forms g=flin(flin(dc.first->F,dc.second,Forms(),NIL),ONE,nf,MONE); Q r(Z(dc.second.p),Z(dc.second.q)); addcon(m,dc.first->s*r-n,g);} }
                for(size_t i=0;i<K;i++)if(d[i]!=0){ if(!d[i].fits_slong_p()){for(int m=l+1;m<LV;m++)if(pf[m].on)pf[m].bad=true;continue;} const_cast<Item*>(v[i])->F=flin(v[i]->F,ONE,nf,R{d[i].get_si(),1}); } }
              for(size_t i=0;i<K;i++)const_cast<Item*>(v[i])->n+=n*d[i];
              jumps[l]++; if(l>=1&&rawf){fprintf(rawf,"%c%d",'A'+c.q,c.side);for(int k=0;k<2;k++){fprintf(rawf," |");for(auto&i:c.h[k])fprintf(rawf," %s %s",i.w.c_str(),i.n.get_str().c_str());}fprintf(rawf,"\n");} for(int m=0;m<=l;m++){stop(c,m);hist[m].clear();} jumped=true; after=true; }
            else { {H&z=hist[l][P.shape];z.second++;z.lastf=t;}stop(c,l);}
          } }
        else if(t-P.start>3*P.len+100){fails[string("L")+char(48+l)+" long"]++;{H&z=hist[l][P.shape];z.second++;z.lastf=t;}stop(c,l);} }
      if(P.on&&!jumped&&s!=P.shape){ auto f=hist[l].find(s); if(f==hist[l].end())hist[l][s]={t,0,0}; else { long d=t-f->second.first; if(d>0&&d*3<P.len&&f->second.second<4)stop(c,l); else f->second.first=t; } }
      if(!pf[l].on&&!jumped){ auto f=hist[l].find(s); if(f!=hist[l].end()){ long d=t-f->second.first; f->second.first=t; if(d>0&&(f->second.second<4||t>f->second.lastf+getb())&&d<200000&&v.size()>0){
            P.on=true;P.bad=false;P.shape=s;P.start=t;P.len=d;P.p0.clear();P.F0.clear(); recount(); int k=0; for(auto*i:v){P.p0.push_back(i->n);P.F0.push_back(i->F); Form e(v.size());e[k++]=ONE; const_cast<Item*>(i)->F.f[l]=e;} } }
        else { if(hist[l].size()>200000)hist[l].clear(); hist[l][s]={t,0,0}; } }
      if(!jumped)break; }
    int r=step(c); t++; if(r==1){printf("HALT after %ld macro steps %ld %ld jumps\n%s\n",t,jumps[0],jumps[1],show(c).c_str());return 0;} if(r==2){printf("STUCK %s\n",show(c).c_str());return 0;}
    if(lim&&t>=lim)break; if(maxj&&jumps[1]>=maxj)break;
    if((t&255)==0){ double e=double(clock()-t0)/CLOCKS_PER_SEC; if(e>nextp&&mode==0){ size_t mx=0;for(int k=0;k<2;k++)for(Item&i:c.h[k])mx=std::max(mx,mpz_sizeinbase(i.n.get_mpz_t(),10)); printf("%.0fs t %ld jumps %ld %ld %ld %ld digits %zu items %zu max %zu\n",e,t,jumps[0],jumps[1],jumps[2],jumps[3],mx,it,maxit);fflush(stdout);nextp*=1.7;} if(e>secs)break; }
  }
  if(mode==0){printf("%s\n",show(c).substr(0,1500).c_str()); for(auto&f:fails)printf("fail %s %ld\n",f.first.c_str(),f.second);}
}
