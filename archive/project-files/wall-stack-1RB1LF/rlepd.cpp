// One side exact (pushdown), other side a window DFA whose pops are restricted to transitions created by pushes
// (observed (K+1)-grams, computed as a fixpoint together with post*).
// usage: ngpds MACHINE K [mirror]   without mirror: left side = window DFA, right exact. mirror: right side window.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int Tw[6][2],Td[6][2],Tn[6][2];
int K;
map<vector<int>,int> Did; vector<vector<int>> Dw; vector<array<int,2>> Dd;
int dget(const vector<int>&w){ auto it=Did.find(w); if(it!=Did.end()) return it->second; int id=Dw.size(); Did[w]=id; Dw.push_back(w); Dd.push_back({-1,-1}); return id; }
int CAP=2; vector<vector<int>> WORDS;
// tokens: 0,1 literal; 2 = blank beyond (only first); 1000*(wi+1)+n = run of n copies of WORDS[wi] (n capped at CAP)
int dstep(int i,int a){ if(Dd[i][a]>=0) return Dd[i][a];
    vector<int> t=Dw[i]; bool blank=!t.empty()&&t[0]==2; vector<int> lit;
    for(size_t j=blank?1:0;j<t.size();j++){ if(t[j]<2) lit.push_back(t[j]); else { int wi=t[j]/1000-1,n=t[j]%1000; for(int r=0;r<n;r++) for(int x:WORDS[wi]) lit.push_back(x);} }
    lit.push_back(a);
    size_t p=0; if(blank) while(p<lit.size()&&lit[p]==0) p++;
    vector<int> o; if(blank) o.push_back(2);
    while(p<lit.size()){ bool hit=false;
      for(size_t wi=0;wi<WORDS.size()&&!hit;wi++){ auto&w=WORDS[wi]; size_t n=0; while(p+(n+1)*w.size()<=lit.size() && equal(w.begin(),w.end(),lit.begin()+p+n*w.size())) n++;
        if(n>=1){ hit=true; int prev=o.empty()?-1:o.back(); int tot=n; if(prev>=1000 && prev/1000-1==(int)wi){ tot+=prev%1000; o.pop_back(); } o.push_back(1000*(wi+1)+min(tot,CAP)); p+=n*w.size(); } }
      if(!hit){ o.push_back(lit[p]); p++; } }
    if((int)o.size()>K) o.erase(o.begin(),o.end()-K);
    int r=dget(o); Dd[i][a]=r; return r; }
int main(int argc,char**argv){
  string m=argv[1]; K=atoi(argv[2]); bool mir=argv[3][0]=='R'; string ex=argv[4], ab=argv[5]; int st0=argv[6][0]-'A'; bool all=false; CAP=atoi(argv[7]); for(int i=8;i<argc;i++){ if(string(argv[i])=="all"){all=true;continue;} vector<int> w; for(char*c=argv[i];*c;c++) w.push_back(*c-'0'); WORDS.push_back(w);} 
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){ string x=m.substr(7*s+3*b,3); if(x[2]=='-'){Tn[s][b]=-1;continue;} Tw[s][b]=x[0]-'0'; Td[s][b]=(x[1]=='R')?1:-1; if(mir) Td[s][b]=-Td[s][b]; Tn[s][b]=x[2]-'A'; }
  vector<int> b0(1,2); dget(b0);
  const int BOT=2, EPS=3; const int F=0; // automaton states: F=0, controls: 1+ (d*6+s) lazily mapped, mids
  unordered_map<ll,int> cid; vector<ll> cinfo; // id -> (kind<<60 | ...)
  auto ctl=[&](int d,int s){ ll k=((ll)d*6+s); auto it=cid.find(k); if(it!=cid.end()) return it->second; int id=1+cinfo.size(); cid[k]=id; cinfo.push_back(k); return id; };
  auto mid=[&](int c,int g){ ll k=(1LL<<60)|((ll)c<<10)|g; auto it=cid.find(k); if(it!=cid.end()) return it->second; int id=1+cinfo.size(); cid[k]=id; cinfo.push_back(k); return id; };
  auto isctl=[&](int id){ return id>0 && (cinfo[id-1]>>60)==0; };
  auto key=[&](ll a,ll g,ll b){ return (a<<34)|(g<<32)|b; };
  unordered_set<ll> rel; vector<vector<pair<int,int>>> out; vector<vector<int>> epsin;
  auto ensure=[&](int q){ if((int)out.size()<=q){ out.resize(q+1); epsin.resize(q+1);} };
  deque<array<int,3>> trans;
  vector<vector<pair<int,int>>> pre; // pre[d] = allowed (p,a)
  vector<vector<array<int,3>>> pend; // pend[d] = (s2,w,q) pop events waiting for preds
  set<pair<int,int>> allowed;
  auto ensd=[&](int d){ if((int)pre.size()<=d){ pre.resize(d+1); pend.resize(d+1);} };
  auto emit2=[&](int p2,int w0,int w1,int q){ int qm=mid(p2,w0); ensure(qm); trans.push_back({p2,w0,qm});
      ll k2=key(qm,w1,q); if(!rel.count(k2)){ rel.insert(k2); out[qm].push_back({w1,q}); for(int p3:epsin[qm]) trans.push_back({p3,w1,q}); } };
  auto allow=[&](int p,int a){ int d=dstep(p,a); if(allowed.count({p,a})) return; allowed.insert({p,a}); ensd(d); pre[d].push_back({p,a});
      for(auto&e:pend[d]) emit2(ctl(p,e[0]),a,e[1],e[2]); };
  allow(0,0);
  // ab: abstract side content far..near ; ex: exact side content near(head cell first)..far ; "-" = empty
  int d0=0; if(ab!="-") for(char ch:ab){ allow(d0,ch-'0'); d0=dstep(d0,ch-'0'); }
  { int prev=F; if(ex=="-") ex="";
    // chain: ctl --ex[0]--> m1 --ex[1]--> ... --BOT--> F
    vector<int> chain; int c0=ctl(d0,st0); int cur=c0;
    for(size_t i=0;i<ex.size();i++){ int nx=mid(c0,100+i)+0; ensure(nx); chain.push_back(nx); }
    // add transitions from the far end first so that out[] is populated
    for(int i=(int)ex.size()-1;i>=0;i--){ int from=chain[i]; int to=(i+1<(int)ex.size())?chain[i+1]:-1; (void)from;(void)to; }
    if(ex.empty()) trans.push_back({c0,BOT,F});
    else { for(size_t i=0;i<ex.size();i++){ int from= i==0?c0:chain[i-1]; int to=chain[i]; trans.push_back({from,ex[i]-'0',to}); }
           trans.push_back({chain.back(),BOT,F}); }
    (void)prev;(void)cur;
  }
  long iter=0; int bad=0;
  while(!trans.empty()){
    auto t=trans.front(); trans.pop_front(); int p=t[0],g=t[1],q=t[2];
    ll k=key(p,g,q); if(rel.count(k)) continue; rel.insert(k); ensure(max(p,q));
    if(getenv("DBG")) fprintf(stderr,"T %d %d %d\n",p,g,q);
    if(++iter%5000000==0) fprintf(stderr,"rel %zu trans %zu states %zu allowed %zu\n",rel.size(),trans.size(),cinfo.size(),allowed.size());
    if(g!=EPS){
      out[p].push_back({g,q});
      if(isctl(p)){
        ll ci=cinfo[p-1]; int d=ci/6,s=ci%6;
        if(g==BOT){ emit2(p,0,BOT,q); /* expand bottom: (p,BOT)->(p,0 BOT) */ }
        else if(Tn[s][g]<0){ bad++; if(bad<=5){ fprintf(stderr,"HALT reachable: window "); for(int x:Dw[d]) fprintf(stderr,"%d ",x); fprintf(stderr," state %c reading %d\n",'A'+s,g);} }
        else { int w=Tw[s][g], dd=Td[s][g], s2=Tn[s][g];
          if(dd==1){ allow(d,w); trans.push_back({ctl(dstep(d,w),s2),EPS,q}); }
          else { ensd(d); pend[d].push_back({s2,w,q}); for(size_t i=0;i<pre[d].size();i++){ auto pa=pre[d][i]; emit2(ctl(pa.first,s2),pa.second,w,q);} }
        }
      }
    } else {
      epsin[q].push_back(p);
      for(size_t i=0;i<out[q].size();i++){ auto gq=out[q][i]; trans.push_back({p,gq.first,gq.second}); }
    }
    if(bad && !all) break;
  }
  printf("K %d mirror %d windows %zu allowed %zu states %zu rel %zu halting %d\n",K,(int)mir,Dw.size(),allowed.size(),cinfo.size(),rel.size(),bad);
}
