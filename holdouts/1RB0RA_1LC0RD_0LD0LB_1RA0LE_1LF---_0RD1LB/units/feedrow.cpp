// A row of units alone on an alternating tape, fed from the left with a chosen rhythm, trip after trip (moves as in fastrows.cpp).
// On the right the head just turns.  A rhythm is a word of phase differences (0 to 3); in it (w)n means n times w.
// usage: feedrow show "UNITS" PHASE RHYTHM [EVERY]    UNITS: gap, u (111 (01) 00) or v (.. 0000), middle, as 0v6 18v6 or (18v6)20; prints the
//                                                     row every EVERY trips and at the end, and the rhythm handed on
//        feedrow words "UNITS" BEFORE K AFTER          every word of K letters 0 and 2 between two fixed rhythms, both phases: what the row is then:
//                                                     its regular part at the end (period 1 or 2), and how many units stand in front of that
//        feedrow random "UNITS" TRIPS TRIES SEED R.txt  random rhythms of an automaton of closedset.py
//        build: g++ -O3 -march=native -std=c++17 -o feedrow feedrow.cpp
#define main fastrows_main
#include "fastrows.cpp"
#undef main
static const ll FAR=1LL<<40;
struct Feed: Sim{ int out=0,ph=0; ll at=0; string sent; int lastout=-1; bool fits=true;       // out: value of the alternating outside; at: first cell of the row
  Feed(const string&a,int phase){ ph=phase; for(size_t i=a.size();i-->0;) R.push(((a[i]-'0')+i)&1,1); out=((1-(a[0]-'0'))+1)&1; turn=((1-(a.back()-'0'))+(ll)a.size())&1; }
  void send(int x){ if(lastout>=0) sent.push_back('0'+((x-lastout)&3)); lastout=x; }
  bool trip(){ static const int PS[4]={0,0,1,3},PB[4]={1,0,1,0}; p=at-1; int j=((ph+p)%4+4)%4; if(PB[j]!=((p+out)&1)){ fits=false; return false; }
    L.a.clear(); L.push(out^1,FAR); R.push(out,1); s=PS[j];
    while(true){ if(R.a.empty()){ int b=(p+turn)&1; if(s==0||(s==1&&b)||(s==3&&!b)){ int k=s==0?(b?0:1):s==1?2:3; send((int)(((k-p)%4+4)%4)); R.push(turn^1,1); s=(p+turn+1)&1?2:1; } else R.push(turn,1); }
      int v=R.a.back().v,b=(p+v)&1;
      if(s==0||(s==1&&b)||(s==3&&!b)){ int k=s==0?(b?0:1):s==1?2:3; ll m=R.a.back().n; R.a.pop_back(); L.push(v^1,m); n+=m; p+=m; k=(k+m)&3; s=k<2?0:k==2?1:3; continue; }
      if((s==2&&b)||(s==1&&!b)){ if(L.a.size()==1&&L.a[0].v==v&&L.a[0].n>FAR/2){ R.pop(); R.push(v^1,1); break; }       // out on the left
        R.pop(); ll m=1; if(L.a.back().v==v){ m+=L.a.back().n; L.a.pop_back(); } n+=m; if(m&1) s=s==2?1:2; R.push(v^1,m); p-=m; R.push(L.pop(),1); continue; }
      if(S[s][b]<0){ halt=true; return false; } R.pop(); int nv=(W[s][b]+p)&1; bool r=D[s][b]; n++; s=S[s][b]; if(r){ L.push(nv,1); p++; continue; } R.push(nv,1); p--; R.push(L.pop(),1); }
    if(R.a.back().v==out){ at=p+R.a.back().n; R.a.pop_back(); } else at=p; return !R.a.empty(); }
  bool feed(int letter){ bool r=trip(); ph=(ph+letter)&3; return r; }                       // one trip, then the letter to the next one
  void row(vector<U>&u){ p=at-1; R.push(out,1); units(u); R.pop(); } };
static string expand(const string&w){ string r; for(size_t i=0;i<w.size();i++){ if(w[i]!='('){ r+=w[i]; continue; } size_t j=w.find(')',i); string x=w.substr(i+1,j-i-1); size_t k=j+1; int n=0; while(k<w.size()&&isdigit(w[k])&&w[k-1]!='|') n=n*10+w[k++]-'0'; while(n--) r+=x; i=k<w.size()&&w[k]=='|'?k:k-1; } return r; }  // (0222)30|02: a bar ends the number
static vector<U> parse(const string&a){ vector<U> u; stringstream q(a); string w,in; int back=-1; while(q>>w){ if(w[0]=='('){ back=u.size(); w=w.substr(1); } size_t j=w.find(')'); int rep=1; if(j!=string::npos){ rep=atoi(w.c_str()+j+1); w=w.substr(0,j); } size_t k=w.find_first_of("uv"); u.push_back({atoll(w.c_str()),w[k]=='u'?2:4,atoll(w.c_str()+k+1)}); if(j!=string::npos){ vector<U> x(u.begin()+back,u.end()); while(--rep>0) u.insert(u.end(),x.begin(),x.end()); } } return u; }
static string tocells(const vector<U>&u){ string a; auto alt=[&](ll n){ while(n-->0) a.push_back(a.back()=='0'?'1':'0'); }; for(auto&x:u){ if(!a.empty()) alt(x.gap); a+="111"; for(ll i=0;i<x.mid;i++) a.push_back(i&1?'1':'0'); a+=string(x.kind,'0'); } return a; }
static string text(const vector<U>&u){ vector<string> w; for(size_t i=0;i<u.size();i++){ auto&x=u[i]; w.push_back((i?to_string(x.gap):string("0"))+(x.kind==2?"u":x.kind==4?"v":x.kind==1?"[11]":x.kind==0?"[00]":x.kind==3?"[0000]":"[?]")+(whole(x)?to_string(x.mid):"")); }
  string r; for(size_t i=0;i<w.size();){ size_t bp=1,bn=1; for(size_t P=1;P<=6;P++){ size_t n=1; while(i+(n+1)*P<=w.size()&&equal(w.begin()+i,w.begin()+i+P,w.begin()+i+n*P)) n++; if(n>1&&(n-1)*P>(bn-1)*bp){ bp=P; bn=n; } }
    if(bn>1&&bn*bp>2){ r+="("; for(size_t k=0;k<bp;k++) r+=(k?" ":"")+w[i+k]; r+=")"+to_string(bn)+" "; i+=bn*bp; } else r+=w[i++]+" "; } return r; }
// the regular part: same unit and gap as one or two places before, up to the end; front: units before it
static string regular(const vector<U>&u,int&front){ auto same=[&](size_t i,size_t P){ return u[i].gap==u[i-P].gap&&u[i].kind==u[i-P].kind&&u[i].mid==u[i-P].mid; }; int best=1<<30; string r; size_t n=u.size();
  for(size_t P=1;P<=2&&n>4;P++){ size_t i=n; while(i-->P+1&&same(i,P)); int f=(int)i-(int)P+1; if(f<best-(int)P+1){ best=f; r=""; vector<U> x(u.begin()+f,u.begin()+f+P); if(P==2&&(x[0].gap>x[1].gap)) swap(x[0],x[1]); for(auto&y:x) r+=(r.empty()?"":" ")+to_string(y.gap)+(y.kind==2?"u":y.kind==4?"v":"?")+to_string(y.mid); } }
  front=best; return r; }
#ifndef FEEDROW_LIB
int main(int c,char**v){ if(c<5) return 1; string mode=v[1]; vector<U> u0=parse(v[2]),u; string a=tocells(u0); ll k=0;
  if(mode=="show"){ Feed f(a,atoi(v[3])); string w=expand(v[4]); ll every=c>5?atoll(v[5]):w.size();
    for(char x:w){ if(!f.feed(x-'0')){ puts(f.halt?"HALT":f.fits?"nothing left":"the phase does not fit"); break; } if(++k%every==0||k==(ll)w.size()){ f.row(u); printf("%lld trips, first cell %lld: %s\n",k,f.at,text(u).c_str()); } }
    printf("handed on: %s\n",f.sent.c_str()); return 0; }
  map<string,map<int,ll>> res; map<string,string> ex; ll halts=0,lost=0,runs=0; int low=1<<30;
  auto finish=[&](Feed&f,bool ok,const string&w){ runs++; if(!ok){ if(f.halt){ halts++; ex["halt"]=w; } else lost++; return; } f.row(u); int fr=0; string r=regular(u,fr); r+=" | units "+string(u.size()==u0.size()?"as before":u.size()<u0.size()?"fewer":"more"); if(!res[r][fr]++&&!ex.count(r)) ex[r]=w; for(size_t i=max(fr,1);i<u.size();i++) low=min<ll>(low,u[i].gap); };
  if(mode=="words"){ string b=expand(v[3]),e=c>5?expand(v[5]):""; int K=atoi(v[4]); for(int ph=0;ph<4;ph+=2) for(ll m=0;m<1LL<<K;m++){ string w=b; for(int i=0;i<K;i++) w+=m>>i&1?'2':'0'; w+=e; Feed f(a,ph); bool ok=true; for(char x:w) if(!(ok=f.feed(x-'0'))) break; finish(f,ok,w); } }
  else { ll trips=atoll(v[3]),tries=atoll(v[4]); mt19937 g(atoi(v[5])); ifstream r(v[6]); int n; r>>n; vector<array<int,4>> R(n); for(auto&x:R) for(int&y:x) r>>y;
    for(ll t=0;t<tries;t++){ Feed f(a,g()%2*2); int j=g()%n; bool ok=true; for(k=0;k<trips&&ok;k++){ int l; do l=g()%4; while(R[j][l]<0); j=R[j][l]; ok=f.feed(l); } finish(f,ok,"-"); } }
  printf("%lld runs, halts %lld, given up %lld; smallest gap in a regular part %d\n",runs,halts,lost,low); for(auto&x:res){ ll n=0; for(auto&y:x.second) n+=y.second; printf("  %-40s %8lld runs, units in front: %d to %d   e.g. %.60s\n",x.first.c_str(),n,x.second.begin()->first,x.second.rbegin()->first,ex[x.first].c_str()); } }
#endif
