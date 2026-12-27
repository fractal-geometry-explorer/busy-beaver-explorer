// A simulator that crosses a whole alternating stretch in one move.  At each new cell on the left the tape is read as a row of units.
// usage: fastrows STEPS print [EVERY]          the run from blank tape, the rows in the format of snap.c, one of EVERY
//        fastrows STEPS                        for each decade of steps: how often each small gap occurs, by the kinds of the two units
//        fastrows STEPS groups                 the same, and at the end the groups of whole units with fewer than 14 free cells
//        fastrows STEPS front [TAILS]          the same as groups, and what stands in front of each group of 3 or more;
//                                              TAILS: the last 450 cells when such a group is at the right end, from 10^10 steps, counted
//                                              between neighbours: how often each size occurs, and each group of 3 or more
//        fastrows test left_units.txt ROWS SEED VISITS
//                 random rows: left edge, 0 to 8 units far apart, then two units settled as in the table of neighbours.  The gaps of the two,
//                 as long as the units in front stay 28 cells or more apart from each other and from the two; on the right the head just turns.
// Lines of numbers: left unit (zeros at the end; middle 0 or 2 = more), right unit (the same; middle 0, 2 or 4 = more), gap mod 4, gap
// (20 to 23: at least 20, class mod 4), count.          build: g++ -O3 -march=native -std=c++17 -o fastrows fastrows.cpp
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
static const char*M="1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB";
struct Run{ int v; ll n; };                                  // n cells whose bit is (position + v) mod 2
struct Stack{ vector<Run> a; void push(int v,ll n){ if(!a.empty()&&a.back().v==v) a.back().n+=n; else a.push_back({v,n}); } int pop(){ Run&r=a.back(); int v=r.v; if(--r.n==0) a.pop_back(); return v; } };
struct U{ ll gap; int kind; ll mid; ll at=0; };                          // kind 2, 4: whole unit; 0: 00, 3: 0000, 1: 11, 9: other
struct Sim{ int W[6][2],D[6][2],S[6][2]; Stack L,R; ll n=0,p=0,lo=0,moves=0; int s=0, turn=-1; bool halt=false; vector<array<ll,3>> w; ll cells;
  Sim(){ for(int i=0;i<6;i++) for(int r=0;r<2;r++){ const char*t=M+7*i+3*r; W[i][r]=t[0]=='1'; D[i][r]=t[1]=='R'; S[i][r]=t[2]=='-'?-1:t[2]-'A'; } }
  void left(int nv,ll m){ R.push(nv,m); p-=m; if(L.a.empty()) L.push(p&1,1); R.push(L.pop(),1); }                      // blank cells on the left
  bool next(ll N){                                           // to the next new cell on the left in state C; false: N steps are over, or halt
    while(n<N){ moves++; if(R.a.empty()){ if(turn<0) R.push(p&1,1); else { int b=(p+turn)&1; if(s==0||(s==1&&b)||(s==3&&!b)){ R.push(turn^1,1); s=(p+turn+1)&1?2:1; } else R.push(turn,1); } }
      int v=R.a.back().v, b=(p+v)&1;
      if(s==0||(s==1&&b)||(s==3&&!b)){ int j=s==0?(b?0:1):s==1?2:3; ll m=R.a.back().n; R.a.pop_back(); L.push(v^1,m); n+=m; p+=m; j=(j+m)&3; s=j<2?0:j==2?1:3; continue; }
      if((s==2&&b)||(s==1&&!b)){ R.pop(); ll m=1; if(!L.a.empty()&&L.a.back().v==v){ m+=L.a.back().n; L.a.pop_back(); } n+=m; if(m&1) s=s==2?1:2; left(v^1,m); }
      else { if(S[s][b]<0){ halt=true; return false; } R.pop(); int nv=(W[s][b]+p)&1; bool r=D[s][b]; n++; s=S[s][b]; if(r){ L.push(nv,1); p++; continue; } left(nv,1); }
      if(p<lo){ lo=p; if(s==2) return true; } }
    return false; }
  void read(){                                               // w: stretches of 2 or more equal cells: first cell, length, bit
    w.clear(); ll q=0; for(size_t k=R.a.size();k-->0;){ q+=R.a[k].n; if(!k) break; ll x=q-1; if(!w.empty()&&w.back()[0]+w.back()[1]-1==x) w.back()[1]++; else w.push_back({x,2,(p+x+R.a[k].v)&1}); } cells=q; }
  void units(vector<U>&u){ read(); u.clear(); ll e=0; for(size_t i=0;i<w.size();i++){ ll g=w[i][0]-e; e=w[i][0]+w[i][1];
      if(w[i][2]&&w[i][1]==3&&i+1<w.size()&&!w[i+1][2]&&(w[i+1][1]==2||w[i+1][1]==4)){ ll at=w[i][0]; i++; u.push_back({g,(int)w[i][1],w[i][0]-e,at}); e=w[i][0]+w[i][1]; }
      else u.push_back({g,w[i][2]?(w[i][1]==2?1:9):w[i][1]==2?0:w[i][1]==4?3:9,0,w[i][0]}); } }
  void print(){ read(); ll e=0; printf("%lld",n-1); for(auto&x:w){ if(x[0]>e) printf(" %lld",x[0]-e); printf(" %c%lld",x[2]?'I':'O',x[1]); e=x[0]+x[1]; } if(cells>e) printf(" %lld",cells-e); puts(""); } };
static map<array<int,6>,ll> H; static map<string,ll> lone; static map<int,ll> G; static map<string,ll> Tr; static map<pair<int,int>,ll> Fr; static map<int,ll> Ahead,First,Last; static map<string,ll> Ex; static map<pair<int,int>,ll> Behind; static map<pair<int,int>,ll> End; static map<string,array<ll,5>> Mid; static map<string,ll> Tails; static map<array<int,3>,ll> Pairs; static int cl(ll g){ return g<20?g:20+g%4; } static bool whole(const U&x){ return x.kind==2||x.kind==4; }
static void note(const U&x,const U&y){ if(whole(x)&&whole(y)) H[{x.kind,(int)min(x.mid,2ll),y.kind,(int)min(y.mid,4ll),(int)(y.gap%4),cl(y.gap)}]++; }
static void table(){ for(auto&h:H){ for(int x:h.first) printf("%d ",x); printf("%lld\n",h.second); } for(auto&l:lone) printf("lone %s %lld\n",l.first.c_str(),l.second); H.clear(); lone.clear(); fflush(stdout); }
static bool settled(const string&a,const string&b,int g){ bool f=a.substr(a.size()-4)=="0000"; if(b=="11100") return g==(f?0:2); if(b=="1110100"||b=="1110000") return a=="11100"?g==2:g%2==0; return g==(f?2:0); }  // the table
int main(int c,char**v){ if(c<2) return 1; vector<U> u;
  if(!strcmp(v[1],"test")){ ifstream f(v[2]); vector<string> A; string s,l; while(getline(f,l)){ stringstream q(l); q>>s; A.push_back(s); }
    ll rows=atoll(v[3]),looks=0,halts=0,close=0; mt19937_64 r(atoll(v[4])); int V=atoi(v[5]); auto rnd=[&](int n){ return (int)(r()%n); };
    for(ll t=0;t<rows;t++){ int k=rnd(9); string a; int bit=0; auto alt=[&](int n){ while(n--){ a.push_back('0'+bit); bit^=1; } };
      auto put=[&](const string&x){ if(x[0]-'0'!=bit) alt(1); a+=x; bit=1-(x.back()-'0'); }; alt(40+rnd(400));
      for(int i=0;i<k;i++){ put(A[rnd(A.size())]); alt(60+rnd(400)); }
      string x,y; do x=A[rnd(A.size())],y=A[rnd(A.size())]; while(x.size()<5||y.size()<5); put(x); int g; do g=28+rnd(60); while(bit!=(y[0]-'0'+g)%2||!settled(x,y,g%4)); alt(g); put(y); alt(8);
      Sim z; z.s=2; z.turn=-2; for(size_t i=a.size();i-->0;) z.R.push(((a[i]-'0')+i)&1,1); z.turn=z.R.a[0].v;
      for(int q=0;q<V;q++){ if(!z.next(LLONG_MAX)){ halts++; break; } z.units(u); if((int)u.size()<2) break; bool ok=true; size_t m=u.size(); if((int)m!=k+2){ close++; break; } for(size_t i=1;i+1<m;i++) ok&=u[i].gap>=28; if(!ok){ close++; break; } looks++; note(u[m-2],u[m-1]); } }
    printf("random rows %lld, left-end visits %lld, halts %lld; rows given up because units in front came close or vanished %lld\n",rows,looks,halts,close); table(); return 0; }
  ll N=(ll)atof(v[1]),every=c>3?atoll(v[3]):1,seq=0,dec=10000000,visits=0; bool front=c>2&&!strcmp(v[2],"front"),groups=front||(c>2&&!strcmp(v[2],"groups")),pr=c>2&&!groups; Sim z;
  while(z.next(N)){ if(pr){ if(seq++%every==0) z.print(); continue; } auto rep=[&](){ printf("## to step %.0e: visits %lld, moves %lld\n",(double)dec,visits,z.moves); table(); visits=0; };
    while(z.n-1>=dec){ rep(); dec*=10; } if(z.n-1<1000000) continue; visits++; z.units(u); for(size_t i=1;i<u.size();i++) note(u[i-1],u[i]);
    if(groups){ auto nm=[&](const U&x){ return to_string(x.mid/2)+(x.kind==2?"u":"v"); }; size_t i=0;
      while(i<u.size()){ if(!whole(u[i])){ i++; continue; } size_t j=i; while(j+1<u.size()&&whole(u[j+1])&&u[j+1].gap<14) j++; G[j-i+1]++;
        if(j>=i+2){ string q=nm(u[i]); for(size_t t=i+1;t<=j;t++) q+=" "+to_string(u[t].gap)+" "+nm(u[t]); Tr[q]++;
          if(front){ int close=0,pieces=0,ahead=0;               // in front: close groups (two or more whole units), pieces that are no whole unit, whole units
            for(size_t t=0;t<i;t++){ if(!whole(u[t])){ pieces++; continue; } size_t e=t; while(e+1<i&&whole(u[e+1])&&u[e+1].gap<14) e++; close+=e>t; ahead+=e-t+1; t=e; }
            Fr[{close,pieces}]++;
            if(close&&z.n-1>=(ll)1e10){ int behind=0,between=0; size_t last=0; for(size_t t=j+1;t<u.size();t++) behind+=whole(u[t]);    // the last close pair in front, and the whole units between it and the group
              for(size_t t=1;t<i;t++) if(whole(u[t])&&whole(u[t-1])&&u[t].gap<14) last=t; for(size_t t=last+1;t<i;t++) between+=whole(u[t]); Pairs[{close,behind>0,min(between,20)}]++; } { int behind=0,d=0; for(size_t t=j+1;t<u.size();t++) behind+=whole(u[t]); for(ll q=z.n-1;q>=10;q/=10) d++; Behind[{d,min(behind,9)}]++;
              if(z.n-1>=(ll)1e10){ if(!behind){ size_t k=u.size()-1;
                  { ll e=0; string o; for(auto&x:z.w){ if(x[0]>=z.cells-450){ o+=o.empty()?" 1000":x[0]>e?" "+to_string(x[0]-e):""; o+=string(" ")+(x[2]?'I':'O')+to_string(x[1]); } e=x[0]+x[1]; }   // snap.c format
                    if(z.cells>e) o+=" "+to_string(z.cells-e); Tails[o]++; } while(k>0&&u[k].gap<26) k--; ll len=z.cells-u[k].at; End[{(int)((z.n-1)/(ll)1e11),len>140}]++; }   // the right end as in rightend.cpp (CUT 28): from the last gap of 26 or more free cells
                else { string g; for(size_t t=i;t<=j;t++) g+=(t>i?" "+to_string(u[t].gap)+" ":"")+nm(u[t]); auto&m=Mid[g]; if(!m[0]) m[1]=z.n-1; m[0]++; m[2]=z.n-1; m[3]=behind; m[4]=max(m[4],(ll)close); } } } Ahead[min(ahead,50)]++; Last[close]=z.n-1; if(!First.count(close)) First[close]=z.n-1;
            if(close>=4){ string r; for(size_t t=0;t<=j;t++) r+=(t?" "+to_string(u[t].gap)+" ":"")+(whole(u[t])?nm(u[t]):"piece"+to_string(u[t].kind)); Ex[r]++; } } }
        i=j+1; } }
    for(size_t i=0;i<u.size();i++) if(!whole(u[i])){ char q[120]; sprintf(q,"behind %d middle %d: gap %d, kind %d, gap %d",i?u[i-1].kind:-1,i?(int)min(u[i-1].mid,2ll):0,cl(u[i].gap),u[i].kind,i+1<u.size()?cl(u[i+1].gap):-1); lone[q]++; } }
  if(!pr){ printf("## to step %.0e: visits %lld, moves %lld\n",(double)N,visits,z.moves); table(); } if(z.halt) printf("HALT after %lld steps\n",z.n);
  if(groups){ printf("groups of whole units with fewer than 14 free cells between neighbours, by size:"); for(auto&g:G) printf(" %d:%lld",g.first,g.second); puts("");
    vector<pair<ll,string>> t; for(auto&x:Tr) t.push_back({x.second,x.first}); sort(t.rbegin(),t.rend()); printf("%zu kinds of groups of 3 or more (m and u or v, free cells):\n",t.size()); for(auto&x:t) printf("%lld %s\n",x.first,x.second.c_str());
    if(front){ printf("in front of a group of 3 or more: close groups, pieces that are no whole unit: times, first and last step\n");
      for(auto&f:Fr) printf("  %d %d: %lld\n",f.first.first,f.first.second,f.second); for(auto&q:Last) printf("  %d close groups in front: first at step %lld, last at step %lld\n",q.first,First[q.first],q.second);
      printf("whole units in front (50: 50 or more):"); for(auto&a:Ahead) printf(" %d:%lld",a.first,a.second); puts(""); printf("whole units behind a group of 3 or more (9: 9 or more), by decade of steps:\n"); for(auto&b:Behind) printf("  10^%d to 10^%d: %d behind: %lld\n",b.first.first,b.first.first+1,b.first.second,b.second);
      printf("from 10^10 steps, groups of 3 or more with no whole unit behind: the right end from its last gap of 26 or more free cells (a wall 28 cells away, as in rightend.cpp) to the last cell, by 10^11 steps:\n");
      for(auto&x:End) printf("  %d to %d times 10^11: %s 140 cells: %lld\n",x.first.first,x.first.first+1,x.first.second?"longer than":"at most",x.second);
      printf("from 10^10 steps, groups of 3 or more with whole units behind: times, first and last step, units behind, most close groups in front\n");
      for(auto&x:Mid) printf("  %s: %lld, %lld to %lld, %lld, %lld\n",x.first.c_str(),x.second[0],x.second[1],x.second[2],x.second[3],x.second[4]);
      printf("from 10^10 steps, groups of 3 or more with close groups in front: close groups, in the middle (1) or the right end (0), whole units between the last of them and the group (20: 20 or more): times\n");
      for(auto&x:Pairs) printf("  %d %d %d: %lld\n",x.first[0],x.first[1],x.first[2],x.second);
      if(c>3){ FILE*t=fopen(v[3],"w"); for(auto&x:Tails) fprintf(t,"%lld%s\n",x.second,x.first.c_str()); fclose(t); }
      for(auto&e:Ex) printf("with 4 or more close groups in front, %lld times: %s\n",e.second,e.first.c_str()); } } }
