// gencol: collision census for a bouncer over any periodic background.
// A *travel rule* is a one-cycle shift rule  s> w  ->  w' s>  (or its mirror  w <s  ->  <s w'), |w| <= P, found by
// simulation inside w.  The head *travels* when at least K rule applications in a row are possible from where it is;
// it then keeps travelling while any rule applies.  Everything between two travels is one *collision*: we record the
// state and the cells the head visited at its start and at its end.  Each record is a window rule that holds on any
// tape around it (the head read nothing else).
// A travel needs the same word at least K times and over at least T cells.
// usage: gencol MACHINE STEPS [K=2] [P=12] [maxwin=400] [T=16] [longest=0]   (longest=1: try the longest rule word first)
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int W[6][2],D[6][2],S[6][2],H[6][2];
struct Rule{int s,d,len; unsigned in,out; int steps;};
vector<Rule> rules; int P=12,K=2,MAXW=400,T=16,LONGEST=0;
vector<int> rid[6][2]; // [s][dir] indexed by (len<<12 | bits)... use map per len
int *tab[6][2][13];
int main(int argc,char**argv){
  string m=argv[1]; ll N=(ll)atof(argv[2]); if(argc>3)K=atoi(argv[3]); if(argc>4)P=atoi(argv[4]); if(argc>5)MAXW=atoi(argv[5]); if(argc>6)T=atoi(argv[6]); if(argc>7)LONGEST=atoi(argv[7]);
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m.c_str()+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  for(int s=0;s<6;s++)for(int di=0;di<2;di++){ int d=di?1:-1;
    for(int len=1;len<=P;len++){ tab[s][di][len]=new int[1<<len]; 
      for(unsigned w=0;w<(1u<<len);w++){ tab[s][di][len][w]=-1;
        bool comp=false; for(int q=1;q<len;q++) if(len%q==0){ bool rep=true; for(int i=q;i<len;i++) if(((w>>i)&1)!=((w>>(i-q))&1)){rep=false;break;} if(rep&&tab[s][di][q][w&((1u<<q)-1)]>=0){comp=true;break;} }
        if(comp)continue;
        int c[16]; for(int i=0;i<len;i++)c[i]=(w>>i)&1; // c[i]: i-th cell in travel order
        int p=0,st=s,n=0; bool ok=false;
        while(n<4*len*len+50){int r=c[p]; if(H[st][r])break; int dd=D[st][r]*d; c[p]=W[st][r]; st=S[st][r]; p+=dd; n++; if(p<0)break; if(p>=len){ok=(st==s);break;}}
        if(ok){unsigned o=0; for(int i=0;i<len;i++)o|=c[i]<<i; tab[s][di][len][w]=rules.size(); rules.push_back({s,d,len,w,o,n});}
      }}}
  fprintf(stderr,"%zu travel rules\n",rules.size());
  ll L=1<<25; vector<unsigned char> tp(L,0); ll p=L/2,lo=p,hi=p; int st=0;
  struct Rec{ll cnt,first;}; unordered_map<string,Rec> cnt; vector<ll> ruleuse(rules.size(),0);
  ll n=0,travsteps=0,ncol=0,nlong=0; 
  bool incol=false; ll c0=0,cp0=0,clo=0,chi=0; int cs0=0; deque<unsigned char> before; int din=0; bool cend=false; bool toolong=false;
  ll nextrep=1000; vector<pair<ll,size_t>> growth;
  auto flush=[&](int dout){ if(!incol)return; incol=false; ncol++;
    if(toolong){nlong++; string key="LONG"; auto&c=cnt[key]; if(!c.cnt)c.first=c0; c.cnt++; return;}
    string key; key+= din==0?'.':(din>0?'>':'<'); key+=' '; if(cend)key+="END ";
    for(ll x=clo;x<=chi;x++){ if(x==cp0){key+='[';key+=char('A'+cs0);key+=']';} key+=char('0'+before[x-clo]); }
    key+=" -> ";
    if(p<clo){key+='[';key+=char('A'+st);key+=']';}
    for(ll x=clo;x<=chi;x++){ if(x==p){key+='[';key+=char('A'+st);key+=']';} key+=char('0'+tp[x]); }
    if(p>chi){key+='[';key+=char('A'+st);key+=']';}
    key+=' '; key+= dout==0?'.':(dout>0?'>':'<');
    auto&c=cnt[key]; if(!c.cnt)c.first=c0; c.cnt++; };
  bool halted=false;
  while(n<N){
    // try travel
    bool trav=false;
    for(int di=0;di<2&&!trav;di++){ int d=di?1:-1; unsigned bits=0; int found=-1;
      if(LONGEST){ for(int i=0;i<P;i++) bits|=(unsigned)tp[p+d*i]<<i; }
      for(int l0=1;l0<=P;l0++){ int len=LONGEST?P+1-l0:l0; int r; if(LONGEST){ r=tab[st][di][len][bits&((1u<<len)-1)]; } else { ll x=p+d*(len-1); bits|=(unsigned)tp[x]<<(len-1); r=tab[st][di][len][bits]; } if(r<0)continue;
        int need=max(K,(T+len-1)/len); bool ok=true; for(int i=len;i<need*len&&ok;i++) if(tp[p+d*i]!=tp[p+d*(i-len)])ok=false;
        if(ok){found=r;break;} }
      if(found>=0){ flush(d); trav=true; Rule&R=rules[found]; ll k=0;
        while(true){ bool ok=true; for(int i=0;i<R.len;i++) if(tp[p+d*i]!=((R.in>>i)&1)){ok=false;break;} if(!ok)break;
          for(int i=0;i<R.len;i++)tp[p+d*i]=(R.out>>i)&1; p+=d*R.len; k++; if(p<P*T+2||p>L-P*T-2){fprintf(stderr,"tape end\n");goto done;} }
        n+=k*R.steps; travsteps+=k*R.steps; ruleuse[found]+=k; if(p<lo)lo=p; if(p>hi)hi=p; din=d; }
    }
    if(trav){ if(n>=nextrep){growth.push_back({n,cnt.size()}); nextrep*=10;} continue;}
    if(!incol){incol=true;c0=n;cp0=p;clo=chi=p;cs0=st;before.clear();before.push_back(tp[p]);cend=(p<=lo||p>=hi);toolong=false;}
    {int r=tp[p]; if(H[st][r]){halted=true; break;}
     tp[p]=W[st][r]; int d=D[st][r]; st=S[st][r]; p+=d; n++;
     if(p<lo){lo=p;cend=true;} if(p>hi){hi=p;cend=true;}
     if(p<=lo||p>=hi)cend=true;
     if(!toolong){ if(p<clo){clo=p;before.push_front(tp[p]);} else if(p>chi){chi=p;before.push_back(tp[p]);} if(chi-clo>MAXW){toolong=true;before.clear();} }
     else { if(p<clo)clo=p; if(p>chi)chi=p; }
    }
    if(n>=nextrep){growth.push_back({n,cnt.size()}); nextrep*=10;}
  }
  done:
  if(halted){ printf("HALT at step %lld state %c\n",n,'A'+st); if(incol&&!toolong){ printf("halting collision started step %lld: %c ",c0,din>0?'>':'<'); for(ll x=clo;x<=chi;x++){ if(x==cp0){printf("[%c]",'A'+cs0);} putchar('0'+before[x-clo]);} printf("\n"); } }
  printf("# steps %lld travel %lld (%.4f) collisions %lld distinct %zu long %lld tape [%lld,%lld]\n",n,travsteps,(double)travsteps/n,ncol,cnt.size(),nlong,lo-L/2,hi-L/2);
  for(auto&g:growth)printf("# by step %lld: %zu kinds\n",g.first,g.second);
  for(size_t i=0;i<rules.size();i++) if(ruleuse[i]){Rule&R=rules[i]; printf("# rule %c %c ",'A'+R.s,R.d>0?'>':'<'); 
    string a,b; for(int j=0;j<R.len;j++){a+=char('0'+((R.in>>j)&1)); b+=char('0'+((R.out>>j)&1));} if(R.d<0){reverse(a.begin(),a.end());reverse(b.begin(),b.end());}
    printf("%s -> %s  (%d steps) used %lld\n",a.c_str(),b.c_str(),R.steps,ruleuse[i]);}
  vector<pair<ll,string>> v; for(auto&kv:cnt)v.push_back({-kv.second.cnt,kv.first}); sort(v.begin(),v.end());
  for(auto&x:v)printf("%lld\t%lld\t%s\n",-x.first,cnt[x.second].first,x.second.c_str());
}
