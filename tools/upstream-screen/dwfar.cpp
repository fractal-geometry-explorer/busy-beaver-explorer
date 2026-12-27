// dwfar: FAR DFA = (delayed nearest D bits exact) x (pending run of ones, cap C) x (window of last W closed or-tokens).
// Generalises upstream SOC93.v (PR 156), whose gap class is replaced here by a plain token window.
// usage: dwfar MACHINE MIRROR D C W [maxEvents] [maxDfa]
#include "../far/farclosure.h"
using namespace std; typedef long long ll;
FarTM parse(string m,int mir){ FarTM t; t.ns=6; for(int q=0;q<6;q++)for(int b=0;b<2;b++){ string x=m.substr(q*7+b*3,3);
  if(x[2]=='-'){t.n[q][b]=-1;t.w[q][b]=0;t.d[q][b]=1;} else {t.w[q][b]=x[0]-'0'; t.d[q][b]=(x[1]=='R'?1:-1)*(mir?-1:1); t.n[q][b]=x[2]-'A';}} return t;}
int main(int c,char**v){
  string M=v[1]; int mir=atoi(v[2]), D=atoi(v[3]), C=atoi(v[4]), W=atoi(v[5]);
  ll maxE=c>6?atoll(v[6]):30000000, maxD=c>7?atoll(v[7]):2000000;
  FarTM tm=parse(M,mir);
  // state: started(bool), bits (D), n (0..C), window vector<int>
  struct S{int st; int bits; int n; vector<int> w; bool operator<(const S&o)const{return tie(st,bits,n,w)<tie(o.st,o.bits,o.n,o.w);}};
  map<S,ll> id; vector<S> raw; auto gid=[&](const S&x){auto it=id.find(x); if(it!=id.end())return it->second; ll k=raw.size(); id[x]=k; raw.push_back(x); return k;};
  gid(S{0,0,0,{}});
  int mask=(1<<D)-1;
  auto delta=[&](ll r,ll b)->ll{ S x=raw[r];
    if(!x.st && b==0) return 0;
    S y=x; y.st=1;
    if(D>0){ int out=(x.bits>>(D-1))&1; bool active = x.st; // bit leaving the delay window
      y.bits=((x.bits<<1)|b)&mask;
      // a bit only leaves once D bits have been read; before that bits are leading zeros (far blank) -> ignore
      if(active){ if(out){ y.n=min(C,x.n+1);} else { if(!(x.n==0 && x.w.empty() && !y.st)) { y.w.push_back(x.n); if((int)y.w.size()>W) y.w.erase(y.w.begin()); y.n=0; } } }
    } else { if(b){y.n=min(C,x.n+1);} else { y.w.push_back(x.n); if((int)y.w.size()>W) y.w.erase(y.w.begin()); y.n=0; } }
    return gid(y); };
  ll cnt=0; auto Dl=[&](ll r,ll b){ ll z=delta(r,b); cnt=raw.size(); return z;};
  FarResult R=far_closure(tm,Dl,maxE,maxD,&cnt);
  printf("%s mir=%d D=%d C=%d W=%d status=%d events=%lld dfa=%zu\n",M.c_str(),mir,D,C,W,R.status,R.events,raw.size());
  return R.status;
}
