// the rules on lists of runs: item (k,c), k=0 a number c, k=5/6 a row of c fives/sixes.  back() = next to the head
#include <bits/stdc++.h>
using namespace std; typedef long long ll; struct It{int k; ll c;}; typedef vector<It> V;
static inline void pu(V&x,int k,ll c){ if(!k){ if(c==5||c==6){k=c;c=1;} } if(k){ if(c<=0)return; if(x.size()&&x.back().k==k){x.back().c+=c;return;} } x.push_back({k,c}); }
static inline ll pp(V&x){ if(x.empty())return 0; It&a=x.back(); if(!a.k){ll c=a.c;x.pop_back();return c;} ll k=a.k; if(--a.c==0)x.pop_back(); return k; }
static inline void bu(V&x,ll k){ ll a=pp(x); pu(x,0,a+k); }
static inline bool Z(const V&p,int i){ int n=p.size(); return n-1-i>=0&&!p[n-1-i].k&&p[n-1-i].c==0; }
struct M{ V l,p; char q; ll st=0;
 bool step(){ st++; int L=l.size(),P=p.size();
  if(q=='A'){
    if(L>2&&!l[L-1].k&&l[L-1].c==1&&l[L-2].k==6&&l[L-2].c==1&&l[L-3].k==5&&l[L-3].c>1&&P&&p[P-1].k==6){
      int i=0; while(i<P&&(p[P-1-i].k==6||(!p[P-1-i].k&&p[P-1-i].c==4)))i++;
      if(i+2<P&&Z(p,i)&&Z(p,i+1)&&!Z(p,i+2)){ ll m=l[L-3].c/2,u=0; int h=P-1-i;
        if(i==1){u=m; p[P-1].c+=u;} else if(p[P-i].k==6){ u=min(m,p[P-i].c); }
        if(u){ // the number behind 0 0
          V f(p.begin()+h-1,p.end()); p.resize(h-1); bu(p,5*u); 
          int s=0; // f: 0 0 block ... front
          p.push_back({0,0});p.push_back({0,0}); s=2; if(i>1){ if(f[2].c>u)p.push_back({6,f[2].c-u}); s=3; }
          for(;s<(int)f.size();s++)pu(p,f[s].k,f[s].c); if(i>1)pu(p,6,2*u);
          l[L-3].c-=2*u; if(!l[L-3].c){ It b=l[L-2],t=l[L-1]; l.resize(L-3); pu(l,b.k,b.c); l.push_back(t);} return true; } } }
    if(P&&!(Z(p,0))&&L&&!l[L-1].k&&l[L-1].c==1){ It a=p.back(); p.pop_back(); It t=l.back(); l.pop_back(); pu(l,a.k,a.c); l.push_back(t); return true; }
    ll a=pp(p); if(a){bu(l,a-1);l.push_back({0,1});return true;} ll b=pp(p); if(!b){bu(l,1);bu(p,1);q='C';return true;} bu(l,1);pu(p,0,b-1);p.push_back({0,0});q='E';return true; }
  if(q=='C'){
    if(L>1&&l[L-1].k==6&&l[L-2].k==5&&l[L-2].c>1){ ll m=l[L-2].c/2; bu(p,5*m); ll w=l[L-1].c; l.pop_back(); l.back().c-=2*m; if(!l.back().c)l.pop_back(); pu(l,6,w+m); return true; }
    if(L>1&&l[L-1].k==6){ ll w=l[L-1].c; It n=l[L-2]; ll v=n.k?n.k:n.c; if(v>=2){ l.pop_back(); pp(l); pu(l,0,v-1); bu(p,1); p.push_back({0,0});p.push_back({0,0}); pu(p,6,w-1); pu(p,0,4); return true; } }
    if(L>2&&l[L-1].k==5&&l[L-1].c==1&&l[L-2].k==6&&P&&!p[P-1].k&&p[P-1].c==4){ ll w=l[L-2].c; It n=l[L-3]; ll v=n.k?n.k:n.c; if(v>=2){ l.pop_back();l.pop_back(); pp(l); pu(l,0,v-1); p.pop_back(); pu(p,6,w+1); pu(p,0,4); return true; } }
    ll m=pp(l); if(m==0)return false; if(m>=7){ ll r=(m-1)%6+1,n=(m-r)/6; pu(l,0,r); bu(p,1); pu(p,5,n-1); pu(p,0,4); return true; }
    if(m==1){bu(p,2);q='E';} else if(m==2)bu(p,3); else if(m==3){bu(l,2);bu(p,1);p.push_back({0,0});q='E';} else if(m==4){bu(l,1);bu(p,2);p.push_back({0,1});q='A';}
    else { bu(l,1); bu(p,m==5?2:1); for(int i=0;i<(m==5?3:5);i++)p.push_back({0,0}); q='E'; } return true; }
  ll m=pp(l); if(m==0){bu(l,1);q='A';} else if(m==1){bu(l,1);bu(p,1);q='A';} else if(m==2){bu(l,1);p.push_back({0,0});p.push_back({0,0});} else {pu(l,0,m-2);p.push_back({0,1});q='A';} return true; }
 void start(const V&x){ p=x; if(p.size()||1){ pu(p,5,1);pu(p,0,4);pu(p,6,1); for(int i=0;i<3;i++)p.push_back({0,0}); } l={{0,1}}; q='E'; }
 bool home(){ int n=p.size(); return q=='E'&&l.size()==1&&!l[0].k&&l[0].c==1&&n>=6&&Z(p,0)&&Z(p,1)&&Z(p,2)&&p[n-4].k==6&&p[n-4].c==1&&!p[n-5].k&&p[n-5].c==4&&p[n-6].k==5; }
 int visit(ll lim){ for(;st<lim;){ if(!step())return 1; if(home()){ int n=p.size(); It f=p[n-6]; p.resize(n-6); if(f.c>1)p.push_back({5,f.c-1}); while(p.size()&&!p[0].k&&!p[0].c)p.erase(p.begin()); return 0; } } return 2; } };
static string sh(const V&x){ string s; for(int i=x.size()-1;i>=0;i--){ if(!x[i].k&&!x[i].c&&i&&!x[i-1].k&&!x[i-1].c){s+="| ";i--;} else s+=to_string(x[i].k?x[i].k:x[i].c)+(x[i].k&&x[i].c>1?"^"+to_string(x[i].c):"")+" "; } return s; }
