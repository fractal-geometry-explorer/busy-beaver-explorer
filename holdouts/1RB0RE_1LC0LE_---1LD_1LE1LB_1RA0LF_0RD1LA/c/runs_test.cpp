#include "runs.h"
typedef vector<ll> W; 
int slow(W&X,ll lim){ W p=X; for(int a:{5,4,6,0,0,0})p.push_back(a); W l={1}; char q='E'; auto add=[](W&x,ll k){if(x.empty())x.push_back(0);x.back()+=k;}; auto pp=[](W&x){ll a=x.empty()?0:x.back(); if(x.size())x.pop_back(); return a;}; auto z=[&](int n){while(n--)p.push_back(0);};
  for(ll i=0;i<lim;i++){
    if(q=='A'){ll a=pp(p); if(a){add(l,a-1);l.push_back(1);} else {ll b=pp(p); if(!b){add(l,1);add(p,1);q='C';} else {add(l,1);p.push_back(b-1);p.push_back(0);q='E';}}}
    else {ll m=pp(l); if(q=='C'){ if(m==0)return 1; if(m==1){add(p,2);q='E';} else if(m==2)add(p,3); else if(m==3){add(l,2);add(p,1);z(1);q='E';} else if(m==4){add(l,1);add(p,2);p.push_back(1);q='A';} else if(m==5){add(l,1);add(p,2);z(3);q='E';} else if(m==6){add(l,1);add(p,1);z(5);q='E';} else {l.push_back(m-6);add(p,1);p.push_back(4);}}
      else {if(m==0){add(l,1);q='A';} else if(m==1){add(l,1);add(p,1);q='A';} else if(m==2){add(l,1);z(2);} else {l.push_back(m-2);p.push_back(1);q='A';}}}
    size_t n=p.size(); if(q=='E'&&l.size()==1&&l[0]==1&&n>=6&&!p[n-1]&&!p[n-2]&&!p[n-3]&&p[n-4]==6&&p[n-5]==4&&p[n-6]==5){p.resize(n-6);X=p;while(X.size()&&!X[0])X.erase(X.begin());return 0;} }
  return 2;}
int main(){ mt19937_64 g(1); ll ok=0,bad=0,ha=0; for(int t=0;t<200000;t++){ W x; int n=1+g()%9; for(int i=0;i<n;i++){ int r=g()%10; if(r<3)x.push_back(4+g()%3); else if(r<5){int k=g()%9;int v=5+g()%2;while(k--)x.push_back(v);} else if(r<8){x.push_back(0);x.push_back(0);} else x.push_back(g()%40);} while(x.size()&&!x[0])x.erase(x.begin()); if(x.empty())continue; V y; for(ll v:x)pu(y,0,v); 
   for(int w=0;w<6;w++){ int a=slow(x,1000000); M m; m.start(y); int b=m.visit(1000000); y=m.p; if(a!=b){bad++;break;} if(a==1){ok++;ha++;break;} V z; for(ll v:x)pu(z,0,v); if(sh(z)!=sh(y)){ if(bad<3)printf("%s\n%s\n",sh(z).c_str(),sh(y).c_str()); bad++;break;} ok++; } } printf("ok %lld (halts %lld) bad %lld\n",ok,ha,bad); }
