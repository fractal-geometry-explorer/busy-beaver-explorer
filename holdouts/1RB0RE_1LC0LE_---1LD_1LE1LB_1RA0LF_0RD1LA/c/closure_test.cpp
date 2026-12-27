// The moves and case splits of closure.cpp against the fourteen rules one by one, on random lists with random values of the variables.
// usage: g++ -O2 -o /tmp/ct closure_test.cpp && /tmp/ct 60000       (6 s)
#define main closure_main
#include "closure.cpp"
#undef main
typedef vector<long> W;
static long val(const It&a,const long*v){ long s=a.c; for(int i=0;i<NV;i++)s+=a.t[i]*v[i]; return s; }
static W flat(const V&l,const long*v){ W o; for(auto&a:l){ long n=val(a,v); if(a.k)while(n-->0)o.push_back(a.k); else o.push_back(n); } return o; }
static int plain(W&x){ W p=x,l={1}; for(int a:{5,4,6,0,0,0})p.push_back(a); char q='E'; auto add=[](W&x,long k){if(x.empty())x.push_back(0);x.back()+=k;}; auto pp=[](W&x){long a=x.empty()?0:x.back(); if(x.size())x.pop_back(); return a;}; auto z=[&](int n){while(n--)p.push_back(0);};
  for(;;){ if(q=='A'){ long a=pp(p); if(a){add(l,a-1);l.push_back(1);} else { long b=pp(p); if(!b){add(l,1);add(p,1);q='C';} else {add(l,1);p.push_back(b-1);p.push_back(0);q='E';} } }
    else { long m=pp(l); if(q=='C')switch(m){ case 0:return 1; case 1:add(p,2);q='E';break; case 2:add(p,3);break; case 3:add(l,2);add(p,1);z(1);q='E';break; case 4:add(l,1);add(p,2);p.push_back(1);q='A';break; case 5:add(l,1);add(p,2);z(3);q='E';break; case 6:add(l,1);add(p,1);z(5);q='E';break; default:l.push_back(m-6);add(p,1);p.push_back(4); }
      else switch(m){ case 0:add(l,1);q='A';break; case 1:add(l,1);add(p,1);q='A';break; case 2:add(l,1);z(2);break; default:l.push_back(m-2);p.push_back(1);q='A'; } }
    size_t n=p.size(); if(q=='E'&&l.size()==1&&l[0]==1&&n>=6&&!p[n-1]&&!p[n-2]&&!p[n-3]&&p[n-4]==6&&p[n-5]==4&&p[n-6]==5){ p.resize(n-6); x=p; return 0; } } }
static W strip(W x){ size_t i=0; while(i<x.size()&&!x[i])i++; return W(x.begin()+i,x.end()); }
int main(int c,char**a){ mt19937 g(1); long good=0,bad=0,halts=0,splits=0,mac=0; for(long t=atol(a[1]);t--;){ long v[NV]={0}; int nv=0; V p; int n=1+g()%13;
    for(int i=0;i<n;i++){ int r=g()%15; if(r<8&&nv<8){ v[nv]=g()%(g()%2?3:60); It x=r<3?mk(6,1+g()%2):r<5?mk(5,1+g()%2):mk(0,(int[]){18,19,25,7}[g()%4]); x.t[nv++]=1+g()%2; pu(p,x); } else if(r<11){ p.push_back(mk(0,0)); if(g()%3)p.push_back(mk(0,0)); } else p.push_back(mk(0,4)); }
    W x=flat(p,v); St s; s.p=p; int e=-1; bool m=false; W mx;
    auto answer=[&](Split q){ splits++; auto br=[&](int x,vector<pair<int,I>> t,I c){ sub(s.l,x,t,c); sub(s.p,x,t,c); };
      if(q.kind==0){ if(v[q.x]==0)br(q.x,{},0); else {br(q.x,{{q.x,1}},1);v[q.x]--;} } else if(q.kind==1){ int r=v[q.x]%q.y; br(q.x,{{q.x,q.y}},r); v[q.x]/=q.y; }
      else if(v[q.y]>=v[q.x]){ br(q.y,{{q.x,1},{q.y,1}},0); v[q.y]-=v[q.x]; } else { br(q.x,{{q.x,1},{q.y,1}},1); v[q.x]-=v[q.y]+1; } };
    // all drain or build visits at once: the plain rules must come past the same list
    for(;;){ V o=s.p; try{ m=macro(s.p); break; }catch(Split q){ s.p=o; answer(q);} }
    if(m){ mac++; mx=strip(flat(s.p,v)); W y=x; int k=0; for(;k<2000&&strip(y)!=mx;k++)if(plain(y))break; if(strip(y)==mx)good++; else bad++; x=flat(s.p,v); }
    start(s); while(e<0){ St o=s; try{ step(s,true); if(home(s))e=0; }catch(Split q){ s=o; answer(q); }catch(Halt){ e=1; } }
    W y=x; int f=plain(y); halts+=f; if(e==f&&(f||strip(y)==strip(flat(s.p,v))))good++; else bad++; }
  printf("agree %ld, disagree %ld (halts %ld, case splits %ld, drain or build %ld)\n",good,bad,halts,splits,mac); }
