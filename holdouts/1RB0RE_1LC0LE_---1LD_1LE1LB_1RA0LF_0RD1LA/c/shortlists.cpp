// Random short lists behind the prefix, over a given alphabet (-1 is the pair 0 0): how often does a halt follow within VISITS visits?
// usage: g++ -O2 -o /tmp/shortlists shortlists.cpp && LAST=1 /tmp/shortlists SEED COUNT MAXLEN VISITS NUMBERS...
//        (1 1000000 10 6 -1 4 5 6 10 15: 15 s).  LAST prints the list at the last visit before each halt;
//        FRONT=N KW=K puts a phase start with a number >= N and K words or more in front.
#include <bits/stdc++.h>
using namespace std; typedef vector<long> V;
int visit(V&X,long lim,set<string>*bg){ // X reversed: back = first
  V p=X; for(int a:{5,4,6,0,0,0})p.push_back(a); V l={1}; char q='E'; auto add=[](V&x,long k){if(x.empty())x.push_back(0);x.back()+=k;}; auto pp=[](V&x){long a=x.empty()?0:x.back(); if(x.size())x.pop_back(); return a;}; auto z=[&](int n){while(n--)p.push_back(0);};
  for(long i=0;i<lim;i++){
    if(q=='A'){long a=pp(p); if(a){add(l,a-1);l.push_back(1);} else {long b=pp(p); if(!b){add(l,1);add(p,1);q='C';} else {add(l,1);p.push_back(b-1);p.push_back(0);q='E';}}}
    else {long m=pp(l); if(q=='C'){ if(m==0)return 1; if(m==1){add(p,2);q='E';} else if(m==2)add(p,3); else if(m==3){add(l,2);add(p,1);z(1);q='E';} else if(m==4){add(l,1);add(p,2);p.push_back(1);q='A';} else if(m==5){add(l,1);add(p,2);z(3);q='E';} else if(m==6){add(l,1);add(p,1);z(5);q='E';} else {l.push_back(m-6);add(p,1);p.push_back(4);}}
      else {if(m==0){add(l,1);q='A';} else if(m==1){add(l,1);add(p,1);q='A';} else if(m==2){add(l,1);z(2);} else {l.push_back(m-2);p.push_back(1);q='A';}}}
    size_t n=p.size(); if(q=='E'&&l.size()==1&&l[0]==1&&n>=6&&!p[n-1]&&!p[n-2]&&!p[n-3]&&p[n-4]==6&&p[n-5]==4&&p[n-6]==5){p.resize(n-6);X=p;return 0;} }
  return 2;}
int main(int c,char**a){ mt19937_64 g(atol(a[1])); long N=atol(a[2]); int L=atoi(a[3]),W=atoi(a[4]); V al; for(int i=5;i<c;i++)al.push_back(atol(a[i])); long h[3]={0,0,0}; map<int,long> at; int sh=0; vector<pair<int,string>> ex; set<long> vals;
  for(long i=0;i<N;i++){ int n=1+g()%L; V x; for(int j=0;j<n;j++){long v=al[g()%al.size()]; if(v<0){x.push_back(0);x.push_back(0);}else x.push_back(v);} if(getenv("FRONT")){ long NN=atol(getenv("FRONT")); int KK=atoi(getenv("KW")); V y; int f=g()%7; if(f){ for(int k=0;k<KK+(int)(g()%3);k++)y.push_back(6); y.push_back(4); if(f>3)y.push_back(4); for(int k=0;k<(f-1)%3;k++)y.push_back(6);} y.push_back(0);y.push_back(0);y.push_back(NN+g()%24); y.insert(y.end(),x.begin(),x.end()); x=y;}
 if(getenv("TAIL")){for(int k=0;k<30;k++)x.push_back(6); for(long v:{0l,0l,200+(long)(g()%60)})x.push_back(v); for(int k=0;k<60;k++)x.push_back(6); for(long v:{0l,0l,300+(long)(g()%60)})x.push_back(v);} V X(x.rbegin(),x.rend()); int r=0,w=0; V Z; for(;w<W;w++){Z=X; r=visit(X,200000,0); if(r)break; for(long v:X)if(v<18)vals.insert(v);} h[r]++; if(r==1){at[w]++; if(getenv("LAST")&&ex.size()<400){V Y(Z.rbegin(),Z.rend()); string s; for(long v:Y)s+=to_string(v)+" "; printf("   last: %s\n",s.c_str());} string s; for(long v:x)s+=to_string(v)+" "; ex.push_back({(int)x.size()*100+w,s});} }
  printf("home %ld halt %ld long %ld | visit of the halt:",h[0],h[1],h[2]); for(auto&k:at)if(k.first<12)printf(" %d:%ld",k.first,k.second); puts(""); sort(ex.begin(),ex.end()); for(size_t i=0;i<ex.size()&&i<6;i++)printf("   visit %d: %s\n",ex[i].first%100,ex[i].second.c_str()); printf("   small values:"); for(long v:vals)printf(" %ld",v); puts(""); }
