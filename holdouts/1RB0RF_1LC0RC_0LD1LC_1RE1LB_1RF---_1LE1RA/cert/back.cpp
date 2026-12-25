#define NOMAIN
#include "reg.hpp"
// F_i: words (with wall) that come back to the top set (N wall blocks or more) within i accelerated steps
int main(int c,char**v){int N=atoi(v[1]),I=atoi(v[2]);now();
 auto step=[&](const Dfa&F){ // pre-image of F
  int n=F.size();auto d=[&](int q,int b){return q<0?-1:F.t[q][b?0:1];};auto run=[&](int q,const char*s){for(;*s;s++)q=d(q,*s=='1');return q;};
  Nfa M;unordered_map<long long,int> id;vector<array<int,3>> todo;auto node=[&](int k,int q,int x){long long K=((long long)k<<40)|((long long)(q+1)<<8)|x;auto it=id.find(K);if(it!=id.end())return it->second;int u=M.add();id[K]=u;todo.push_back({k,q,x});return u;};
  int acc=M.add();M.acc[acc]=1;
  // kinds: 1 crossing x=mode|last<<1 ; 2 untouched x=1 if a drain may start ; 3 after 1 0 of the hit (odd run so far) ; 4 one more 0 ; 5 tail x=mode|(odd run)<<1|(kind 0 empty,1 "1",2 other)<<2|last<<4 ; 6 drain ones; 7 drain zeros odd; 8 even ; 9 after first 1; 10 accept
  M.st={node(1,run(0,"11"),1|2),node(2,0,1)};
  for(size_t i=0;i<todo.size();i++){auto [k,q,x]=todo[i];int u=i+1;if(q<0)continue;auto e=[&](int a,int w){M.e[u].push_back({a?0:1,w});};
   if(k==1){int b=x&1;for(int a=0;a<2;a++){int b2=b^a;int r=d(q,b2);if(r>=0)e(a,node(1,r,b2|(a<<1)));}if(!(x>>1&1)){int r=d(q,b);if(r>=0&&F.a[r])M.e[u].push_back({-1,acc});}}
   else if(k==2){for(int a=0;a<2;a++){int r=d(q,a);if(r>=0)e(a,node(2,r,a?0:1));}
     // hit: 1 0 -> 000
     {int h=run(q,"000");if(h>=0){int w=M.add();todo.push_back({99,0,0});M.e[u].push_back({0,w});M.e[w].push_back({1,node(3,h,0)});}}
     if(x){int h=run(q,"00");if(h>=0)e(1,node(6,h,0));}}
   else if(k==3){int r=d(q,0);if(r>=0)e(0,node(4,r,0));e(1,node(5,q,0|0|0|(1<<4)));}
   else if(k==4){int r=d(q,0);if(r>=0)e(0,node(3,r,0));}
   else if(k==5){int b=x&1,od=x>>1&1,ty=x>>2&3,la=x>>4&1;for(int a=0;a<2;a++){if(a&&od)continue;int b2=b^a;int r=d(q,b2);if(r<0)continue;int t2=ty==0&&a?1:2;e(a,node(5,r,b2|((a?0:!od)<<1)|(t2<<2)|(a<<4)));}
     if(la&&!od&&ty!=1){int r=d(q,b);if(r>=0&&F.a[r])M.e[u].push_back({-1,acc});}}
   else if(k==6){int h=run(q,"00");if(h>=0)e(1,node(6,h,0));int r=d(q,0);if(r>=0)e(0,node(7,r,0));}
   else if(k==7){int r=d(q,0);if(r>=0)e(0,node(8,r,0));r=d(q,1);if(r>=0)e(1,node(9,r,0));}
   else if(k==8){int r=d(q,0);if(r>=0)e(0,node(7,r,0));}
   else if(k==9){int r=d(q,1);if(r>=0&&F.a[r])e(1,acc);}
  }
  return det(M);};
 // top: N blocks then anything that ends with 0 or 11
 Dfa ALL;ALL.t={{1,0},{1,0}};ALL.a={1,0};Dfa EV;EV.t={{1,0},{2,0},{2,0}};EV.a={0,0,1};Dfa T=uni(ALL,EV);Nfa M;int s=M.add();M.st={s};int at=s;for(int i=0;i<N;i++){int e=M.add();M.path(at,"11s",e);at=e;}int o=M.e.size();for(int i=0;i<T.size();i++)M.add();for(int i=0;i<T.size();i++){M.acc[o+i]=T.a[i];for(int k=0;k<2;k++)if(T.t[i][k]>=0)M.e[o+i].push_back({k,o+T.t[i][k]});}M.e[at].push_back({-1,o});
 Dfa Top=det(M);Dfa F=Top;printf("top %d\n",F.size());
 for(int i=1;i<=I;i++){Dfa G=step(F);bool done=subset(Top,G);Dfa H=uni(F,G);bool fix=subset(H,F);printf("%d: pre %d F %d %s %s %.1f",i,G.size(),H.size(),done?"DONE":"",fix?"FIXED":"",now());
  // level languages
  int q=0;printf(" lv");for(int k=0;k<N&&q>=0;k++){Dfa A;if(F.t.size()){Nfa Z;for(int a=0;a<H.size();a++){Z.add();Z.acc[a]=H.a[a];for(int b=0;b<2;b++)if(H.t[a][b]>=0)Z.e[a].push_back({b,H.t[a][b]});}int r=0;for(int z=0;z<3*k;z++)r=r<0?-1:H.t[r][z%3==2];if(r>=0){Z.st={r};A=det(Z);}}printf(" %d:%d",k-N,A.size());}
  puts("");fflush(stdout);F=H;if(i==(c>3?atoi(v[3]):-1)){int r=0;for(int k=0;k<N&&r>=0;k++){Nfa Z;for(int a=0;a<H.size();a++){Z.add();Z.acc[a]=H.a[a];for(int b=0;b<2;b++)if(H.t[a][b]>=0)Z.e[a].push_back({b,H.t[a][b]});}Z.st={r};Dfa A=det(Z);A=filt(A,0,[](int f,char a){if(f==0)return a=='1'?1:4;if(f==1)return a=='1'?2:4;if(f==2)return a=='s'?-1:4;return f;},[](int f){return true;});save(ones(A),string("sd_")+v[3]+"_O"+to_string(k-N));save(evs(A),string("sd_")+v[3]+"_E"+to_string(k-N));for(int z:{0,0,1})r=r<0?-1:H.t[r][z];}return 0;}
  if(done){save(F,"Fback");return 0;}if(fix)return 1;}}
