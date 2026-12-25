// Aimed search for words that halt: trains of fronts whose distances are in ratio 4, so that all reach the walls at the same time.
//
//   g++ -O2 -std=c++17 -o trains trains.cpp && ./trains WALLGAP WALLS SECONDS SEED BEAM RIGHT
//   for example ./trains 0 2 100 1 300 4        (found the halting train of STACK.md, "A train of fronts that halts")
//
// Word: s1 [g1] s2 [g2] ... sf [gf], then WALLS walls 14 that are WALLGAP copies apart, then RIGHT copies; a front s is 3, 1, 31 or 11, [g] is g
// copies of 1 3, and every trip arrives as a plain pass. Trains grow from the right: a new first front stands at about 4 times the distance of the
// one after it. The BEAM most dangerous trains are kept; danger is the smallest sum of two neighbouring even entries near the walls (2 2 gives 4).
// The word is followed for all trips with the list map of places.cpp. In a word on its own, put a run in front of the train and
// change the first front: a plain pass before `31` is the front `1` behind a run.
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <random>
#include <cmath>
#include <ctime>
#include <algorithm>
#include <set>
typedef std::string S; struct St{char k;int p,x;};
static void blk(S&o,int x,int&p){ if(x==1){p+=3;return;} if(x%2==0){o+=char(1+p);o.append(x/2-1,1);} else {o+=char(2+p);o.append((x-3)/2,1);} p=2;}
static bool step(St&s,int a,S&o){ switch(s.k){
 case'W': s.k='S'; s.x=a+1; return true;
 case'S': if(a==0){s.k='Z';return true;} blk(o,s.x,s.p); if(a==1){s.k='W';s.x=0;return true;} o+=char(1+s.p);o+=char(a-2);s={'K',0,0};return true;
 case'Z': if(a){blk(o,s.x+3,s.p);o+=char(a);s={'K',0,0};}else s.k='z';return true;
 case'z': if(a)return false; blk(o,s.x+1,s.p);o+=char(1+s.p);s={'K',0,0};return true; }
 o+=char(a);return true;}
static bool w2(const St&s){return s.k=='W'&&s.p==2;}
static bool ha; static int dng; 
static bool cell(S c,const S&P,S&R){ R.clear();size_t keep=0,n=P.size()/3;S o; for(size_t j=0;;j++){St s={'W',2,0};if(j<n)s={P[3*j],P[3*j+1],P[3*j+2]};o.clear();for(size_t i=0;i<c.size();i++){if(s.k=='K'){o.append(c,i,S::npos);break;}if(!step(s,c[i],o)){ha=true;return false;}}
  for(size_t i=0;i+1<o.size();i++)if(!(o[i]&1)&&!(o[i+1]&1))dng=std::min(dng,o[i]+o[i+1]);
  if(s.k!='K'){R+=s.k;R+=char(s.p);R+=char(s.x);if(!w2(s))keep=R.size();} if(j>=n&&w2(s)&&o==c)break; c.swap(o); if(j>200000)return false;} R.resize(keep);return true;}
// grow trains from the right: ./grow WALLGAP NWALLS SECONDS SEED BEAM RIGHT
struct T{std::string d;std::vector<int> g,p;double v;};
int main(int ac,char**av){int w=atoi(av[1]),NW=atoi(av[2]);double lim=atof(av[3]);std::mt19937 r(atoi(av[4]));size_t BW=atoi(av[5]);int RT=atoi(av[6]);const char*N[4]={"3","1","31","11"};double t0=clock();auto now=[&]{return (clock()-t0)/CLOCKS_PER_SEC;};S X={1,3},c;for(int k=0;k<NW;k++){c+=char(1);c+=char(4);for(int j=0;j<(k<NW-1?w:RT);j++)c+=X;}
 auto eval=[&](T&t){S P,R;ha=false;dng=99;bool ok=true;auto feed=[&](const S&z){if(ok){ok=cell(z,P,R);P=R;}};t.d="";for(size_t i=0;i<t.g.size();i++){S z;for(const char*q=N[t.p[i]];*q;q++)z+=char(*q-'0');feed(z);for(int j=0;j<t.g[i];j++)feed(X);t.d+=std::string(N[t.p[i]])+"["+std::to_string(t.g[i])+"]";}feed(c);t.v=ha?-10:dng;return ha;};
 std::vector<T> B{{"",{},{},99}};for(int f=1;f<=8&&now()<lim;f++){std::vector<T> C;std::set<std::string> seen;double start=now();double slot=(lim-start)/(f<5?8:2);long n=0;int hits=0;
  while(now()-start<slot){T t=B[r()%B.size()];int x=t.g.empty()?0:t.g[0];int g0=t.g.empty()?(int)(r()%4):std::max(0,4*x+(int)(r()%14)-4);t.g.insert(t.g.begin(),g0);t.p.insert(t.p.begin(),r()%4);if(r()%2){size_t i=r()%t.g.size();t.g[i]=std::max(0,t.g[i]+(int)(r()%5)-2);}if(r()%4==0)t.p[r()%t.p.size()]=r()%4;n++;if(eval(t)){if(hits++<2){printf("HALT walls %d gap %d right %d: %s\n",NW,w,RT,t.d.c_str());fflush(stdout);}}
   if(seen.insert(t.d).second){t.v+=(r()%100)*0.01;C.push_back(t);} if(C.size()>6*BW){std::nth_element(C.begin(),C.begin()+BW,C.end(),[](const T&a,const T&b){return a.v<b.v;});C.resize(BW);} }
  if(C.empty())break; std::sort(C.begin(),C.end(),[](const T&a,const T&b){return a.v<b.v;});if(C.size()>BW)C.resize(BW);printf("  walls %d gap %d: %d fronts, %ld tried, best danger %.0f %s, halts %d\n",NW,w,f,n,std::floor(C[0].v),C[0].d.c_str(),hits);fflush(stdout);B=C;} }
