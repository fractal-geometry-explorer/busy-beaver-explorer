// right side parsed from the blank end into levels (README step 11); used by level_closure.cpp
#pragma once
#include <bits/stdc++.h>
using namespace std;
int KN=1,CAP=6,RM=1,SCAP=2,ZC=4,PQ=1,U1=0,U2=0,U3=0;
// op: status of the nearest level with a run >=2 (0 none, 1 ok, 2 nearest such run is a non-final 2); z: something outside the grammar was seen
// ns: nearest run >=2 among the runs dropped from the window (0 none,1 final 2,2 non-final 2,3 larger); pq: 0, 1 = "2" seen, 2 = "0 .. 2" seen
struct S{int st,op,cur,gap,sc,z,ns,pq,cnt,fg;vector<array<int,2>>v;vector<int>tl;bool operator<(const S&o)const{return tie(st,op,cur,gap,sc,z,ns,pq,cnt,fg,v,tl)<tie(o.st,o.op,o.cur,o.gap,o.sc,o.z,o.ns,o.pq,o.cnt,o.fg,o.v,o.tl);}};
#define S0 S{0,0,0,0,0,0,0,0,0,0,{},{}}
int inc1(int r){r++;if(r>=CAP+RM)r-=RM;return r;}
int nst(int ns,int c,bool last,int g){ return c<2?(g>=3?4:ns):c==2?(last?1:g>=3?5:2):3; }
S step(S s,int b){
 if(!s.st){if(!b)return s;s.st=1;s.cur=1;s.gap=0;return s;}
 if(b){ s.cur=s.cur?inc1(s.cur):1; return s; }
 if(!s.cur){ s.gap=min(s.gap+1,ZC); return s; }
 int c=s.cur,g=s.gap; s.cur=0; s.gap=1; if((int)s.tl.size()<2*U2){s.tl.push_back(g);s.tl.push_back(c);}
 bool empty=s.v.empty()&&!s.cnt;
 if(c==1&&empty&&g<=1){ s.sc=min(s.sc+1,SCAP); return s; }
 if(c==1&&g==1&&!s.v.empty()&&s.v.back()[1]==1){ // two singles: the level is complete
   int ns=s.ns; for(size_t i=0;i+1<s.v.size();i++) ns=nst(ns,s.v[i][1],i==0&&!s.cnt&&s.v[i][0]<2,s.v[i][0]); if(s.v.size()==1&&0){} 
   // a double zero in front of the singles does not count as a run for "last"
   if(s.v.back()[0]>=3)ns=4; if(ns)s.op=ns==1||ns==3?1:ns;  s.v.clear(); s.cnt=0;s.fg=0;s.ns=0;s.pq=0;s.sc=2; return s; }
 if(empty&&s.sc<2)s.z=2; if(empty&&U3)s.fg=g;
 if(PQ){ // read from the far end: 2, then 0, then 1 with only runs that are 3 mod 4 (or any) between
   if((g==2&&s.pq==1)||(g>=3&&empty))s.pq=2; else if(g==2&&empty&&U1)s.pq=max(s.pq,1); if(c==2)s.pq=max(s.pq,1); else if(c==1&&s.pq==2)s.z=max(s.z,1); }
 s.v.push_back({g,c});
 if((int)s.v.size()>KN){ s.ns=nst(s.ns,s.v[0][1],!s.cnt&&s.v[0][0]<2,s.v[0][0]); s.cnt=1; s.v.erase(s.v.begin()); }
 return s;}
