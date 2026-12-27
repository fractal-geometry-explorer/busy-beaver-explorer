#pragma once
#include <bits/stdc++.h>
using namespace std;
int N=3,CAP=4,RM=4,RC=2,OC=1,ZC=6,TB=2,TC=4,RS=3;
struct S{int st,oc,cur,gap;vector<array<int,3>>v;vector<int>tl;int rl;bool operator<(const S&o)const{return tie(st,oc,cur,gap,v,tl,rl)<tie(o.st,o.oc,o.cur,o.gap,o.v,o.tl,o.rl);}};
// cur>0: in a run of class cur (its gap = gap); cur==0: in a gap of length gap
int inc1(int r){r++;if(r>=CAP+RM)r-=RM;return r;}
S step(S s,int b){
 if(!s.st){if(!b)return s;s.st=1;s.rl=0;s.oc=0;s.cur=1;s.gap=0;return s;}
 if(b){ if(s.cur){ if(s.cur==1){s.oc=min(s.oc+1,OC); if(s.rl>=8&&s.rl%8==0)s.rl++;} s.cur=inc1(s.cur);} else s.cur=1; }
 else if(s.cur){ int c=s.cur; if((int)s.tl.size()<TB) s.tl.push_back(s.gap*8+min(c,TC)); if(!s.v.empty()&&s.v.back()[0]==s.gap&&s.v.back()[1]==c) s.v.back()[2]=min(s.v.back()[2]+1,c==1?RS:RC); else s.v.push_back({s.gap,c,1});
   while((int)s.v.size()>N)s.v.erase(s.v.begin()); s.cur=0;s.gap=1; }
 else { if(s.gap<ZC){s.gap++; if(s.gap==3){s.rl=min(s.rl/8+1,2)*8;} } }
 return s;}
