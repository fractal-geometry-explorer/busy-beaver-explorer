// level_closure KN CAP RM SCAP ZC PQ U1 U2 U3 [OUT.dfa]: FAR closure with the automaton of level_dfa.h
// right DFA over blocks: list of (gap,class,count) with equal neighbours merged; last N entries kept, plus tail class: danger / opaque count
#include "../../../tools/far/farclosure.h"
using namespace std; typedef long long ll;
#include "level_dfa.h"
int main(int c,char**v){ string M="1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA";
 int*P[]={&KN,&CAP,&RM,&SCAP,&ZC,&PQ,&U1,&U2,&U3}; for(int i=1;i<c&&i<=9;i++)*P[i-1]=atoi(v[i]);
 map<S,int>id;vector<S>st;vector<array<int,2>>dt; auto get=[&](S s){auto it=id.find(s);if(it!=id.end())return it->second;int y=st.size();id[s]=y;st.push_back(s);dt.push_back({-1,-1});return y;};
 get(S0); ll cnt=1; auto dl=[&](ll r,int b)->ll{if(dt[r][b]<0){int y=get(step(st[r],b));dt[r][b]=y;}cnt=st.size();return dt[r][b];};
 FarTM tm=far_parse(M,0); FarResult R=far_closure(tm,dl,400000000LL,4000000,&cnt);
 printf("%s dfa=%zu events=%lld\n",R.status==0?"CLOSED":R.status==1?"halt":"limit",st.size(),R.events);
 if(R.status==0&&c>10){FILE*f=fopen(v[10],"w");fprintf(f,"%zu\n",st.size());for(size_t i=0;i<st.size();i++)fprintf(f,"%d %d\n",dt[i][0],dt[i][1]);fclose(f);} }
