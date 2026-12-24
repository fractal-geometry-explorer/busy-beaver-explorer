// right_closure N CAP RM RC OC ZC TB TC RS [OUT.dfa]: FAR closure with the right side abstracted by right_dfa.h
// right DFA over blocks: list of (gap,class,count) with equal neighbours merged; last N entries kept, plus tail class: danger / opaque count
#include "../../../tools/far/farclosure.h"
using namespace std; typedef long long ll;
#include "right_dfa.h"
int main(int c,char**v){ string M="1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA";
 int*P[]={&N,&CAP,&RM,&RC,&OC,&ZC,&TB,&TC,&RS}; for(int i=1;i<c&&i<=9;i++)*P[i-1]=atoi(v[i]);
 map<S,int>id;vector<S>st;vector<array<int,2>>dt; auto get=[&](S s){auto it=id.find(s);if(it!=id.end())return it->second;int y=st.size();id[s]=y;st.push_back(s);dt.push_back({-1,-1});return y;};
 get(S{0,0,0,0,{},{},0}); ll cnt=1; auto dl=[&](ll r,int b)->ll{if(dt[r][b]<0){int y=get(step(st[r],b));dt[r][b]=y;}cnt=st.size();return dt[r][b];};
 FarTM tm=far_parse(M,0); FarResult R=far_closure(tm,dl,400000000LL,4000000,&cnt);
 if(getenv("DUMP"))for(size_t i=0;i<st.size();i++){fprintf(stderr,"ST %zu %d:",i,st[i].oc);for(auto&t:st[i].v)fprintf(stderr," g%d,%dx%d",t[0],t[1],t[2]);fprintf(stderr," cur%d gap%d\n",st[i].cur,st[i].gap);}
 printf("RS=%d TB=%d TC=%d ZC=%d N=%d CAP=%d RM=%d RC=%d OC=%d: %s dfa=%zu events=%lld\n",RS,TB,TC,ZC,N,CAP,RM,RC,OC,R.status==0?"CLOSED":R.status==1?"halt":"limit",st.size(),R.events);
 if(R.status==0&&c>10){FILE*f=fopen(v[10],"w");fprintf(f,"%zu\n",st.size());for(size_t i=0;i<st.size();i++)fprintf(f,"%d %d\n",dt[i][0],dt[i][1]);fclose(f);} }
