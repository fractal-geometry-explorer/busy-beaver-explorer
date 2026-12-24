// 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: the group chain read off a file of gaps (written by unit_groups_run.c), cut
// at the rounds where the only r left is the new one at the first group.  Prints, per length of a stretch in rounds,
// how many there are and their mean gain 6*aa - letters, then the losing stretches as (rounds, gain):count.
//   g++ -O2 -o stretches unit_stretches.cpp && ./stretches GAPS 3000000
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){ ifstream f(v[1],ios::binary); long R=atol(v[2]); vector<unsigned char> G((istreambuf_iterator<char>(f)),{}); size_t gi=0;int want=1;
 deque<char> dummy; string g; map<pair<int,int>,long> H; map<string,long> S; map<int,long> len; long n0=0;int F=0,L=0,prev=1; long tot=0,cyc=0; map<int,pair<long,double>> byl; long consec=0;map<int,long> runs;int run=0; map<int,long> dep;
 for(long n=0;n<R;n++){ vector<pair<int,int>> st; st.push_back({0,2});
  while(!st.empty()){ int k=st.back().first,z=st.back().second;st.pop_back();
   while(1){ if(k>=(int)g.size()){ if(z==2){ if(!want){ if(gi>=G.size())goto done; want=G[gi++];} want--; g.push_back((want==0?1:4)*2+1);z=0;} L++;F--;if(z==0&&prev==0)F+=6;prev=z;break;}
    int b=g[k]>>1,h=g[k]&1; if(!h){if(z==2){g[k]|=1;z=0;}k++;continue;} if(z==1){g[k]&=~1;z=2;k++;continue;}
    int r=z==2; if(b>1){g[k]=(b-1)*2+r;st.push_back({k+1,2});z=1;k++;continue;}
    g.erase(k,1);for(auto&q:st)if(q.first>k)q.first--;st.push_back({k,r?2:0});z=1;}}
  int held=0;for(char x:g)held+=x&1;
  if(held==1&&(g[0]&1)){ int m=n+1-n0; H[{min(m,60),F}]++;len[m]++;tot+=F;cyc++;byl[m].first++;byl[m].second+=F; if(m==1)run++;else{runs[run]++;run=0;}
    string s;for(char x:g)s+=char('0'+(x>>1)); while(s.size()&&s.back()=='4')s.pop_back(); S[s]++;dep[s.size()]++; n0=n+1;F=0;L=0; }
 }
 done: printf("stretches %ld mean gain %.3f distinct states %zu\n",cyc,(double)tot/cyc,S.size());
 int q=0;for(auto&p:byl){ if(q++<40||p.first>200&&q%20==0)printf("%d:%ld:%.2f ",p.first,p.second.first,p.second.second/p.second.first);} printf("\nmax len %d\n",len.rbegin()->first);
 printf("runs of single rounds: ");for(auto&p:runs)printf("%d:%ld ",p.first,p.second);puts("");
 printf("negative stretches with >1 round: ");for(auto&p:H)if(p.first.first>1&&p.first.second<=0)printf("(%d,%d):%ld ",p.first.first,p.first.second,p.second);puts("");
 printf("depth: ");for(auto&p:dep)printf("%d:%ld ",p.first,p.second);puts("");
 vector<pair<long,string>> o;for(auto&p:S)o.push_back({p.second,p.first});sort(o.rbegin(),o.rend());for(int i=0;i<25&&i<(int)o.size();i++)printf("%s:%ld ",o[i].second.c_str(),o[i].first);puts("");
}
