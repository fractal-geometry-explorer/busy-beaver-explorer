// births: for each tape on stdin (cells from the cell under the head, state B) run STEPS steps and record every step at which a run of
// three 1s first lies strictly right of the head (a "birth"): the 14 cells before the rightmost such run (the head is on the last of
// them), the 5 cells after it, and the longest time until no such run is left. Prints the kinds with counts. usage: births STEPS
#include <bits/stdc++.h>
using namespace std;
int W[6][2]={{1,-1},{1,0},{0,0},{1,1},{1,1},{1,1}}, Mv[6][2]={{1,0},{1,-1},{-1,1},{-1,-1},{1,1},{1,1}}, S[6][2]={{1,-1},{2,3},{1,4},{1,2},{3,5},{3,0}};
int main(int argc,char**argv){ long long maxs=atoll(argv[1]); string r; int L=1<<18; vector<char> t(L); map<string,pair<long long,long long>> cnt; long long halts=0,n=0,total=0;
  while(getline(cin,r)){ n++; fill(t.begin(),t.end(),0); int p=L/2; for(size_t k=0;k<r.size();k++) t[p+k]=r[k]-'0'; int s=1; set<int> tr; bool in=false; string cur; long long len=0;
    auto upd=[&](int i){ for(int j=i-2;j<=i;j++){ if(t[j]&&t[j+1]&&t[j+2]) tr.insert(j); else tr.erase(j); } };
    for(long long st=0;st<maxs;st++){ int rd=t[p]; if(s==0&&rd==1){ halts++; break; }
      t[p]=W[s][rd]; upd(p); p+=Mv[s][rd]; s=S[s][rd]; if(p<16||p>L-16) break;
      bool has=!tr.empty()&&*tr.rbegin()>p;
      if(has&&!in){ int q=*tr.rbegin(); cur=""; for(int j=q-14;j<q+3+5;j++){ if(j==q||j==q+3) cur+=' '; cur+=char('0'+t[j]); } cur+=string("  head ")+char('A'+s)+" "+(q-p<=14?to_string(q-p):string("far")); in=true; len=0; }
      if(has) len++; if(!has&&in){ in=false; auto&c=cnt[cur]; c.first++; c.second=max(c.second,len); total++; } } }
  fprintf(stderr,"tapes %lld, halts %lld, intervals %lld, kinds %zu\n",n,halts,total,cnt.size());
  vector<pair<long long,string>> v; for(auto&e:cnt) v.push_back({e.second.first,e.first+"  maxlen "+to_string(e.second.second)}); sort(v.rbegin(),v.rend()); for(size_t i=0;i<v.size()&&i<25;i++) printf("%8lld  %s\n",v[i].first,v[i].second.c_str()); }
