// left_shapes_from: the same shapes, from tapes read on standard input (cells from B's cell rightwards, one tape
// per line, for example from "grammar.py members"), each run for STEPS steps from state B.
// usage: left_shapes_from STEPS < tapes
#include <bits/stdc++.h>
using namespace std;
int W[6][2]={{1,-1},{1,0},{0,0},{1,1},{1,1},{1,1}}, Mv[6][2]={{1,0},{1,-1},{-1,1},{-1,-1},{1,1},{1,1}}, S[6][2]={{1,-1},{2,3},{1,4},{1,2},{3,5},{3,0}};
int main(int argc,char**argv){ long long maxs=atoll(argv[1]); long long halts=0,events=0,n=0; unordered_map<string,long long> shapes; unordered_map<string,string> ex; string r;
  int L=1<<17; vector<char> t(L);
  while(getline(cin,r)){ n++; fill(t.begin(),t.end(),0); int p=L/2,lo=p,hi=p+r.size(); for(size_t k=0;k<r.size();k++) t[p+k]=r[k]-'0'; int s=1;
    for(long long st=0;st<maxs;st++){ int rd=t[p]; if(s==0&&rd==1){ halts++; printf("HALT %s after %lld\n",r.c_str(),st); break; }
      if(s==1&&rd==0&&st>0){ int q=lo; while(q<=hi&&!t[q])q++; if(p<q){ events++;
           string o; int e=hi; while(e>p&&!t[e])e--; int qq=p+1; char last=0; int cnt=0;
           while(qq<=e){ char tk; if(t[qq]&&t[qq+1]&&!t[qq+2]){tk='b';qq+=3;} else if(t[qq]&&!t[qq+1]&&qq+1<=e){tk='a';qq+=2;} else {tk=t[qq]?'1':'0'; qq++;}
              if(tk==last) cnt++; else {last=tk;cnt=1;} if(cnt<=3||tk=='0'||tk=='1') o+=tk; }
           auto itx=shapes.find(o); if(itx==shapes.end()){ shapes[o]=1; ex[o]=r.substr(0,60)+" step "+to_string(st); } else itx->second++; } }
      t[p]=W[s][rd]; p+=Mv[s][rd]; s=S[s][rd]; if(p<lo)lo=p; if(p>hi)hi=p; if(p<8||p>L-8) break; } }
  fprintf(stderr,"tapes %lld, halts %lld, events %lld, shapes %zu\n",n,halts,events,shapes.size());
  for(auto&e:shapes) printf("%lld %s [%s]\n",e.second,e.first.c_str(),ex[e.first].c_str()); }
