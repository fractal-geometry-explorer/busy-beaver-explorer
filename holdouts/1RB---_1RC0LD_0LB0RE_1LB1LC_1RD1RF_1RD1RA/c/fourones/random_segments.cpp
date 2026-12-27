// random_segments: direct runs from B at the left end of random tapes 0 0 (10)^x [0 10 (110)^y (10)^z]{NSEG} 0 10 (110)^c 1
// with every exponent uniform in 0..PM-1; reports halts and the shapes seen at left-end visits (exponents of 6 or
// more written N).
// usage: random_segments TAPES STEPS_PER_TAPE PM NSEG SEED SHAPES_TO_PRINT
#include <bits/stdc++.h>
using namespace std;
int W[6][2]={{1,-1},{1,0},{0,0},{1,1},{1,1},{1,1}}, Mv[6][2]={{1,0},{1,-1},{-1,1},{-1,-1},{1,1},{1,1}}, S[6][2]={{1,-1},{2,3},{1,4},{1,2},{3,5},{3,0}};
int main(int argc,char**argv){ int NT=atoi(argv[1]); long long maxs=atoll(argv[2]); int PM=atoi(argv[3]); int nseg=atoi(argv[4]); mt19937 rng(atoi(argv[5]));
  long long halts=0; map<string,long long> shapes; map<string,string> ex; int maxseg=0;
  for(int it=0;it<NT;it++){ string r="00"; string desc; int x=rng()%PM; for(int k=0;k<x;k++) r+="10"; desc="x="+to_string(x);
    for(int sg=0;sg<nseg;sg++){ int y=rng()%PM, z=rng()%PM; r+="010"; for(int k=0;k<y;k++) r+="110"; for(int k=0;k<z;k++) r+="10"; desc+=" ("+to_string(y)+","+to_string(z)+")"; }
    int c=rng()%PM; r+="010"; for(int k=0;k<c;k++) r+="110"; r+="1"; desc+=" c="+to_string(c);
    int L=1<<16; vector<char> t(L,0); int p=L/2,lo=p,hi=p+r.size(); for(size_t k=0;k<r.size();k++) t[p+k]=r[k]-'0'; int s=1;
    for(long long st=0;st<maxs;st++){ int rd=t[p]; if(s==0&&rd==1){ halts++; printf("HALT %s after %lld\n",desc.c_str(),st); break; }
      if(s==1&&rd==0&&p<=lo&&t[p+1]==0){ // E0 event: B>0 at/left of left end, followed by 0
         // shape: tokenise
         string o; int q=p+1; int e=hi; while(e>q&&!t[e])e--; int seg=0; string last; int cnt=0;
         auto flush=[&](){ if(cnt){ o+=last; if(cnt>=6) o+="^N"; else if(cnt>1) o+="^"+to_string(cnt); o+=" "; } cnt=0; };
         while(q<=e){ string tk; if(t[q]&&t[q+1]&&!t[q+2]){tk="b";q+=3;} else if(t[q]&&!t[q+1]){tk="a";q+=2;} else {tk=t[q]?"1":"0"; if(!t[q])seg++; q++;}
            if(tk!=last){flush();last=tk;} cnt++; } flush(); maxseg=max(maxseg,seg);
         if(!shapes[o]++) ex[o]=desc; }
      t[p]=W[s][rd]; p+=Mv[s][rd]; s=S[s][rd]; if(p<lo)lo=p; if(p>hi)hi=p; if(p<8||p>L-8) break; } }
  printf("halts %lld, shapes %zu, max zeros %d\n",halts,shapes.size(),maxseg);
  vector<pair<long long,string>> v; for(auto&e:shapes) v.push_back({e.second,e.first}); sort(v.rbegin(),v.rend());
  for(size_t i=0;i<v.size()&&i<(size_t)atoi(argv[6]);i++) printf("%lld  %s   [%s]\n",v[i].first,v[i].second.c_str(),ex[v[i].second].c_str()); }
