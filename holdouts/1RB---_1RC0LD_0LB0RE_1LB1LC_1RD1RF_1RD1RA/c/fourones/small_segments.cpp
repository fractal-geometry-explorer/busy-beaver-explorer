// small_segments: direct runs from B at the left end of every tape 0 0 (10)^x [0 10 (110)^y (10)^z]{NSEG} 0 10 (110)^c 1
// with x <= XM and y, z, c <= PM (c <= CM when the environment variable CM is set); reports the halts.
// usage: small_segments XM PM STEPS_PER_TAPE NSEG
#include <bits/stdc++.h>
using namespace std;
int W[6][2]={{1,-1},{1,0},{0,0},{1,1},{1,1},{1,1}}, Mv[6][2]={{1,0},{1,-1},{-1,1},{-1,-1},{1,1},{1,1}}, S[6][2]={{1,-1},{2,3},{1,4},{1,2},{3,5},{3,0}};
int main(int argc,char**argv){ int XM=atoi(argv[1]),PM=atoi(argv[2]); long long maxs=atoll(argv[3]); int nseg=atoi(argv[4]);
  long long tested=0,halts=0; 
  vector<int> par(1+2*nseg+1);
  function<void(int)> rec=[&](int i){ if(i==(int)par.size()){ string r="00"; for(int k=0;k<par[0];k++) r+="10"; for(int sg=0;sg<nseg;sg++){ r+="010"; for(int k=0;k<par[1+2*sg];k++) r+="110"; for(int k=0;k<par[2+2*sg];k++) r+="10"; } r+="010"; for(int k=0;k<par.back();k++) r+="110"; r+="1";
      int L=1<<17; static vector<char> t; t.assign(L,0); int p=L/2; for(size_t k=0;k<r.size();k++) t[p+k]=r[k]-'0'; int s=1; tested++;
      for(long long st=0;st<maxs;st++){ int rd=t[p]; if(s==0&&rd==1){ halts++; if(halts<=40){ printf("HALT after %lld: x=%d",st,par[0]); for(int sg=0;sg<nseg;sg++) printf(" (y=%d z=%d)",par[1+2*sg],par[2+2*sg]); printf(" c=%d\n",par.back()); } break; } t[p]=W[s][rd]; p+=Mv[s][rd]; s=S[s][rd]; if(p<8||p>L-8) break; }
      return; }
    int lim=(i==0)?XM:PM; if(i==(int)par.size()-1&&getenv("CM")) lim=atoi(getenv("CM")); for(int v=0;v<=lim;v++){ par[i]=v; rec(i+1);} };
  rec(0); printf("tested %lld halts %lld\n",tested,halts); }
