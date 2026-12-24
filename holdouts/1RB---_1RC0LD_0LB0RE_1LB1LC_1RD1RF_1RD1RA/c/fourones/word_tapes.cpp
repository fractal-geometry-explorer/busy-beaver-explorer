// word_tapes: direct runs from B at the left end of every tape "0 w 1", w a string of at most LEN words over
// a = 10, b = 110 and a single 0 (no two 0s in a row, not ending in 0); reports the halts.
// usage: word_tapes LEN STEPS_PER_TAPE
#include <bits/stdc++.h>
using namespace std;
int W[6][2]={{1,-1},{1,0},{0,0},{1,1},{1,1},{1,1}}, Mv[6][2]={{1,0},{1,-1},{-1,1},{-1,-1},{1,1},{1,1}}, S[6][2]={{1,-1},{2,3},{1,4},{1,2},{3,5},{3,0}};
int main(int argc,char**argv){ int LEN=atoi(argv[1]); long long maxs=atoll(argv[2]); const char* tk[3]={"10","110","0"}; const char* nm="ab0";
  long long tested=0,halts=0; int L=1<<15; vector<char> t(L);
  for(int len=1;len<=LEN;len++){ long long tot=1; for(int i=0;i<len;i++) tot*=3;
    for(long long code=0;code<tot;code++){ string r="0",d; long long c=code; bool ok=true; char prev=0; for(int i=0;i<len;i++){ int k=c%3; c/=3; if(k==2&&prev=='0') ok=false; prev=nm[k]; r+=tk[k]; d+=nm[k]; } if(!ok||prev=='0') continue; r+="1";
      fill(t.begin(),t.end(),0); int p=L/2; for(size_t k=0;k<r.size();k++) t[p+k]=r[k]-'0'; int s=1; tested++;
      for(long long st=0;st<maxs;st++){ int rd=t[p]; if(s==0&&rd==1){ halts++; if(halts<=60) printf("HALT after %lld: B>0 %s 1\n",st,d.c_str()); break; } t[p]=W[s][rd]; p+=Mv[s][rd]; s=S[s][rd]; if(p<8||p>L-8) break; } } }
  printf("tested %lld halts %lld\n",tested,halts); }
