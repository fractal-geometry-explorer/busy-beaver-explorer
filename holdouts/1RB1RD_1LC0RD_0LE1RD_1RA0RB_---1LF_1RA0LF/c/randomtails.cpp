// Random tapes: the prefix and 30 to 59 words of bulk as in the real run, then a random right part; run plainly from the left end.
//   mode 0: two to seven counters with the usual separators   1: random cells   2: random words 00 and 101   3: random words 0 and 101
//   g++ -O3 -fopenmp -o /tmp/randomtails randomtails.cpp && /tmp/randomtails 2000000 1500 1     steps, tapes, mode
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){ long N=atol(v[1]); int runs=atoi(v[2]); int mode=atoi(v[3]); const char*M="1RB1RD1LC0RD0LE1RD1RA0RB---1LF1RA0LF"; int nx[12],wr[12],d[12]; for(int i=0;i<12;i++){const char*q=M+3*i; wr[i]=q[0]=='1'; d[i]=q[1]=='R'?1:-1; nx[i]=q[2]=='-'?-1:q[2]-'A';}
 const char*sep1[]={"000","00000","000001010000","0001010000","01011"}; const char*sep[]={"001010000","00","0000","00001010000","001010000","00","00101000000","001010010100"};
 string PRE="000101101101101010100000000010110101010000101000000001010"; long h=0; map<string,int> hs;
 #pragma omp parallel for schedule(dynamic)
 for(int r=0;r<runs;r++){ mt19937 g(r*7+mode); string t=PRE; int bulk=30+g()%30; for(int i=0;i<bulk;i++)t+="00000001010"; string desc; auto add=[&](string s){t+=s;desc+=" "+s;}; auto ct=[&](int m){int k=g()%m; for(int i=0;i<k;i++)t+="101"; desc+=" "+to_string(k);};
  add(sep1[g()%5]); if(mode==0){ int k=2+g()%6; for(int i=0;i<k;i++){ ct(i%2?6:40); if(i<k-1)add(sep[g()%8]); } } else if(mode==3){ int k=5+g()%60; string s; for(int i=0;i<k;i++) s+= g()%2?"0":"101"; add(s);} else if(mode==2){ int k=5+g()%60; string s; for(int i=0;i<k;i++) s+= g()%2?"00":"101"; add(s);} else { int k=5+g()%40; string s; for(int i=0;i<k;i++) s+='0'+g()%2; add(s);} 
  vector<unsigned char> T(200000,0); long p=100000; for(size_t i=0;i<t.size();i++) T[p+1+i]=t[i]-'0'; int s=5; long n=0; bool H=false; long hi=p+t.size(),mxp=p; for(;n<N;n++){ int k=2*s+T[p]; if(nx[k]<0){H=true;break;} T[p]=wr[k]; p+=d[k]; if(p>mxp)mxp=p; s=nx[k]; if(p<10||p>199990)break; }
  if(H){
   #pragma omp critical
   { h++; if(h<=12) printf("halt after %ld at %ld of %ld:%s\n",n,p-100000,(long)t.size(),desc.c_str()); } } }
 printf("mode %d halts %ld of %d\n",mode,h,runs); }
