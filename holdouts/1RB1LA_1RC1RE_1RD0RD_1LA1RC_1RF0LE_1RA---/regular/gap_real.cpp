// As gap_halts.cpp, but the row behind the gap is made of blocks u^n (n = 1 to 40) and the strings S, T, K, I5, a^7, a^4 u 1^4, a 1^6 a^4 of
// real rows, 1,000 words long and cut at a random pair.   usage: gap_real SEED SECONDS_PER_GAP STEP_LIMIT GAP...
#include <bits/stdc++.h>
using namespace std;static const char*TM[]={"1RB1LA","1RC1RE","1RD0RD","1LA1RC","1RF0LE","1RA---"};
int main(int a,char**v){mt19937_64 g(atoi(v[1]));double sec=atof(v[2]);long LIM=atof(v[3]);vector<string>S={
  "10111111101010111111",
  "1010101011111110101010111111",
  "10101010111111101011111111101011101111111011111111101011101011101010101010111010101110111111111010101011111111",
  "1010101011111110101111111110101110111111101111111110101110101110101010101011101010111011111111",
  "10101010101010",
  "101010101010111111",
  "1011111110101010"};static signed char t[2000000];const int O=600000;
 for(int i=4;i<a;i++){int m=atoi(v[i]);for(int par=0;par<2;par++){long n=0,h=0,cr=0,un=0,end=0;long hk=0;clock_t t0=clock();while(clock()-t0<sec*CLOCKS_PER_SEC/2){string b;while(b.size()<6000){int N=1+g()%40;while(N--)b+="101011";b+=S[g()%S.size()];}string fr;for(size_t k=1;k<b.size();k+=2)fr+=b[k];fr=fr.substr(g()%60);
   int lo=O,p=O,q=4,sz=O+1+m,k=0;memset(t+O,0,m+2);long s=0;int r=0;while(1){if(p>=sz){bool f=((sz-O)&1)==par;if(f&&q==2&&((sz-lo)&1)==0){r=1;break;}if(k>=(int)fr.size()){r=3;break;}t[sz++]=f?fr[k++]-'0':1;continue;}
    if(p<lo){lo=p;t[p]=0;if(lo<9)break;}const char*x=TM[q]+3*t[p];if(x[0]=='-'){r=2;break;}t[p]=x[0]-'0';p+=x[1]=='R'?1:-1;q=x[2]-'A';if(++s>LIM)break;}
   n++;if(r==1)cr++;else if(r==2)h++;else if(r==3)end++;else un++;}
  if(cr!=n)printf("gap %d: rows %ld halt %ld crossed %ld swept to the end %ld unfinished %ld\n",m,n,h,cr,end,un);}}}
