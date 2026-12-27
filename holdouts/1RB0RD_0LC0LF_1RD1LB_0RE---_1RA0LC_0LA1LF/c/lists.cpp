// Every R-instant (head back at the right end, state A, right end 110) from step A on, until step B, as "step cells"; "HALT n" at a halt.
//   g++ -O2 -o lists c/lists.cpp;  ./lists A B [CELLS]     CELLS: start tape, ending in 110, head on the last 1 in state A; default blank tape
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int c,char**v){const char*M="1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF";ll A=atof(v[1]),MAX=atof(v[2]);string init=c>3?v[3]:"";int W[6][2],D[6][2],S[6][2];for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+s*7+r*3;if(p[0]=='-')S[s][r]=-1;else{W[s][r]=p[0]-'0';D[s][r]=p[1]=='R'?1:-1;S[s][r]=p[2]-'A';}}
 int Z=1<<20;vector<char>t(Z,0);int h=Z/2,q=0,hi=h,lo=h;if(init.size()){for(size_t i=0;i<init.size();i++)t[h+i]=init[i]-'0';h+=init.size()-2;hi=h+1;}
 int mn=h;for(ll n=0;n<=MAX;n++){int b=t[h];if(h>hi)hi=h;if(h<lo)lo=h;if(h<mn)mn=h;if(h>=hi-1&&q==0&&b==1&&t[h-1]==1&&!t[h+1]){if(n>=A){int k=lo;while(!t[k])k++;bool vis=mn<=k;printf("%lld ",n);while(k<=h)putchar('0'+t[k++]);puts("");}mn=h;}
  if(S[q][b]<0){printf("HALT %lld\n",n);break;}t[h]=W[q][b];h+=D[q][b];q=S[q][b];}}
