// Left-end shapes: (state, first 24 cells) each time the head reaches a new leftmost cell.
//   shapes real A 1e10            run from blank tape in state A (1RB1RF.. itself), B (twin 1RB1LB..), E (1RB0LD..); prints the shapes
//   shapes random SEED SECONDS    uniformly random right parts behind one of the 12 real 8-cell shapes; shapes from extension 30 on
// States are those of 1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE. Build: g++ -O2 -o shapes shapes.cpp
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
const char*T[6]={"1RB1RF","1RC1LC","1LD0LE","---1LE","1RF0LB","0RA1RE"};
const char*S8[]={"B00010100","B00111110","B00010101","B00111111","E01110010","E01101010","E00101001","E00100101","E00101011","E01110111","E00101111","E01111111"};
int wr[6][2],mv[6][2],nx[6][2];
int main(int c,char**v){
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*q=T[s]+3*r;wr[s][r]=q[0]-'0';mv[s][r]=q[1]=='R'?1:-1;nx[s][r]=q[0]=='-'?-1:q[2]-'A';}
 map<string,ll> C;ll ext=0;const int N=24;
 auto note=[&](const vector<char>&t,int p,int s){string w(1,'A'+s);for(int j=0;j<N;j++)w+=char('0'+t[p+j]);C[w]++;ext++;};
 if(string(v[1])=="real"){int s=v[2][0]-'A';ll n=atof(v[3]);int W=1<<21;vector<char>t(W,0);int p=W/2,lo=p,hi=p;
  for(ll i=0;i<n;i++){if(p>hi)hi=p;if(p<lo){lo=p;if(hi-lo>60)note(t,p,s);}int r=t[p];if(nx[s][r]<0){fprintf(stderr,"HALT %lld\n",i);return 0;}t[p]=wr[s][r];p+=mv[s][r];s=nx[s][r];}}
 else{mt19937_64 g(atoi(v[2]));double secs=atof(v[3]);const int L=2000,KM=150;vector<char>t(L+KM+50);map<int,ll> H;clock_t t0=clock();
  while(clock()-t0<secs*CLOCKS_PER_SEC){const char*z=S8[g()%12];int o=KM+20;fill(t.begin(),t.end(),0);for(int j=0;j<8;j++)t[o+j]=z[1+j]-'0';for(int j=8;j<L;j++)t[o+j]=g()&1;
   int p=o,lo=o,s=z[0]-'A';while(p<o+L){if(p<lo){lo=p;if(o-lo>=30)note(t,p,s);if(o-lo>=KM)break;}int r=t[p];if(nx[s][r]<0){H[o-lo]++;break;}t[p]=wr[s][r];p+=mv[s][r];s=nx[s][r];}}
  for(auto&h:H)fprintf(stderr,"halts after %d extensions: %lld\n",h.first,h.second);}
 fprintf(stderr,"%lld extensions, distinct shapes:",ext);for(int n:{8,12,16,20,24}){set<string>P;for(auto&x:C)P.insert(x.first.substr(0,n+1));fprintf(stderr," %zu",P.size());}fprintf(stderr,"\n");
 for(auto&x:C)puts(x.first.c_str());}
