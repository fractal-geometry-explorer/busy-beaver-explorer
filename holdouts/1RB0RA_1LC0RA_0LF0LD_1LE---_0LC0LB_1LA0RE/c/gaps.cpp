// gaps GAPS L STEPS, for one machine (1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE). For every word of L gaps (distance between neighbouring 1s) from the
// digits of GAPS, put the word left of a growing block (10)^20 or (10)^21, start in B on the blank right end, and run STEPS steps.
// g++ -O2 -o gaps gaps.cpp && ./gaps 23 12 1e6
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){string M="1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE",gs=v[1];int L=atoi(v[2]);long S=atof(v[3]);
 int W[6][2],R[6][2],N[6][2];for(int s=0;s<6;s++)for(int b=0;b<2;b++){string x=M.substr(s*7+3*b,3);W[s][b]=x[0]=='1';R[s][b]=x[1]=='R'?1:-1;N[s][b]=x[2]=='-'?-1:x[2]-'A';}
 static char t[1<<14];const int O=1<<13;long tot=0,ha=0;string first;vector<int>a(L,0);
 while(1){for(int n0:{20,21}){memset(t,0,sizeof t);int p=O;for(int i=0;i<n0;i++){t[p]=1;p-=2;}p+=2;for(int i:a){p-=gs[i]-'0';t[p]=1;}
   int x=O+1,s=1;tot++;for(long i=0;i<S;i++){int b=t[x],q=N[s][b];if(q<0){if(!ha++)for(int i:a)first+=gs[i];break;}t[x]=W[s][b];x+=R[s][b];s=q;}}
  int i=0;while(i<L&&++a[i]==(int)gs.size())a[i++]=0;if(i==L)break;}
 printf("gaps %s, words of length %d: %ld tapes, %ld halt %s\n",gs.c_str(),L,tot,ha,first.c_str());}
