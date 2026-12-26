// half MACHINE SIDE STEPS PERIOD: runs only the driven side (SIDE = R or L of the start cut); the other side answers by its signal.
// Exact when the signal is a theorem (lean/Signal.lean of the machine). STEPS counts steps on the driven side only.
// g++ -O2 -o half half.cpp && ./half 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE L 1e10 4
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){string M=v[1];int right=v[2][0]=='R';double S=atof(v[3]);
 int W[6][2],R[6][2],N[6][2];for(int s=0;s<6;s++)for(int b=0;b<2;b++){string x=M.substr(s*7+3*b,3);W[s][b]=x[0]=='1';R[s][b]=(x[1]=='R')==right?1:-1;N[s][b]=x[2]=='-'?-1:x[2]-'A';}
 // record word from a full run of 1e6 steps
 vector<int>e;{const int O=1<<20;vector<char>t(2*O);int x=O+(right?0:-1),s=0;for(int i=0;i<1000000;i++){int b=t[x],n=N[s][b];if(n<0)return 1;t[x]=W[s][b];int d=R[s][b];if((d>0?x+1:x)==O)e.push_back(d>0?n:6+n);x+=d;s=n;}}
 int P=atoi(v[4]);int n=e.size();int L=n-P;while(L>0&&e[L-1]==e[L-1+P])L--;auto ev=[&](long i){return i<n?e[i]:e[L+(i-L)%P];};
 vector<char>t(1<<26);long cr=0;int x,s;double next=1e6;long steps=0;int hi=0;
 if(right){x=0;s=0;}else{x=-1;}
 // enter: if start is on the driving side, take events until first entry
 if(!right){if(ev(0)>=6)return 2;x=0;s=ev(0);cr=1;}
 while(steps<S){int b=t[x],q=N[s][b];if(q<0){printf("HALT inner %ld crossing %ld\n",steps,cr);return 0;}t[x]=W[s][b];x+=R[s][b];s=q;steps++;if(x>hi)hi=x;
  if(x<0){if(ev(cr)!=6+q){printf("MISMATCH at crossing %ld\n",cr);return 3;}s=ev(cr+1);cr+=2;x=0;}
  if(steps>=next){int d=0;printf("inner %.0e crossings %ld cells %d\n",next,cr,hi);fflush(stdout);next*=10;}}
}
