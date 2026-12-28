// depth MACHINE SIDE STEPS DEPTH: for every cut of the driven side, "cut:crossings/period@lead-in" of its crossing word (0 = none seen).
// Uses the signal at the start cut: period 4 as proved for the pair below, or the period given as fifth argument (read off after 2*10^7 steps).
// g++ -O2 -o depth depth.cpp && ./depth 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE L 2e8 440
// ./depth 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- L 1e10 2000 102
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){string M=v[1];int right=v[2][0]=='R';double S=atof(v[3]);int D=atoi(v[4]);const int P=c>5?atoi(v[5]):4;
 int W[6][2],R[6][2],N[6][2];for(int s=0;s<6;s++)for(int b=0;b<2;b++){string x=M.substr(s*7+3*b,3);W[s][b]=x[0]=='1';R[s][b]=(x[1]=='R')==right?1:-1;N[s][b]=x[2]=='-'?-1:x[2]-'A';}
 const int O=1<<20;vector<int>e;{vector<char>t(2*O);int x=O+(right?0:-1),s=0;for(int i=0;i<(c>5?20000000:1000000);i++){int b=t[x],n=N[s][b];if(n<0)return 1;t[x]=W[s][b];int d=R[s][b];if((d>0?x+1:x)==O)e.push_back(d>0?n:6+n);x+=d;s=n;}}
 int n=e.size(),L=n-P;while(L>0&&e[L-1]==e[L-1+P])L--;auto ev=[&](long i){return i<n?e[i]:e[L+(i-L)%P];};
 vector<char>t(1<<20);vector<string>w(D+1);long cr=0;int x=0,s=0;if(!right){s=ev(0);cr=1;}
 for(long i=0;i<S;i++){int b=t[x],q=N[s][b];if(q<0)return puts("halt"),0;t[x]=W[s][b];int d=R[s][b];int ct=d>0?x+1:x;if(ct<=D&&ct>0)w[ct].push_back(d>0?'A'+q:'a'+q);x+=d;s=q;if(x<0){s=ev(cr+1);cr+=2;x=0;}}
 for(int d=1;d<=D;d++){string t2(w[d].rbegin(),w[d].rend());int m=t2.size();if(m<8)break;vector<int>z(m);int l=0,r=0,p=0;for(int i=1;i<m;i++){if(i<r)z[i]=min(r-i,z[i-l]);while(i+z[i]<m&&t2[z[i]]==t2[i+z[i]])z[i]++;if(i+z[i]>r)l=i,r=i+z[i];if(i+z[i]>=m/2&&i*3<=m){p=i;break;}}
  printf("%d:%d/%d%s ",d,m,p,p?("@"+to_string(m-p-z[p])).c_str():"");}
 puts("");}
