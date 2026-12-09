// Merge census: every time a head moving DIR (L or R) arrives next to the pair P (for L: P ends on the cell left of
// the head; for R: P starts on the cell right of the head), print step, state, and the real tape from p-W to p+W.
// usage: ./merges MACHINE STEPS PAIR DIR W
#include <bits/stdc++.h>
using namespace std;
int W_[6][2],D[6][2],S[6][2],H[6][2];
int main(int argc,char**argv){
  string m=argv[1]; long long N=atoll(argv[2]); string P=argv[3]; int K=P.size(); int dir=argv[4][0]=='L'?-1:1; int W=atoi(argv[5]);
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m.c_str()+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W_[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long L=1<<26; vector<unsigned char> tp(L,0); long p=L/2,p0=p; int st=0;
  for(long long n=0;n<N;n++){int r=tp[p]; if(H[st][r]){printf("HALT %lld\n",n);break;}
    int d=D[st][r]; tp[p]=W_[st][r]; p+=d; st=S[st][r];
    if(d!=dir) continue;
    bool ok=true; for(int i=0;i<K;i++){ long c= dir<0? p-K+i : p+1+i; if(tp[c]!=P[i]-'0'){ok=false;break;} }
    if(!ok) continue;
    string s; for(long y=p-W;y<=p+W;y++) s.push_back('0'+tp[y]);
    printf("%lld %c %ld %s\n",n+1,'A'+st,p-p0,s.c_str());
  }
}
