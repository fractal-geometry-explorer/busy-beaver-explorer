// How often the machine halts when all but the last M cells of the real stream (r1.txt) are cut out: from every turning
// point in turns.txt, the real left side followed by the last M cells, run for STEPS steps.
//     g++ -O2 -o shortstream shortstream.cpp && ./shortstream 4e5 40
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
const char*M="1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC";
int main(int c,char**v){int W[6][2],D[6][2],S[6][2];for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+s*7+r*3;if(p[0]=='-')S[s][r]=-1;else{W[s][r]=p[0]-'0';D[s][r]=p[1]=='R'?1:-1;S[s][r]=p[2]-'A';}}
 ifstream f("r1.txt");string a,b,x,w,l,r;f>>a>>b>>x>>w;ifstream g("turns.txt");vector<string>L;while(g>>a>>b>>l>>r)L.push_back(l);ll MAX=atof(v[1]);
 for(int m:{atoi(v[2])}){int h0=0,lft=0,run=0;ll s0=0;map<string,int>ends;for(auto&l:L){vector<char>t(500000,0);ll o=1000;for(size_t i=0;i<l.size();i++)t[o+i]=l[i]-'0';ll h=o+l.size(),hi=h+m;for(int i=0;i<m;i++)t[h+i]=w[w.size()-m+i]-'0';int q=0;ll k=0;
   while(1){int y=t[h];if(S[q][y]<0){h0++;s0+=k;string e;for(ll i=h-10;i<h;i++)e+=char('0'+t[i]);ends[e]++;break;}t[h]=W[q][y];h+=D[q][y];q=S[q][y];if(h>hi)hi=h;if(h<1000){lft++;break;}if(++k>MAX||h>499000){run++;break;}}}
  printf("m %d halts %d leftexit %d running %d avg halt step %lld",m,h0,lft,run,h0?s0/h0:0);for(auto&e:ends);;puts("");}}
