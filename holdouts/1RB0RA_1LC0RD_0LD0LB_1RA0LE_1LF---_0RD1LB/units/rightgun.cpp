// The right end of the real run fed with the rhythm 0222 for ever, the rest of the row left out: does it make units?
// Input: lines "count cells" (from the first cell of a unit to the last visited cell).  Blank on the right.  Prints how the row changes
// per 12 trips once it repeats: units, first wall, last visited cell, and whether the tail is the same again.
// usage: rightgun tails.txt LETTERS     build: g++ -O2 -std=c++17 -o rightgun rightgun.cpp
#include <bits/stdc++.h>
using namespace std;
static const char*M="1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB"; static const int PS[4]={0,0,1,3},PB[4]={1,0,1,0},WD[4]={0,2,2,2};
int main(int c,char**v){ ifstream f(v[1]); int N=atoi(v[2]); int W[6][2],D[6][2],S[6][2]; for(int i=0;i<6;i++) for(int r=0;r<2;r++){ const char*t=M+7*i+3*r; W[i][r]=t[0]=='1'; D[i][r]=t[1]=='R'?1:-1; S[i][r]=t[2]=='-'?-1:t[2]-'A'; }
  map<string,pair<long,long>> res; long cnt,starts=0; string a;
  while(f>>cnt>>a){ for(int first=0;first<4;first++) for(int rot=0;rot<4;rot++){ int P=4*N+400; vector<char> t(P,0); for(char x:a) t.push_back(x-'0'); t.resize(P+a.size()+8*N+400,0);
      for(int i=P-1;i>=0;i--) t[i]=1-t[i+1]; int lo=P,hi=P+a.size()-1,ph=first; bool halt=false,bad=false; vector<array<int,3>> h; vector<string> tail;
      for(int k=0;k<N&&!halt;k++){ int p=lo-1,j=((ph+p-P)%4+4)%4; if(PB[j]!=t[p]){ bad=true; break; } int s=PS[j],m=lo-1; for(int i=0;i<p;i++) t[i]^=1;
        while(true){ int b=t[p]; if(p<m&&((s==2&&b)||(s==1&&!b))) break; if(S[s][b]<0){ halt=true; break; } m=min(m,p); hi=max(hi,p); t[p]=W[s][b]; p+=D[s][b]; s=S[s][b]; }
        if(halt) break; for(int i=0;i<=p;i++) t[i]^=1;                        // the head goes on to the left and comes back
        lo=1; while(t[lo]!=t[lo+1]) lo++;
        ph=(ph+WD[(k+rot)%4])%4; int n=0; for(int i=lo-1;i+3<=hi;i++) n+=!t[i]&&t[i+1]&&t[i+2]&&t[i+3]; h.push_back({n,lo-P,hi-P}); tail.push_back(string(t.begin()+max(lo,hi-60),t.begin()+hi+1)); }
      if(bad) continue; starts++; string r; if(halt) r="halt"; else { auto&x=h[N-1],&y=h[N-13]; r="per 12 trips: units "+to_string(x[0]-y[0])+", first cell "+to_string(x[1]-y[1])+", last cell "+to_string(x[2]-y[2])+(tail[N-1]==tail[N-13]?", same tail":", other tail"); } auto&z=res[r]; z.first++; z.second+=cnt; } }
  printf("starts %ld\n",starts); for(auto&x:res) printf("  %s: %ld\n",x.first.c_str(),x.second.first); }
