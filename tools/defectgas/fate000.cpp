// Every block 1 000 1 that forms: does it outlive the collision that made it, and which head reaches it next (moving left/right, state)?
// usage: g++ -O2 -o fate000 fate000.cpp && ./fate000 MACHINE STEPS
// Track exact blocks 1 000 1 (M1/M4 style; set SLOWDIR L) or mirrored, their formation and the next head that reaches them.
#include <bits/stdc++.h>
using namespace std;
int W[6][2],D[6][2],S[6][2],H[6][2];
int main(int argc,char**argv){
  string m=argv[1]; long long N=atoll(argv[2]);
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m.c_str()+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long L=1<<26; vector<unsigned char> tp(L,0); long p=L/2,lo=p,hi=p; int st=0;
  struct B{long c; long long t; int away;}; vector<B> live; map<string,long long> fate; long long shown=0;
  auto is000=[&](long c){return tp[c-1]==1&&tp[c]==0&&tp[c+1]==0&&tp[c+2]==0&&tp[c+3]==1;};
  for(long long n=0;n<N;n++){int r=tp[p]; if(H[st][r]){printf("HALT %lld\n",n);break;}
    int d=D[st][r]; tp[p]=W[st][r]; long wp=p; p+=d; st=S[st][r]; if(p<lo)lo=p; if(p>hi)hi=p;
    // update live
    for(size_t i=0;i<live.size();){ B&b=live[i]; bool rm=false; string f;
      if(!is000(b.c)){ f= b.away? "destroyed by a head (after leaving)":"destroyed during formation transit"; rm=true; }
      else { long dist = p<b.c? b.c-p : (p>b.c+2? p-(b.c+2):0); if(dist>=8 && !b.away){ b.away=1; string ctx; for(long y=b.c-10;y<=b.c+12;y++) ctx.push_back('0'+tp[y]); fate[string("survivor, head ")+(p<b.c?"left":"right")+" of block"]++; if(true){ printf("survivor at step %lld head %s ctx %s\n",n,(p<b.c?"left":"right"),ctx.c_str()); } }
        if(b.away && d==-1 && p==b.c+3){ f=string("reached by a head moving left, state ")+char('A'+st); rm=true; }
        if(b.away && d==1 && p==b.c-1){ f=string("reached by a head moving right, state ")+char('A'+st); rm=true; } }
      if(rm){ fate[f]++; if(shown<8 && f.find("moving left")!=string::npos){shown++; printf("left arrival at step %lld (formed %lld)\n",n,b.t);} live.erase(live.begin()+i);} else i++; }
    for(long c=wp-3;c<=wp+1;c++) if(is000(c)){ bool have=false; for(auto&b:live) if(b.c==c) have=true; if(!have){ live.push_back({c,n,0}); fate["formed"]++; } }
  }
  for(auto&kv:fate) printf("%10lld %s\n",kv.second,kv.first.c_str());
}
