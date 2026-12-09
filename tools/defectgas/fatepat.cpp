// Follow every occurrence of a pattern P (cells c..c+k-1) in the real run: how it formed (where the head was),
// and what happened next: destroyed, or reached by a head (direction, state on the cell next to it).
// usage: ./fatepat MACHINE STEPS PATTERN [maxshow]
#include <bits/stdc++.h>
using namespace std;
int W[6][2],D[6][2],S[6][2],H[6][2];
int main(int argc,char**argv){
  string m=argv[1]; long long N=atoll(argv[2]); string P=argv[3]; int K=P.size(); int maxshow=argc>4?atoi(argv[4]):5;
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m.c_str()+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long L=1<<26; vector<unsigned char> tp(L,0); long p=L/2; int st=0;
  struct B{long c; long long t; int away; string how;}; vector<B> live; map<string,long long> fate; map<string,int> shown;
  auto is=[&](long c){for(int i=0;i<K;i++) if(tp[c+i]!=P[i]-'0') return false; return true;};
  auto ctx=[&](long c){string s; for(long y=c-14;y<c+K+14;y++){ if(y==p) s.push_back('A'+st); else s.push_back('0'+tp[y]);} return s;};
  for(long long n=0;n<N;n++){int r=tp[p]; if(H[st][r]){printf("HALT %lld\n",n);break;}
    int d=D[st][r]; tp[p]=W[st][r]; long wp=p; p+=d; st=S[st][r];
    for(size_t i=0;i<live.size();){ B&b=live[i]; bool rm=false; string f;
      if(!is(b.c)){ f= b.away? "destroyed after the head left ("+b.how+")":"destroyed before the head left"; rm=true; }
      else { long dist = p<b.c? b.c-p : (p>=b.c+K? p-(b.c+K-1):0);
        if(dist>=8 && !b.away){ b.away=1; b.how=string("head went ")+(p<b.c?"left":"right"); fate["survived, "+b.how]++;
          if(shown[b.how]++<maxshow) printf("survivor at step %lld (formed %lld), %s: %s\n",n,b.t,b.how.c_str(),ctx(b.c).c_str()); }
        if(b.away && d==-1 && p==b.c+K){ f=string("reached by a head moving left, state ")+char('A'+st)+" ("+b.how+")"; rm=true; }
        if(b.away && d==1 && p==b.c-1){ f=string("reached by a head moving right, state ")+char('A'+st)+" ("+b.how+")"; rm=true; } }
      if(rm){ fate[f]++; if(shown[f]++<maxshow) printf("%s at step %lld (formed %lld): %s\n",f.c_str(),n,b.t,ctx(b.c).c_str()); live.erase(live.begin()+i);} else i++; }
    for(long c=wp-K+1;c<=wp;c++) if(is(c)){ bool have=false; for(auto&b:live) if(b.c==c) have=true; if(!have){ live.push_back({c,n,0,""}); fate["formed"]++; } }
  }
  for(auto&kv:fate) printf("%10lld %s\n",kv.second,kv.first.c_str());
}
