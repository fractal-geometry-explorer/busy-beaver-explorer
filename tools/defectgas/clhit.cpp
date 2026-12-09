// census of clusters met by a traveling head: when the head steps onto p moving d and cells p+d,p+2d are equal (a wall begins),
// record (dir, state, word) where word = cells from p+d to the end of the last wall before G clean alternating cells. Words reaching a tape end are marked.
#include <bits/stdc++.h>
using namespace std;
int W[6][2],D[6][2],S[6][2],H[6][2];
int main(int argc,char**argv){
  string m=argv[1]; long long N=atoll(argv[2]); int G=atoi(argv[3]);
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m.c_str()+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long L=1<<26; vector<unsigned char> tp(L,0); long p=L/2,lo=p,hi=p; int st=0;
  map<string,pair<long long,long long>> cnt;
  for(long long n=0;n<N;n++){int r=tp[p]; if(H[st][r]){printf("HALT %lld\n",n);break;}
    int d=D[st][r]; tp[p]=W[st][r]; p+=d; st=S[st][r]; if(p<lo)lo=p; if(p>hi)hi=p;
    long q=p+d; if(tp[q]==tp[q+d] && tp[p]!=tp[q]){
      // scan
      long e=q; long lastw=q+d; int clean=0; bool end=false; long x=q+d;
      while(true){ if(x+d<lo-1||x+d>hi+1){end=true;break;} if(tp[x]==tp[x+d]){lastw=x+d;clean=0;} else {clean++; if(clean>=G)break;} x+=d; if(llabs(x-q)>60){end=true;break;} }
      string w; if(end) w="END"; else { for(long y=q;;y+=d){w.push_back('0'+tp[y]); if(y==lastw)break;} }
      string key=string(d==1?"R ":"L ")+char('A'+st)+" "+w;
      auto&c=cnt[key]; if(!c.first) c.second=n; c.first++; }
  }
  for(auto&kv:cnt) printf("%lld\t%lld\t%s\n",kv.second.first,kv.second.second,kv.first.c_str());
}
