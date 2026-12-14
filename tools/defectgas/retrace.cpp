// Retrace law census.  Every time a left-travelling head (>= 8 steps left) turns right at cell c, remember its state on
// arrival at c+K and where it began its leftward travel (its origin: the cell of its last right-to-left turn).  When the
// next left-moving head arrives at c+K, compare states.  usage: ./retrace MACHINE STEPS K [L|R]  (R mirrors the machine)
// Output: state in, state out, reflections on the excursion (3 = 3 or more), excursion reach vs origin (-1 short, 1 past), (reach-origin) mod 4.
#include <bits/stdc++.h>
using namespace std;
int W_[6][2],D[6][2],S[6][2],H[6][2];
struct Ev{long c; int sin; int refl; long reach; long long n0; long orig;};
int main(int argc,char**argv){
  string m=argv[1]; long long N=atoll(argv[2]); int K=atoi(argv[3]); int dir=argc>4&&argv[4][0]=='R'?1:-1;
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m.c_str()+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W_[i][r]=t[0]-'0';D[i][r]=(t[1]=='R'?1:-1)*(-dir);S[i][r]=t[2]-'A';}
  // with dir=R the machine is mirrored so that the interesting side is always "left"
  long L=1<<26; vector<unsigned char> tp(L,0); long p=L/2; int st=0; int ld=0; long run=0;
  long orig=0; long posbuf[16]; int stbuf[16]; int bi=0;
  vector<Ev> stk; map<array<long,5>,long long> C;
  for(long long n=0;n<N;n++){int r=tp[p]; if(H[st][r]){printf("HALT %lld\n",n);break;}
    int d=D[st][r];
    if(d!=ld){ if(ld==-1 && run>=8){ // turn at p after leftward travel
        int s=-1; for(int k=0;k<16;k++) if(posbuf[k]==p+K) s=stbuf[k];
        if(s>=0) stk.push_back({p,s,0,p,n,orig}); }
      if(ld==1) orig=p;
      if(ld==1 && !stk.empty()) stk.back().refl++;
      run=0; }
    run++; ld=d; tp[p]=W_[st][r]; p+=d; st=S[st][r];
    if(!stk.empty() && p>stk.back().reach) stk.back().reach=p;
    if(d==-1){ posbuf[bi]=p; stbuf[bi]=st; bi=(bi+1)&15;
      while(!stk.empty() && p==stk.back().c+K){ Ev e=stk.back(); stk.pop_back();
        if(e.reach<=e.c+K) continue;
        long dd=e.reach-e.orig; array<long,5> k={e.sin,st,min(e.refl,3),dd==0?0:(dd>0?1:-1),((dd%4)+4)%4};
        C[k]++; if(!stk.empty()&&e.reach>stk.back().reach) stk.back().reach=e.reach; }
      if(stk.size()>1000) stk.erase(stk.begin());
    }
  }
  for(auto&[k,v]:C) printf("in %c out %c refl %ld reach-vs-origin %ld diff%%4 %ld : %lld\n",'A'+(int)k[0],'A'+(int)k[1],k[2],k[3],k[4],v);
}
