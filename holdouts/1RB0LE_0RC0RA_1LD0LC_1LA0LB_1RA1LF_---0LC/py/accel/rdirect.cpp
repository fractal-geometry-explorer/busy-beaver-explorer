// R-orbit: the carry region next to the counter, with blocks B^inf to its left and every jump replaced by
// its normal return (teleport). Direct simulation. Prints jump events and block consumption.
#include <bits/stdc++.h>
using namespace std;
static int W[6][2],D[6][2],NS[6][2];
int main(int argc,char**argv){
  const char*M="1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC";
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*g=M+7*s+3*r; if(g[0]=='-'){NS[s][r]=-1;continue;} W[s][r]=g[0]-'0';D[s][r]=g[1]=='R'?1:-1;NS[s][r]=g[2]-'A';}
  long long maxj=atoll(argv[1]); long long maxe=atoll(argv[2]);
  string RS="11101111111010111010111", RS2="11111011111010111010111010111";
  string B="111111111010", Q="1111101010", J="101011101110";
  int N=1<<24; vector<unsigned char> tp(N);
  int E=N-200;  // R ends at E (exclusive)
  for(int i=0;i<E;i++) tp[i]=B[((i-(E-10))%12+12)%12]-'0';   // blocks aligned to end at E-10
  for(int i=0;i<10;i++) tp[E-10+i]=Q[i]-'0';
  int rl=E-10; // left edge of R (aligned): everything left of rl is B
  long long jumps=0; long long steps=0;
  for(long long e=0;e<maxe;e++){
    for(int i=0;i<60;i++)tp[E+i]=0; for(size_t i=0;i<RS.size();i++)tp[E+i]=RS[i]-48;
    int pos=E+RS.size(),hi=pos,st=1,arr=0,minpos=pos;
    while(1){
      if(st==2 && pos<=minpos && pos<=rl && ((E-10-pos)%12==0) && tp[pos]==1){
        // a jump: carry crosses all blocks; normal return
        jumps++; for(int i=0;i<12;i++)tp[pos-12+i]=J[i]-'0'; tp[pos]=0; st=0; minpos=pos;
        if(jumps<=60 || (jumps&(jumps-1))==0) {printf("jump %lld at event %lld steps %lld Rlen %d\n",jumps,e,steps,E-pos); fflush(stdout);}
        if(jumps>=maxj){printf("done\n");return 0;}
        continue;
      }
      int r=tp[pos]; int ns=NS[st][r];
      if(ns<0){printf("HALT event %lld jumps %lld pos %d (Rlen %d)\n",e,jumps,pos,E-pos);return 1;}
      tp[pos]=W[st][r]; pos+=D[st][r]; st=ns; steps++; if(pos<minpos)minpos=pos;
      if(pos<100){printf("tape full\n");return 2;}
      if(pos>hi){hi=pos;if(st==1&&++arr==3)break;}
      if(pos>=N-2){printf("RIGHT\n");return 2;}
    }
    if(pos!=E+(int)RS2.size()){printf("BAD end of event %lld\n",e);return 3;}
    for(size_t i=0;i<RS2.size();i++) if(tp[E+i]!=RS2[i]-'0'){printf("BAD RS2 %lld\n",e);return 3;}
    while(true){ bool isB=true; for(int i=0;i<12;i++) if(tp[rl-12+i]!=B[i]-'0'){isB=false;break;} if(isB)break; rl-=12; }
    // rl: also must not move right; check minpos left of rl modifications
    if(minpos<rl){ int a=rl; while(a>minpos) a-=12; for(int b=a;b<rl;b+=12){bool isB=true; for(int i=0;i<12;i++) if(tp[b+i]!=B[i]-'0'){isB=false;} if(!isB){rl=b;break;}} }
  }
  printf("events done, jumps %lld rl %d\n",jumps,E-rl);
}
