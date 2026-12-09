// at each D-at-left-end moment print the chunk list: words of tokens (a=1^1 0, b=1^3 0, digit k for 1^k 0, Ek for final 1^k), blocks (ba)^n
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<27)
unsigned char tape[N]; int T[6][2][3]; int tk[1<<22];
int main(int argc,char**argv){
  char*m=argv[1]; double maxd=atof(argv[2]); long long max=(long long)maxd; 
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){char*t=m+7*s+3*b; if(t[0]=='-'){T[s][b][0]=-1;continue;} T[s][b][0]=t[0]-'0';T[s][b][1]=t[1]=='R'?1:-1;T[s][b][2]=t[2]-'A';}
  long long h=N/2,lo=h,hi=h; int st=0;
  for(long long k=0;k<max;k++){
    if(st==3 && h<=lo && tape[h]==0){
      long long e=hi; while(e>h&&tape[e]==0)e--;
      int nt=0; long long i=h+1; 
      while(i<=e){ int c=0; while(i<=e&&tape[i]==1){c++;i++;} if(i<=e){tk[nt++]=c; i++;} else tk[nt++]=-c; }
      printf("%lld ",k);
      int j=0; char w[4096]; int wl=0; w[0]=0;
      while(j<nt){
        if(tk[j]==3&&j+1<nt&&tk[j+1]==1){int n=0; while(j+1<nt&&tk[j]==3&&tk[j+1]==1){n++;j+=2;} printf("%s^%d ",w,n); wl=0;w[0]=0;}
        else { int x=tk[j]; if(wl<4000){ if(x==1)wl+=sprintf(w+wl,"a"); else if(x==3)wl+=sprintf(w+wl,"b"); else if(x<0)wl+=sprintf(w+wl,"E%d",-x); else wl+=sprintf(w+wl,"<%d>",x);} j++; }
      }
      printf("%s\n",w);
    }
    int x=tape[h]; int*tr=T[st][x]; if(tr[0]<0){printf("HALT %lld\n",k);return 0;}
    tape[h]=tr[0]; h+=tr[1]; st=tr[2]; if(h<lo)lo=h; if(h>hi)hi=h;
  }
}
