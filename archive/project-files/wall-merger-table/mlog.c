// log, at every ordinary sample where some inner gap first becomes <=1, the neighbouring gaps
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<25)
static unsigned char tape[N];
int tr[6][2][3];
void parse(const char*s){ for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*t=s+q*7+b*3; if(t[2]=='-'){tr[q][b][2]=-1;continue;} tr[q][b][0]=t[0]-'0'; tr[q][b][1]=t[1]=='R'?1:-1; tr[q][b][2]=t[2]-'A';}}
static const char *P[6] = {"1001", "1001100", "100110", "10011", "10010", "0"};
int main(int argc,char**argv){ parse(argv[1]); long long max=atoll(argv[2]);
 int h=N/2, lo=h, hi=h, st=0; long long n=0; int prevflag[4096]={0};
 while(n<max){ int b=tape[h]; if(tr[st][b][2]<0){printf("HALT %lld\n",n);return 0;} tape[h]=tr[st][b][0]; h+=tr[st][b][1]; st=tr[st][b][2]; n++;
  if(h<lo)lo=h; if(h>hi)hi=h;
  if(st==3&&h==lo&&tape[h]==1){
    // parse
    long long gaps[4096]; char walls[4096][32]; int nw=0; long long run=0; int p=lo; char w[64]; int wl=0; int ok=1;
    while(p<=hi){ if(p+3<=hi+3&&tape[p]==1&&!tape[p+1]&&!tape[p+2]&&!tape[p+3]){ if(wl){w[wl]=0; if(nw<4096){strncpy(walls[nw],w,31);gaps[nw]=run;} nw++; run=0; wl=0;} run++; p+=4; continue;}
      if(wl<63) w[wl++]='0'+tape[p]; else ok=0; p++; }
    // gaps[i] = run before wall i; inner gaps i>=1
    for(int i=1;i<nw&&i<4096;i++){ int f=gaps[i]<=1; if(f&&!prevflag[i]){ printf("%lld wall %d/%d gap %lld  left %lld right %lld  shapes %s|%s\n",n,i,nw,gaps[i],gaps[i-1],(i+1<nw?gaps[i+1]:-1),walls[i-1],walls[i]); }
    }
    for(int i=0;i<4096;i++) prevflag[i]=(i<nw&&i>0)?gaps[i]<=1:0;
  }}
}
