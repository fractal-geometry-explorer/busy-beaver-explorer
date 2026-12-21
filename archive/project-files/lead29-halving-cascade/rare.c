// print context at each occurrence of (state,sym) event; args: machine steps state sym maxprint
#include <stdio.h>
#include <stdlib.h>
#define N (1<<24)
static unsigned char tape[N];
int main(int c,char**v){
  const char*m=v[1]; long long steps=atoll(v[2]); int S=v[3][0]-'A', Y=atoi(v[4]); long long maxp=atoll(v[5]);
  int wr[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+s*7+r*3; if(p[2]=='-'){nx[s][r]=-1;continue;} wr[s][r]=p[0]-'0'; mv[s][r]=p[1]=='R'?1:-1; nx[s][r]=p[2]-'A';}
  long long pos=N/2, lo=pos, hi=pos; int st=0; long long np=0;
  for(long long t=1;t<=steps;t++){
    int r=tape[pos];
    if(st==S && r==Y && np<maxp){ np++;
      int seg=0; for(long long i=lo;i<pos;i++) if(tape[i]==tape[i+1]) seg++;
      int segs=seg; for(long long i=pos;i<hi;i++) if(tape[i]==tape[i+1]) segs++;
      printf("%lld off=%lld/%lld seg=%d/%d ",t,pos-lo,hi-lo,seg,segs);
      for(long long i=pos-12;i<pos;i++)putchar('0'+tape[i]); printf("[%c]",'A'+st); for(long long i=pos;i<pos+12;i++)putchar('0'+tape[i]); putchar('\n');
    }
    if(nx[st][r]<0){printf("HALT %lld\n",t);break;}
    tape[pos]=wr[st][r]; pos+=mv[st][r]; st=nx[st][r];
    if(pos<lo)lo=pos; if(pos>hi)hi=pos;
  }
}
