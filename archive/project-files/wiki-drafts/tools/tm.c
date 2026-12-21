// fast TM sim: prints snapshots. usage: tm TNF maxsteps mode N
// mode 0: dump every step for first N steps: "pos state" + tape window later via python. Simpler: dump tape row per step.
// mode e: record rows at each new-record extent (left or right) or every k-th such event.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define T (1<<26)
unsigned char tape[T];
int main(int argc,char**argv){
  char*s=argv[1]; long long maxs=atoll(argv[2]); char mode=argv[3][0]; long long N=atoll(argv[4]);
  int nw[6][2],mv[6][2],ns[6][2];
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){char*t=s+q*7+b*3;
    if(t[2]=='-'||t[2]=='Z'||t[2]=='H'){ns[q][b]=-1;nw[q][b]=1;mv[q][b]=1;}
    else{nw[q][b]=t[0]-'0';mv[q][b]=t[1]=='R'?1:-1;ns[q][b]=t[2]-'A';}}
  long long p=T/2,lo=p,hi=p; int q=0; long long st=0;
  // output: rows "step state headpos lo hi" then bytes of tape[lo..hi]
  FILE*o=stdout; long long ev=0;
  while(st<maxs){
    int b=tape[p]; int nq=ns[q][b];
    if(mode=='s' && st<N){ fprintf(o,"R %lld %d %lld %lld %lld\n",st,q,p,lo,hi); fwrite(tape+lo,1,hi-lo+1,o); fputc('\n',o);}
    if(nq<0){fprintf(o,"HALT %lld\n",st);return 0;}
    tape[p]=nw[q][b]; p+=mv[q][b]; q=nq; st++;
    if(mode=='p' && st%N==0){fprintf(o,"R %lld %d %lld %lld %lld\n",st,q,p,lo,hi);fwrite(tape+lo,1,hi-lo+1,o);fputc('\n',o);}
    if(mode=='w' && p==hi){ev++; if(ev%N==0){fprintf(o,"R %lld %d %lld %lld %lld\n",st,q,p,lo,hi);fwrite(tape+lo,1,hi-lo+1,o);fputc('\n',o);}}
    if(mode=='v' && p==lo){ev++; if(ev%N==0){fprintf(o,"R %lld %d %lld %lld %lld\n",st,q,p,lo,hi);fwrite(tape+lo,1,hi-lo+1,o);fputc('\n',o);}}
    if(p<lo){lo=p; if(mode=='l'){ev++; if(ev%N==0){fprintf(o,"R %lld %d %lld %lld %lld\n",st,q,p,lo,hi);fwrite(tape+lo,1,hi-lo+1,o);fputc('\n',o);}}}
    if(p>hi){hi=p; if(mode=='r'){ev++; if(ev%N==0){fprintf(o,"R %lld %d %lld %lld %lld\n",st,q,p,lo,hi);fwrite(tape+lo,1,hi-lo+1,o);fputc('\n',o);}}}
    if(p<=1||p>=T-2){fprintf(o,"OUT %lld\n",st);return 0;}
    if(mode=='s'&&st>=N)return 0;
  }
  fprintf(o,"END %lld %lld %lld\n",st,lo,hi); return 0;
}
