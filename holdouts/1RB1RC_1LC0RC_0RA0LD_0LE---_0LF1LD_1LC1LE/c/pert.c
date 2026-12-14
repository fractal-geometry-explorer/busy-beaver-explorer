// pert: perturb one block of the real tape at a bounce and run on; see README, "Walls meeting walls".
// pert: run blank tape to step S0, then at that moment (head at a bounce, state C, new leftmost) perturb block #j
// (counted from the left end, in tokens) by delta a's, then run up to N more steps; report halt step or none.
// usage: pert S0 j delta N
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int TW[6][2],TD[6][2],TS[6][2];
int main(int argc,char**argv){
  const char*M="1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE";
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=M+7*i+3*r; if(t[2]=='-'){TS[i][r]=-1;continue;} TW[i][r]=t[0]-'0';TD[i][r]=t[1]=='R'?1:-1;TS[i][r]=t[2]-'A';}
  long long S0=atoll(argv[1]); int J=atoi(argv[2]); int delta=atoi(argv[3]); long long N=atoll(argv[4]);
  long SZ=1<<27; unsigned char*tp=calloc(SZ,1); unsigned char*t2=calloc(SZ,1); long h=SZ/2,lo=h,hi=h; int s=0; long long st=0;
  for(;;st++){
    int r=tp[h]; if(TS[s][r]<0){printf("HALT-before %lld\n",st);return 0;}
    tp[h]=TW[s][r]; h+=TD[s][r]; s=TS[s][r]; if(h>hi)hi=h;
    if(h<lo){lo=h; if(st>=S0 && s==2) break;}
  }
  // tokenize, find block J
  long e=hi+2; while(!tp[e])e--;
  long i=lo; int blk=0; long bstart=-1,bend=-1; 
  while(i<=e){ long j=i; while(j<=e && tp[j]==1&&tp[j+1]==0) j+=2; if(j>i){blk++; if(blk==J){bstart=i;bend=j;break;} i=j;} else i++; }
  if(bstart<0){printf("NOBLOCK\n");return 0;}
  long len=(bend-bstart)/2; if(len+delta<1){printf("TOOSHORT\n");return 0;}
  // rebuild tape: copy [lo,bend) then delta change
  memset(t2,0,SZ); long off=0; 
  for(long k=lo;k<bend;k++) t2[k+off]=tp[k];
  if(delta>0){ for(int d=0;d<delta;d++){t2[bend+off]=1;t2[bend+off+1]=0;off+=2;} }
  else off=2*delta;
  for(long k=bend;k<=e+2;k++) t2[k+off]=tp[k];
  tp=t2; e+=off;
  long long st1=st;
  if(getenv("DUMP")){FILE*f=fopen(getenv("DUMP"),"w"); fprintf(f,"%c %ld\n",'A'+s,h-lo); for(long k=lo;k<=e+2;k++)fputc('0'+tp[k],f); fputc('\n',f); fclose(f);}
  for(long long k=0;k<N;k++){
    int r=tp[h]; if(TS[s][r]<0){printf("HALT %lld after %lld block %d len %ld delta %d\n",st1,k,J,len,delta); if(getenv("SHOW")){long a=h-60; for(long q=a;q<h+60;q++)putchar('0'+tp[q]); printf("\n%*s^ state %c\n",60,"",'A'+s);}return 0;}
    tp[h]=TW[s][r]; h+=TD[s][r]; s=TS[s][r];
    if(h<=10||h>=SZ-10){printf("EDGE\n");return 0;}
  }
  printf("NONE %lld block %d len %ld delta %d\n",st1,J,len,delta);
}
