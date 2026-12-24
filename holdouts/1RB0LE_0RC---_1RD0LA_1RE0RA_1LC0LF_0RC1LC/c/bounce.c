// one bounce of 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC on a cell buffer.
// starts in state E at pos (the first blank right of the tape); stops when the head, in state E, steps right of every cell visited so far.
// returns 0 ok, 1 halt, 2 left edge reached, 3 right edge reached, 4 step limit
#include <stdint.h>
static const char*MS="1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC";
long bounce(uint8_t*t,long len,long pos,long maxsteps,long*out){
  int W[6][2],D[6][2],N[6][2];
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*x=MS+7*s+3*b; if(x[0]=='-'){N[s][b]=-1;W[s][b]=0;D[s][b]=0;continue;} W[s][b]=x[0]-'0';D[s][b]=x[1]=='R'?1:-1;N[s][b]=x[2]-'A';}
  long p=pos,hi=pos,lo=pos,st=0; int s=4;
  for(;;){
    int c=t[p]; if(N[s][c]<0){ out[0]=st; out[1]=lo; out[2]=p; return 1; }
    t[p]=W[s][c]; p+=D[s][c]; s=N[s][c]; st++;
    if(p<lo){ lo=p; if(p<0){ out[0]=st; out[1]=lo; out[2]=p; return 2; } }
    if(p>hi){ hi=p; if(p>=len){ out[0]=st; return 3; } if(s==4){ out[0]=st; out[1]=lo; out[2]=p; return 0; } }
    if(st>=maxsteps){ out[0]=st; return 4; }
  }
}
