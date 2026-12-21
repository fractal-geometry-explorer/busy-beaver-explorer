// turns FROM TO: print big turning points: step, pos-lo, state, when head direction reverses after moving >= 100 cells one way
#include <stdio.h>
#include <stdlib.h>
int W[6][2],Mv[6][2],Nx[6][2];
int main(int argc,char**v){char*m="1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA";for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*p=m+i*7+b*3;if(p[2]=='-'){Nx[i][b]=-1;}else{W[i][b]=p[0]-'0';Mv[i][b]=p[1]=='R'?1:-1;Nx[i][b]=p[2]-'A';}}
 long long from=atoll(v[1]),to=atoll(v[2]); int SZ=1<<26; unsigned char*t=calloc(SZ,1); long h=SZ/2,lo=h,hi=h; int s=0;
 long ext=h; int dir=0; long long extk=0; int exts=0;
 for(long long k=1;k<=to;k++){int b=t[h]; t[h]=W[s][b]; h+=Mv[s][b]; s=Nx[s][b]; if(h<lo)lo=h; if(h>hi)hi=h;
   if(dir>=0){ if(h>ext){ext=h;extk=k;exts=s;} else if(h<ext-100){ if(k>=from) printf("R-turn %lld pos %ld (hi %ld) st %c\n",extk,ext-lo,hi-lo,'A'+exts); dir=-1; ext=h;extk=k;}}
   else { if(h<ext){ext=h;extk=k;exts=s;} else if(h>ext+100){ if(k>=from) printf("L-turn %lld pos %ld st %c\n",extk,ext-lo,'A'+exts); dir=1; ext=h;extk=k;}}
 }}
