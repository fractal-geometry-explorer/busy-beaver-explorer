// dump STEPS : print "pos_head-lo state tape" after STEPS
#include <stdio.h>
#include <stdlib.h>
int W[6][2],Mv[6][2],Nx[6][2];
int main(int argc,char**v){char*m="1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA";for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*p=m+i*7+b*3;if(p[2]=='-'){Nx[i][b]=-1;}else{W[i][b]=p[0]-'0';Mv[i][b]=p[1]=='R'?1:-1;Nx[i][b]=p[2]-'A';}}
 long long st=atoll(v[1]); int SZ=1<<26; unsigned char*t=calloc(SZ,1); long h=SZ/2,lo=h,hi=h; int s=0;
 for(long long k=1;k<=st;k++){int b=t[h]; if(Nx[s][b]<0){printf("HALT\n");return 1;} t[h]=W[s][b]; h+=Mv[s][b]; s=Nx[s][b]; if(h<lo)lo=h; if(h>hi)hi=h;}
 printf("%ld %c ",h-lo,'A'+s); for(long q=lo;q<=hi;q++)putchar('0'+t[q]); putchar('\n');}
