// edgedepth START STEPS OUT [TAPEFILE]: plain cell-by-cell run of the twin sweepers' table; one line per visit to the left edge:
// how far from the edge the head went since the last visit, the step, the tape width.  TAPEFILE: start tape, head on its first cell.
#include <stdio.h>
#include <stdlib.h>
#define N (1<<25)
static unsigned char t[N];
int main(int c,char**v){const char*m="1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA";int nx[12],wr[12],mv[12];
for(int i=0;i<12;i++){const char*p=m+i/2*7+i%2*3;if(p[0]=='-'){nx[i]=-1;continue;}wr[i]=p[0]-'0';mv[i]=p[1]=='R'?1:-1;nx[i]=p[2]-'A';}
int s=v[1][0]-'A';long S=atof(v[2]);FILE*o=fopen(v[3],"w");int h=N/2,lo=h,hi=h;
if(c>4){FILE*f=fopen(v[4],"r");int ch;while((ch=fgetc(f))=='0'||ch=='1')t[hi++]=ch-'0';hi--;}
int away=0,depth=0;long k;for(k=0;k<S;k++){int i=s*2+t[h];if(nx[i]<0){puts("HALT");break;}t[h]=wr[i];h+=mv[i];s=nx[i];if(h<lo)lo=h;if(h>hi)hi=h;
if(h<4||h>N-4){puts("out of tape");break;}
int d=h-lo;if(d<6){if(away){fprintf(o,"%d %ld %d\n",depth,k,hi-lo+1);away=0;}depth=0;}else{if(d>depth)depth=d;if(d>14)away=1;}}
printf("%s steps %ld width %d\n",v[1],k,hi-lo+1);}
