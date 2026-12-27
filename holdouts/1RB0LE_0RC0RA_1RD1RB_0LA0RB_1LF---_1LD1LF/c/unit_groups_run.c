// 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: the group chain (py/unit_groups.py) for many rounds.
// Stops with a message if an r reaches the left end, if `bb` is written, or if two units do not pair.  Start state on stdin:
//   gcc -O2 -o groups_run unit_groups_run.c && (cd ../py && python3 unit_hostile.py start) | ./groups_run 20000000 [GAPS]
// GAPS: file for the gaps between groups of size 1, one byte each.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef struct{int8_t b,h;int16_t pad;int d;int nx,pv;}G;
static G*g;static long cap=60000000;static int cnt=0,first,last;static long x;static int prev=0,rep=1,wait;
static FILE*f;static int gap=0;static int deep=0,md=0;static long L=0,aa=0,run=0,maxrun=0;
static void add(int b,int d,int h){g[cnt].b=b;g[cnt].d=d;g[cnt].h=h;g[cnt].nx=-1;g[cnt].pv=cnt?last:-1;if(cnt)g[last].nx=cnt;else first=0;last=cnt++;
 gap++;if(b==1){if(f)fputc(gap,f);gap=0;}}
static void endl_(int z){L++;int u=4;if(z==prev){if(z==1){printf("bb!\n");exit(1);}u=rep;rep=8-rep;aa++;if(run>maxrun)maxrun=run;run=0;}else run++;prev=z;
 if(!wait)wait=u;else{if(u<wait){printf("bad pair\n");exit(1);}add(wait,(u-wait)/3,0);wait=0;}}
int main(int c,char**v){long R=atol(v[1]);g=malloc(cap*sizeof(G));if(c>2)f=fopen(v[2],"wb");int n0;FILE*q=stdin;fscanf(q,"%ld %d %d",&x,&wait,&n0);
 while(n0--){int b,d,h;fscanf(q,"%d %d %d",&b,&d,&h);add(b,d,h);if(h)deep=cnt-1;}
 long minx=x,maxsteps=0;long L0=0,a0=0;double mn=9;
 static int sg[100000],sz[100000];
 for(long n=1;n<=R&&cnt<cap-100;n++){x--;int sp=0;sg[sp]=first;sz[sp++]=2;long dep=0;
  while(sp){int k=sg[--sp],z=sz[sp];
   while(1){
    if(k<0){if(z==2){printf("r at left end\n");exit(1);}endl_(z);break;}
    if(z!=2&&k>deep){k=-1;continue;}G*p=g+k;
    if(!p->h){if(z==2){p->h=1;z=0;if(k>deep)deep=k;} k=p->nx;continue;}
    if(z==1){p->h=0;z=2;k=p->nx;continue;}
    int r=z==2;int l=p->nx;
    if(p->b>1){p->b--;p->h=r;sg[sp]=l;sz[sp++]=2;z=1;k=l;continue;}
    if(p->pv>=0){g[p->pv].nx=l;g[p->pv].d+=p->d;}else{first=l;x+=3*p->d;}
    if(l>=0)g[l].pv=p->pv;else{printf("last died\n");exit(1);}
    sg[sp]=l;sz[sp++]=r?2:0;z=1;k=l;
   }}
  if(x<minx)minx=x;while(deep>first&&!g[deep].h&&g[deep].pv>=0)deep=g[deep].pv;{int q=deep,d=0;while(q!=first&&d<9999){q=g[q].pv;d++;}if(d>md)md=d;}
  if(n%2000==0){double s=2.0*(aa-a0)/(L-L0);if(s<mn)mn=s;L0=L;a0=aa;}
  if(n%(R/5)==0)printf("n %ld x %ld min x %ld letters %ld supply %.4f lowest over 2000 rounds %.4f longest letters without aa %ld depth %d\n",n,x,minx,L,2.0*aa/L,mn,maxrun,md),fflush(stdout);
 }}
