/* evcmp X Y STEPS SX SY SIDE: run X and Y event by event (record alternations). At every event where X is on SIDE
   (0/1; 2 = all), compare the lists of 1-run lengths: X_run*SY == Y_run*SX for all runs except the last.
   Prints counts of agreeing events and the first disagreement. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W (1LL<<27)
typedef struct { unsigned char *t; long long h,lo,hi; int st,last; int wr[8][2],dr[8][2],nx[8][2]; long long steps; } M;
static void init(M*m,const char*s){ m->t=calloc(W,1); m->h=m->lo=m->hi=W/2; m->st=0; m->last=-1; m->steps=0;
  int ns=(strlen(s)+1)/7; for(int a=0;a<ns;a++)for(int y=0;y<2;y++){const char*t=s+7*a+3*y;
    if(t[2]=='-'||t[2]<'A'||t[2]>='A'+ns){m->nx[a][y]=-1;} else{m->wr[a][y]=t[0]-'0';m->dr[a][y]=t[1]=='R'?1:-1;m->nx[a][y]=t[2]-'A';}}}
static int next(M*m,long long cap){
  while(m->steps<cap){ int y=m->t[m->h]; int n=m->nx[m->st][y]; if(n<0) return -1;
    m->t[m->h]=m->wr[m->st][y]; m->h+=m->dr[m->st][y]; m->st=n; m->steps++;
    if(m->h<m->lo){m->lo=m->h; if(m->lo<4) return -3; if(m->last!=0){m->last=0; return 0;}}
    else if(m->h>m->hi){m->hi=m->h; if(m->hi>W-4) return -3; if(m->last!=1){m->last=1;return 1;}} }
  return -2; }
static int runs(M*m,long long*o){ int n=0; long long p=m->lo; while(p<=m->hi){int c=m->t[p]; long long q=p; while(q<=m->hi&&m->t[q]==c)q++; if(c) o[n++]=q-p; p=q;} return n; }
static long long ox[1<<22],oy[1<<22];
int main(int c,char**v){ M x,y; init(&x,v[1]); init(&y,v[2]); long long T=atoll(v[3]); int SX=atoi(v[4]),SY=atoi(v[5]),SIDE=atoi(v[6]);
  long long ev=0,cmp=0,good=0; long long firstbad=-1,lastbad=-1;
  for(;;){ int a=next(&x,T), b=next(&y,T); if(a<0||b<0){printf("stop %d %d\n",a,b);break;} ev++;
    if(a!=b){ if(firstbad<0)firstbad=ev; lastbad=ev; continue; }
    if(SIDE!=2 && a!=SIDE) continue;
    cmp++; int nx=runs(&x,ox), ny=runs(&y,oy); int mn=(nx<ny?nx:ny)-1, g=0;
    for(int i=0;i<mn;i++) if(ox[i]*SY==oy[i]*SX) g++;
    if(abs(nx-ny)<=1 && g==mn) good++; else { if(firstbad<0) firstbad=ev; lastbad=ev; }
  }
  printf("events %lld compared %lld agree %lld firstbad %lld lastbad %lld steps %lld %lld\n",ev,cmp,good,firstbad,lastbad,x.steps,y.steps);
}
