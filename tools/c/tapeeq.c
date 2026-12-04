/* tapeeq X Y STEPS SIDE: at every record-alternation event where both machines are on SIDE, compare the whole tapes
   (cells lo..hi, aligned at the left end; the head's cell is compared after the write). Counts equal events. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W (1LL<<28)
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
int main(int c,char**v){ M x,y; init(&x,v[1]); init(&y,v[2]); long long T=atoll(v[3]); int SIDE=atoi(v[4]);
  long long ev=0,cmp=0,eq=0,maxdiff=0; int states[8][8]={{0}};
  for(;;){ int a=next(&x,T), b=next(&y,T); if(a<0||b<0){printf("stop %d %d\n",a,b);break;} ev++;
    if(a!=b){ printf("side mismatch at event %lld\n",ev); break; }
    if(a!=SIDE) continue; cmp++;
    long long nx=x.hi-x.lo, ny=y.hi-y.lo, n=nx<ny?nx:ny, d=0;
    for(long long i=0;i<=n;i++) d+= x.t[x.lo+i]!=y.t[y.lo+i];
    d+= (nx>ny?nx-ny:ny-nx);
    if(d==0) eq++; if(d>maxdiff) maxdiff=d; states[x.st][y.st]++;
  }
  printf("events %lld compared %lld tapes equal %lld max differing cells %lld steps %lld %lld width %lld\nstate pairs:",ev,cmp,eq,maxdiff,x.steps,y.steps,x.hi-x.lo);
  for(int i=0;i<8;i++)for(int j=0;j<8;j++) if(states[i][j]) printf(" %c%c:%d",'A'+i,'A'+j,states[i][j]); printf("\n");
}
