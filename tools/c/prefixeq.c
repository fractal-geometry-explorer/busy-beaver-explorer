/* prefixeq A B STEPS: at each left-record event (side 0) of A, run B to its first left-record event whose tape is at
   least as long, check that A's tape lo..hi is a prefix of B's, and print B's remaining suffix and both states */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W (1LL<<30)
typedef struct{unsigned char*T;long long h,lo,hi,st;int q,last,wr[8][2],dr[8][2],nx[8][2];}M;
void init(M*m,const char*s){int ns=(strlen(s)+1)/7;for(int a=0;a<ns;a++)for(int y=0;y<2;y++){const char*t=s+7*a+3*y;if(t[2]=='-')m->nx[a][y]=-1;else{m->wr[a][y]=t[0]-'0';m->dr[a][y]=t[1]=='R'?1:-1;m->nx[a][y]=t[2]-'A';}}
 m->T=calloc(W,1);m->h=m->lo=m->hi=W/2;m->st=0;m->q=0;m->last=-1;}
int nextev(M*m,long long cap){while(m->st<cap){int y=m->T[m->h],n=m->nx[m->q][y];if(n<0)return -1;m->T[m->h]=m->wr[m->q][y];m->h+=m->dr[m->q][y];m->q=n;m->st++;
 if(m->h<m->lo){m->lo=m->h;if(m->last!=0){m->last=0;return 0;}}else if(m->h>m->hi){m->hi=m->h;if(m->hi>W-2)return -3;if(m->last!=1){m->last=1;}}}return -2;}
int main(int c,char**v){M a,b;init(&a,v[1]);init(&b,v[2]);long long cap=atoll(v[3]);
 int i=0,ok=0,eb=0;
 for(;;){int ea=nextev(&a,cap);while(ea==0&&eb==0&&b.hi-b.lo<a.hi-a.lo+1)eb=nextev(&b,cap);if(ea!=0||eb!=0){printf("stop %d %d\n",ea,eb);break;}
  long long la=a.hi-a.lo+1,lb=b.hi-b.lo+1;int eq=lb>=la&&memcmp(a.T+a.lo,b.T+b.lo,la)==0;ok+=eq;
  char suf[64]={0};for(long long k=0;k<lb-la&&k<60;k++)suf[k]='0'+b.T[b.lo+la+k];
  fflush(stdout);printf("%d A %c B %c headA %lld headB %lld lenA %lld lenB %lld prefix %d suffix %s stepsA %lld stepsB %lld\n",++i,'A'+a.q,'A'+b.q,a.h-a.lo,b.h-b.lo,la,lb,eq,suf,a.st,b.st);}
 printf("equal %d of %d\n",ok,i);}
