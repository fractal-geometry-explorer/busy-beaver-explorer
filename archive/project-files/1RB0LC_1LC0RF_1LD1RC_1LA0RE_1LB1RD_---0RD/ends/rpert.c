// Right-end perturbation: run to S, at a left visit merge two blocks near the right end (offset OFF cells from hi) in a copy,
// then run both copies for TRIPS left visits; per visit print: trip, equal(left W cells), state crossing lo+60 leftward in each run.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define WW (1<<22)
typedef struct{unsigned char t[WW];long h,lo,hi;int st;long long i;} R;
int ns[6][2],mv[6][2],wr[6][2];
static R a,b;
static inline int step(R*r){int c=r->t[r->h],n=ns[r->st][c];if(n<0)return 0;r->t[r->h]=wr[r->st][c];r->h+=mv[r->st][c];r->st=n;if(r->h<r->lo)r->lo=r->h;if(r->h>r->hi)r->hi=r->h;r->i++;return 1;}
// run to next left visit; return state when crossing lo+60 leftwards
int visit(R*r){int arm=0,ms=-1;while(1){step(r);if(r->h-r->lo>80)arm=1; if(arm&&r->h==r->lo+60&&ms<0&&r->t[r->h+1]==1)ms=r->st; if(arm&&r->h<=r->lo+6)return ms;}}
int main(int c,char**v){char*tm=v[1];long long S=atoll(v[2]);int OFF=atoi(v[3]),TR=atoi(v[4]),W=atoi(v[5]);
for(int s=0;s<6;s++)for(int q=0;q<2;q++){char*p=tm+s*7+q*3;if(p[0]=='-'){ns[s][q]=-1;continue;}wr[s][q]=p[0]-'0';mv[s][q]=p[1]=='R'?1:-1;ns[s][q]=p[2]-'A';}
a.h=a.lo=a.hi=WW/2;a.st=0;while(a.i<S)step(&a);visit(&a);
memcpy(&b,&a,sizeof(R));
// find a block boundary near hi-OFF: pattern 1 0 1 1 1 ; merge by setting the 0 to 1 and removing one 1 ... instead flip: x where t[x]=0,t[x-1]=1,t[x+1]=1
long x=b.hi-OFF; while(!(b.t[x]==0&&b.t[x-1]==1&&b.t[x+1]==1))x--;
// merge blocks: 1^m 0 1^n 0 -> 1^(m+n+1) 0 : that's m+n+1 = 4k+3+4j+3+1 = 4(k+j+1)+3 ok
b.t[x]=1; // remove the zero; the tape now has one cell more of 1 — shift right part left by... keep length: drop the final 0 of the next block? simpler: accept length change by shifting
// shift cells x+1..hi left by 0: leaving as is gives 1^(m+n+1)0, legal. tape length unchanged.
fprintf(stderr,"merged at hi-%ld (lo..hi = %ld..%ld)\n",b.hi-x,a.lo-WW/2,a.hi-WW/2);
int first=-1;
for(int k=0;k<TR;k++){int ma=visit(&a),mb=visit(&b);
 int eq=(a.lo==b.lo)&&!memcmp(a.t+a.lo,b.t+b.lo,W);
 if(k<4){for(int q=0;q<W;q++)putchar(48+a.t[a.lo+q]);putchar(10);for(int q=0;q<W;q++)putchar(48+b.t[b.lo+q]);putchar(10);}
 printf("%d %c %c %s lo %ld %ld  h %ld %ld\n",k,ma<0?'-':'A'+ma,mb<0?'-':'A'+mb,eq?"same":"DIFF",a.lo-WW/2,b.lo-WW/2,a.h-a.lo,b.h-b.lo);}
}
