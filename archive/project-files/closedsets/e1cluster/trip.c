#include "tm.h"
// trip MACHINE RECNO: run to the RECNO-th C-record, then print tape snapshots each time the head turns, until the next C-record
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); int R=atoi(v[2]);
 long long SZ=1LL<<24; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0; int rec=0; int on=0; int lastd=0;
 for(long long i=0;;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("HALT\n");return 0;}
  long long ph=h; int d=m.d[q][y]; t[h]=m.w[q][y]; h+=d; q=s; if(h<lo)lo=h; if(h>hi)hi=h;
  if(on && d!=lastd){ printf("%c %6lld ",'A'+q,ph-lo); for(long long k=lo;k<=hi;k++){ if(k==ph) putchar('['); putchar('0'+t[k]); if(k==ph) putchar(']');} putchar('\n'); }
  lastd=d;
  if(ph==hi && h==hi-1 && q==2){ rec++; if(rec==R) on=1; else if(rec==R+1) return 0; } }}
