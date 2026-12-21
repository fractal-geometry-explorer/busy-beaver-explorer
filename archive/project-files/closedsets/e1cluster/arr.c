#include "tm.h"
// during each trip (between C-records), when the leftmost head position mn first drops to within 3 cells right of a
// feature (double cell at p,p+1, p<mn), print: arrival key = state + 8 cells around, gap to previous feature passed
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]);
 long long SZ=1LL<<26; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0; long long mn=h; long long lastf=-1;
 for(long long i=0;i<N;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("HALT\n");return 0;}
  long long ph=h; t[h]=m.w[q][y]; h+=m.d[q][y]; q=s; if(h<lo)lo=h; if(h>hi)hi=h;
  if(h<mn){ mn=h; // check if a feature sits at h-2,h-1 (double) 
     if(h-2>=lo && t[h-2]==t[h-1] && !(t[h]==t[h-1]) ){ printf("%c %d%d|%d%d%d%d gapprev %lld\n",'A'+q,t[h-2],t[h-1],t[h],t[h+1],t[h+2],t[h+3], lastf<0?-1:lastf-(h-2)); lastf=h-2; } }
  if(ph==hi && h==hi-1 && q==2){ printf("REC\n"); mn=h; lastf=-1; } }}
