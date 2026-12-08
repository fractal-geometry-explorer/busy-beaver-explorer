// dump TABLE START  t1 t2 ... : at each step t print "t st nl lbits nr rbits" (list-sim form, trimmed; bits first element first)
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  const char*t=argv[1]; int st=argv[2][0]-'A';
  int W[6][2],M[6][2],Q[6][2];
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=t+s*7+b*3; if(p[2]=='-'){Q[s][b]=-1;continue;} W[s][b]=p[0]-'0';M[s][b]=p[1]=='R'?1:-1;Q[s][b]=p[2]-'A';}
  long SZ=1<<26; unsigned char*tp=calloc(SZ,1); long h=SZ/2,lo=h,hi=h; long long i=0;
  for(int a=3;a<argc;a++){ long long T=atoll(argv[a]);
    for(;i<T;i++){int b=tp[h]; int q=Q[st][b]; if(q<0){printf("HALT %lld\n",i);return 1;} tp[h]=W[st][b]; h+=M[st][b]; st=q; if(h<lo)lo=h; if(h>hi)hi=h;}
    long le=lo; while(le<h && tp[le]==0) le++;  // left list: h-1 down to le
    long re=hi; while(re>=h && tp[re]==0) re--;
    printf("%lld %c ",T,'A'+st);
    if(le>=h) printf("-"); else for(long k=h-1;k>=le;k--)putchar('0'+tp[k]);
    putchar(' ');
    if(re<h) printf("-"); else for(long k=h;k<=re;k++)putchar('0'+tp[k]);
    putchar('\n');
  }
}
