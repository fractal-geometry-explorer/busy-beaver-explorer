// Remains left by the merged counter of 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA (top digit 2, n digits 2, lowest digit 1)
// when it overflows on blank tape and the machine returns to the restart configuration L0 C> r. Plain simulation.
// With P3_CKPT=file in the environment the run saves its state there (bit-packed tape, every 5 minutes) and resumes
// from it; with P3_DEADLINE=unix-seconds it saves and exits with code 75 at that time.
// usage: p3rem n [W=64]   prints "G-W <d>" and the runs of r after the first mark (0^G REM...), as  REM: 1^7 0^1 ...
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
static const char *TM="1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA";
static unsigned char *t; static long N;
static long put(long p,const char*s){for(;*s;s++)if(*s=='0'||*s=='1')t[p++]=*s-'0';return p;}
static long putrun(long p,int sym,long k){for(long i=0;i<k;i++)t[p++]=sym;return p;}
int main(int c,char**v){long n=atol(v[1]),W=c>2?atol(v[2]):64;N=4096+1400+W+20*n+(1L<<16);t=calloc(N,1);long base=2048;
 // P0 = 1^3 0 1^2 0 1^5 0 ; block 1^1322 0 1^2 0 ; wall 1^W ; 0 ; top digit 2 ; D2^n ; D1 ; 0 1
 long p=put(base,"111011011111""0");p=putrun(p,1,1322);p=put(p,"0110");p=putrun(p,1,W);long wallend=p;
 p=put(p,"0");p=put(p,"0111011");for(long i=0;i<n;i++)p=put(p,"0111011");p=put(p,"01110111");p=put(p,"01");
 static const char*L0="1110110111110""11111111111111111""00""1110""1110""110""1110""1110""1";long l0=strlen(L0);
 long q=p;int st=2;unsigned long long s=0;
 const char*CK=getenv("P3_CKPT");time_t dead=getenv("P3_DEADLINE")?(time_t)atol(getenv("P3_DEADLINE")):0,lastck=time(0);
 if(CK){FILE*f=fopen(CK,"rb");if(f){long a,b,cN,cq;int cst;unsigned long long cs;
   if(fscanf(f,"%ld %ld %ld %ld %d %llu\n",&a,&b,&cN,&cq,&cst,&cs)==6&&a==n&&b==W&&cN==N){unsigned char*pk=malloc(N/8+1);
     if(fread(pk,1,N/8+1,f)==(size_t)(N/8+1)){for(long i=0;i<N;i++)t[i]=(pk[i>>3]>>(i&7))&1;q=cq;st=cst;s=cs;fprintf(stderr,"resumed at step %llu\n",s);}free(pk);}
   fclose(f);}}
 for(;;){
  for(long k=0;k<(1L<<28);k++,s++){
   if(st==2&&q<base+200&&t[q]==0&&t[q-1]==1){int ok=1;for(long i=0;i<l0;i++)if(t[q-l0+i]!=L0[i]-'0'){ok=0;break;}if(ok&&s>0)goto done;}
   int b=t[q];const char*e=TM+st*7+b*3;if(e[0]=='-'){printf("HALT\n");return 2;}
   t[q]=e[0]-'0';q+=e[1]=='R'?1:-1;st=e[2]-'A';if(q<=0||q>=N-1){printf("oob q=%ld N=%ld s=%llu\n",q,N,s);return 1;}}
  if(CK){time_t now=time(0);int stop=dead&&now>=dead;if(stop||now-lastck>=300){lastck=now;
    char tmp[4096];snprintf(tmp,4096,"%s.tmp",CK);FILE*f=fopen(tmp,"wb");unsigned char*pk=calloc(N/8+1,1);
    for(long i=0;i<N;i++)if(t[i])pk[i>>3]|=1<<(i&7);
    fprintf(f,"%ld %ld %ld %ld %d %llu\n",n,W,N,q,st,s);fwrite(pk,1,N/8+1,f);fclose(f);free(pk);rename(tmp,CK);}
   if(stop)return 75;}}
 done: if(CK)remove(CK);
 // r = tape from q on: 0^a 1^6 0^G REM
 long hi=N-1;while(hi>q&&!t[hi])hi--;
 long i=q;long a=0;while(t[i]==0){a++;i++;}long m=0;while(t[i]==1){m++;i++;}long G=0;while(t[i]==0){G++;i++;}
 printf("steps %llu first %ld mark %ld G-W %ld\nREM:",s,a,m,G-W);
 while(i<=hi){int sym=t[i];long k=0;while(i<=hi&&t[i]==sym){k++;i++;}printf(" %d^%ld",sym,k);}printf("\n");return 0;}
