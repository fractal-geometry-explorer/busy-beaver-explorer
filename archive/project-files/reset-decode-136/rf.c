// rf TM infile nsteps [flipfile]: read "t state headidx cells", apply flips (cell indices), run nsteps, print "t state headidx cells" (re-based); also reports max head index reached
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<21)
unsigned char tape[N]; int W[6][2],M[6][2],S[6][2]; char buf[N];
int main(int argc,char**argv){const char*tm=argv[1];
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=tm+s*7+b*3; if(p[2]=='-'){W[s][b]=-1;continue;} W[s][b]=p[0]-'0';M[s][b]=p[1]=='R'?1:-1;S[s][b]=p[2]-'A';}
  FILE*f=fopen(argv[2],"r"); long long t; char st; long long h; fscanf(f,"%lld %c %lld %s",&t,&st,&h,buf); fclose(f);
  long long n=strlen(buf), base=N/2-n/2; for(long long i=0;i<n;i++) tape[base+i]=buf[i]-'0';
  for(int a=4;a<argc;a++){ long long c=atoll(argv[a]); tape[base+c]^=1; }
  long long pos=base+h,lo=base,hi=base+n-1; int s=st-'A'; long long ns=atoll(argv[3]);
  long long stopp=getenv("STOPP")?atoll(getenv("STOPP")):(1LL<<60); int stops=getenv("STOPS")?getenv("STOPS")[0]-'A':0; int stopr=getenv("STOPR")?atoi(getenv("STOPR")):1; long long k;
  for(k=0;;k++){int b=tape[pos]; if(k>=ns*20) break; if(k>=ns && (stopp==(1LL<<60) || (pos-base==stopp && s==stops && b==stopr))) break; if(W[s][b]<0){printf("HALT %lld\n",t+k);return 0;} tape[pos]=W[s][b];pos+=M[s][b];s=S[s][b]; if(pos<lo)lo=pos; if(pos>hi)hi=pos;}
  printf("%lld %c %lld %lld ",t+k,'A'+s,pos-lo, lo-base); for(long long i=lo;i<=hi;i++) putchar('0'+tape[i]); putchar('\n');
}
