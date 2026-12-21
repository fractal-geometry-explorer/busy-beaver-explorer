// Unbatched family-X visit engine (mirrored tape, seven rules); samples the body's widget core.
// usage: wcat ROUND_FROM ROUND_TO SAMPLE   (prints distinct widget cores with counts)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 200000
static unsigned char t[N]; static long len; static long b; static long nvis=0, samp;
static const char *F="001110011001100110011001100110011001100011001011001100110011001100110011001100110011001100";
typedef struct {char s[256]; long c;} E; static E tab[1<<16]; static int ntab=0;
static int hidx[1<<20];
static unsigned hsh(const char*s){unsigned h=2166136261u; while(*s){h^=(unsigned char)*s++; h*=16777619u;} return h;}
static void add(const char*s){ unsigned h=hsh(s)&((1<<20)-1); while(hidx[h]){ E*e=&tab[hidx[h]-1]; if(!strcmp(e->s,s)){e->c++;return;} h=(h+1)&((1<<20)-1);} if(ntab<(1<<16)-1){strncpy(tab[ntab].s,s,255);tab[ntab].c=1;ntab++;hidx[h]=ntab;} }
static int K=32;
static void core(long i){
  long n=len; while(n>0&&t[n-1]==0)n--;
  if(i < n-K) return;
  char out[300]; long s0=n-K<0?0:n-K; int o=0;
  for(long j=s0;j<n;j++) out[o++]='0'+t[j];
  out[o]=0; add(out);
}
static void V(long i){
  if(i+8>=N){fprintf(stderr,"tape\n");exit(1);}
  if(i+8>len) len=i+8;
  nvis++; core(i);
  unsigned char *p=t+i;
  if(p[0]==1){
    if(p[1]==1&&p[2]==0&&p[3]==0){V(i+4);V(i+4);return;}
    if(p[1]==1&&p[2]==0&&p[3]==1&&p[4]==1&&p[5]==0&&p[6]==0){V(i+7); p[0]=1;p[1]=1;p[2]=0;p[3]=0;p[4]=1;p[5]=1;p[6]=0; V(i+4);return;}
    fprintf(stderr,"halt window at %ld\n",i);exit(2);
  }
  if(p[1]==1){p[0]=0;p[1]=0;return;}
  if(p[2]==0){p[0]=0;p[1]=1;p[2]=1;return;}
  if(p[3]==0){p[0]=0;p[1]=1;p[2]=1;p[3]=0;V(i+4);return;}
  if(p[3]==1&&p[4]==0){p[0]=0;p[1]=1;p[2]=1;p[3]=0;p[4]=0;V(i+5);return;}
  if(p[3]==1&&p[4]==1&&p[5]==0&&p[6]==0){p[0]=0;p[1]=1;p[2]=1;p[3]=0;p[4]=1;p[5]=1;p[6]=0;V(i+7);return;}
  fprintf(stderr,"halt window at %ld\n",i);exit(2);
}
int main(int argc,char**argv){
  int R0=atoi(argv[1]),R1=atoi(argv[2]); samp=atol(argv[3]); K=samp;
  const char*s4="0011100"; len=7; for(int k=0;k<7;k++)t[k]=s4[k]-'0';
  b=1L<<40;
  for(int r=4;r<R1;r++){
    if(r>=R0 && r%4==0){ long m=0; while(!memcmp(t+5*m,"\0\0\1\1\0",5))m++; 
      for(int k=0;k<90;k++) if(t[5*m+k]!=F[k]-'0'){fprintf(stderr,"front mismatch at round %d\n",r);exit(3);} b=5*m+90; }
    else if(b<(1L<<40)) b++;
    V(0); memmove(t+1,t,len); t[0]=0; len++; while(len>0&&t[len-1]==0)len--;
  }
  for(int k=0;k<ntab;k++) printf("%ld %s\n",tab[k].c,tab[k].s);
  fprintf(stderr,"visits %ld\n",nvis);
}
