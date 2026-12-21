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
static void core(long i){
  if(t[i]==0&&t[i+1]==0&&t[i+2]==1&&t[i+3]==1&&t[i+4]==0) return;
  long n=len-i; while(n>0 && t[i+n-1]==0) n--;
  static int best[N+16]; static signed char ch[N+16];
  long m=n; for(long j=m;j<m+9;j++){best[j]=0;ch[j]=0;}
  #define C(j) ((j)<n? t[i+(j)] : 0)
  for(long j=m-1;j>=0;j--){
    best[j]=1<<29; ch[j]=-1;
    int a=C(j),bb=C(j+1),c=C(j+2),d=C(j+3);
    char tk=0; if(a==1&&bb==1&&c==0&&d==0)tk='D'; else if(a==0&&bb==1&&c==1&&d==0)tk='o'; else if(a==0&&bb==0&&c==1&&d==0)tk='i';
    if(tk&&best[j+4]<best[j]){best[j]=best[j+4];ch[j]=tk;}
    int wd=a*4+bb*2+c; // widgets 110=6 011=3 001=1 000=0 010=2
    if((wd==6||wd==3||wd==1||wd==0||wd==2) && best[j+3]+1<best[j]){best[j]=best[j+3]+1;ch[j]='0'+wd;}
    if(a==0 && best[j+1]+3<best[j]){best[j]=best[j+1]+3;ch[j]='Z';}
  }
  char out[600]; int o=0; long j=0;
  if(n==0){add("blank");return;}
  if(best[0]>=(1<<29)){ add("NOPARSE"); return; }
  char prev=0;
  while(j<n && o<590){
    char c=ch[j];
    if(c=='D'||c=='o'||c=='i'){ if(prev!='T'){out[o++]='T';prev='T';} j+=4; }
    else if(c=='Z'){ out[o++]='z'; prev='z'; j+=1; }
    else { int wd=c-'0'; out[o++]='['; out[o++]='0'+((wd>>2)&1); out[o++]='0'+((wd>>1)&1); out[o++]='0'+(wd&1); out[o++]=']'; prev=']'; j+=3; }
  }
  out[o]=0; add(out);
}
static void V(long i){
  if(i+8>=N){fprintf(stderr,"tape\n");exit(1);}
  if(i+8>len) len=i+8;
  nvis++; if(samp && nvis%samp==0) core(i);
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
  int R0=atoi(argv[1]),R1=atoi(argv[2]); samp=atol(argv[3]);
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
