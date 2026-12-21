// Unbatched family-X visit engine (mirrored tape, seven rules); samples the body's widget core.
// usage: wcat ROUND_FROM ROUND_TO SAMPLE   (prints distinct widget cores with counts)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 200000
static unsigned char t[N]; static long len; static long b; static long nvis=0, samp;
static const char *F="001110011001100110011001100110011001100011001011001100110011001100110011001100110011001100";
typedef struct {char s[256]; long c;} E; static E tab[1<<16]; static int ntab=0;
static void add(const char*s){ for(int k=0;k<ntab;k++) if(!strcmp(tab[k].s,s)){tab[k].c++;return;} if(ntab<(1<<16)){strncpy(tab[ntab].s,s,255);tab[ntab].c=1;ntab++;} }
static void core(void){
  // parse body t[b..len) : tokens D=1100 o=0110 i=0010 (cost0), Z=0 (1), '1' (100); allow start offsets via phase prefixes
  long n=len-b; if(n<=0){add("empty");return;}
  static int best[N+8]; static char ch[N+8];
  long m=n+8; // pad zeros
  #define C(j) ((j)<n? t[b+(j)] : 0)
  best[m]=0; ch[m]=0;
  for(long j=m-1;j>=0;j--){
    int all0=1; for(long k=j;k<m;k++) if(C(k)){all0=0;break;}
    if(all0){best[j]=0;ch[j]='E';continue;}
    best[j]=1<<29; ch[j]=0;
    if(j+4<=m){
      int a=C(j),bb=C(j+1),c=C(j+2),d=C(j+3);
      char tk=0; if(a==1&&bb==1&&c==0&&d==0)tk='D'; else if(a==0&&bb==1&&c==1&&d==0)tk='o'; else if(a==0&&bb==0&&c==1&&d==0)tk='i';
      if(tk&&best[j+4]<best[j]){best[j]=best[j+4];ch[j]=tk;}
    }
    int lc=C(j)?100:1; if(best[j+1]+lc<best[j]){best[j]=best[j+1]+lc;ch[j]=C(j)?'1':'Z';}
  }
  char toks[N/2]; long nt=0; for(long j=0;j<m&&ch[j]!='E';){toks[nt++]=ch[j]; j+= (ch[j]=='1'||ch[j]=='Z')?1:4;}
  // first loose token after position 0, last loose token
  long lo=-1,hi=-1; for(long k=1;k<nt;k++) if(toks[k]=='1'||toks[k]=='Z'){ if(lo<0)lo=k; hi=k; }
  char out[512]; int o=0;
  out[o++]=toks[0]; out[o++]='|';
  if(lo<0){ strcpy(out+o,"none"); add(out); return; }
  long s=lo-1<1?1:lo-1, e=hi+2>nt?nt:hi+2;
  if(lo==1) out[o++]='^';
  char prev=0; for(long k=s;k<e&&o<500;k++){ char c=toks[k]; if((c=='D'||c=='o'||c=='i')&&c==prev&&o>0&&out[o-1]=='+') continue; if((c=='D'||c=='o'||c=='i')&&c==prev){out[o++]='+';continue;} out[o++]=c; prev=c; }
  if(hi+2>=nt) out[o++]='$';
  out[o]=0; add(out);
}
static void V(long i){
  if(i+8>=N){fprintf(stderr,"tape\n");exit(1);}
  if(i+8>len) len=i+8;
  nvis++; if(i>=b && samp && nvis%samp==0) core();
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
