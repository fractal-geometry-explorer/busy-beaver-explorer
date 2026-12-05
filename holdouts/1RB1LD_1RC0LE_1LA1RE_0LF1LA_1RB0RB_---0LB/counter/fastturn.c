// usage: fastturn INIT MAXTURNS EVERY WORDBLOCKS [VFROM VCOUNT [NMAX [EXPANDAT [DUMPAT DUMPFILE]]]]
// (STOPEV=k in the environment: stop k turns after the first event.)
// Direct simulation of 1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB with the block of ones kept short.
// At each turnaround (tape W 1^n C>0, blank beyond) the block is shortened by 6 while n > NMAX;
// the counter's dynamics depends on n only through n mod 6 (checked), and the true step count is
// recovered as simulated steps + (8/3)*(N_true - n) per turn.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,1},{1,0},{1,1},{0,1},{1,0},{-1,0}};
int M[6][2]={{1,-1},{1,-1},{-1,1},{-1,-1},{1,1},{0,-1}};
int S[6][2]={{1,3},{2,4},{0,4},{5,0},{1,1},{-1,1}};
long long SZ; unsigned char *t;
static char buf[3000000];
typedef unsigned __int128 u128;
void pr128(u128 x){char s[50];int i=49;s[i]=0;if(!x){printf("0");return;}while(x){s[--i]='0'+(int)(x%10);x/=10;}printf("%s",s+i);}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); if(fscanf(f,"%s",buf)!=1)return 1; int rle=(buf[0]=='R'); int hoff; char sc; long long Ntrue; char stepsbuf[64];
  if(fscanf(f,"%d %c %lld %63s",&hoff,&sc,&Ntrue,stepsbuf)!=4)return 1; fclose(f);
  long long maxturns=atoll(argv[2]); long long every=atoll(argv[3]); int wlen=atoi(argv[4]); int NMAX=argc>7?atoi(argv[7]):48;
  u128 steps=0; for(char*q=stepsbuf;*q;q++)steps=steps*10+(*q-'0');
  long long expandat = argc>8?atoll(argv[8]):-1; SZ = (expandat>=0)? (long long)4e6 + (Ntrue + 3*expandat + 3000000LL) : 4000000; t=calloc(SZ,1);
  int base=2000000; int L=0;
  if(!rle){ L=strlen(buf); for(int i=0;i<L;i++)t[base+i]=buf[i]-'0'; }
  else { char*q=buf+1; while(*q){ int v=*q-'0'; q++; long long len=strtoll(q,&q,10); for(long long i=0;i<len;i++)t[base+L+i]=v; L+=len; if(*q==',')q++; } }
  int p=base+hoff,s=sc-'A',mx=p,mn=p; long long tk=0; int lastb=-1, reach=p; long long D=0; // D = Ntrue - nsmall
  { int b=p-1; while(t[b])b--; D=Ntrue-(p-1-b); lastb=b; }
  u128 extra=0; long long stopat=-1;
  while(tk<maxturns && (stopat<0||tk<stopat)){
    int r=t[p]; if(s==5&&r==0){printf("HALT turn %lld pos %d steps~",tk,p-base); pr128(steps+extra); printf("\n"); return 0;}
    t[p]=W[s][r]; p+=M[s][r]; s=S[s][r]; steps++;
    if(p<reach)reach=p; if(p<mn){mn=p; }
    if(p>mx)mx=p;
    if(p<5||p>SZ-5000){printf("tape overflow\n");return 1;}
    if(s==2&&t[p]==0&&p==mx&&t[p-1]==1){
      tk++;
      extra += (u128)(16*(D/6));   // per-turn correction for the cut block
      int b=p-1; while(t[b])b--; int n=p-1-b;
      int bad=0; for(int i=p;i<p+8;i++)if(t[i])bad=1;
      if(b!=lastb||bad){ if(getenv("STOPEV")&&stopat<0) stopat=tk+atoll(getenv("STOPEV")); printf("EVENT turn %lld: b %d -> %d, n %d, rightclean %d\n",tk,lastb-base,b-base,n,!bad); lastb=b;}
      Ntrue=n+D;
      if(tk==expandat){ long long add=D; for(long long i=0;i<add;i++)t[p+i]=1; p+=add; mx=p; D=0; NMAX=2000000000; printf("expanded block to %lld\n",Ntrue); }
      if(n>NMAX && !bad){ for(int i=0;i<6;i++)t[p-1-i]=0; p-=6; mx=p; D+=6; }
      if(argc>9 && tk==atoll(argv[9])){ FILE*g=fopen(argv[10],"w"); fprintf(g,"R"); int lo=(mn<base?mn:base); int i=lo; int first=1; while(i<p){int v=t[i],j=i; while(j<p&&t[j]==v)j++; fprintf(g,"%s%d%d",first?"":",",v,j-i); first=0; i=j;} fprintf(g,"\n%d C %lld ",p-lo,Ntrue); { u128 x=steps+extra; char sb[50];int k=49;sb[k]=0; if(!x)sb[--k]='0'; while(x){sb[--k]='0'+(int)(x%10);x/=10;} fprintf(g,"%s\n",sb+k);} fclose(g); printf("dumped turn %lld\n",tk); }
      if(tk%every==0 || (argc>5 && tk>=atoll(argv[5]) && tk<atoll(argv[5])+atoll(argv[6]))){
        printf("turn %lld N %lld steps ",tk,Ntrue); pr128(steps+extra);
        printf(" b %d mn %d reach %d : ",b-base,mn-base,b-reach+1);
        int st=b-3*wlen+1; if(st<mn-3)st=mn-3; while((b-st+1)%3)st++;
        for(int i=st;i<=b;i+=3){int x=t[i],y=t[i+1],z=t[i+2]; putchar(x&&y&&!z?'a':(x&&y&&z?'b':(!x&&!y&&!z?'_':'?')));}
        printf("\n"); fflush(stdout); reach=p;
      }
    }
  }
  printf("end turns %lld\n",tk);
}
