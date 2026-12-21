// For each H CfgR event (src orientation) find if some O configuration has the same tape outside a window of radius W around H's head.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define N (1<<23)
int EX=2;
typedef struct {int w,d,q;} Tr;
void parse(const char*s,Tr T[6][2],int fl){for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=s+7*i+3*b; if(t[2]=='-'){T[i][b].q=-1;continue;} T[i][b].w=t[0]-'0';int d=t[1]=='R'?1:-1; T[i][b].d=fl?-d:d; T[i][b].q=t[2]-'A';}}
uint64_t *Z; Tr TH[6][2],TO[6][2];
uint64_t zh(long i){uint64_t x=i*0x9E3779B97F4A7C15ULL; x^=x>>31; x*=0xBF58476D1CE4E5B9ULL; x^=x>>29; return x|1;}
typedef struct {uint64_t key; int p; long ev; int hit;} E;
E*tab; long tabn; long cap=1<<24;
long hidx(uint64_t k){return (k*0x9E3779B97F4A7C15ULL)>>40;}
int main(int argc,char**argv){
  long maxH=atol(argv[1]), maxO=atol(argv[2]); int W=atoi(argv[3]); EX=atoi(argv[4]);
  parse("1RB1RA_1LC0RE_1LD1LB_1RA0LE_1RA0LF_0LB---",TH,0);
  parse("1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE",TO,1);
  unsigned char*t=calloc(N,1); long h=N/2; int q=2; uint64_t tot=0;
  tab=calloc(cap,sizeof(E)); long nev=0;
  // pass 1: H
  for(long s=0;s<maxH;s++){
    Tr a=TH[q][t[h]]; if(a.q<0){printf("H halt\n");break;}
    if(t[h]!=a.w){ if(a.w) tot+=zh(h); else tot-=zh(h);} t[h]=a.w; h+=a.d; q=a.q;
    if(q==0&&t[h]==0&&t[h+1]==1&&t[h+2]==0&&t[h+3]==0){
      uint64_t w=0; for(long i=h-W;i<=h+W;i++) if(t[i]) w+=zh(i);
      uint64_t k=(tot-w)^((uint64_t)h*0x1234567ULL);
      long j=hidx(k); while(tab[j].key && tab[j].key!=k) j=(j+1)&(cap-1);
      if(!tab[j].key){tab[j].key=k;tab[j].p=h;tab[j].ev=nev++;}
    }
  }
  printf("H events %ld\n",nev);
  // pass 2: O
  unsigned char*u=calloc(N,1); h=N/2; q=0; tot=0; long hits=0; long mn=N/2;
  for(long s=0;s<maxO;s++){
    Tr a=TO[q][u[h]]; if(a.q<0){printf("O halt\n");break;}
    if(u[h]!=a.w){ if(a.w) tot+=zh(h); else tot-=zh(h);} u[h]=a.w; h+=a.d; q=a.q; if(h<mn)mn=h;
    uint64_t ex=0; for(long i=mn;i<mn+EX;i++) if(u[i]) ex+=zh(i);
    for(long p=h-W;p<=h+W;p++){
      uint64_t w=ex; for(long i=p-W;i<=p+W;i++) if(u[i] && i>=mn+EX) w+=zh(i);
      uint64_t k=(tot-w)^((uint64_t)p*0x1234567ULL);
      long j=hidx(k); while(tab[j].key && tab[j].key!=k) j=(j+1)&(cap-1);
      if(tab[j].key && !tab[j].hit){tab[j].hit=1;hits++;}
    }
  }
  // report hit fraction and first misses
  long miss=0; long firstmiss=-1;
  for(long j=0;j<cap;j++) if(tab[j].key && !tab[j].hit){miss++; if(firstmiss<0||tab[j].ev<firstmiss) firstmiss=tab[j].ev;}
  printf("W %d hits %ld miss %ld firstmiss ev %ld\n",W,hits,miss,firstmiss);
}
