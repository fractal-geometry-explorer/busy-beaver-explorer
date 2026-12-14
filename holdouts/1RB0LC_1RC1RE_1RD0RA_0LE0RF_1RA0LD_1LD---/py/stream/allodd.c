#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// like nest.c but prints compact info: n r ndig f allodd first head(4 tokens)
int W[6][2]={{1,0},{1,1},{1,0},{0,0},{1,0},{1,-1}};
int Mv[6][2]={{1,-1},{1,1},{1,1},{-1,1},{1,-1},{-1,0}};
int Nx[6][2]={{1,2},{2,4},{3,0},{4,5},{0,3},{3,-1}};
static long dig[1<<22];
int main(int argc,char**argv){
  long N=1<<25; unsigned char*t=calloc(N,1);
  long p=N/4; int r=atoi(argv[1]); char*ds=argv[2]; char*T=argv[3]; long long maxn=atoll(argv[4]);
  long i=p; for(int k=0;k<r;k++)t[i++]=1;
  // ds: comma list, allow "1x2686" repetition syntax
  for(char*c=ds;*c;){int d=strtol(c,&c,10); int rep=1; if(*c=='x'){c++; rep=strtol(c,&c,10);} if(*c==',')c++; for(int q=0;q<rep;q++){ t[i++]=0; for(int k=0;k<3*d+2;k++)t[i++]=1;}}
  p=i; for(char*c=T;*c;c++) t[i++]=*c-'0';
  int st=3; long hi=i+2; long pmin=p-100; long long n=0,lastR=-100; int armed=1;
  long lo=N/4-5;
  while(n<maxn){
    int b=t[p];
    if(Nx[st][b]<0){printf("HALT %lld\n",n);return 0;}
    int armed_now=(p-pmin>=3); if(armed_now)armed=1;
    if(armed&&st==3&&b==0&&t[p-1]==1&&n-lastR<14){
      long q=p-1,L=0; while(t[q]){L++;q--;}
      if(L>=2&&(L-2)%3==0){
        armed=0; pmin=p;
        // parse left
        long z=lo; while(!t[z])z++; long rr=0; while(t[z]){rr++;z++;}
        long nd=0; int bad=0;
        while(z<p){ if(t[z]!=0){bad=1;break;} z++; long LL=0; while(t[z]){LL++;z++;} if((LL-2)%3||LL<2){bad=1;break;} dig[nd++]=(LL-2)/3; }
        int ao=1; if(!bad) for(long k=0;k<nd;k++) if(dig[k]%2==0){ao=0;break;}
        if(!bad && rr%3==0 && ao){
          long e=nd; while(e>0&&dig[e-1]==1)e--; int f=(e>0&&dig[e-1]==0);
          int allodd=1; for(long k=0;k<nd;k++) if(dig[k]%2==0){allodd=0;break;}
          printf("%lld r%ld n%ld f%d o%d [",n,rr,nd,f,allodd); for(long k=0;k<nd&&k<25;k++)printf("%ld,",dig[k]); printf("] |");
          // head tokens of S = t[p+1..]
          long s=p+1; int tok=0;
          while(tok<14 && s<=hi+2){ long zz=0; while(t[s]==0 && zz<5 && s<=hi+2){zz++;s++;} long a=0; while(t[s]==1&&t[s+1]==0){a++;s+=2;}
            if(zz==0&&a==0){ if(t[s]==1){printf(" o");s++;tok++;continue;} else break; }
            if(zz>2) printf(" Z%ld",zz-2);
            printf(" %c%ld", zz>=2?'D':(zz==1?'H':'A'), a); tok++;
            if(s>hi+1)break; }
          printf("\n");
        }
      }
    }
    t[p]=W[st][b]; int mv=Mv[st][b]; st=Nx[st][b]; p+=mv; n++;
    if(p>hi)hi=p; if(p<pmin)pmin=p; if(mv==1)lastR=n; if(p<lo)lo=p-2;
    if(p<5||p>N-5){printf("OOB\n");return 1;}
  }
  return 0;
}
