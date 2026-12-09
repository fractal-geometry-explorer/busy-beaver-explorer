// gcc -O2 -o xcount xcount.c && ./xcount 17200000000
// xcount MAX: count steady X-configurations (GL A> t2 t2 t2 t5 ..., blank left of GL); print maximal streaks
#include <stdio.h>
#include <stdlib.h>
int W[6][2],Mv[6][2],Nx[6][2];
int main(int argc,char**v){char*m="1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA";for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*p=m+i*7+b*3;if(p[2]=='-'){Nx[i][b]=-1;}else{W[i][b]=p[0]-'0';Mv[i][b]=p[1]=='R'?1:-1;Nx[i][b]=p[2]-'A';}}
 long long max=atoll(v[1]); int SZ=1<<26; unsigned char*t=calloc(SZ,1); long h=SZ/2,lo=h; int s=0;
 const char*gl="10111110111110101010101010111011"; const char*want="01010010100101001010101010";
 long long first=-1,last=-1,streak=0,total=0;
 for(long long k=1;k<=max;k++){int b=t[h]; if(Nx[s][b]<0){printf("HALT %lld\n",k);return 0;} t[h]=W[s][b]; h+=Mv[s][b]; s=Nx[s][b]; if(h<lo)lo=h;
  if(s==0 && h-lo<40 && t[h-1]==1 && t[h-2]==1 && t[h-3]==0){
    int ok=1; for(int q=0;q<32;q++) if(t[h-32+q]!=gl[q]-'0'){ok=0;break;}
    for(int q=1;q<=4&&ok;q++) if(t[h-32-q]) ok=0;
    for(int q=0;q<26&&ok;q++) if(t[h+q]!=want[q]-'0') ok=0;
    if(ok){ total++; if(last>=0 && k-last < 3*(k-first)/(streak+1)+100000){streak++; last=k;} else { if(streak) printf("streak %lld..%lld cycles %lld\n",first,last,streak); first=last=k; streak=1;} }
  }}
 if(streak) printf("streak %lld..%lld cycles %lld\n",first,last,streak);
 printf("total X configurations %lld\n",total);
}
