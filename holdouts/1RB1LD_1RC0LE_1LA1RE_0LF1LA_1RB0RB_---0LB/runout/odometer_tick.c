// 1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB: the tick map of the era counter (runout/README.md), started at 0.
// usage: odometer_tick T out.bin   (writes the low 128 bits after N ticks, N = 0..T-1, as 16-byte words)
// dump low-128-bit states of the tick map orbit of 0: state after N ticks, N=0..T-1
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
int main(int c,char**v){ long long T=atoll(v[1]); unsigned char b[400]={0};
 FILE*f=fopen(v[2],"wb");
 for(long long n=0;n<T;n++){
  u128 s=0; for(int i=127;i>=0;i--) s=(s<<1)|b[i]; fwrite(&s,16,1,f);
  int j=0; for(;;){ while(b[j]){b[j]=0;j++;} b[j]=1; int k=j+1; while(b[k])k++; if(j>390||k>390){fprintf(stderr,"overflow\n");return 1;}
   if(((k-j-1)&1)==0)break; j=k+1; }
 } fclose(f); }
