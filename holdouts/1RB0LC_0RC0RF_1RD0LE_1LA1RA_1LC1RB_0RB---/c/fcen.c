// Census of state F for 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---: every time the head is in F, the 12 cells left of
// it and the 9 cells from it on, counted by pattern.  F reading 1 is the halting transition.
// usage: cc -O2 -o fcen fcen.c && ./fcen STEPS | sort        (2^29 cells of tape; enough for 3e9 steps)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int T[12][3]={{1,1,1},{0,-1,2},{0,1,2},{0,1,5},{1,1,3},{0,-1,4},{1,-1,0},{1,1,0},{1,-1,2},{1,1,1},{0,1,1},{0,0,-1}};
int main(int c,char**v){ uint64_t lim=strtoull(v[1],0,10); size_t N=1u<<28; unsigned char*tp=calloc(2*N,1); size_t pos=N; int st=0;
  static char keys[4096][40]; static uint64_t cnt[4096], first[4096]; int nk=0;
  for(uint64_t t=0;t<lim;t++){
    if(st==5){ char k[40]; int j=0; for(int i=-12;i<=8;i++){ if(i==0){k[j++]='F';k[j++]='>';} k[j++]='0'+tp[pos+i]; } k[j]=0;
      int f=-1; for(int i=0;i<nk;i++) if(!strcmp(keys[i],k)){f=i;break;} if(f<0){f=nk++; strcpy(keys[f],k); first[f]=t;} cnt[f]++; }
    int*x=T[2*st+tp[pos]]; if(x[2]<0){printf("HALT %llu\n",(unsigned long long)t);break;} tp[pos]=x[0]; pos+=x[1]; st=x[2]; }
  for(int i=0;i<nk;i++) printf("%s %llu first %llu\n",keys[i],(unsigned long long)cnt[i],(unsigned long long)first[i]);
}
