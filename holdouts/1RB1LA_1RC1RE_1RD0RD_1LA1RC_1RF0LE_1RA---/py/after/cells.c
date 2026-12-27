// Runs the machine cell by cell on the row in the file argv[1] (head at its right end, state D, blank tape right of it).
// After a packet has gone left of the row it stops when the head leaves the region (up to the last checkpoint) to the right, and prints the region.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int a,char**v){ // file: "Zleft" string of region cells ; head starts on the right end (blank, state D, checkpoint)
 static char T[]="1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---"; FILE*f=fopen(v[1],"r"); static char b[1<<20]; if(fscanf(f,"%s",b)!=1)return 1; long n=strlen(b),Z=1000,N=1<<26;
 unsigned char*t=calloc(N,1); for(long i=0;i<n;i++)t[Z+i]=b[i]-'0'; long p=Z+n,low=Z+(strchr(b,'1')-b); int q=3; unsigned long k=0,trips=0; int W[6][2],M[6][2],Q[6][2];
 for(int i=0;i<6;i++)for(int s=0;s<2;s++){char*c=T+i*7+s*3;W[i][s]=c[0]-'0';M[i][s]=c[1]=='R'?1:-1;Q[i][s]=c[2]=='-'?-1:c[2]-'A';}
 long B=0,hi=p,ck=0; long mn=low;
 while(1){ int s=t[p]; if(q==3&&!s&&p>=hi){ trips++; ck=p; } if(Q[q][s]<0){printf("HALT %lu\n",k);return 0;} if(p<low&&!B){B=ck-Z-6;printf("collapse after %lu trips, region %ld\n",trips,B);}
  if(p<mn)mn=p; t[p]=W[q][s]; if(p>hi)hi=p; p+=M[q][s]; q=Q[q][s]; k++; if(B){ static long pp; if(pp==Z+B-1&&p==Z+B){printf("%c %lu leftmost read %ld\n",'A'+q,k,mn-Z); for(long i=0;i<B;i++)putchar('0'+t[Z+i]); puts(""); return 0;} pp=p; } }
}
