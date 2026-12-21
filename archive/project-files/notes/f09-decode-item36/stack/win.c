#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// read words (digits) and print distinct k-windows with '^' padding and '$' end
#define HS (1<<22)
char *keys[HS];
int main(int c,char**v){int k=atoi(v[1]); static char line[1<<27]; long nd=0;
 while(fgets(line,sizeof line,stdin)){ int n=strlen(line); if(line[n-1]=='\n')line[--n]=0;
  static char s[1<<27]; int m=0; for(int i=0;i<k-1;i++)s[m++]='^'; memcpy(s+m,line,n); m+=n; s[m++]='$';
  for(int i=0;i+k<=m;i++){ unsigned long h=0; for(int j=0;j<k;j++)h=h*131+s[i+j]; h=(h*0x9E3779B97F4A7C15ULL)>>42;
    while(keys[h] && strncmp(keys[h],s+i,k))h=(h+1)&(HS-1);
    if(!keys[h]){keys[h]=strndup(s+i,k);nd++;} } }
 for(long h=0;h<HS;h++)if(keys[h])puts(keys[h]); fprintf(stderr,"%ld\n",nd);}
