// dec: at each bounce (new leftmost head position) print tokenized tape: blocks as numbers, separators as strings
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int TW[6][2],TD[6][2],TS[6][2];
int main(int argc,char**argv){
  const char*M="1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE";
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=M+7*i+3*r; if(t[2]=='-'){TS[i][r]=-1;continue;} TW[i][r]=t[0]-'0';TD[i][r]=t[1]=='R'?1:-1;TS[i][r]=t[2]-'A';}
  long long N=atoll(argv[1]); long long every=argc>2?atoll(argv[2]):1; long long from=argc>3?atoll(argv[3]):0;
  long SZ=1<<26; unsigned char*tp=calloc(SZ,1); long h=SZ/2,lo=h,hi=h; int s=0; long long nb=0, cb=0;
  if(getenv("LOAD")){FILE*f=fopen(getenv("LOAD"),"r"); char c; long off; fscanf(f,"%c %ld\n",&c,&off); s=c-'A'; long i=0; int ch; while((ch=fgetc(f))=='0'||ch=='1'){tp[lo+i]=ch-'0'; i++;} hi=lo+i; h=lo+off; fclose(f);}
  for(long long st=0;st<N;st++){
    int r=tp[h]; if(TS[s][r]<0){printf("HALT %lld\n",st);return 0;}
    tp[h]=TW[s][r]; h+=TD[s][r]; s=TS[s][r];
    if(h>hi)hi=h;
    if(h<lo){lo=h; nb++;
      if(s==2) cb++; if(st>=from && s==2 && cb%every==0){
        printf("%lld %lld %ld %c:",st,cb,lo-SZ/2,'A'+s);
        long i=lo, e=hi; while(e>lo&&!tp[e])e--;
        while(i<=e){
          long j=i; while(j+1<=e+1 && tp[j]==1&&tp[j+1]==0) j+=2;
          if(j>i){printf(" %ld",(j-i)/2); i=j;}
          else {printf(" ."); while(i<=e && !(tp[i]==1&&tp[i+1]==0)){putchar('0'+tp[i]); i++;}}
        }
        putchar('\n');
      }
    }
  }
}
