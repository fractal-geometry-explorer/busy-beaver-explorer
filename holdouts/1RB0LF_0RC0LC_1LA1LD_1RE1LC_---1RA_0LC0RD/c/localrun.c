/* Used by py/jumprun.py.  Runs the table from "tape 010111 B>" (the tape is a 0/1 string; left of it blank, or an edge
   the head may not cross) until npass more visits to new cells on the right in state B.  Returns the length of the new
   tape written to out, or -1 halt, -2 crossed the left edge, -3 out of room, -4 step limit. */
#include <string.h>
#include <stdlib.h>
static const int W[6][2]={{1,0},{0,0},{1,1},{1,1},{0,1},{0,0}},D[6][2]={{1,-1},{1,-1},{-1,-1},{1,-1},{0,1},{-1,1}},
 NX[6][2]={{1,5},{2,2},{0,3},{4,2},{-1,0},{2,3}};
long localrun(const char*in,long len,int blankleft,int npass,char*out,long cap,long long maxs,long long*steps){
  unsigned char*t=calloc(cap,1);long b0=2000,p=b0+len,lo=b0,hi=p;int s=1;long long k=0;long r=-4;
  for(long i=0;i<len;i++)t[b0+i]=in[i]-'0';
  for(;k<maxs;k++){int b=t[p];if(NX[s][b]<0){r=-1;break;}
    t[p]=W[s][b];p+=D[s][b];s=NX[s][b];
    if(p<lo){if(!blankleft){r=-2;break;}lo=p;if(p<2){r=-3;break;}}
    if(p>hi){hi=p;if(p>cap-3){r=-3;break;}if(s==1&&--npass==0){k++;r=0;break;}}}
  if(r==0){for(long i=lo;i<hi;i++)out[i-lo]='0'+t[i];r=hi-lo;}
  *steps=k;free(t);return r;}
