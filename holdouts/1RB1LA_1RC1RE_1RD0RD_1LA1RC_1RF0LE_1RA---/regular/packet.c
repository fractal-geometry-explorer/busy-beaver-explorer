// one packet through a string (or one trip at the right end); cells are '0'/'1' chars; returns packets passed on, or -1.  *n: length afterwards
static const char W[6][2]={{'1','1'},{'1','1'},{'1','0'},{'1','1'},{'1','0'},{'1',0}};
static const int D[6][2]={{1,-1},{1,1},{1,1},{-1,1},{1,-1},{1,0}},Q[6][2]={{1,0},{2,4},{3,3},{0,2},{5,4},{0,0}};
#include <string.h>
int go(char*t,int*n,int i,int q,int left,int ck){int end=*n,off=0,p=0,hi=end-1;if(ck)while(t[hi]=='0')hi--;
 // off: cells cut at the left so far (t+off is the current start)
 for(long k=0;k<200000000L;k++){
  if(i>=end){if(ck||q!=3)return -1;*n=end;return p;}
  if(i<off+12)return -1;
  if(left&&i==off+12&&q==4&&!memcmp(t+off+12,"1000111110",10)){off+=4;memcpy(t+off,"101011101011101011",18);i=off+18;q=3;p++;continue;}
  char y=t[i];
  if(ck&&q==3&&y=='0'&&i==hi+1&&!memcmp(t+i-9,"011111111",9)){*n=i;return p;}
  int b=y-'0';if(q==5&&b)return -1;
  t[i]=W[q][b];if(i>hi&&t[i]=='1')hi=i;i+=D[q][b];q=Q[q][b];}
 return -1;}
// maximal repeats: for every period p<=pmax list [i,j) with j-i-p>=need(p); out triples, returns count
int reps(const char*s,int n,int pmax,int*out,int mx){int c=0;for(int p=1;p<=pmax&&p*60<=n;p++){int need=59*p>200?59*p:200-p;int st=0;
  for(int k=0;k<=n-p;k++){if(k==n-p||s[k]!=s[k+p]){if(k-st>=need&&c<mx){out[3*c]=st;out[3*c+1]=k+p;out[3*c+2]=p;c++;}st=k+1;}}}
 return c;}
