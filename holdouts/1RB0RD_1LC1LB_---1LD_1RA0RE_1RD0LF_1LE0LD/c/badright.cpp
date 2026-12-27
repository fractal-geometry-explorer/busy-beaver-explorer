/* badright M N: words p of at most M cells such that, for some left tape, goR L (p ...) halts after reading at most N cells of L and nothing beyond p.  Prints each shortest such p of up to 11 cells with a left word (nearest cell first). */
#include <bits/stdc++.h>
using namespace std;const char*M="1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD";int nx[12],wr[12],mv[12];const int O=200;int n;
bool rec(vector<char> t,int p,int s,int lo,int hi,int len,string&w){long g=0;while(1){if(p<lo){if(len>=n)return false;for(int x=0;x<2;x++){auto u=t;u[p]=x;string w2=w+(char)('0'+x);if(rec(u,p,s,p,hi,len+1,w2)){w=w2;return true;}}return false;}
 if(p>=hi)return false;int i=s*2+t[p];if(nx[i]<0)return true;t[p]=wr[i];p+=mv[i];s=nx[i];if(++g>200000)return false;}}
int main(int c,char**v){int m=atoi(v[1]);n=atoi(v[2]);for(int i=0;i<12;i++){const char*p=M+i/2*7+i%2*3;nx[i]=p[0]=='-'?-1:p[2]-'A';wr[i]=p[0]-'0';mv[i]=p[1]=='R'?1:-1;}
 vector<string> cur{""};for(int l=1;l<=m;l++){vector<string> nxt;printf("len %d:",l);int nb=0;for(auto&q:cur)for(char x:{'0','1'}){string p=q+x;vector<char> t(400,0);for(int i=0;i<l;i++)t[O+i]=p[i]-'0';string w;if(rec(t,O,3,O,O+l,0,w)){nb++;if(l<=11)printf(" %s(%s)",p.c_str(),w.c_str());}else nxt.push_back(p);}printf(" [%d bad, %zu open]\n",nb,nxt.size());cur=nxt;fflush(stdout);}
 if(c>3){FILE*f=fopen(v[3],"w");for(auto&q:cur)fprintf(f,"%s\n",q.c_str());fclose(f);}}
