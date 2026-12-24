// one_step: for each tape on stdin (cells from the cell under the head; the machine starts in state B), run until the K-th next
// left-end tape (B reads a 0 left of every 1) and print that tape in words (a = 10, b = 110, else the single cell), or HALT / TIMEOUT.
// With ALL = 1 every left-end tape up to the K-th is printed. A line "A" is the blank tape started in state A.
// usage: one_step MAXSTEPS [K] [ALL]
#include <bits/stdc++.h>
using namespace std;
int W[6][2]={{1,-1},{1,0},{0,0},{1,1},{1,1},{1,1}}, Mv[6][2]={{1,0},{1,-1},{-1,1},{-1,-1},{1,1},{1,1}}, S[6][2]={{1,-1},{2,3},{1,4},{1,2},{3,5},{3,0}};
int main(int argc,char**argv){ long long maxs=atoll(argv[1]); int K=argc>2?atoi(argv[2]):1; bool all=argc>3&&atoi(argv[3]); string r; int L=1<<17; vector<char> t(L);
  while(getline(cin,r)){ fill(t.begin(),t.end(),0); int p=L/2,lo=p,hi=p+r.size(); for(size_t k=0;k<r.size();k++) t[p+k]=r[k]-'0'; int s=1; if(!r.empty()&&r[0]==65){ s=0; t[p]=0; } int k=0; bool done=false;
    for(long long st=0;st<maxs;st++){ int rd=t[p]; if(s==0&&rd==1){ puts("HALT"); done=true; break; }
      if(s==1&&rd==0&&st>0){ int q=lo; while(q<=hi&&!t[q])q++; if(p<q){ k++; if(all||k==K){
           string o; int e=hi; while(e>p&&!t[e])e--; int qq=p+1;
           while(qq<=e){ char tk; if(t[qq]&&t[qq+1]&&!t[qq+2]){tk='b';qq+=3;} else if(t[qq]&&!t[qq+1]&&qq+1<=e){tk='a';qq+=2;} else {tk=t[qq]?'1':'0'; qq++;} o+=tk; }
           puts(o.c_str()); } if(k==K){ done=true; break; } } }
      t[p]=W[s][rd]; p+=Mv[s][rd]; s=S[s][rd]; if(p<lo)lo=p; if(p>hi)hi=p; if(p<8||p>L-8) break; }
    if(!done) puts(all?"END":"TIMEOUT"); } }
