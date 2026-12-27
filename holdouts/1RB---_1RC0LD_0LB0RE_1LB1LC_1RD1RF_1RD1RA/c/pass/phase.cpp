// phase: for each tape on stdin (cells from the head's cell, state B; a line "A" = blank tape from state A), print one line per event until
// the K-th left-end event: "T left|q r|right" at each turn to the right that ends a leftward run of at least MINRUN cells (left and
// right parts in words), and "E right" at each left-end event (B on a 0 left of every 1). usage: phase MAXSTEPS K MINRUN
#include <bits/stdc++.h>
using namespace std;
int W[6][2]={{1,-1},{1,0},{0,0},{1,1},{1,1},{1,1}}, Mv[6][2]={{1,0},{1,-1},{-1,1},{-1,-1},{1,1},{1,1}}, S[6][2]={{1,-1},{2,3},{1,4},{1,2},{3,5},{3,0}};
string tokz(vector<char>&t,int a,int e){ string o; int qq=a; while(qq<=e){ char tk; if(qq+2<=e&&t[qq]&&t[qq+1]&&!t[qq+2]){tk='b';qq+=3;} else if(qq+1<=e&&t[qq]&&!t[qq+1]){tk='a';qq+=2;} else {tk=t[qq]?'1':'0'; qq++;} o+=tk; } return o; }
int main(int argc,char**argv){ long long maxs=atoll(argv[1]); int K=atoi(argv[2]), minrun=atoi(argv[3]); string r; int L=1<<18; vector<char> t(L);
  while(getline(cin,r)){ fill(t.begin(),t.end(),0); int p=L/2,lo=p,hi=p; int s=1; if(r=="A") s=0; else { for(size_t k=0;k<r.size();k++) t[p+k]=r[k]-'0'; hi=p+r.size(); }
    int dir=1,lastturn=p,k=0; bool done=false;
    for(long long st=0;st<maxs;st++){ int rd=t[p]; if(s==0&&rd==1){ puts("HALT"); done=true; break; }
      bool le=false; if(s==1&&rd==0&&st>0){ int q=lo; while(q<=hi&&!t[q])q++; if(p<q){ le=true; int e=hi; while(e>p&&!t[e])e--; printf("E %s\n",tokz(t,p+1,e).c_str()); if(++k==K){ done=true; break; } } }
      int m=Mv[s][rd]; if(m!=dir){ if(m>0&&lastturn-p>=minrun&&!le){ int q=lo; while(q<p&&!t[q])q++; int e=hi; while(e>p&&!t[e])e--; printf("T %s|%c%d|%s\n",tokz(t,q,p-1).c_str(),'A'+s,rd,tokz(t,p+1,e).c_str()); } lastturn=p; dir=m; }
      t[p]=W[s][rd]; p+=m; s=S[s][rd]; if(p<lo)lo=p; if(p>hi)hi=p; if(p<16||p>L-16) break; }
    puts(done?"END":"TIMEOUT"); } }
