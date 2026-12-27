// run_trace: from blank tape, print "STEP T left|Qd|right" at each turn to the right that ends a leftward run of at least
// MINRUN cells and "STEP E|B0|right" at each left-end event (tapes in words a = 10, b = 110, run-length). usage: run_trace MAXSTEPS MINRUN
#include <bits/stdc++.h>
using namespace std;
int W[6][2]={{1,-1},{1,0},{0,0},{1,1},{1,1},{1,1}}, Mv[6][2]={{1,0},{1,-1},{-1,1},{-1,-1},{1,1},{1,1}}, S[6][2]={{1,-1},{2,3},{1,4},{1,2},{3,5},{3,0}};
string tokz(vector<char>&t,int a,int e){ string o; int qq=a; while(qq<=e){ char tk; if(qq+2<=e&&t[qq]&&t[qq+1]&&!t[qq+2]){tk='b';qq+=3;} else if(qq+1<=e&&t[qq]&&!t[qq+1]){tk='a';qq+=2;} else {tk=t[qq]?'1':'0'; qq++;} o+=tk; }
  string c; for(size_t i=0;i<o.size();){ size_t j=i; while(j<o.size()&&o[j]==o[i]) j++; c+=o[i]; if(j-i>1) c+="^"+to_string(j-i); c+=' '; i=j; } if(!c.empty()) c.pop_back(); return c; }
int main(int argc,char**argv){ long long maxs=atoll(argv[1]); int minrun=atoi(argv[2]); int L=1<<16; vector<char> t(L); int p=L/2,lo=p,hi=p,s=0,dir=1,lastturn=p;
  for(long long st=0;st<maxs;st++){ int rd=t[p]; if(s==0&&rd==1){ puts("HALT"); return 0; }
    bool le=false; if(s==1&&rd==0){ int q=lo; while(q<=hi&&!t[q])q++; if(p<q){ le=true; int e=hi; while(e>p&&!t[e])e--; printf("%lld E|B0|%s\n",st,tokz(t,p+1,e).c_str()); } }
    int m=Mv[s][rd]; if(m!=dir){ if(m>0&&lastturn-p>=minrun&&!le){ int q=lo; while(q<p&&!t[q])q++; int e=hi; while(e>p&&!t[e])e--; printf("%lld T %s|%c%d|%s\n",st,tokz(t,q,p-1).c_str(),'A'+s,rd,tokz(t,p+1,e).c_str()); } lastturn=p; dir=m; }
    t[p]=W[s][rd]; p+=m; s=S[s][rd]; if(p<lo)lo=p; if(p>hi)hi=p; }
}
