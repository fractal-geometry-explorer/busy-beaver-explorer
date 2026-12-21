// log RecT-shaped configurations of 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA when (top,len) changes
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int argc,char**argv){ ll N=atoll(argv[1]); const char* M=argc>2?argv[2]:"1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA";
 int W[6][2],D[6][2],Q[6][2]; for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*x=M+7*s+3*b; if(x[0]=='-'){Q[s][b]=-1;continue;} W[s][b]=x[0]-'0'; D[s][b]=x[1]=='R'?1:-1; Q[s][b]=x[2]-'A';}
 vector<char> T(1<<26,0); ll h=1<<25, lo=h, hi=h; int q=0; string last="";
 for(ll i=0;i<N;i++){
  if(q==2 && T[h]==0 && T[h+1]==0 && T[h-1]==1 && T[h-2]==0){
    // tokens leftwards from h-2: token = ones count before a zero (reading leftwards: zero at h-2, then ones...)
    vector<int> tk; ll p=h-3; while(p>=lo && tk.size()<4000){ int c=0; while(p>=lo && T[p]==1){c++;p--;} tk.push_back(c); p--; if(p<lo) break; }
    // tk[0..] near-first. parse pairs (a,b) where Rl near-first = ones a, then zero, ones b, zero -> tokens (a,b)
    size_t j=0; string digs; 
    auto dg=[&](int a,int b)->char{ if(a==3&&b==2) return 'm'; if(a==2&&b==2) return '0'; if(a==3&&b==3) return '1'; if(a==2&&b==3) return '2'; if(a==3&&b==4) return '3'; return 0; };
    while(j+1<tk.size()){ char c=dg(tk[j],tk[j+1]); if(!c) break; digs+=c; j+=2; }
    // base: TLone = tokens 3 then 0 ; TDig d = Rl d then 0 -> last parsed digit is top with following 0 token
    string top="?"; if(j<tk.size() && tk[j]==3 && j+1<tk.size() && tk[j+1]==0) top="L";
    else if(j<tk.size() && tk[j]==0 && digs.size()) { top=string("T")+digs.back(); digs.pop_back(); }
    if(top!="?"){ string key=top+":"+to_string(digs.size());
      if(key!=last){ last=key; printf("%lld top=%s len=%zu low..high=%s l0:",i,top.c_str(),digs.size(),digs.c_str());
        size_t k=j+(top=="L"?1:1); int shown=0; for(size_t t=k;t<tk.size()&&shown<14;t++,shown++) printf(" %d",tk[t]); printf("\n"); } }
  }
  int b=T[h]; if(Q[q][b]<0){ printf("HALT %lld\n",i); return 0;} T[h]=W[q][b]; int nq=Q[q][b]; h+=D[q][b]; q=nq; if(h<lo)lo=h; if(h>hi)hi=h; }
}
