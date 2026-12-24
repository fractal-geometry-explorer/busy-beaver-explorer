/* wallwords: does the head stand beside a long wall w w w ... in the run from blank tape (30,000,000 steps)?
 * stdin: lines `machine side w` (side L or R, as printed by py/shield_scan.py).  Output: how often the head stepped on beside a
 * wall of at least max(30, 6|w|) cells, the longest wall in cells, the last step at which this happened, steps run.
 * Build: g++ -O2 -std=c++17 -o wallwords wallwords.cpp        Trust level: trusted computation (a screen). */
#include <bits/stdc++.h>
using namespace std; int main(){string tm,d,w; const long N=30000000; while(cin>>tm>>d>>w){int W[6][2],D[6][2],S[6][2]; for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*t=tm.c_str()+7*s+3*b;if(t[2]=='-'){S[s][b]=-1;continue;}W[s][b]=t[0]-'0';D[s][b]=((t[1]=='R')==(d=="L"))?1:-1;S[s][b]=t[2]-'A';}
 int p=w.size(); set<string> rot; for(int i=0;i<p;i++)rot.insert(w.substr(i)+w.substr(0,i)); vector<char> t(400000,0); vector<int> m(400000,0); int x=200000,s=0; long mx=0; long ent=0; bool in=false; long lastin=0; int need=max(30,6*p); long i;
 for(i=0;i<N;i++){ if(x<50||x>399900)break; int b=t[x]; if(S[s][b]<0)break; t[x]=W[s][b]; int dd=D[s][b]; if(dd>0){ m[x]=(t[x]==t[x-p])?m[x-1]+1:0; if(m[x]>=need){ string z(t.begin()+x-p+1,t.begin()+x+1); for(auto&c:z)c+='0'; if(rot.count(z)){ if(m[x]>mx)mx=m[x]; if(!in){ent++;in=true;lastin=i;} } else in=false;} else in=false;} else in=false; x+=dd;s=S[s][b];}
 printf("%s %s %s entries %ld maxlen %ld last %ld steps %ld\n",tm.c_str(),d.c_str(),w.c_str(),ent,mx,lastin,i);} }
