// Random tapes for 1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD in the list form of py/list_map.py, run step by step.
//   random_lists TRIALS SEED SIZE STEPS D
// D = -1: normal form, the last run free.  D >= 0: exactly D of the numbers get a wrong remainder mod 3, at
// random places: p (left list), j, k (first run), r (a middle run), L (the last run).  Prints halts per place.
#include <bits/stdc++.h>
using namespace std;const char*M="1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD";int w[12],m[12],nn[12];const int SZ=1<<16;static unsigned char T[SZ];
int main(int c,char**v){int tr=atoi(v[1]);srand48(atoi(v[2]));int mx=atoi(v[3]);long lim=atof(v[4]);int ND=atoi(v[5]);
 for(int i=0;i<12;i++){const char*t=M+7*(i/2)+3*(i%2);w[i]=t[0]-'0';m[i]=t[1]=='R'?1:-1;nn[i]=t[0]=='-'?-1:t[2]-'A';}
 map<string,array<int,2>> H;int sh=0,tot=0;
 for(int t=0;t<tr;t++){int d=lrand48()%4,ns=lrand48()%4; // intervals: p_1..p_d , middle (n vs k), j , runs 1..ns(last = run ns to blank a / b)
  int nI=d+2+ns; vector<int> def(nI+1,0);set<int> ch;while((int)ch.size()<ND)ch.insert(lrand48()%(nI));if(ND<0&&lrand48()%3)ch.insert(nI-1);for(int x:ch)def[x]=1+lrand48()%2;
  string s,nm,cat;auto rep=[&](const char*z,int k){while(k-->0)s+=z;};
  for(int i=0;i<d;i++){int p=3*(lrand48()%mx)-1+def[i];if(def[i])cat+="p";if(s.empty()&&p<0)continue;if(p<0)s+="0";else{s+="0001";rep("001",p);}nm+=to_string(p)+" ";}
  int n=lrand48()%(3*mx)-1,j=2+3*(lrand48()%mx)+def[d];if(def[d])cat+="j";
  // class of middle/first run; if ns==0 the first run is last
  int k=((n+1)%3+3*(lrand48()%mx)+def[d+1]);if(def[d+1])cat+=ns?"k":"L";
  if(n<0)s+="0";else{s+="0001";rep("001",n);}s+="0001";rep("001",j);int head=s.size();nm+="; n "+to_string(n)+" j "+to_string(j)+" | "+to_string(k);
  string r;auto rr=[&](const char*z,int k){while(k-->0)r+=z;};rr("000001",k);
  for(int i=0;i<ns;i++){r+="001";int S=lrand48()%2;if(S)r+="1000001";else r+="1111001001001001";int q=3*(lrand48()%mx)+def[d+2+i];if(def[d+2+i])cat+=i==ns-1?"L":"r";rr("000001",q);nm+=(S?" S":" T")+to_string(q);}
  r+="001";if(lrand48()%2){r+="1111001001";nm+=" b";}else nm+=" a";s+=r.substr(1);
  memset(T,0,SZ);int b=SZ/2-1000;for(size_t i=0;i<s.size();i++)T[b+i]=s[i]=='1';int p=b+head,q=2;long i;int h=0;
  for(i=0;i<lim&&p>9&&p<SZ-9;i++){int e=2*q+T[p];if(nn[e]<0){h=1;break;}T[p]=w[e];p+=m[e];q=nn[e];}
  H[cat][0]++;if(h){H[cat][1]++;tot++;if(sh++<12&&ND==1)printf("halt %ld: %s [%s]\n",i,nm.c_str(),cat.c_str());}}
 printf("defects %d trials %d halts %d :",ND,tr,tot);for(auto&x:H)printf(" %s %d/%d",x.first.c_str(),x.second[1],x.second[0]);puts("");}
