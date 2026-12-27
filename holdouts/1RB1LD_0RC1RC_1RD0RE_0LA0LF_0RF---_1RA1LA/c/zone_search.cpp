// Search of the zones that can really be reached (from the zone "1", with n mod 8 free every round) for a round that halts.
// Every zone is expanded with all 8 remainders by direct simulation; the zones with many blocks other than 11 go first.
//   g++ -O2 -o zone_search zone_search.cpp && ./zone_search SEED SECONDS MODE MAXLEN      MODE 11 or 12, MAXLEN 260
#include <bits/stdc++.h>
using namespace std;
static const char*M="1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA";
int W[6][2],D[6][2],NX[6][2];static unsigned char T[1<<16];
// returns 0 ok,1 halt,2 other
static long mxt=0;static double rich=0;
int rnd(const string&Z,int n,string&Z2,int&n2){memset(T,0,sizeof T);int lo=8192,p=lo;for(char c:Z)T[p++]=c-'0';for(int i=0;i<n;i++){T[p++]=1;T[p++]=1;T[p++]=0;}T[p++]=0;T[p++]=1;int hi=p,s=0,R=p;while(R>lo&&!T[R])R--;long la=0;mxt=0;rich=0;
 for(long k=0;k<20000000;k++){int b=T[p];if(NX[s][b]<0)return 1;T[p]=W[s][b];if(W[s][b]){if(p>R)R=p;}else if(p==R){while(R>lo&&!T[R])R--;}p+=D[s][b];s=NX[s][b];if(p<lo)lo=p;if(p>65000||p<5)return 2;
  if(p>R&&(s==4||(s==2&&T[p-1]))){if(k-la>mxt)mxt=k-la;la=k;}
  if(p>hi){hi=p;if(s==0&&T[p-1]==1&&T[p-2]==0){int e=p-2,u=0;while(e-3>=lo&&!T[e-1]&&T[e-2]&&T[e-3])e-=3,u++;if(u>=8){int a=lo;while(a<e&&!T[a])a++;Z2.assign(T+a,T+e);for(char&c:Z2)c+='0';n2=u;return 0;}}}}
 return 2;}
void init(){for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*s=M+7*i+3*b;NX[i][b]=s[2]=='-'?-1:s[2]-'A';W[i][b]=s[0]-'0';D[i][b]=s[1]=='R'?1:-1;}}
string runs(const string&Z){string s=Z+"110",o;int r=0,prev=-1,c=0;auto fl=[&]{if(c){o+=to_string(prev);if(c>1)o+="^"+to_string(c);o+=" ";}};for(char ch:s){if(ch=='1')r++;else{if(r==prev)c++;else{fl();prev=r;c=1;}r=0;}}fl();return o;}
int main(int c,char**v){init();mt19937 g(atoi(v[1]));double T0=atof(v[2]);int mode=atoi(v[3]);size_t mxl=atoi(v[4]);auto t0=clock();
 struct Nd{string z;int par,r;float sc;};vector<Nd> nd{{"1",-1,0,0}};unordered_set<string> seen{"1"};set<pair<float,int>> pq;pq.insert({0,0});long N=0,h=0;map<int,long> hist;float best=-1,bs=0;
 auto rl=[](const string&Z){vector<int> r;int k=0;for(char ch:Z+"0")if(ch=='1')k++;else r.push_back(k),k=0;return r;};
 while((clock()-t0)/1e6<T0&&pq.size()){auto it=pq.end();--it;if(g()%4==0){it=pq.begin();advance(it,g()%min<size_t>(pq.size(),2000));}int i=it->second;pq.erase(it);if(pq.size()>400000)while(pq.size()>200000)pq.erase(pq.begin());
  for(int r=0;r<8;r++){string z=nd[i].z,Z2;int n2;int e=rnd(z,16+r+8*(z.size()/24),Z2,n2);N++;if(e==1){h++;printf("HALT zone %s r%d\n",runs(z).c_str(),r);int d=0;for(int j=i;j>=0;j=nd[j].par)d++;printf("  depth %d\n",d);for(int j=i;j>=0;j=nd[j].par)printf("   %s via r%d\n",runs(nd[j].z).c_str(),nd[j].r);if(h>3)return 0;continue;}if(e)continue;
   long mt=mxt;float L=z.size()+40;if(Z2.size()>mxl||!seen.insert(Z2).second)continue;auto R=rl(Z2);float a=0,b=0;for(int x:R)if(x!=2)a++;else b++;float sc=mode==0?a:mode==1?a-0.5*b:a-0.05*Z2.size();if(mode==8)sc=a-0.35*b;if(mode==11){sc=min(a-0.35f*b,10.f)+(g()%1000)*0.002+min(mt/150.f,1.5f);}if(mode==12){float x=0;for(size_t q=0;q<R.size();q++)x+=R[q]==2?-0.35:R[q]==3?0.3:1;sc=min(x,8.f)+(g()%1000)*0.002+min(mt/150.f,1.5f);}if(mode==9)sc=a-0.3*b+mt/60.;if(mode==10){sc=0;for(size_t q=0;q<R.size();q++)sc+=R[q]==2?-0.3:R[q]==3?0.2:R[q]==5?0.7:1.2;}if(mode==3)sc=mt/400.;if(mode==4)sc=mt/L;if(mode==5)sc=mt/400.-0.3*b;if(mode==6)sc=a-0.5*b+(count(R.begin(),R.end(),3)*-0.7);if(mode==7){sc=0;for(size_t q=0;q<R.size();q++)sc+=R[q]==2?-0.4:R[q]==3?0:R[q]==5?0.5:1;}bs=max(bs,(float)(mt/400.));sc+=(g()%100)*0.001;hist[(int)a]++;nd.push_back({Z2,i,r,sc});pq.insert({sc,(int)nd.size()-1});if(sc>best+0.5&&(best=sc,mode<3)){best=sc;printf("t%.0f sc %.1f len %zu %s\n",(clock()-t0)/1e6,sc,Z2.size(),runs(Z2).c_str());}}}
 
 printf("rounds %ld zones %zu halts %ld | non-2 runs:",N,nd.size(),h);for(auto&x:hist)printf(" %d:%ld",x.first,x.second);printf(" best trip %.0f",bs);puts("");}
