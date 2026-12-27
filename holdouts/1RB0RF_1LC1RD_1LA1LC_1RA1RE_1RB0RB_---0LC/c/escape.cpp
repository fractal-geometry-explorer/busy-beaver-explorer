// How often does the cycle at the left end break?  The list `settled` of lean/Cycle.lean is followed by random frames
// (j, r), both geometric with ratio 1/2, chosen when the stack machine (two rules, lean/Cycle.lean) first needs them; at the
// next arrival at the left end the first 36 frames are compared with endWord.  Fewer than 16 equal frames: the next cycle
// is not the same ("OFF", with the frames).  Such a run goes on directly for 3e6 steps to look for a halt.
// Samples with a list over 420 elements or over 400 frames are dropped and counted as "toolong".
// usage: escape SEED LISTFILE SECONDS     (LISTFILE: settled, leftmost element first, from py/endcycle.py list)
#include <bits/stdc++.h>
using namespace std;
typedef string Q; // bytes
typedef pair<int,int> F;
#include <stdint.h>
static uint64_t x;static inline uint64_t rn(){x^=x<<13;x^=x>>7;x^=x<<17;return x*2685821657736338717ULL;}
static int geo(){return __builtin_ctzll(rn()|(1ULL<<30));}
static int geoj(){return geo();} 
int tab[12];
static unsigned char t[1<<20];
int main(int c,char**v){x=88172645463325252ULL*(2*atoi(v[1])+1);Q K;{ifstream f(v[2]);string s((istreambuf_iterator<char>(f)),{});for(auto&a:s)if(!isdigit(a))a=' ';istringstream i(s);int a;while(i>>a)K.push_back(a);}
 const char*m="1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC";for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*q=m+s*7+b*3;tab[s*2+b]=q[0]=='-'?-1:(q[0]-'0')|((q[1]=='R'?1:0)<<1)|((q[2]-'A')<<2);}
 int ff[36][2]={{3,0},{0,3},{0,1},{0,1},{1,3},{5,2},{0,1},{0,0},{0,1},{4,2},{4,3},{0,0},{0,0},{0,0},{0,0},{0,1},{1,1},{1,0},{1,0},{2,0},{0,0},{4,0},{2,3},{0,2},{2,0},{3,0},{0,0},{1,0},{1,5},{1,0},{1,5},{5,2},{0,0},{0,1},{0,1},{1,0}};
 double secs=atof(v[3]);long n=0,big=0,halts=0,back=0,off=0,lost=0;map<int,long> ag;clock_t T=clock();
 while(clock()-T<secs*CLOCKS_PER_SEC){n++;vector<int> hist; // choices
  Q S=K;int tt=0,r=0;vector<F> fr;bool ok=true;long pops=0;
  for(;;){ if(r==0){F f;if(fr.empty()){f={geoj(),geo()};hist.push_back(f.first);hist.push_back(f.second);pops++;}else{f=fr.back();fr.pop_back();}
     S.push_back(tt+1);S.append(f.first,(char)0);tt=0;r=f.second;if(S.size()>420||pops>400){ok=false;break;}}
   else{if(S.size()<2)break;int mm=(unsigned char)S.back();S.pop_back();int xx=(unsigned char)S.back();S.pop_back();fr.push_back({tt,r-1});tt=xx+1;r=mm;}}
  if(!ok){big++;continue;}
  int a=0,z=fr.size();while(a<36&&a<z&&fr[z-1-a].first==ff[a][0]&&fr[z-1-a].second==ff[a][1])a++;if(!S.empty()||tt!=1||r!=6)a=-1;ag[a]++;
  if(a>=16)continue; off++;{printf("OFF agree %d frames %zu:",a,hist.size()/2);for(int q:hist)printf(" %d",q);puts("");fflush(stdout);}
  // raw from here, up to R steps, random frames beyond
  memset(t,0,sizeof t);int p=1<<19,st=p;for(int k=0;k<9;k++)t[p++]=1;p++;for(char q:S){for(int k=0;k<3*q+2;k++)t[p++]=1;p++;}for(int k=0;k<3*tt+1;k++)t[p++]=1;int h=p;p+=3*r+2;
  for(int i=z-1;i>=0;i--){for(int k=0;k<3*fr[i].first+4;k++)t[p++]=1;p+=3*fr[i].second+2;}
  vector<int> h2;int s=3;long k=0;int res=0;for(;k<3000000;k++){if(h>=p-2){int j=geoj(),rr=geo();if(p+3*(j+rr)>(1<<20)-50){res=2;break;}h2.push_back(j);h2.push_back(rr);for(int q=0;q<3*j+4;q++)t[p++]=1;p+=3*rr+2;}
    int w=tab[s*2+t[h]];if(w<0){res=1;break;}t[h]=w&1;h+=(w&2)-1;s=w>>2;if(h<20){res=2;break;}}
  if(res==1){halts++;if(halts<=3){printf("HALT agree %d steps %ld frames(%zu):",a,k,hist.size()/2+h2.size()/2);for(int q:hist)printf(" %d",q);printf(" |");for(int q:h2)printf(" %d",q);puts("");fflush(stdout);}}
 }
 printf("seed %s n %ld toolong %ld off %ld halts %ld agree:",v[1],n,big,off,halts);for(auto&q:ag)printf(" %d:%ld",q.first,q.second);puts("");}
