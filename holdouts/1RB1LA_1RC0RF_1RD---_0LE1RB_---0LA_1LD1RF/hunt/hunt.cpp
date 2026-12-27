// Exact simulator of the block-length map of 1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF, a checkpointed halt hunt.
//   hunt TARGET_MOVES      state in $LR_CKPT/state (or ./state), chunk end in $LR_DEADLINE. Exit 0: target reached or HALT; 3: time is up.
// State: a list b[lo..hi] of numbers (block length minus 1) and a pointer i. b[lo-1] = -1 stands for the empty list to the left.
// Move, a = b[i], q = a/2:  odd: b[i-1] += q+1, b[i] = q, i-- ;  even, a >= 4: b[i-1] += q+4, b[i] = q-2, i = hi.
// Even a < 4 uses the generic two-stack rules `gen` (DeepMind's proved rules, two macro rules joined into one move).
// The machine halts exactly when the pointer meets the leftmost number while it is 2^k - 1.
#include <bits/stdc++.h>
using namespace std;typedef long long ll;typedef unsigned long long u64;
struct G{vector<u64>L,R;};
static void bump(vector<u64>&S,u64 k){if(!k)return;if(S.empty())S.push_back(k-1);else S.back()+=k;}
static bool gen(G&g){auto&L=g.L;auto&R=g.R;if(L.empty())return false;u64 a=L.back(),q=a>>1;L.pop_back();bump(L,q);bump(R,q);
 if(a&1){bump(L,1);R.push_back(0);return true;}
 if(R.empty()){bump(L,3);return true;}
 u64 d=R.back();R.pop_back();
 if(d==0){if(R.empty()){bump(L,6);return true;}return false;}
 if(d==1){bump(L,4);bump(R,1);return true;}
 bump(L,4);L.push_back(d-2);bump(R,1);
 while(true){if(R.empty()){R.push_back(0);break;}u64 e=R.back();R.pop_back();if(!e){bump(R,1);break;}L.push_back(e-1);bump(R,1);}
 return true;}
static u64 buf[1<<17];
static double now(){return chrono::duration<double>(chrono::system_clock::now().time_since_epoch()).count();}
int main(int c,char**v){
 u64 N=(u64)atof(v[1]);const char*dir=getenv("LR_CKPT");string D=dir?dir:".",fn=D+"/state";double dl=getenv("LR_DEADLINE")?atof(getenv("LR_DEADLINE"))-20:now()+(c>2?atof(v[2]):1e18);
 G g;g.L={2};u64 m=1,expo=0;
 {ifstream f(fn);if(f>>m>>expo){size_t n;f>>n;g.L.resize(n);for(auto&x:g.L)f>>x;f>>n;g.R.resize(n);for(auto&x:g.R)f>>x;}else m=1,expo=0;}
 u64 m0=m;double t0=now(),last=t0;u64 it=0;
 auto save=[&](const char*note){auto wr=[&](string p,auto fun){{ofstream f(p+".tmp");fun(f);}rename((p+".tmp").c_str(),p.c_str());};
  wr(fn,[&](ofstream&f){f<<m<<" "<<expo<<"\n"<<g.L.size();for(u64 x:g.L)f<<" "<<x;f<<"\n"<<g.R.size();for(u64 x:g.R)f<<" "<<x;f<<"\n";});
  wr(D+"/PROGRESS",[&](ofstream&f){f<<note<<" moves "<<(double)m<<" exposures "<<expo<<" rate "<<(m-m0)/(now()-t0+1e-9)/1e6<<"M/s\n";});};
 while(m<N){
  if(g.R.empty()||g.R.back()!=0||g.L.size()<1||(!(g.L.back()&1)&&g.L.back()<4)){if(!gen(g)){save("HALT!!!");printf("HALT after %llu moves\n",m);return 0;}m++;continue;}
  u64*b=buf+(1<<16);int lo=0,hi=-1;for(u64 x:g.L)b[++hi]=x;int i=hi;for(int j=(int)g.R.size()-2;j>=0;j--)b[++hi]=g.R[j];b[lo-1]=~0ull;
  u64 a=b[i];bool stop=false;
  while(!stop){
   for(int r=0;r<(1<<22);){ // branch-free plain moves; leave on a rare move
     if(__builtin_expect((a&~2ull)==0,0)){m+=r;r=1<<30;
      if(a==2&&i==hi&&i>lo){b[i-1]+=5;hi--;i--;a=b[i];m++;break;}
      if(a==0&&i==hi&&i>lo&&b[i-1]>=16){u64 x=b[i-1]+6,q=x>>1,o=x&1;hi--;i--;m+=2;expo+=i==lo;b[i-1]+=q+4-3*o;b[i]=q-3+2*o;if(i==lo){lo--;b[lo-1]=~0ull;}if(o)i--;a=b[i];break;}
      stop=true;break;}
     u64 o=a&1,q=a>>1;b[i-1]+=q+4-3*o;b[i]=q-2+2*o;int z=(i==lo);lo-=z;expo+=z;b[lo-1]=~0ull;i=hi+(-(int)o&(i-1-hi));a=b[i];
     if(++r==(1<<22)){m+=r;break;}
   }
   if((++it&0xffff)==0){double el=now();if(el>dl||el-last>60)break;}
   if(m>=N||lo<-60000)break;
  }
  g.L.assign(b+lo,b+i+1);g.R.clear();for(int j=hi;j>i;j--)g.R.push_back(b[j]);g.R.push_back(0);
  double el=now();if(el-last>60||el>dl){last=el;save("running");if(el>dl)return 3;}
 }
 save("limit");u64 h=1469598103934665603ull,mass=0;for(auto*S:{&g.L,&g.R}){for(u64 x:*S){h=(h^x)*1099511628211ull;mass+=x+2;}h=(h^77)*1099511628211ull;}
 printf("m %llu mass %llu hash %016llx exposures %llu L",m,mass,h,expo);for(u64 x:g.L)printf(" %llu",x);printf(" | R");for(int j=(int)g.R.size()-1;j>=0;j--)printf(" %llu",g.R[j]);puts("");}
