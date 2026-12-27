// SEEDS (optional): lines "r x x x ..." tried first.
// One generation, X >= M: guided search along the ridge "low block right behind a large block". usage: ridge M N SEC SEED [SEEDS]
#include "forced.h"
#include <chrono>
#include <map>
#include <set>
int main(int c,char**v){int M=atoi(v[1]),N=atoi(v[2]);double sec=atof(v[3]);mt19937_64 g(atoi(v[4]));auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 struct E{vector<int>x;int r;};vector<E>P,SD;map<pair<int,int>,vector<int>> cell;map<pair<int,int>,long> used;int gl=0;map<int,pair<vector<int>,int>>best;long runs=0;
 auto rv=[&]{int z=g()%4;return z<2?(int)(g()%3):z==2?(int)(g()%8):(int)(g()%26);};
 vector<int>o;double nx=15;
 if(c>5){FILE*f=fopen(v[5],"r");char L[4000];while(fgets(L,4000,f)){int n,p=0,q,rr;if(sscanf(L,"%d%n",&rr,&n)<1)continue;p=n;vector<int>y;while(sscanf(L+p,"%d%n",&q,&n)==1){y.push_back(q);p+=n;}while((int)y.size()<N)y.push_back(0);SD.push_back({y,rr});}fclose(f);}
 size_t sd=0;while(el()<sec){vector<int>x;int r;if(sd<SD.size()){x=SD[sd].x;r=SD[sd].r;x.resize(N);sd++;}else if(P.size()<30||g()%100==0){x.resize(N);for(auto&t:x)t=rv();r=g()%10;}else{
   // choose a cell: prefer low and rarely used
   auto it=cell.begin();double bs=-1e18;for(int q=0;q<6;q++){auto j=cell.begin();advance(j,g()%cell.size());double s=-j->first.first*1.0+0.05*j->first.second-0.7*log(1.0+used[j->first]);if(s>bs){bs=s;it=j;}}
   used[it->first]++;auto&b=it->second;E&a=P[b[g()%b.size()]];x=a.x;r=a.r;int k=1+g()%4;while(k--){int i=g()%N;switch(g()%7){case 0:x[i]=rv();break;case 1:x[i]=max(0,x[i]+(int)(g()%7)-3);break;case 2:x.erase(x.begin()+i);x.push_back(rv());break;case 3:x.insert(x.begin()+i,rv());x.pop_back();break;case 4:{int L=1+g()%12,j=g()%N;auto y=x;for(int q=0;q<L&&i+q<N&&j+q<N;q++)x[i+q]=y[j+q];break;}
     case 5:{E&b2=P[g()%P.size()];int L=5+g()%30,j=g()%N;for(int q=0;q<L&&i+q<N&&j+q<N;q++)x[i+q]=b2.x[j+q];break;}case 6:{int L=1+g()%8;vector<int>y(x.begin()+i,x.begin()+min(N,i+L));x.insert(x.begin()+i,y.begin(),y.end());x.resize(N);}}}
   if(g()%20==0)r=g()%10;}
  vector<int>a=x;for(auto&t:a)t+=M;runs++;bool ok=runf(M,r,a,o);bool kept=false;int id=P.size();size_t e=ok?o.size():o.size()-1;for(size_t i=1;i<e;i++){int d=o[i]-M;if(d>=0)continue;pair<int,int>k{d,min(200,(o[i-1]-M)/3)};auto&b=cell[k];if(b.size()<8||g()%400==0){if(!kept){P.push_back({x,r});kept=true;}if(b.size()<8)b.push_back(id);else b[g()%8]=id;}if(d<gl){gl=d;best[d]={x,r};printf("t %.0f runs %ld low %d behind %d\n",el(),runs,d,o[i-1]-M);fflush(stdout);}}
  if(!ok){printf("NORMAL SHAPE LOST: r %d X:",r);for(int t:x)printf(" %d",t);puts("");best[-99]={x,r};break;}
 }
 printf("M %d runs %ld lowest %d\n",M,runs,gl);map<int,int>mi;for(auto&q:cell){int a=q.first.first,b=q.first.second*3;if(!mi.count(a)||b<mi[a])mi[a]=b;}for(auto&q:mi)printf(" low %d: smallest block before it about %d\n",q.first,q.second);map<int,int>mx;for(auto&q:cell)mx[q.first.first]=max(mx[q.first.first],q.first.second*3);for(auto&q:mx)printf(" low %d: largest block before it about %d\n",q.first,q.second);
 auto it=best.begin();printf("r %d X:",it->second.second);for(int t:it->second.first)printf(" %d",t);puts("");vector<int>a=it->second.first;for(auto&t:a)t+=M;runf(M,it->second.second,a,o);printf("out:");for(int t:o)printf(" %d",t-M);puts("");}
