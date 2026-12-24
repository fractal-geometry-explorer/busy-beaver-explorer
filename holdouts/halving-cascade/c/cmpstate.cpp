// compare two saved states cell by cell without expanding them (state.txt of hunt.cpp or state2.txt of hunt2.cpp)
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <cstring>
using namespace std; typedef unsigned long long u64;
struct T { string h[4]; vector<pair<string,u64>> s[2]; };
static T rd(const char*p){ T t; FILE*f=fopen(p,"r"); if(!f) exit(3); char l[1000]; bool v2=strstr(p,"state2"); fgets(l,1000,f); char a[99],b[99]; sscanf(l,"%s %s",a,b); t.h[0]=a;t.h[1]=b;
 for(int d=0;d<2;d++){ fgets(l,1000,f); long n=atol(l); while(n--){ fgets(l,1000,f); char w[900]; int x,y; u64 k; if(v2){ sscanf(l,"%s %llu",w,&k); t.s[d].push_back({w,k}); } else { sscanf(l,"%d %d %llu",&x,&y,&k); string q(1,'0'+x); if(k) q+=char('0'+y); else k=1; t.s[d].push_back({q,k}); } } } return t; }
struct It { vector<pair<string,u64>>&s; int d; long i; u64 r; int j; It(vector<pair<string,u64>>&s,int d):s(s),d(d),i((long)s.size()-1),r(0),j(0){} 
 int next(){ if(i<0) return -1; const string&w=s[i].first; int c=(d==0?w[w.size()-1-j]:w[j])-'0'; if(++j==(int)w.size()){ j=0; if(++r==s[i].second){ r=0; i--; } } return c; } };
int main(int c,char**v){ T a=rd(v[1]),b=rd(v[2]); if(a.h[0]!=b.h[0]||a.h[1]!=b.h[1]){ printf("DIFFERENT step or state: %s %s / %s %s\n",a.h[0].c_str(),a.h[1].c_str(),b.h[0].c_str(),b.h[1].c_str()); return 1; }
 u64 n=0; for(int d=0;d<2;d++){ It x(a.s[d],d),y(b.s[d],d); while(true){ int p=x.next(),q=y.next(); if(p<0&&q<0) break; if((p<0?0:p)!=(q<0?0:q)){ printf("DIFFERENT at side %d cell %llu\n",d,n); return 1; } n++; } }
 printf("SAME step %s state %s, %llu cells compared\n",a.h[0].c_str(),a.h[1].c_str(),n); }
