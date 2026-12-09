// Word-level macro simulator for 1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC.
// Tape at a visit (F at left end reading 0): F> 0 1 (10)^a0 s1 (10)^a1 ... sn (10)^an 0^inf, s_i in {0,1}.
// usage: wsim VISITS [print_from print_every]   (starts from visit 1: word "0" -> see init)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef long long ll; typedef __int128 i128;
#define MAXN 512
ll a[MAXN+2]; int s[MAXN+2]; int n;
int Ts[MAXN]; int nTs;
static void pr128(i128 x){char b[64];int i=63;b[i]=0;if(x==0){printf("0");return;}while(x>0){b[--i]='0'+(int)(x%10);x/=10;}printf("%s",b+i);}
static void rmwalls(int j){ // remove walls j and j+1 and gaps a[j], a[j+1]; a[j-1] += a[j+1] (a[j]==0)
  a[j-1]+=a[j]+a[j+1];
  for(int i=j;i+2<=n;i++){a[i]=a[i+2];s[i]=s[i+2];}
  n-=2;
}
int main(int argc,char**argv){
  ll V=atoll(argv[1]); ll pf=argc>2?atoll(argv[2]):-1, pe=argc>3?atoll(argv[3]):1;
  // initial: visit 30 of the direct run: v30 t2655: word read from the direct simulator
  // we start from visit 1 instead: v1 t9: "F> 0 1 1 0 0" -> 0 1 (10)^1 then end: a0=1, n=0
  n=0; a[0]=1; i128 t=9; ll v=1;
  ll cntT=0,cntA=0,cntE=0,cntI=0,cntTD=0,weird=0,danger=0,maxn=0;
  ll histT[70]={0},histA[70]={0}; ll minT=1LL<<62,minA=1LL<<62;
  while(v<V){
    if(pf>=0 && v>=pf && (v-pf)%pe==0){printf("v%lld t",v);pr128(t);printf(":");printf(" %lld",a[0]);for(int i=1;i<=n;i++)printf(" [%d] %lld",s[i],a[i]);printf("\n");}
    // right sweep
    int k=1; nTs=0; int kind=0; ll S=0; int mode=0; ll cost=16;
    while(k<=n){
      S+=a[k-1];
      if(s[k]==1){ // turn
        if(a[k]==0){weird++; if(weird<10)printf("WEIRD [1]0 v%lld\n",v);}
        s[k]=0; a[k]-=1; kind=1;
        if(a[k]==0 && k<n && s[k+1]==0){ // T pair formed; precursor check
          ll g=a[k-1]; int b=g>0?63-__builtin_clzll(g):0; histT[b]++; if(getenv("LOGT"))printf("TF v%lld k%d g%lld n%d\n",v,k,g,n); if(k>1&&g<minT)minT=g;
          if(k>1 && g==1 && s[k-1]==1){printf("PRECURSOR v%lld k%d\n",v,k);}
        }
        if(a[k]==0 && k<n && s[k+1]==1){ ll g=a[k-1]; int b=g>0?63-__builtin_clzll(g):0; histA[b]++; if(k>1&&g<minA)minA=g; }
        break;
      }
      // s[k]==0
      if(k<n && a[k]==0){
        if(s[k+1]==1){ kind=2; S+=a[k]; rmwalls(k); break; } // annihilation
        // T pair
        if(k+1<n && a[k+1]==0){ if(s[k+2]==0){danger++; printf("DANGER/HALT v%lld k%d\n",v,k); goto done;} else {weird++; if(weird<10)printf("WEIRD T0[1] v%lld\n",v);} }
        if(k+1==n && a[k+1]<=1){weird++; if(weird<10)printf("WEIRD Tend v%lld\n",v);}
        Ts[nTs++]=k; S+=a[k]; k+=2; continue;
      }
      s[k]=1; k++;
    }
    if(k>n && kind==0){ // end
      S+=a[n]; kind=3; n++; s[n]=1; a[n]=1; mode=1; cost+=7; cntE++;
    }
    if(kind==1)cntI++; if(kind==2)cntA++;
    // return: T's right to left
    for(int q=nTs-1;q>=0;q--){
      int j=Ts[q];
      // T walls j, j+1 (both [0]), a[j]==0. passing: walls j,j+1 still s=0 (we did not flip them)
      if(!mode){ a[j-1]-=1; s[j]=1; a[j]=2; s[j+1]=0; mode=1; cost+=19; cntT++; if(a[j-1]<0){weird++;printf("WEIRD neg\n");} }
      else { rmwalls(j); mode=0; cost+=3; cntTD++; }
    }
    // left end
    if(!mode) a[0]+=2;
    else { for(int i=n;i>=1;i--){a[i+1]=a[i];s[i+1]=s[i];} a[1]=a[0]+1; s[1]=0; a[0]=0; n++; }
    // normalise trailing [0] 0
    while(n>0 && s[n]==0 && a[n]==0) n--;
    t+=6*(i128)S+cost; v++;
    if(n>maxn)maxn=n; if(n>=MAXN-4){printf("too many walls\n");break;}
  }
  done:
  printf("END v%lld t=",v); pr128(t); printf(" (%.4g) n=%d maxn=%lld a0=%lld turns=%lld annih=%lld T=%lld TD=%lld E=%lld weird=%lld danger=%lld minTgap=%lld minAgap=%lld\n",(double)t,n,maxn,a[0],cntI,cntA,cntT,cntTD,cntE,weird,danger,minT,minA);
  printf("T-formation gap-before histogram (log2):"); for(int b=0;b<64;b++) if(histT[b]) printf(" %d:%lld",b,histT[b]); printf("\n");
  printf("A-formation gap-before histogram (log2):"); for(int b=0;b<64;b++) if(histA[b]) printf(" %d:%lld",b,histA[b]); printf("\n");
}
