// 52-bit multiply-add kernel: out = (sum (-1)^j a_j k_j + delta) / 2^h with 0 <= a_j < 2^52, sum a_j <= 2^52.
#pragma once
#include <immintrin.h>
#include <cstdint>
#include <vector>
#include <cstring>
struct K52{ typedef uint64_t u64; typedef int64_t i64;
 static const u64 M=(1ULL<<52)-1;
 struct Tab{ __m512i pi0[52],pi1[52],pi2[52]; __m512i ps0[52],ps1[52],ps2[52]; __m512i ui0[64],ui1[64],us0[64],us1[64];
  Tab(){ alignas(64) u64 a[8],b[8],c[8],d[8],e[8],f[8];
   for(int o=0;o<52;o++){ for(int q=0;q<8;q++){int bit=o+64*q,j=bit/52,s=bit%52; a[q]=j;b[q]=j+1;c[q]=j+2;d[q]=s;e[q]=52-s;f[q]=104-s;} pi0[o]=_mm512_load_si512(a);pi1[o]=_mm512_load_si512(b);pi2[o]=_mm512_load_si512(c);ps0[o]=_mm512_load_si512(d);ps1[o]=_mm512_load_si512(e);ps2[o]=_mm512_load_si512(f); }
   for(int o=0;o<64;o++){ for(int q=0;q<8;q++){int bit=o+52*q; a[q]=bit/64;b[q]=bit/64+1;c[q]=bit%64;d[q]=64-bit%64; if(b[q]>7){b[q]=7;d[q]=64;} } ui0[o]=_mm512_load_si512(a);ui1[o]=_mm512_load_si512(b);us0[o]=_mm512_load_si512(c);us1[o]=_mm512_load_si512(d); } } };
 static const Tab&tab(){static const Tab t;return t;}
 typedef std::vector<u64> V;
 // 64-bit words -> 52-bit digits, padded with zeros to a multiple of 8 plus 8
 static size_t unpack(V&o,const u64*p,size_t n){ const Tab&t=tab(); size_t nd=(64*n+51)/52, cap=(nd+7)/8*8+8; if(o.size()<cap)o.resize(cap+cap/8); const __m512i m=_mm512_set1_epi64(M); size_t i=0;
  for(;i<nd;i+=8){ size_t bit=52*i,w=bit/64; int of=bit%64; size_t r=n-w; __m512i x=r>=8?_mm512_loadu_si512(p+w):_mm512_maskz_loadu_epi64((__mmask8)((1u<<r)-1),p+w);
   __m512i y=_mm512_or_si512(_mm512_srlv_epi64(_mm512_permutexvar_epi64(t.ui0[of],x),t.us0[of]),_mm512_sllv_epi64(_mm512_permutexvar_epi64(t.ui1[of],x),t.us1[of])); _mm512_storeu_si512(&o[i],_mm512_and_si512(y,m)); }
  for(;i<cap;i++)o[i]=0; return nd; }
 struct Term{const u64*p;size_t nd;u64 a;};   // digits padded: groups of 8 up to nd are readable
 // returns 1 ok, 0 negative, -1 inexact halving
 static int run(V&out,V&dg,const Term*t,int nt,i64 delta,int h){ size_t L=0;for(int j=0;j<nt;j++)if(t[j].nd>L)L=t[j].nd; size_t G=(L+7)/8; size_t need=8*G+32; if(dg.size()<need)dg.resize(need+need/8);
  const __m512i m=_mm512_set1_epi64(M); __m512i hp=_mm512_setzero_si512(),qp=hp; __mmask8 bad=0; __m512i co[32];for(int j=0;j<nt;j++)co[j]=_mm512_set1_epi64(t[j].a);
  // delta enters digit 0 (|delta| < 2^62)
  const __m512i one=_mm512_set1_epi64(1); int na=nt; size_t g=0;
  for(;g<=G;g++){ size_t l=8*g; __m512i A=_mm512_setzero_si512(),B=A,C=A,D=A;
   while(na>0&&8*((t[na-1].nd+7)/8)<=l)na--;
   for(int j=0;j<na;j+=2){ if(8*((t[j].nd+7)/8)<=l)continue; __m512i x=_mm512_loadu_si512(t[j].p+l);A=_mm512_madd52lo_epu64(A,x,co[j]);B=_mm512_madd52hi_epu64(B,x,co[j]);}
   for(int j=1;j<na;j+=2){ if(8*((t[j].nd+7)/8)<=l)continue; __m512i x=_mm512_loadu_si512(t[j].p+l);C=_mm512_madd52lo_epu64(C,x,co[j]);D=_mm512_madd52hi_epu64(D,x,co[j]);}
   A=_mm512_sub_epi64(A,C);B=_mm512_sub_epi64(B,D);
   __m512i d=_mm512_add_epi64(A,_mm512_alignr_epi64(B,hp,7)); hp=B; if(!g){ d=_mm512_add_epi64(d,_mm512_maskz_set1_epi64(1,delta)); }
   __m512i q=_mm512_srai_epi64(d,52); d=_mm512_add_epi64(_mm512_and_si512(d,m),_mm512_alignr_epi64(q,qp,7)); qp=q;
   bad|=_mm512_test_epi64_mask(d,_mm512_andnot_si512(m,_mm512_set1_epi64(-1))); _mm512_storeu_si512(&dg[l],d); }
  size_t nd=8*(G+1); (void)one;
  if(bad){ i64 c=0; for(size_t i=0;i<nd;i++){i64 v=(i64)dg[i]+c;dg[i]=(u64)v&M;c=v>>52;} if(c<0)return 0; if(c)return -2; }
  if(dg[nd-1]>>51)return 0;                  // cannot happen for a true non-negative result
  if(h&&(dg[0]&((1ULL<<h)-1)))return -1;
  for(size_t i=nd;i<nd+16;i++)dg[i]=0;
  while(nd&&!dg[nd-1])nd--; if(!nd){out.clear();return 1;}
  size_t nb=52*nd-h; size_t nw=(nb+63)/64; size_t cap=(nw+7)/8*8; if(out.size()<nw){out.reserve(nw+nw/16+8);} out.resize(cap); const Tab&tb=tab();
  for(size_t i=0;i<nw;i+=8){ size_t bit=64*i+h,j=bit/52;int o=bit%52; __m512i x=j<nd?_mm512_loadu_si512(&dg[j]):_mm512_setzero_si512(),y=j+8<nd?_mm512_loadu_si512(&dg[j+8]):_mm512_setzero_si512();
   __m512i r=_mm512_or_si512(_mm512_srlv_epi64(_mm512_permutex2var_epi64(x,tb.pi0[o],y),tb.ps0[o]),_mm512_or_si512(_mm512_sllv_epi64(_mm512_permutex2var_epi64(x,tb.pi1[o],y),tb.ps1[o]),_mm512_sllv_epi64(_mm512_permutex2var_epi64(x,tb.pi2[o],y),tb.ps2[o]))); _mm512_storeu_si512(&out[i],r); }
  while(!out.empty()&&!out.back())out.pop_back(); return 1; }
};
