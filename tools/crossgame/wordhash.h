#pragma once
typedef unsigned long long u64;static const int LF=24,LA=40;
static inline u64 hw(u64 x){x^=x>>31;x*=0xBF58476D1CE4E5B9ULL;x^=x>>29;x*=0x94D049BB133111EBULL;x^=x>>32;return x|2;}
static inline u64 ha(u64 h,int a){return hw(h*0x9E3779B97F4A7C15ULL+a+1)|(u64)1<<1;}
