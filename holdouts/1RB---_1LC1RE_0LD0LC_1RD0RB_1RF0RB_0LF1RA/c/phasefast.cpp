// The overflow map of lean/Phase.lean (`phase`), iterated fast from (7, 103, 1).
// The counter is one long bit array whose low end moves, so an overflow costs as much as the digits it reads.
// usage: phasefast COUNT [DUMP]   COUNT overflows; with DUMP, prints M, Y mod p, C mod p at every DUMP-th (p = 10^9 + 7)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <cmath>
typedef uint64_t u64; typedef std::vector<u64> Big;
static std::vector<u64> B; static u64 pos;                       // bit i of the counter is bit pos + i of B
static bool get(u64 i) { return B[i >> 6] >> (i & 63) & 1; }
static void need(u64 i) { if ((i >> 6) + 2 >= B.size()) { B.resize(B.size() + B.size() / 4 + 1024); } }
static u64 lowzeros(u64 i, u64 top) {                             // first set bit at or above i (there is one, at most top)
  u64 w = i >> 6, x = B[w] >> (i & 63);
  if (x) return i + __builtin_ctzll(x);
  for (w++; !B[w]; w++) if (w > (top >> 6)) { puts("no set bit"); exit(3); }
  return (w << 6) + __builtin_ctzll(B[w]);
}
static void addat(u64 i, u64 x) { u64 w = i >> 6, s = i & 63; unsigned __int128 y = (unsigned __int128)x << s; u64 lo = (u64)y, hi = (u64)(y >> 64);
  B[w] += lo; u64 c = B[w] < lo; w++; u64 t = B[w] + hi, c2 = t < hi; t += c; c2 += t < c; B[w] = t; while (c2) { w++; c2 = ++B[w] == 0; } }
static void subat(u64 i, u64 x) { u64 w = i >> 6, s = i & 63; unsigned __int128 y = (unsigned __int128)x << s; u64 lo = (u64)y, hi = (u64)(y >> 64);
  u64 c = B[w] < lo; B[w] -= lo; w++; u64 t = B[w], u = t - hi, c2 = t < hi; c2 += u < c; u -= c; B[w] = u; while (c2) { w++; c2 = B[w]-- == 0; } }
static void add(Big& v, u64 bit) { size_t w = bit >> 6; while (v.size() <= w + 1) v.push_back(0); u64 x = 1ull << (bit & 63); v[w] += x; for (bool c = v[w] < x; c; ) { if (++w == v.size()) v.push_back(0); c = ++v[w] == 0; } }
static void dec(Big& v, u64 x) { bool c = v[0] < x; v[0] -= x; for (size_t w = 1; c; w++) c = v[w]-- == 0; }
static void shl(Big& v, u64 s) { size_t q = s >> 6, n = v.size(); int r = s & 63; v.resize(n + q + 1); for (size_t i = n + q + 1; i-- > 0; ) { u64 a = i >= q && i - q < n ? v[i - q] : 0, b = r && i >= q + 1 && i - q - 1 < n ? v[i - q - 1] >> (64 - r) : 0; v[i] = (r ? a << r : a) | b; } while (v.size() > 1 && !v.back()) v.pop_back(); }
static u64 modp(const Big& v) { const u64 p = 1000000007; unsigned __int128 r = 0; for (size_t i = v.size(); i-- > 0; ) r = ((r << 64) + v[i]) % p; return (u64)r; }
// 1 + 2 v, then the shift of an absorbed block of l digits; returns the digits added to w
static u64 absorb(Big& v, u64 l) { shl(v, 1); v[0] |= 1; if (l % 2 == 0) { shl(v, 3 * (l / 2)); return 3 * (l / 2) + 1; } shl(v, 3 * (l / 2) + 2); v[0] |= 1; return 3 * (l / 2) + 3; }
int main(int c, char** a) {
  u64 N = strtoull(a[1], 0, 10), dump = c > 2 ? strtoull(a[2], 0, 10) : 0; B.assign(1 << 16, 0); pos = 64; B[1] = 1; u64 M = 7; Big Y{103};
  double closest = 0; u64 cat = 0; u64 maxz = 0, evens = 0;
  for (u64 n = 1; n <= N; n++) {
    u64 b = Y[0] & 1, top = pos + M - 1; need(top + 200); size_t yw = Y.size();
    B[top >> 6] |= 1ull << (top & 63);                            // C < 2^(M-1)
    for (size_t i = 0; i < yw; i++) { u64 x = Y[i] >> 1 | (i + 1 < yw ? Y[i + 1] << 63 : 0); if (x) subat(pos + 64 * i, x); }
    u64 hi = top + 1; while (hi > pos && !get(hi)) hi--;          // the highest digit
    u64 f = lowzeros(pos, hi); if (f == pos + M - 1) { printf("overflow %llu: Y %s\n", (unsigned long long)n, b ? "= 2C + 1: HALT" : "= 2C"); return 2; }
    if (n > 20 && double(f - pos) / M > closest) { closest = double(f - pos) / M; cat = n; }
    Big v{b ? 0ull : 1ull}; u64 w = b ? M - 1 : M; bool K = b; bool done = false;
    if (b) { pos--; B[pos >> 6] &= ~(1ull << (pos & 63)); }       // K starts with 2 H
    while (!done) {
      if (pos > hi) { break; }                                    // counter used up: C = 0
      f = lowzeros(pos, hi); u64 z = f - pos; if (z > maxz) maxz = z; pos = f + 1;
      if (K) { add(v, z + 1); dec(v, 2); w += absorb(v, z); K = z & 1; }
      else {
        add(v, z + 2); add(v, z + 1); dec(v, 2); u64 l = z + 1; bool d = pos <= hi && get(pos); pos++;
        if (!d) { w += absorb(v, l); if (l % 2 == 0) done = true; }
        else if (l % 2 == 0) { u64 q = 3 * (l / 2); shl(v, q + 1); Big o; add(o, q); dec(o, 1); for (size_t i = 0; i < o.size() && i < v.size(); i++) v[i] |= o[i]; if (v.size() < o.size()) for (size_t i = v.size(); i < o.size(); i++) v.push_back(o[i]); w += q + 1; done = true; }
        else { shl(v, 1); v[0] |= 1; u64 q = 3 * (l / 2) + 2; shl(v, q - 1); w += q; if (pos > hi) { hi = pos; B[pos >> 6] |= 1ull << (pos & 63); } else { addat(pos, 1); if (get(hi + 1)) hi++; } pos--; B[pos >> 6] &= ~(1ull << (pos & 63)); K = true; }
      }
    }
    M = w + 1; Y = v; evens += !(Y[0] & 1);
    if (dump && n % dump == 0) { const u64 p = 1000000007; u64 r = 0; if (hi >= pos) for (u64 i = hi + 1; i-- > pos; ) r = (2 * r + get(i)) % p; printf("%llu %llu %llu %llu\n", (unsigned long long)n, (unsigned long long)M, (unsigned long long)modp(Y), (unsigned long long)r); }
    if (n % (N < 10 ? 1 : N / 10) == 0 && !dump) { printf("overflow %llu: M = %llu\n", (unsigned long long)n, (unsigned long long)M); fflush(stdout); }
  }
  if (!dump) printf("no halt; Y even %llu times; longest run of zeros read %llu; lowest 1 of H at most at %.4f of the string (overflow %llu, from the 21st on; 1 would halt)\n", (unsigned long long)evens, (unsigned long long)maxz, closest, (unsigned long long)cat);
}
