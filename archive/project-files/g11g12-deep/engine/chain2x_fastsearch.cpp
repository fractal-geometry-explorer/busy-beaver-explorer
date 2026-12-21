// chain2x: C++ port of chain2.py / chain.py / lrdeep.py (thread "Port the deep-run engine to C++", 8 Dec 2026).
//
// Exact accelerated simulator for shuttles with an ACTIVE left side (hashlife-style oracles on nested regions) and a
// PASSIVE right side (chain of finite transducers fed with ropes of states).  The algorithm, the rope hashing
// (content interning by two polynomial hashes mod 2^61-1 and 2^89-1) and every decision of the Python engine are kept
// one to one, so a run from the same state makes the same events, cuts and failing-symbol searches; only the memory
// layout differs (dense arrays and open-addressing tables instead of Python dicts; ~10x less memory per entry).
// Big numbers (steps, rope lengths, power counts) are fixed-width unsigned integers of NW 64-bit limbs with overflow
// checks (overflow aborts the program: recompile with a larger -DNW).
//
// usage:
//   chain2x MACHINE [--mirror] [--cl 4] [--cr 4] [--w 2] [--tmax T] [--ropecap N] [--memcap B] [--hardmem B]
//           [--guess] [--events-out FILE] [--cold] [--check-ckpt]
// Under longrun (LR_CKPT set): resumes from $LR_CKPT/state.txt (+ events.txt, cuts.txt), saves every LRDEEP_SAVE_S
// seconds (default 240) at consistent points, exactly like lrdeep.py.  Without LR_CKPT it uses ./ckpt.
// --tmax: stop (save, exit 0) once t >= T (for tests).  --events-out: also print each event's tape (check2 format).
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <cmath>
#include <string>
#include <vector>
#include <array>
#include <memory>
#include <map>
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
#include <stdexcept>
#include <functional>
#include <fstream>
#include <sstream>
#include <ctime>
#include <sys/time.h>
#include <sys/stat.h>
#include <unistd.h>
#include <fcntl.h>
#include <pthread.h>
#include <malloc.h>

typedef uint64_t u64;
typedef uint32_t u32;
typedef uint8_t u8;
typedef unsigned __int128 u128;

#ifndef NW
#define NW 6
#endif

static long probe_depth_max = 400;
static std::string dump_dir_arg; static bool search_undo_arg = false; static bool fast_search_arg = false;   // --probedepth
static void fatal(const char* m) { fprintf(stderr, "FATAL: %s\n", m); fflush(stderr); _exit(3); }

// ---------------------------------------------------------------- fixed-width big unsigned
struct U {
    u64 w[NW];
    U() { memset(w, 0, sizeof w); }
    U(u64 x) { memset(w, 0, sizeof w); w[0] = x; }
    bool zero() const { for (int i = 0; i < NW; i++) if (w[i]) return false; return true; }
    bool small() const { for (int i = 1; i < NW; i++) if (w[i]) return false; return true; }
    u64 lo() const { return w[0]; }
    int cmp(const U& o) const {
        for (int i = NW - 1; i >= 0; i--) if (w[i] != o.w[i]) return w[i] < o.w[i] ? -1 : 1;
        return 0;
    }
    bool operator<(const U& o) const { return cmp(o) < 0; }
    bool operator<=(const U& o) const { return cmp(o) <= 0; }
    bool operator>(const U& o) const { return cmp(o) > 0; }
    bool operator>=(const U& o) const { return cmp(o) >= 0; }
    bool operator==(const U& o) const { return memcmp(w, o.w, sizeof w) == 0; }
    bool operator!=(const U& o) const { return !(*this == o); }
    U& operator+=(const U& o) {
        u64 c = 0;
        for (int i = 0; i < NW; i++) {
            u128 s = (u128)w[i] + o.w[i] + c; w[i] = (u64)s; c = (u64)(s >> 64);
        }
        if (c) fatal("big number overflow (add): recompile with larger NW");
        return *this;
    }
    U& operator+=(u64 x) {
        u64 c = x;
        for (int i = 0; i < NW && c; i++) { u128 s = (u128)w[i] + c; w[i] = (u64)s; c = (u64)(s >> 64); }
        if (c) fatal("big number overflow (add): recompile with larger NW");
        return *this;
    }
    U& operator-=(const U& o) {
        u64 b = 0;
        for (int i = 0; i < NW; i++) {
            u128 d = (u128)w[i] - o.w[i] - b; w[i] = (u64)d; b = (u64)(d >> 64) ? 1 : 0;
        }
        if (b) fatal("big number underflow");
        return *this;
    }
    friend U operator+(U a, const U& b) { a += b; return a; }
    friend U operator-(U a, const U& b) { a -= b; return a; }
    friend U operator*(const U& a, const U& b) {
        u64 r[2 * NW]; memset(r, 0, sizeof r);
        int na = NW, nb = NW;
        while (na > 0 && !a.w[na - 1]) na--;
        while (nb > 0 && !b.w[nb - 1]) nb--;
        for (int i = 0; i < na; i++) {
            u64 c = 0;
            for (int j = 0; j < nb; j++) {
                u128 s = (u128)a.w[i] * b.w[j] + r[i + j] + c; r[i + j] = (u64)s; c = (u64)(s >> 64);
            }
            r[i + nb] += c;
        }
        for (int i = NW; i < 2 * NW; i++) if (r[i]) fatal("big number overflow (mul): recompile with larger NW");
        U o; memcpy(o.w, r, sizeof o.w); return o;
    }
    void shl1() {
        if (w[NW - 1] >> 63) fatal("big number overflow (shl)");
        for (int i = NW - 1; i > 0; i--) w[i] = (w[i] << 1) | (w[i - 1] >> 63);
        w[0] <<= 1;
    }
    void shr1() { for (int i = 0; i < NW - 1; i++) w[i] = (w[i] >> 1) | (w[i + 1] << 63); w[NW - 1] >>= 1; }
    int bits() const {
        for (int i = NW - 1; i >= 0; i--) if (w[i]) return 64 * i + 64 - __builtin_clzll(w[i]);
        return 0;
    }
    bool bit(int k) const { return (w[k >> 6] >> (k & 63)) & 1; }
    // divide by small d, return remainder
    u64 divsmall(u64 d) {
        u128 r = 0;
        for (int i = NW - 1; i >= 0; i--) { u128 c = (r << 64) | w[i]; w[i] = (u64)(c / d); r = c % d; }
        return (u64)r;
    }
    double dbl() const { double x = 0; for (int i = NW - 1; i >= 0; i--) x = x * 18446744073709551616.0 + (double)w[i]; return x; }
    std::string str() const {
        if (zero()) return "0";
        U x = *this; std::string s;
        while (!x.zero()) {
            u64 r = x.divsmall(10000000000000000000ULL);
            char buf[24];
            if (x.zero()) snprintf(buf, sizeof buf, "%llu", (unsigned long long)r);
            else snprintf(buf, sizeof buf, "%019llu", (unsigned long long)r);
            s = std::string(buf) + s;
        }
        return s;
    }
    static U parse(const std::string& s) {
        U x;
        for (char c : s) {
            if (c < '0' || c > '9') fatal(("bad number " + s).c_str());
            x = x * U(10); x += (u64)(c - '0');
        }
        return x;
    }
    u64 hash() const { u64 h = 0x9e3779b97f4a7c15ULL; for (int i = 0; i < NW; i++) h = (h ^ w[i]) * 0x100000001b3ULL + (h >> 29); return h; }
};
static void divmod(const U& a, const U& b, U& q, U& r) {
    if (b.zero()) fatal("division by zero");
    if (a.small() && b.small()) { q = U(a.w[0] / b.w[0]); r = U(a.w[0] % b.w[0]); return; }
    if (b.small()) { q = a; r = U(q.divsmall(b.w[0])); return; }
    q = U(); r = U();
    for (int k = a.bits() - 1; k >= 0; k--) {
        r.shl1(); if (a.bit(k)) r.w[0] |= 1;
        if (r >= b) { r -= b; q.w[k >> 6] |= (1ULL << (k & 63)); }
    }
}

static inline u64 mix64(u64 x) {
    x += 0x9e3779b97f4a7c15ULL; x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL; return x ^ (x >> 31);
}

// ---------------------------------------------------------------- open-addressing map: index table + dense entries
template <class K, class V, class H>
struct FlatMap {
    // entries live in chunks of up to CS (each chunk grows by doubling until full), so a big table never
    // reallocates (and briefly doubles) all of its entries at once
    static const int CB = 20; static const size_t CS = (size_t)1 << CB;
    std::vector<std::vector<std::pair<K, V>>> ch; size_t n = 0;
    std::vector<u32> slot;   // 0 = empty, else index+1
    u64 mask = 0;
    std::pair<K, V>& at(size_t i) { return ch[i >> CB][i & (CS - 1)]; }
    size_t size() const { return n; }
    void clear() { std::vector<std::vector<std::pair<K, V>>>().swap(ch); n = 0; std::vector<u32>().swap(slot); mask = 0; }
    void grow() {
        size_t cap = slot.empty() ? 16 : slot.size() * 2;
        std::vector<u32>().swap(slot); std::vector<u32>(cap, 0).swap(slot); mask = cap - 1;
        for (size_t i = 0; i < n; i++) {
            u64 p = H()(at(i).first) & mask;
            while (slot[p]) p = (p + 1) & mask;
            slot[p] = (u32)(i + 1);
        }
    }
    V* find(const K& k) {
        if (slot.empty()) return nullptr;
        u64 p = H()(k) & mask;
        while (u32 s = slot[p]) {
            std::pair<K, V>& e = at(s - 1);
            if (e.first == k) return &e.second;
            p = (p + 1) & mask;
        }
        return nullptr;
    }
    V& insert(const K& k, const V& v) {   // k must be absent
        if ((n + 1) * 10 >= slot.size() * 7) grow();
        if (n >= 0xfffffff0u) fatal("table too big");
        if (ch.empty() || ch.back().size() == CS) ch.emplace_back();
        ch.back().emplace_back(k, v); n++;
        u64 p = H()(k) & mask;
        while (slot[p]) p = (p + 1) & mask;
        slot[p] = (u32)n;
        return ch.back().back().second;
    }
    size_t bytes() const { size_t b = slot.capacity() * 4; for (auto& c : ch) b += c.capacity() * sizeof(std::pair<K, V>); return b; }
};

// ---------------------------------------------------------------- machine
struct Tr { int8_t wr, mv, nq; bool ok; };
static std::vector<std::array<Tr, 2>> table_of(const std::string& m) {
    std::vector<std::array<Tr, 2>> T;
    size_t i = 0;
    while (i < m.size()) {
        std::string s = m.substr(i, 6); i += 7;
        std::array<Tr, 2> row;
        for (int r = 0; r < 2; r++) {
            std::string t = s.substr(3 * r, 3);
            if (t[2] == '-') row[r] = {0, 0, 0, false};
            else row[r] = {(int8_t)(t[0] - '0'), (int8_t)(t[1] == 'R' ? 1 : -1), (int8_t)(t[2] - 'A'), true};
        }
        T.push_back(row);
    }
    return T;
}
static std::string mirror(const std::string& m) {
    std::string o = m;
    for (size_t i = 0; i < o.size(); i++)
        if (i % 7 == 1 || i % 7 == 4) o[i] = o[i] == 'L' ? 'R' : o[i] == 'R' ? 'L' : o[i];   // '---' untouched
    return o;
}

struct Trouble { std::string why; };
struct StopEx { std::vector<u64> levels; int q; U steps; };

// ---------------------------------------------------------------- modular arithmetic for the rope hashes
// P1 is a safe prime (P1 = 2q+1, q prime) and B1 a square, so B1 has prime order q: B1^L = 1 only if q | L.
// (With the Mersenne prime 2^61-1, whose P1-1 is smooth, every rope of a highly composite length L that is a
// pure power hashed to 0, and x^n, y^m of equal length collided: found at 2.18e525 on 1RB1LC_1LA1RD_..., 12 Dec 2026.)
static const u64 P1 = 2305843009213691579ULL;
static const u128 P2 = (((u128)1) << 89) - 1;
static const u64 B1 = 1000006000009ULL /* 1000003^2 */, B2 = 998244353;
// P1 = 2^61 - 2373: reduce by folding the bits above 2^61 (x = hi*2^61 + lo == hi*2373 + lo)
static const u64 C1 = (1ULL << 61) - P1, M61 = (1ULL << 61) - 1;
static inline u64 mul1(u64 a, u64 b) {
    u128 x = (u128)a * b;   // a, b < 2^61, so x >> 61 < 2^61
    u128 y = (u128)(u64)(x >> 61) * C1 + (u64)(x & M61);
    u64 r = (u64)(y >> 61) * C1 + (u64)(y & M61);
    if (r >= P1) r -= P1;
    return r;
}
static inline u64 add1(u64 a, u64 b) { u64 r = a + b; if (r >= P1) r -= P1; return r; }
static inline u128 mul2(u128 a, u128 b) {
    u64 a0 = (u64)a, a1 = (u64)(a >> 64), b0 = (u64)b, b1 = (u64)(b >> 64);
    u128 p00 = (u128)a0 * b0;
    u128 p01 = (u128)a0 * b1 + (u128)a1 * b0;
    u128 p11 = (u128)a1 * b1;
    u128 t = p01 << 64;
    u128 lo = p00 + t; u64 carry = lo < p00 ? 1 : 0;
    u128 hi = (p01 >> 64) + p11 + carry;
    u128 r = (lo & P2) + (lo >> 89) + (hi << 39);
    r = (r & P2) + (r >> 89);
    r = (r & P2) + (r >> 89);
    while (r >= P2) r -= P2;
    return r;
}
static inline u128 add2(u128 a, u128 b) { u128 r = a + b; if (r >= P2) r -= P2; return r; }
static u64 pow1(u64 r, const U& n) {
    u64 res = 1; int nb = n.bits();
    for (int k = nb - 1; k >= 0; k--) { res = mul1(res, res); if (n.bit(k)) res = mul1(res, r); }
    return res;
}
static u128 pow2(u128 r, const U& n) {
    u128 res = 1; int nb = n.bits();
    for (int k = nb - 1; k >= 0; k--) { res = mul2(res, res); if (n.bit(k)) res = mul2(res, r); }
    return res;
}
static u64 mod1(const U& n) {
    u64 b64 = mul1(1ULL << 32, 1ULL << 32);   // 2^64 mod P1
    u64 r = 0;
    for (int i = NW - 1; i >= 0; i--) r = add1(mul1(r, b64), n.w[i] % P1);
    return r;
}
static u128 mod2(const U& n) {
    u128 b64 = ((u128)1) << 64;   // < P2
    u128 r = 0;
    for (int i = NW - 1; i >= 0; i--) r = add2(mul2(r, b64), (u128)n.w[i]);
    return r;
}
struct H64 { u64 operator()(u64 x) const { return mix64(x); } };
struct H128 { u64 operator()(u128 x) const { return mix64((u64)x ^ mix64((u64)(x >> 64))); } };
static FlatMap<u64, u64, H64> INV1;
static FlatMap<u128, u128, H128> INV2;
// cached r^n for the rope hashes (many ropes share a length, so the same powers recur)
struct PwKey1 { u64 r; U n; bool operator==(const PwKey1& o) const { return r == o.r && n == o.n; } };
struct PwKey2 { u128 r; U n; bool operator==(const PwKey2& o) const { return r == o.r && n == o.n; } };
struct PwH1 { size_t operator()(const PwKey1& k) const { return mix64(k.r ^ k.n.hash()); } };
struct PwH2 { size_t operator()(const PwKey2& k) const { return mix64((u64)k.r ^ mix64((u64)(k.r >> 64)) ^ k.n.hash()); } };
static std::unordered_map<PwKey1, u64, PwH1> PW1;
static std::unordered_map<PwKey2, u128, PwH2> PW2;
static u64 pow1c(u64 r, const U& n) {
    PwKey1 k{r, n}; auto it = PW1.find(k); if (it != PW1.end()) return it->second;
    if (PW1.size() > (1u << 18)) PW1.clear();
    u64 v = pow1(r, n); PW1.emplace(k, v); return v;
}
static u128 pow2c(u128 r, const U& n) {
    PwKey2 k{r, n}; auto it = PW2.find(k); if (it != PW2.end()) return it->second;
    if (PW2.size() > (1u << 18)) PW2.clear();
    u128 v = pow2(r, n); PW2.emplace(k, v); return v;
}
static u64 pow1s(u64 r, u64 e) { u64 res = 1; while (e) { if (e & 1) res = mul1(res, r); r = mul1(r, r); e >>= 1; } return res; }
static u128 pow2s(u128 r, u64 e) { u128 res = 1; while (e) { if (e & 1) res = mul2(res, r); r = mul2(r, r); e >>= 1; } return res; }
struct UH { size_t operator()(const U& k) const { return k.hash(); } };
// (B1^n, B2^n), memoised for every binary prefix n >> j: the counts n met down a block chain are mostly
// floor halvings of one another or differ in a few low bits, so a new n usually costs a few multiplications
struct BnV { u64 a; u128 b; };
static std::unordered_map<U, BnV, UH> BN;
static const BnV& bn(const U& n) {
    auto it = BN.find(n); if (it != BN.end()) return it->second;
    if (BN.size() > (1u << 19)) BN.clear();
    static std::vector<U> pre; pre.clear(); U m = n; BnV v{1, 1};
    while (true) {
        if (m.zero()) break;
        auto jt = BN.find(m); if (jt != BN.end()) { v = jt->second; break; }
        if (pre.size() >= 48) {   // no short way from a known prefix: plain exponentiation, keep only n
            BnV d{pow1(B1, n), pow2((u128)B2, n)};
            return BN.emplace(n, d).first->second;
        }
        pre.push_back(m); m.shr1();
    }
    for (size_t i = pre.size(); i-- > 0;) {
        v.a = mul1(v.a, v.a); v.b = mul2(v.b, v.b);
        if (pre[i].w[0] & 1) { v.a = mul1(v.a, B1); v.b = mul2(v.b, (u128)B2); }
        BN[pre[i]] = v;
    }
    return BN.find(n)->second;
}
static u64 bn1(const U& n) { return bn(n).a; }
static u128 bn2(const U& n) { return bn(n).b; }
static u64 inv1(u64 r) { u64* p = INV1.find(r); if (p) return *p; if (INV1.size() > (1u << 20)) INV1.clear(); U e(P1 - 2); u64 v = pow1(r - 1, e); INV1.insert(r, v); return v; }
static u128 inv2(u128 r) { u128* p = INV2.find(r); if (p) return *p; if (INV2.size() > (1u << 20)) INV2.clear(); U e; e.w[0] = (u64)(P2 - 2); e.w[1] = (u64)((P2 - 2) >> 64); u128 v = pow2(r - 1, e); INV2.insert(r, v); return v; }
// geometric sums 1 + r + ... + r^(n-1) given rn = r^n
static u64 geo1r(u64 r, const U& n, u64 rn) { if (r == 1) return mod1(n); return mul1((rn + P1 - 1) % P1, inv1(r)); }
static u128 geo2r(u128 r, const U& n, u128 rn) { if (r == 1) return mod2(n); return mul2((rn + P2 - 1) % P2, inv2(r)); }
static u64 geo1(u64 r, const U& n) {
    if (r == 1) return mod1(n);
    u64* p = INV1.find(r); u64 inv;
    if (!p) {
        if (INV1.size() > (1u << 20)) INV1.clear();
        U e(P1 - 2); inv = pow1(r - 1, e); INV1.insert(r, inv);
    } else inv = *p;
    return mul1((pow1c(r, n) + P1 - 1) % P1, inv);
}
static u128 geo2(u128 r, const U& n) {
    if (r == 1) return mod2(n);
    u128* p = INV2.find(r); u128 inv;
    if (!p) {
        if (INV2.size() > (1u << 20)) INV2.clear();
        U e; e.w[0] = (u64)(P2 - 2); e.w[1] = (u64)((P2 - 2) >> 64); inv = pow2(r - 1, e); INV2.insert(r, inv);
    } else inv = *p;
    return mul2((pow2c(r, n) + P2 - 1) % P2, inv);
}

// ---------------------------------------------------------------- ropes (hash-consed words, interned by content)
enum { K_EMPTY = 0, K_SYM = 1, K_CAT = 2, K_POW = 3 };
// big numbers of the ropes (lengths, power counts) live in a limb pool: only the limbs in use are stored
struct LimbPool {
    static const size_t PS = (size_t)1 << 20;
    std::vector<std::vector<u64>> pool;
    u64 put(const U& x) {
        int nl = (x.bits() + 63) / 64;
        if (pool.empty() || pool.back().size() + nl > PS) { pool.emplace_back(); pool.back().reserve(PS); }
        size_t ci = pool.size() - 1, ix = pool.back().size();
        for (int i = 0; i < nl; i++) pool.back().push_back(x.w[i]);
        return ((u64)ci << 28) | ((u64)ix << 8) | (u64)nl;
    }
    U get(u64 off) const {
        U o; int nl = (int)(off & 0xff); size_t ci = off >> 28, ix = (off >> 8) & (PS - 1);
        for (int i = 0; i < nl; i++) o.w[i] = pool[ci][ix + i];
        return o;
    }
    bool eq(u64 off, const U& x) const {
        int nl = (int)(off & 0xff); size_t ci = off >> 28, ix = (off >> 8) & (PS - 1);
        for (int i = 0; i < NW; i++) { u64 v = i < nl ? pool[ci][ix + i] : 0; if (v != x.w[i]) return false; }
        return true;
    }
    size_t bytes() const { size_t b = 0; for (auto& p : pool) b += p.capacity() * 8; return b; }
};
struct RNode { u128 h2, p2; u64 h1, p1; u64 len; u32 a, b, rt; u8 kind; };
struct PowX { u64 n, rc; };
struct RKey { u64 h1; u128 h2; U len; bool operator==(const RKey& o) const { return h1 == o.h1 && h2 == o.h2 && len == o.len; } };
struct PKey { u32 x; U n; bool operator==(const PKey& o) const { return x == o.x && n == o.n; } };
struct HPK { u64 operator()(const PKey& k) const { return mix64(k.x ^ k.n.hash()); } };

struct Ropes {
    std::vector<RNode> nd;
    std::vector<PowX> px;
    LimbPool lp;
    std::vector<u32> slot; u64 mask = 0;
    FlatMap<PKey, u32, HPK> pc;
    Ropes() { RNode e{}; e.kind = K_EMPTY; e.p1 = 1; e.p2 = 1; e.rt = 0; e.len = lp.put(U(0)); nd.push_back(e); px.push_back(PowX{lp.put(U(0)), lp.put(U(0))}); grow(); }
    size_t size() const { return nd.size(); }
    size_t bytes() const { return nd.capacity() * sizeof(RNode) + px.capacity() * sizeof(PowX) + slot.capacity() * 4 + pc.bytes() + lp.bytes(); }
    static u64 hk(u64 h1, u128 h2) { return mix64(h1 ^ (u64)h2 ^ ((u64)(h2 >> 64) << 17)); }
    void grow() {
        size_t cap = slot.empty() ? 1024 : slot.size() * 2;
        std::vector<u32>(cap, 0).swap(slot); mask = cap - 1;
        for (size_t i = 1; i < nd.size(); i++) {
            u64 p = hk(nd[i].h1, nd[i].h2) & mask;
            while (slot[p]) p = (p + 1) & mask;
            slot[p] = (u32)i;
        }
    }
    U len(u32 r) const { return lp.get(nd[r].len); }
    U rc(u32 r) const { return nd[r].kind == K_POW && nd[r].b ? lp.get(px[nd[r].b].rc) : U(1); }
    U n(u32 r) const { return lp.get(px[nd[r].b].n); }
    // returns existing id for this content or creates it
    u32 mk(u8 kind, u32 a, u32 b, const U* npow, const U& ln, u64 h1, u128 h2, u64 p1, u128 p2) {
        u64 p = hk(h1, h2) & mask;
        while (u32 s = slot[p]) {
            const RNode& x = nd[s];
            if (x.h1 == h1 && x.h2 == h2 && lp.eq(x.len, ln)) return s;
            p = (p + 1) & mask;
        }
        if ((nd.size() + 1) * 10 >= slot.size() * 7) {
            grow(); p = hk(h1, h2) & mask;
            while (slot[p]) p = (p + 1) & mask;
        }
        if (nd.size() >= 0xfffffff0u) fatal("too many ropes");
        u32 i = (u32)nd.size();
        RNode x; x.h1 = h1; x.h2 = h2; x.p1 = p1; x.p2 = p2; x.len = lp.put(ln); x.a = a; x.b = b; x.kind = kind;
        if (kind == K_POW) {
            x.rt = nd[a].rt;
            x.b = (u32)px.size();
            U rcn = rc(a) * *npow; px.push_back(PowX{lp.put(*npow), lp.put(rcn)});
        } else x.rt = i;
        nd.push_back(x);
        slot[p] = i;
        return i;
    }
    u32 sym(int q) { return mk(K_SYM, (u32)q, 0, nullptr, U(1), (u64)(q + 1), (u128)(q + 1), B1, (u128)B2); }
    u32 cat(u32 x, u32 y) {
        if (x == 0) return y;
        if (y == 0) return x;
        if (nd[x].rt == nd[y].rt) {
            // x = r^a, y = r^b: the hashes of r^(a+b) follow from the concatenation formula (same content, so the
            // same values _pow would compute), without exponentiating
            u32 rt = nd[x].rt; U n = rc(x) + rc(y);
            PKey k{rt, n};
            u32* v = pc.find(k);
            if (v) return *v;
            if (pc.size() > 200000) pc.clear();
            const RNode &X = nd[x], &Y = nd[y];
            u64 h1 = add1(mul1(X.h1, Y.p1), Y.h1);
            u128 h2 = add2(mul2(X.h2, Y.p2), Y.h2);
            u64 p1 = mul1(X.p1, Y.p1); u128 p2 = mul2(X.p2, Y.p2);
            U ln = len(x) + len(y);
            u32 r = mk(K_POW, rt, 0, &n, ln, h1, h2, p1, p2);
            pc.insert(k, r);
            return r;
        }
        const RNode &X = nd[x], &Y = nd[y];
        u64 h1 = add1(mul1(X.h1, Y.p1), Y.h1);
        u128 h2 = add2(mul2(X.h2, Y.p2), Y.h2);
        U ln = len(x) + len(y);
        u64 p1 = mul1(X.p1, Y.p1); u128 p2 = mul2(X.p2, Y.p2);
        return mk(K_CAT, x, y, nullptr, ln, h1, h2, p1, p2);
    }
    u32 pow(u32 x, const U& n) {
        if (n.zero() || x == 0) return 0;
        if (n == U(1)) return x;
        U rcx = rc(x);
        if (rcx > U(1)) return pow(nd[x].rt, rcx * n);
        PKey k{x, n};
        u32* v = pc.find(k);
        if (v) return *v;
        if (pc.size() > 200000) pc.clear();
        u32 r = _pow(x, n);
        pc.insert(k, r);
        return r;
    }
    u32 _pow(u32 x, const U& n) {
        RNode X = nd[x];
        U L = len(x);
        // X.p = B^L, so X.p^n = (B^n)^L: with B^n cached per n (n recurs down the block chain) and L small,
        // this costs log2(L) multiplications instead of log2(n)
        u64 rn1; u128 rn2;
        if (L.small()) { u64 l = L.lo(); rn1 = pow1s(bn1(n), l); rn2 = pow2s(bn2(n), l); }
        else { rn1 = pow1c(X.p1, n); rn2 = pow2c(X.p2, n); }
        u64 h1 = mul1(X.h1, geo1r(X.p1, n, rn1));
        u128 h2 = mul2(X.h2, geo2r(X.p2, n, rn2));
        U ln = L * n;
        return mk(K_POW, x, 0, &n, ln, h1, h2, rn1, rn2);
    }
    u32 seq(const std::vector<int>& s) { u32 r = 0; for (int q : s) r = cat(r, sym(q)); return r; }
    u32 cats(std::vector<u32> parts) {
        std::vector<u32> p2;
        for (u32 p : parts) if (p) p2.push_back(p);
        if (p2.empty()) return 0;
        while (p2.size() > 1) {
            std::vector<u32> nx;
            for (size_t i = 0; i < p2.size(); i += 2) nx.push_back(i + 1 < p2.size() ? cat(p2[i], p2[i + 1]) : p2[i]);
            p2.swap(nx);
        }
        return p2[0];
    }
    u32 prefix(u32 r, const U& p) {
        if (p.zero()) return 0;
        if (p >= len(r)) return r;
        u8 k = nd[r].kind;
        if (k == K_CAT) {
            u32 a = nd[r].a, b = nd[r].b;
            U la = len(a);
            if (p <= la) return prefix(a, p);
            return cat(a, prefix(b, p - la));
        }
        if (k == K_POW) {
            u32 x = nd[r].a;
            U full, rem; divmod(p, len(x), full, rem);
            u32 pw = pow(x, full);
            return cat(pw, prefix(x, rem));
        }
        fatal("prefix of a symbol");
        return 0;
    }
};

// ---------------------------------------------------------------- tape (cells with value 1; positions may be < 0)
struct Tape {
    std::vector<u8> c; long off = 0;
    Tape() { c.assign(4096, 0); off = 2048; }
    void fit(long x) {
        while (x + off < 0) { size_t n = c.size(); std::vector<u8> d(2 * n, 0); memcpy(&d[n], &c[0], n); c.swap(d); off += n; }
        while (x + off >= (long)c.size()) c.resize(c.size() * 2, 0);
    }
    int get(long x) const { long i = x + off; return (i < 0 || i >= (long)c.size()) ? 0 : c[i]; }
    void set(long x, int v) { fit(x); c[x + off] = (u8)v; }
    bool empty() const { for (u8 v : c) if (v) return false; return true; }
    long mn() const { for (size_t i = 0; i < c.size(); i++) if (c[i]) return (long)i - off; return 0; }
    long mx() const { for (size_t i = c.size(); i-- > 0;) if (c[i]) return (long)i - off; return 0; }
};

// ---------------------------------------------------------------- engine
struct Engine;

struct SKey { u32 r; u8 c; bool operator==(const SKey& o) const { return r == o.r && c == o.c; } };
struct HSK { u64 operator()(const SKey& k) const { return mix64(((u64)k.r << 8) | k.c); } };
struct SVal { U steps; u32 out; u8 c; };
typedef std::array<int8_t, 8> Rho;   // -1 = unknown
static Rho rho_empty() { Rho r; r.fill(-1); return r; }

struct Side {
    Engine* e; int od; int w;
    std::vector<u8> blocks;            // block contents, bit i = cell i (inner to outer)
    std::vector<Rho> rho;
    std::vector<FlatMap<SKey, SVal, HSK>> memo;
    bool guess = false;
    long mm_k = -1; int mm_q0 = -1, mm_q = -1;
    bool hg_changed = false;
    bool log_learn = false; std::vector<std::pair<size_t,int>> learned;   // --searchundo: rho entries learned by probes during one run
    void undo_learned() { for (auto& x : learned) rho[x.first][x.second] = -1; if (!learned.empty()) clear_memo(); learned.clear(); }   // a halt after guessed returns made us recompute some rho entries
    int plain_rho(size_t k1, int q, long lim);   // last response mismatch seen (block k, entry q0, observed exit q)
    Side(Engine* e_, int od_, int w_, const std::vector<u8>& bl) : e(e_), od(od_), w(w_), blocks(bl) {
        rho.assign(bl.size(), rho_empty()); memo.resize(bl.size());
    }
    void ensure(size_t k) { while (blocks.size() <= k) { blocks.push_back(0); rho.push_back(rho_empty()); memo.emplace_back(); } }
    void clear_memo() { for (auto& m : memo) m.clear(); }
    Rho& inner_rho(size_t k);
    int probe(size_t k, int q, int depth, const std::vector<u8>* bl);
    void excursion(size_t k, u8 c, int q0, u8& cout, u32& rout, U& steps);
    void process(size_t k, u8 c, u32 r, u8& cout, u32& rout, U& steps);
    U run(u32 r, std::vector<u8>& out);   // throws Trouble
    int lf(size_t k, u8& c, u32 r, U& off);                        // fast search: offset of the first failing symbol
    bool lo_out(size_t k, u8 c, u32 r, U x, U& off);                // fast search: input symbol whose output holds x
    int find_fail_prefix(u32 r0, U& p);                             // 0 = no failure, 1 = p found, -1 = give up
    size_t bytes() const { size_t b = 0; for (auto& m : memo) b += m.bytes() + sizeof(m); return b; }
};

struct NKey { u64 c; u32 j, prev; bool operator==(const NKey& o) const { return c == o.c && j == o.j && prev == o.prev; } };
struct HNK { u64 operator()(const NKey& k) const { return mix64(k.c ^ mix64(((u64)k.j << 32) | k.prev)); } };
struct NInfo { u64 c; u32 j, prev; };
// hash-consed left-region nodes (content c of level j on top of node prev); ids are stable; dead ids (j == DEADJ) are
// recycled through a free list after a node cleanup (Engine::gc)
static const u32 DEADJ = 0xfffffffeu;
struct NodeTab {
    static const int CB = 20; static const size_t CS = (size_t)1 << CB;
    std::vector<std::vector<NInfo>> ch; size_t n = 0, live = 0;
    std::vector<u32> slot; u64 mask = 0;   // 0 = empty, else id+1
    std::vector<u32> freel;
    NInfo& operator[](size_t i) { return ch[i >> CB][i & (CS - 1)]; }
    const NInfo& operator[](size_t i) const { return ch[i >> CB][i & (CS - 1)]; }
    size_t size() const { return live; }
    size_t ids() const { return n; }
    static u64 hk(u64 c, u32 j, u32 prev) { return mix64(c ^ mix64(((u64)j << 32) | prev)); }
    void reindex(size_t cap) {
        std::vector<u32>().swap(slot); std::vector<u32>(cap, 0).swap(slot); mask = cap - 1;
        for (size_t i = 0; i < n; i++) {
            const NInfo& x = (*this)[i]; if (x.j == DEADJ) continue;
            u64 p = hk(x.c, x.j, x.prev) & mask;
            while (slot[p]) p = (p + 1) & mask;
            slot[p] = (u32)(i + 1);
        }
    }
    u32 get(u64 c, u32 j, u32 prev) {
        if (slot.empty()) reindex(1024);
        u64 p = hk(c, j, prev) & mask;
        while (u32 s = slot[p]) {
            const NInfo& x = (*this)[s - 1];
            if (x.c == c && x.j == j && x.prev == prev) return s - 1;
            p = (p + 1) & mask;
        }
        if ((live + 1) * 10 >= slot.size() * 7) {
            reindex(slot.size() * 2); p = hk(c, j, prev) & mask;
            while (slot[p]) p = (p + 1) & mask;
        }
        u32 i;
        if (!freel.empty()) { i = freel.back(); freel.pop_back(); (*this)[i] = NInfo{c, j, prev}; }
        else {
            if (n >= 0xfffffff0u) fatal("too many nodes");
            if (ch.empty() || ch.back().size() == CS) { ch.emplace_back(); ch.back().reserve(CS); }
            ch.back().push_back(NInfo{c, j, prev}); i = (u32)n; n++;
        }
        live++;
        slot[p] = i + 1;
        return i;
    }
    // keep only the ids with mark[i] set; the others go to the free list
    void sweep(const std::vector<u64>& mark) {
        std::vector<u32>().swap(freel);
        live = 0;
        for (size_t i = 0; i < n; i++) {
            NInfo& x = (*this)[i];
            if ((mark[i >> 6] >> (i & 63)) & 1) { live++; continue; }
            x.j = DEADJ;
        }
        for (size_t i = n; i-- > 0;) if ((*this)[i].j == DEADJ) freel.push_back((u32)i);   // lowest ids reused first
        size_t cap = 1024; while (cap * 7 <= live * 20) cap *= 2;   // load <= 0.35 after a cleanup
        reindex(cap);
    }
    size_t bytes() const { size_t b = slot.capacity() * 4 + freel.capacity() * 4; for (auto& c : ch) b += c.capacity() * sizeof(NInfo); return b; }
};
struct MKey { u32 nid, rv; u8 q; bool operator==(const MKey& o) const { return nid == o.nid && rv == o.rv && q == o.q; } };
struct HMK { u64 operator()(const MKey& k) const { return mix64(((u64)k.nid << 32) ^ ((u64)k.rv << 8) ^ k.q); } };
struct MVal { U steps; u32 nid, rope; u8 q; };
// left memo with the step counts stored in a limb pool (only the limbs in use), ~3x smaller than FlatMap<MKey, MVal>
struct MValC { u64 off; u32 nid, rope; u8 q, hit; };
struct LeftMemo {
    FlatMap<MKey, MValC, HMK> m;
    static const size_t PS = (size_t)1 << 20;
    std::vector<std::vector<u64>> pool;
    size_t size() const { return m.size(); }
    void clear() { m.clear(); std::vector<std::vector<u64>>().swap(pool); }
    bool find(const MKey& k, MVal& out) {
        MValC* c = m.find(k); if (!c) return false;
        c->hit = 1;
        out.nid = c->nid; out.rope = c->rope; out.q = c->q;
        memset(out.steps.w, 0, sizeof out.steps.w);
        int nl = (int)(c->off & 0xff); size_t ci = c->off >> 28, ix = (c->off >> 8) & (PS - 1);
        for (int i = 0; i < nl; i++) out.steps.w[i] = pool[ci][ix + i];
        return true;
    }
    void insert(const MKey& k, const MVal& v) {
        int nl = (v.steps.bits() + 63) / 64;
        if (pool.empty() || pool.back().size() + nl > PS) { pool.emplace_back(); pool.back().reserve(PS); }
        size_t ci = pool.size() - 1, ix = pool.back().size();
        for (int i = 0; i < nl; i++) pool.back().push_back(v.steps.w[i]);
        MValC c; c.off = ((u64)ci << 28) | ((u64)ix << 8) | (u64)nl; c.nid = v.nid; c.rope = v.rope; c.q = v.q; c.hit = 0;
        m.insert(k, c);
    }
    size_t bytes() const { size_t b = m.bytes(); for (auto& p : pool) b += p.capacity() * 8; return b; }
    void steps_of(const MValC& c, U& out) const {
        memset(out.w, 0, sizeof out.w);
        int nl = (int)(c.off & 0xff); size_t ci = c.off >> 28, ix = (c.off >> 8) & (PS - 1);
        for (int i = 0; i < nl; i++) out.w[i] = pool[ci][ix + i];
    }
};
static const u32 NONE = 0xffffffffu;

struct Tables {
    Ropes R;
    NodeTab ninfo;
    LeftMemo memo;
    Rho core_rho;
    std::unique_ptr<Side> Rs;
};

static long rss_bytes() {
    FILE* f = fopen("/proc/self/statm", "r"); long a = 0, b = 0;
    if (f) { if (fscanf(f, "%ld %ld", &a, &b) != 2) b = 0; fclose(f); }
    return b * 4096;
}
static double now() { struct timeval tv; gettimeofday(&tv, 0); return tv.tv_sec + tv.tv_usec * 1e-6; }

struct SearchHint { bool have = false; U t; long b = 0, h = 0; int q = 0; U len; u64 h1 = 0; u128 h2 = 0; U lo, hi, g; int phase = 0; };

struct Engine {
    std::string m; std::vector<std::array<Tr, 2>> T; int cl, cr, w;
    Tape tape; long h = 0; int q = 0; U t;
    U direct; long rebuilds = 0; bool halted = false; U halted_at;
    long gcs = 0, gc_every = 0; double gc_s = 0; long gc_mem = 0; double gc_keep = 0.35; bool gc_due = false;
    std::vector<u32> pins;   // node ids held by live run_level/oracle frames (roots for gc)
    struct Pin {
        std::vector<u32>& v; size_t i;
        Pin(std::vector<u32>& v_, u32 x) : v(v_), i(v_.size()) { v.push_back(x); }
        ~Pin() { v.resize(i); }
        void set(u32 x) { v[i] = x; }
    };
    long memo_drops = 0, oracles = 0, excursions = 0, rho_changes = 0, flushes = 0, core_changes = 0;
    size_t rope_cap = 1500000; long hard_mem = 0;
    std::map<u64, u32> rvers; long rv_cache = -1;
    std::map<std::string, long> fails;
    bool has_b = false; long b = 0;
    std::shared_ptr<Tables> tb;
    std::map<long, std::shared_ptr<Tables>> cache;
    u32 J = 0, top = 0;
    long early_streak = 0, hint_used = 0;
    std::string dump_dir; long ndump = 0; bool search_undo = false;
    bool fast_search = false; long fs_ok = 0, fs_fallback = 0, fs_iters = 0;
    long rho_fix = 0, rho_fixes = 0, rho_guesses = 0, fix_streak = 0, rho_window = -1, rho_refreshed = 0, rho_cycles = 0,
         dummy_fix_ = 0; std::unordered_set<u64> fixes_seen; long dummy2_ = 0, mm_repeat = 0, mm_last_k = -1; int mm_last_q0 = -1, mm_last_q = -1;
    bool guess_r = false;
    SearchHint search_hint;
    std::function<void(const SearchHint&)> on_search;
    std::function<void(const std::string&)> log;
    std::function<void()> on_event;   // called by the driver wrapper (lrdeep's se) before each step_engine

    Engine(const std::string& m_, int cl_, int cr_, int w_) : m(m_), T(table_of(m_)), cl(cl_), cr(cr_), w(w_) {}
    Ropes& R() { return tb->R; }
    Side& Rs() { return *tb->Rs; }

    // ---------- plain simulation
    template <class F>
    void dstep(long n, F count) {
        long hh = h; int qq = q;
        for (long i = 0; i < n; i++) {
            int r = tape.get(hh); const Tr& tr = T[qq][r];
            if (!tr.ok) { h = hh; q = qq; halted = true; halted_at = t + U(1); throw Trouble{"HALT"}; }
            if (tr.wr != r) tape.set(hh, tr.wr);
            hh += tr.mv; qq = tr.nq; t += 1; count(hh);
        }
        h = hh; q = qq; direct += (u64)n;
    }
    void dstep(long n) { dstep(n, [](long) {}); }

    // ---------- cut
    u32 node0(u64 core) {
        return tb->ninfo.get(core, 0, NONE);
    }
    u32 nodej(u32 j, u32 prev, u64 blk) {
        return tb->ninfo.get(blk, j, prev);
    }
    std::vector<u64> levels_of(u32 nid) {
        std::vector<u64> out;
        while (nid != NONE) { const NInfo& x = tb->ninfo[nid]; out.push_back(x.c); nid = x.prev; }
        std::reverse(out.begin(), out.end());
        return out;
    }
    u64 core_bits(long bb) { u64 c = 0; for (int i = 0; i < cl + cr + 1; i++) if (tape.get(bb - cl + i)) c |= 1ULL << i; return c; }
    u64 lblock(long x) { u64 c = 0; for (int i = 0; i < w; i++) if (tape.get(x - i)) c |= 1ULL << i; return c; }
    u8 rblock(long x) { u8 c = 0; for (int i = 0; i < w; i++) if (tape.get(x + i)) c |= 1 << i; return c; }
    void build(long nb) {
        rv_cache = -1;
        if (has_b && b == nb) { rebuild_keep(); return; }
        if (has_b && tb) cache[b] = tb;
        if (cache.count(nb) && cache.size() <= 8) {
            tb = cache[nb]; b = nb; has_b = true;
            rebuild_keep(); log("cut: b=" + std::to_string(nb) + " at t=" + t.str() + " (cached)"); return;
        }
        if (cache.size() > 8) cache.clear();
        b = nb; has_b = true;
        tb = std::make_shared<Tables>();
        long lo = tape.empty() ? h : std::min(tape.mn(), h), hi = tape.empty() ? h : std::max(tape.mx(), h);
        u32 nid = node0(core_bits(nb));
        long x = nb - cl - 1; u32 j = 0;
        while (x >= lo) { j++; nid = nodej(j, nid, lblock(x)); x -= w; }
        J = j; top = nid;
        std::vector<u8> Rb; x = nb + cr + 1;
        while (x <= hi) { Rb.push_back(rblock(x)); x += w; }
        tb->core_rho = rho_empty();
        tb->Rs.reset(new Side(this, +1, w, Rb)); tb->Rs->guess = guess_r;
        log("cut: b=" + std::to_string(nb) + " at t=" + t.str());
    }
    void rebuild_keep() {
        long lo = std::min(tape.mn(), h), hi = std::max(tape.mx(), h);
        u32 nid = node0(core_bits(b));
        long x = b - cl - 1; u32 j = 0;
        while (x >= lo) { j++; nid = nodej(j, nid, lblock(x)); x -= w; }
        J = j; top = nid;
        std::vector<u8> Rb; x = b + cr + 1;
        while (x <= hi) { Rb.push_back(rblock(x)); x += w; }
        Rs().blocks = Rb;
        while (Rs().rho.size() < Rb.size()) { Rs().rho.push_back(rho_empty()); Rs().memo.emplace_back(); }
    }
    u32 rver() {
        if (rv_cache >= 0) return (u32)rv_cache;
        u64 k = 0;
        for (int i = 0; i < 8; i++) k |= (u64)(u8)tb->core_rho[i] << (8 * i);
        auto it = rvers.find(k);
        u32 v;
        if (it == rvers.end()) { v = (u32)rvers.size(); rvers[k] = v; } else v = it->second;
        rv_cache = v; return v;
    }
    int rho_r(int qq) {
        int r = tb->core_rho[qq];
        if (r < 0) {
            try { r = Rs().probe(0, qq, 0, nullptr); }
            catch (Trouble&) { throw Trouble{"core rho unknown"}; }
            tb->core_rho[qq] = (int8_t)r; rv_cache = -1;
        }
        return r;
    }
    // ---------- left side
    // core_sim: returns new cells, exit state, steps; appends right symbols to out
    void core_sim(u64 cells, int i, int qq, const U* budget, u64& cout, int& qx, u64& steps, std::vector<int>& out) {
        int n = cl + cr + 1; steps = 0;
        while (true) {
            int c = (cells >> i) & 1; const Tr& tr = T[qq][c];
            if (!tr.ok) throw Trouble{"halt in core"};
            if (tr.wr) cells |= 1ULL << i; else cells &= ~(1ULL << i);
            qq = tr.nq; i += tr.mv; steps++;
            if (i < 0) { cout = cells; qx = qq; return; }
            if (i >= n) {
                if (budget && U((u64)out.size()) == *budget) { StopEx s; s.levels.push_back(cells); s.q = qq; s.steps = U(steps); throw s; }
                out.push_back(qq); qq = rho_r(qq); i = n - 1;
            }
            if (steps > 10000000ULL) throw Trouble{"core runaway"};
        }
    }
    MVal oracle(u32 nid, int qq) {
        Pin pin(pins, nid);
        if (gc_due) gc();
        MKey k{nid, rver(), (u8)qq};
        { MVal hit; if (tb->memo.find(k, hit)) return hit; }
        if (ev_cap > 0 && oracles - ev_oracles0 > ev_cap) throw Trouble{"event oracle cap (pivot re-chosen)"};
        MVal v = run_level(nid, qq, -1, nullptr);
        // rver may have changed during run_level (a guessed core answer); Python keys by the value before the run
        tb->memo.insert(k, v); oracles++;
        if (oracles % 50000 == 0 && gc_mem > 0 && rss_bytes() > gc_mem) gc_due = true;
        if (gc_every > 0 && oracles % gc_every == 0) gc_due = true;   // test knob   // cleanup at the next oracle entry
        return v;
    }
    // node cleanup: keep the memo entries used since the last cleanup (highest levels first, at most gc_keep of the
    // memo), drop the rest, then free every node not reachable from the kept entries, the live frames (pins) and top.
    // The memo is only a cache and node ids never reach the output, so results do not change.
    void gc() {
        gc_due = false; double t0 = now();
        LeftMemo& M = tb->memo; NodeTab& N = tb->ninfo;
        size_t before_nodes = N.size(), before_memo = M.size();
        size_t keep_max = (size_t)(gc_keep * (double)M.size());
        std::vector<size_t> hist;
        for (size_t i = 0; i < M.m.size(); i++) {
            auto& e = M.m.at(i); if (!e.second.hit) continue;
            u32 j = N[e.first.nid].j; if (hist.size() <= j) hist.resize(j + 1, 0); hist[j]++;
        }
        // half the budget for entries hit since the last cleanup (highest levels first), the rest for the newest entries
        size_t acc = 0; long jmin = (long)hist.size();
        while (jmin > 0 && acc + hist[jmin - 1] <= keep_max / 2) { jmin--; acc += hist[jmin]; }
        std::vector<u8> keep(M.m.size(), 0);
        for (size_t i = 0; i < M.m.size(); i++) { auto& e = M.m.at(i); if (e.second.hit && (long)N[e.first.nid].j >= jmin) keep[i] = 1; }
        for (size_t i = M.m.size(); i-- > 0 && acc < keep_max;) if (!keep[i]) { keep[i] = 1; acc++; }
        LeftMemo K;
        for (size_t i = 0; i < M.m.size(); i++) {
            if (!keep[i]) continue;
            auto& e = M.m.at(i);
            MVal v; v.nid = e.second.nid; v.rope = e.second.rope; v.q = e.second.q; M.steps_of(e.second, v.steps);
            K.insert(e.first, v);
        }
        M.clear(); std::swap(M, K);
        mark_sweep();
        if (gc_mem > 0 && rss_bytes() > 0.85 * gc_mem) {   // still too big: drop the whole memo
            M.clear(); memo_drops++; mark_sweep();
            if (hard_mem > 0 && rss_bytes() > hard_mem) throw Trouble{"memory guard"};
        }
        gcs++; gc_s += now() - t0;
        if (log_gc) {
            char buf[300];
            snprintf(buf, sizeof buf, "gc %ld: nodes %zu -> %zu, memo %zu -> %zu (hit levels >= %ld), rss %.2f GB, %.1f s\n", gcs, before_nodes, N.size(),
                     before_memo, M.size(), jmin, rss_bytes() / 1e9, now() - t0);
            log_gc(buf);
        }
    }
    std::function<void(const char*)> log_gc;
    void mark_sweep() {
        NodeTab& N = tb->ninfo; LeftMemo& M = tb->memo;
        std::vector<u64> mark((N.ids() + 63) / 64, 0);
        auto root = [&](u32 x) {
            while (x != NONE && !((mark[x >> 6] >> (x & 63)) & 1)) { mark[x >> 6] |= 1ULL << (x & 63); x = N[x].prev; }
        };
        for (u32 x : pins) root(x);
        root(top);
        for (size_t i = 0; i < M.m.size(); i++) { auto& e = M.m.at(i); root(e.first.nid); root(e.second.nid); }
        N.sweep(mark);
        malloc_trim(0);
    }
    MVal run_level(u32 nid, int qq, int start, const U* budget) {
        Ropes& Rp = R();
        NInfo inf = tb->ninfo[nid];
        u32 j = inf.j;
        if (j == 0) {
            u64 cells; int qx; u64 st; std::vector<int> out;
            core_sim(inf.c, start < 0 ? 0 : start, qq, budget, cells, qx, st, out);
            MVal v; v.nid = node0(cells); v.q = (u8)qx; v.steps = U(st); v.rope = Rp.seq(out);
            return v;
        }
        u64 cells = inf.c; u32 prev = inf.prev; U steps; u64 dsteps = 0; std::vector<u32> ropes; U used;
        Pin pin(pins, prev);
        int idx;
        if (start < 0) idx = w - 1;
        else {
            MVal v;
            try { v = run_level(prev, qq, start, budget); }
            catch (StopEx& e) { e.levels.push_back(cells); throw; }
            prev = v.nid; pin.set(prev); qq = v.q; steps += v.steps; ropes.push_back(v.rope); used += Rp.len(v.rope); idx = 0;
        }
        while (true) {
            if (idx >= w) {
                MVal v; v.nid = nodej(j, prev, cells); v.q = (u8)qq; steps += dsteps; v.steps = steps; v.rope = R().cats(ropes);
                return v;
            }
            if (idx < 0) {
                MVal v;
                if (!budget) v = oracle(prev, qq);
                else {
                    v = oracle(prev, qq);
                    if (!(used + R().len(v.rope) <= *budget)) {
                        U nb = *budget - used;
                        try { v = run_level(prev, qq, -1, &nb); }
                        catch (StopEx& e) { e.steps += steps; e.steps += dsteps; e.levels.push_back(cells); throw; }
                    }
                }
                prev = v.nid; pin.set(prev); qq = v.q; steps += v.steps; ropes.push_back(v.rope); used += R().len(v.rope); idx = 0;
                continue;
            }
            int c = (cells >> idx) & 1; const Tr& tr = T[qq][c];
            if (!tr.ok) throw Trouble{"halt in left block"};
            if (tr.wr) cells |= 1ULL << idx; else cells &= ~(1ULL << idx);
            qq = tr.nq; idx += tr.mv == -1 ? 1 : -1; dsteps++;
        }
    }
    MVal event_run(const U* budget) {
        int start = (int)(h - (b - cl));
        return run_level(top, q, start, budget);
    }
    Tape materialise(const std::vector<u64>& levels, const std::vector<u8>& rbl) {
        Tape tp;
        u64 core = levels[0];
        for (int i = 0; i < cl + cr + 1; i++) if ((core >> i) & 1) tp.set(b - cl + i, 1);
        long x = b - cl - 1;
        for (size_t l = 1; l < levels.size(); l++) {
            for (int i = 0; i < w; i++) if ((levels[l] >> i) & 1) tp.set(x - i, 1);
            x -= w;
        }
        x = b + cr + 1;
        for (u8 c : rbl) { for (int i = 0; i < w; i++) if ((c >> i) & 1) tp.set(x + i, 1); x += w; }
        return tp;
    }
    void flush_tables_ropecap() {
        // like step_engine's rope cap: drop ropes, left memo and right memo (nodes stay)
        tb->R = Ropes();
        tb->memo.clear(); Rs().clear_memo(); flushes++;
    }
    // returns 1 committed, 0 fell back, -1 (Python None) handled a failure and is back in the core
    int step_engine() {
        if (R().size() > rope_cap) flush_tables_ropecap();
        ev_oracles0 = oracles;
        MVal ev = event_run(nullptr);
        u32 rp = ev.rope;
        std::vector<u8> rbl; U rst; bool ok = true;
        Rs().mm_k = -1; Rs().hg_changed = false;
        Rs().log_learn = search_undo; Rs().learned.clear();
        try { rst = Rs().run(rp, rbl); Rs().learned.clear(); }
        catch (Trouble& e) {
            ok = false; fails[e.why.substr(0, 70)]++;
            if (search_undo) Rs().undo_learned();
            bool fix_ok = fix_streak < 512;   // bounded: guesses can cycle, then use the exact search below
            if (Rs().hg_changed && fix_ok) { Rs().clear_memo(); Rs().hg_changed = false; rho_fixes++; fix_streak++; return -1; }
            Rs().hg_changed = false;
            // --rhofix N: the same response mismatch N times in a row -> adopt the observed response
            long mk = Rs().mm_k;
            if (mk >= 0 && mk == mm_last_k && Rs().mm_q0 == mm_last_q0 && Rs().mm_q == mm_last_q) mm_repeat++;
            else { mm_repeat = 1; mm_last_k = mk; mm_last_q0 = Rs().mm_q0; mm_last_q = Rs().mm_q; }
            if (rho_fix > 0 && fix_ok && mk >= 0 && mm_repeat >= rho_fix &&
                !fixes_seen.insert(((u64)mk << 8) | ((u64)Rs().mm_q0 << 4) | (u64)Rs().mm_q).second) {
                fix_streak = 1L << 40; fix_ok = false; rho_cycles++;   // the same fix again: the guesses cycle
            }
            if (rho_fix > 0 && fix_ok && mk >= 0 && mm_repeat >= rho_fix) {
                Rho& d = Rs().inner_rho((size_t)mk);
                d[Rs().mm_q0] = (int8_t)Rs().mm_q;
                // stale entries tend to come in runs of neighbouring blocks: refresh the known entries of the
                // next blocks inwards by direct simulation of the current blocks (still only guesses)
                long nref = 0;
                for (long j = mk - 2; j >= 0 && j >= mk - 2 - rho_window; j--)
                    for (int qq = 0; qq < 6; qq++) {
                        int cur = Rs().rho[(size_t)j][qq]; if (cur < 0) continue;
                        int r2 = Rs().plain_rho((size_t)j + 1, qq, 200000);
                        if (r2 >= 0 && r2 != cur) { Rs().rho[(size_t)j][qq] = (int8_t)r2; nref++; }
                    }
                rho_refreshed += nref;
                if (mk == 0) rv_cache = -1;
                Rs().clear_memo(); rho_fixes++; fix_streak++; mm_repeat = 0; mm_last_k = -1;
                if (rho_fixes <= 20) log("rhofix at t=" + t.str() + " block " + std::to_string(mk) + " " + (char)('A' + Rs().mm_q0) + "->" + (char)('A' + Rs().mm_q) + " refreshed " + std::to_string(nref));
                return -1;
            }
        }
        if (ok) {
            fix_streak = 0; fixes_seen.clear();
            J += 1;
            top = nodej(J, ev.nid, 0);
            Rs().blocks = rbl;
            t += ev.steps; t += rst;
            std::vector<u64> levels = levels_of(top);
            tape = materialise(levels, rbl);
            h = b - cl - 1 - (long)(J - 1) * w; q = ev.q;
            return 1;
        }
        Ropes& Rp = R();
        SearchHint key; key.have = true; key.t = t; key.b = b; key.h = h; key.q = q; key.len = Rp.len(rp); key.h1 = Rp.nd[rp].h1; key.h2 = Rp.nd[rp].h2;
        bool use = search_hint.have && search_hint.t == key.t && search_hint.b == key.b && search_hint.h == key.h &&
                   search_hint.q == key.q && search_hint.len == key.len && search_hint.h1 == key.h1 && search_hint.h2 == key.h2;
        U lo, hi, g; int phase;
        if (use) { lo = search_hint.lo; hi = search_hint.hi; g = search_hint.g; phase = search_hint.phase; hint_used++; }
        else { lo = U(0); hi = key.len; g = U(1); phase = 0; }
        auto cb = [&]() { if (on_search) { SearchHint s = key; s.lo = lo; s.hi = hi; s.g = g; s.phase = phase; on_search(s); } };
        std::vector<u8> tmp;
        if (fast_search) {
            // locate the failing symbol directly (see Side::find_fail_prefix); falls back to the bisection below
            U pc = use ? hi : key.len; bool done = false;
            for (int it = 0; it < 200; it++) {
                Rs().learned.clear();
                U pf; int rc;
                try { rc = Rs().find_fail_prefix(pc == key.len ? rp : R().prefix(rp, pc), pf); }
                catch (Trouble&) { rc = -1; }
                if (rc == 0) { lo = hi = pc; done = true; fs_ok++; fs_iters += it + 1; break; }
                if (rc < 0) { fs_fallback++; break; }
                if (search_undo) Rs().undo_learned();
                if (!(pf < pc)) { fs_fallback++; break; }
                pc = pf; hi = pc; lo = U(0); phase = 1; cb();
            }
            if (done) phase = 1;
        }
        while (phase == 0 && g < hi) {
            Rs().learned.clear();
            try { Rs().run(R().prefix(rp, g), tmp); lo = g; g.shl1(); Rs().learned.clear(); }
            catch (Trouble& te) { if (getenv("CHAIN_TRACE2")) fprintf(stderr, "gallop fail: %s\n", te.why.c_str()); hi = g - U(1); phase = 1; if (search_undo) Rs().undo_learned(); }
            cb();
        }
        phase = 1;
        while (lo < hi) {
            U mid = lo + hi + U(1); mid.shr1();
            Rs().learned.clear();
            try { Rs().run(R().prefix(rp, mid), tmp); lo = mid; Rs().learned.clear(); }
            catch (Trouble& te) { if (getenv("CHAIN_TRACE2")) fprintf(stderr, "bisect fail: %s\n", te.why.c_str()); hi = mid - U(1); if (search_undo) Rs().undo_learned(); }
            cb();
        }
        U p = lo;
        rst = Rs().run(R().prefix(rp, p), rbl);
        std::vector<u64> levels; U lst; int qq;
        try { event_run(&p); fatal("replay did not stop"); }
        catch (StopEx& e) { levels = e.levels; lst = e.steps; qq = e.q; }
        tape = materialise(levels, rbl);
        h = b + cr + 1; q = qq; t += lst; t += rst;
        excursions++;
        if (!dump_dir.empty()) {   // --dumpdir: exact configuration at each searched failure (for plain-simulation studies)
            std::string fn = dump_dir + "/dump_" + std::to_string(ndump++ % 50) + ".txt";
            FILE* f = fopen(fn.c_str(), "w");
            if (f) { fprintf(f, "chain2x-state 1\nt %s\nh %ld\nq %d\n", t.str().c_str(), h, q);
                long n = 0; for (size_t i = 0; i < tape.c.size(); i++) if (tape.c[i]) n++;
                fprintf(f, "tape %ld", n); for (size_t i = 0; i < tape.c.size(); i++) if (tape.c[i]) fprintf(f, " %ld", (long)i - tape.off);
                fprintf(f, "\nb %ld\n", b); fclose(f); }
        }
        std::vector<std::pair<long, int>> st0{{-1, qq}};
        if (!dlearn(10000000, true, &st0, nullptr)) return 0;
        if (p < U(64)) early_streak++; else early_streak = 0;
        if (early_streak >= 1) dlearn(std::min(20000L << std::min(early_streak, 12L), 20000000L), false, nullptr, nullptr);
        Counter cnt;
        dlearn(piv_win, false, nullptr, &cnt);
        long nb = choose(cnt);
        if (nb != b) { build(nb); rebuilds++; dlearn(20000, false, nullptr, nullptr); }
        if (!back_to_core()) return 0;
        rebuild_keep();
        fix_streak = 0; fixes_seen.clear();
        return -1;
    }
    struct Counter {
        std::unordered_map<long, long> m; std::vector<long> order;
        void add(long x) { auto it = m.find(x); if (it == m.end()) { m[x] = 1; order.push_back(x); } else it->second++; }
        long get(long x) const { auto it = m.find(x); return it == m.end() ? 0 : it->second; }
    };
    bool dlearn(long n, bool until_core, std::vector<std::pair<long, int>>* stack0, Counter* count) {
        long hh = h; int qq = q;
        long e0 = b + cr;
        std::vector<std::pair<long, int>> stack; if (stack0) stack = *stack0;
        for (long it = 0; it < n; it++) {
            if (until_core && hh <= e0) break;
            int r = tape.get(hh); const Tr& tr = T[qq][r];
            if (!tr.ok) { h = hh; q = qq; halted = true; halted_at = t + U(1); throw Trouble{"HALT"}; }
            if (tr.wr != r) tape.set(hh, tr.wr);
            long h2 = hh + tr.mv; qq = tr.nq; t += 1; direct += 1;
            if (h2 > hh && hh >= e0 && (hh - e0) % w == 0) {
                stack.push_back({(hh - e0) / w - 1, qq});
            } else if (h2 < hh && h2 >= e0 && (h2 - e0) % w == 0) {
                long k = (h2 - e0) / w - 1;
                while (!stack.empty() && stack.back().first > k) stack.pop_back();
                if (!stack.empty() && stack.back().first == k) {
                    int qo = stack.back().second; stack.pop_back();
                    Rho* d;
                    if (k == -1) d = &tb->core_rho;
                    else { Rs().ensure(k); d = &Rs().rho[k]; }
                    int old = (*d)[qo];
                    if (old != qq) {
                        if (old >= 0) {
                            rho_changes++;
                            if (rho_changes < 40) {
                                char buf[200];
                                snprintf(buf, sizeof buf, " boundary %ld: %c->%c was %c", k, 'A' + qo, 'A' + qq, 'A' + old);
                                log("rho change at t=" + t.str() + buf);
                            }
                            Rs().clear_memo();
                            if (k == -1) core_changes++;
                        }
                        (*d)[qo] = (int8_t)qq;
                        if (k == -1) rv_cache = -1;
                    }
                }
            }
            hh = h2;
            if (count) count->add(hh);
        }
        h = hh; q = qq;
        if (until_core) return hh <= e0;
        return true;
    }
    bool back_to_core(long cap = 1000000) {
        long n = 0;
        while (!(b - cl <= h && h <= b + cr)) { dstep(1); if (++n > cap) return false; }
        return true;
    }
    long pick_pivot(long n) { Counter cnt; dstep(n, [&](long x) { cnt.add(x); }); return choose(cnt); }
    long rs_mem = 0, rs_calls = 0, rs_drops = 0;   // --rsmem: clear the right memos when RSS is above this
    long ev_cap = 0, ev_oracles0 = 0;   // --evcap: give up an event after this many new left oracles
    long piv_win = 20000;   // --pivwin: steps of plain simulation counted when choosing a pivot
    bool has_fixb = false; long fixb = 0;   // --fixb: always use this pivot (experiments)
    long choose(const Counter& cnt) {
        if (has_fixb) return fixb;
        bool have = false; long bv = 0, bp = 0;
        for (long p : cnt.order) {
            long v = 0; for (long x = p - cl; x <= p + cr; x++) v += cnt.get(x);
            if (!have || v > bv) { have = true; bv = v; bp = p; }
        }
        if (has_b) {
            long v = 0; for (long x = b - cl; x <= b + cr; x++) v += cnt.get(x);
            if ((double)v >= 0.9 * (double)bv) return b;
        }
        return bp;
    }
    // returns 0 = reached tmax, 1 = HALT
    int run(const U& tmax, bool start_engine, long plain = 20000) {
        bool engine = start_engine;
        while (t < tmax) {
            try {
                double tp0 = now_s();
                if (!engine) {
                    struct TAcc { double& a; double t0; ~TAcc() { a += now_s() - t0; } } tacc{tm_plain, tp0};
                    if (has_b) dlearn(plain, false, nullptr, nullptr); else dstep(plain);
                    long nb = pick_pivot(piv_win);
                    if (cap_skip && nb == cap_b && skip_left > 0) { skip_left--; cap_skips++; continue; }   // --capskip
                    build(nb); rebuilds++;
                    dlearn(20000, false, nullptr, nullptr);
                    if (!back_to_core()) continue;
                    build(nb);
                    engine = true;
                }
                if (on_event) on_event();
                long or0 = oracles; long b0 = b;
                double te0 = now_s(); int ok;
                { struct TAcc { double& a; double t0; ~TAcc() { a += now_s() - t0; } } tacc{tm_engine, te0}; ok = step_engine(); }
                if (evtrace) fprintf(stderr, "EVT ok=%d b0=%ld b=%ld dOr=%ld caps=%ld ev=%zu plain_s=%.1f engine_s=%.1f\n", ok, b0, b, oracles - or0, caps_since, events.size(), tm_plain, tm_engine);
                if (ok == -1) { if (event_hook) event_hook(); continue; }
                if (ok == 1) { caps_since = 0; cap_run = 0; skip_left = 0; cap_b = LONG_MIN;
                    events.push_back({t, tape.mx() - tape.mn() + 1});
                    if (event_hook) event_hook();
                    if (!back_to_core()) { engine = false; continue; }
                    rebuild_keep();
                } else engine = false;
            } catch (Trouble& e) {
                if (halted) return 1;
                fails["engine: " + e.why.substr(0, 60)]++;
                if (cap_skip && e.why.find("event oracle cap") != std::string::npos) {
                    // the same pivot keeps hitting the cap: let plain simulation carry the run for a growing number
                    // of rounds before the engine tries that pivot again (reset by the next committed event)
                    if (b == cap_b) cap_run++; else { cap_b = b; cap_run = 1; }
                    skip_left = std::min((1L << std::min(cap_run, 9L)) - 1, 255L);
                }
                if (evtrace) { caps_since++; fprintf(stderr, "CAP b=%ld h=%ld oracles=%ld ev=%zu plain_s=%.1f engine_s=%.1f\n", b, h, oracles, events.size(), tm_plain, tm_engine); }
                if (engine && e.why.find("core rho unknown") != std::string::npos) {
                    try {
                        dlearn(3000, false, nullptr, nullptr);
                        if (back_to_core()) { rebuild_keep(); continue; }
                    } catch (Trouble&) { if (halted) return 1; }
                }
                engine = false;
            }
        }
        return 0;
    }
    std::vector<std::pair<U, long>> events;
    double tm_plain = 0, tm_engine = 0; static double now_s() { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec + 1e-9 * ts.tv_nsec; }
    bool cap_skip = false; long cap_b = LONG_MIN, cap_run = 0, skip_left = 0, cap_skips = 0;
    long caps_since = 0; bool evtrace = getenv("CHAIN_EVTRACE") != nullptr;
    std::function<void()> event_hook;
};

Rho& Side::inner_rho(size_t k) { return k == 0 ? e->tb->core_rho : rho[k - 1]; }

int Side::probe(size_t k, int q, int depth, const std::vector<u8>* bl) {
    if (depth > probe_depth_max) throw Trouble{"probe depth"};
    ensure(k);
    if (!bl) bl = &blocks;
    u8 cells = k < bl->size() ? (*bl)[k] : 0; int i = 0; long n = 0;
    const auto& T = e->T;
    while (true) {
        int c = (cells >> i) & 1; const Tr& tr = T[q][c];
        if (!tr.ok) throw Trouble{"halt in probe"};
        if (tr.wr) cells |= 1 << i; else cells &= ~(1 << i);
        q = tr.nq; i += tr.mv == od ? 1 : -1; n++;
        if (n > 1000000) throw Trouble{"probe runaway"};
        if (i == w) {
            int r = rho[k][q];
            if (r < 0) { r = probe(k + 1, q, depth + 1, bl); rho[k][q] = (int8_t)r; if (log_learn) learned.push_back({k, q}); }
            q = r; i = w - 1;
        } else if (i < 0) return q;
    }
}

int Side::plain_rho(size_t k1, int q, long lim) {
    // exact plain simulation of the current (pre-run) blocks from block k1, cell 0, state q, until the head
    // leaves to the inner side (return the state), halts (-1) or runs out of steps (-2)
    std::vector<u8> bl(blocks.begin() + std::min(k1, blocks.size()), blocks.end());
    const auto& T = e->T; long j = 0; int i = 0;
    for (long n = 0; n < lim; n++) {
        if ((size_t)j >= bl.size()) bl.resize(j + 1, 0);
        int cv = (bl[j] >> i) & 1; const Tr& tr = T[q][cv];
        if (!tr.ok) return -1;
        if (tr.wr) bl[j] |= 1 << i; else bl[j] &= ~(1 << i);
        q = tr.nq; i += tr.mv == od ? 1 : -1;
        if (i == w) { j++; i = 0; } else if (i < 0) { j--; i = w - 1; if (j < 0) return q; }
    }
    return -2;
}

void Side::excursion(size_t k, u8 c, int q, u8& cout, u32& rout, U& steps) {
    u8 cells = c; int i = 0; long n = 0; std::vector<int> out; int q0 = q;
    const auto& T = e->T;
    while (true) {
        int cv = (cells >> i) & 1; const Tr& tr = T[q][cv];
        if (!tr.ok) {
            if (e->rho_fix > 0 && !out.empty()) {
                // the halt follows returns taken from rho[k]: recompute those entries by direct simulation
                for (int qt : out) {
                    int r2 = plain_rho(k + 1, qt, 20000000);
                    if (r2 >= 0 && r2 != rho[k][qt]) { rho[k][qt] = (int8_t)r2; hg_changed = true; }
                }
                if (hg_changed) throw Trouble{"halt after guessed return"};
            }
            throw Trouble{"halt"};
        }
        if (tr.wr) cells |= 1 << i; else cells &= ~(1 << i);
        q = tr.nq; i += tr.mv == od ? 1 : -1; n++;
        if (n > 1000000) throw Trouble{"runaway"};
        if (i == w) {
            out.push_back(q);
            int r = rho[k][q];
            if (r < 0) {
                // noprobe is always set on the right side in chain2
                if (!guess) throw Trouble{"rho unknown R block " + std::to_string(k)};
                try { r = probe(k + 1, q, 0, nullptr); }
                catch (Trouble&) {
                    // --rhofix: guess instead of failing; the response check one level out validates it and
                    // the rhofix path replaces a wrong guess with the observed exit
                    if (e->rho_fix <= 0) throw Trouble{"rho unknown R block " + std::to_string(k)};
                    r = plain_rho(k + 1, q, 20000000);
                    if (r < 0) r = (k > 0 && rho[k - 1][q] >= 0) ? rho[k - 1][q] : q;
                    e->rho_guesses++;
                }
                rho[k][q] = (int8_t)r; if (log_learn) learned.push_back({k, (int)q});
            }
            q = r; i = w - 1;
        } else if (i < 0) {
            Rho& ir = inner_rho(k);
            if (ir[q0] != q) {
                char buf[120];
                snprintf(buf, sizeof buf, "response R block %zu: %c->%c, assumed %d", k, 'A' + q0, 'A' + q, (int)ir[q0]);
                if (getenv("CHAIN_TRACE2") && ir[q0] < 0) { fprintf(stderr, "dbg k=%zu rho.size=%zu row:", k, rho.size()); for (int z = 0; z < 6; z++) fprintf(stderr, " %d", (int)ir[z]); fprintf(stderr, " core:"); for (int z = 0; z < 6; z++) fprintf(stderr, " %d", (int)e->tb->core_rho[z]); fprintf(stderr, "\n"); }
                mm_k = (long)k; mm_q0 = q0; mm_q = q;
                throw Trouble{buf};
            }
            cout = cells; rout = e->R().seq(out); steps = U((u64)n); return;
        }
    }
}

void Side::process(size_t k, u8 c, u32 r, u8& cout, u32& rout, U& steps) {
    Ropes& R = e->R();
    if (r == 0) { cout = c; rout = 0; steps = U(); return; }
    if (e->rs_mem > 0 && ++e->rs_calls % 100000 == 0 && rss_bytes() > e->rs_mem) {
        // right memos are only a cache (looked up and inserted, never held across a recursive call): drop them all
        for (auto& m : memo) m.clear();
        malloc_trim(0); e->rs_drops++;
    }
    SKey key{r, c};
    SVal* p = memo[k].find(key);
    if (p) { cout = p->c; rout = p->out; steps = p->steps; return; }
    u8 kd = R.nd[r].kind; SVal v;
    if (kd == K_SYM) {
        excursion(k, c, (int)R.nd[r].a, v.c, v.out, v.steps);
    } else if (kd == K_CAT) {
        u32 a = R.nd[r].a, bb = R.nd[r].b;
        u8 c1; u32 o1; U t1; process(k, c, a, c1, o1, t1);
        u8 c2; u32 o2; U t2; process(k, c1, bb, c2, o2, t2);
        v.c = c2; v.out = e->R().cat(o1, o2); v.steps = t1 + t2;
    } else {
        u32 x = R.nd[r].a; U n = R.n(r);
        int seen[256]; for (int i = 0; i < 256; i++) seen[i] = -1;
        seen[c] = 0; std::vector<u8> cs{c}; std::vector<u32> outs; std::vector<U> ts;
        u8 cur = c; u64 i = 0; bool done = false;
        while (U(i) < n) {
            u8 c2; u32 o; U tt; process(k, cur, x, c2, o, tt);
            outs.push_back(o); ts.push_back(tt); i++; cur = c2;
            if (U(i) == n) break;
            if (seen[cur] >= 0) {
                u64 mu = seen[cur], lam = i - mu;
                U rem = n - U(i);
                U full = rem; u64 part = full.divsmall(lam);
                Ropes& R2 = e->R();
                u32 cyc = R2.cats(std::vector<u32>(outs.begin() + mu, outs.begin() + mu + lam));
                U tc; for (u64 z = mu; z < mu + lam; z++) tc += ts[z];
                u32 tail = R2.cats(std::vector<u32>(outs.begin() + mu, outs.begin() + mu + part));
                U ttl; for (u64 z = mu; z < mu + part; z++) ttl += ts[z];
                u32 all = R2.cats(outs);
                u32 pw = R2.pow(cyc, full);
                u32 out = R2.cats({all, pw, tail});
                static const bool trace4 = getenv("CHAIN_TRACE4") != nullptr;
                if (trace4 && k == 3) {
                    auto ex = [&](u32 r0) { std::string o; int lim = 24; std::function<void(u32)> f = [&](u32 x) { if (lim <= 0) return; const RNode& nd = R2.nd[x]; if (nd.kind == K_SYM) { o += (char)('A' + (int)nd.a); lim--; } else if (nd.kind == K_CAT) { f(nd.a); f(nd.b); } else if (nd.kind == K_POW) { U nn = R2.n(x); u64 m = nn.small() ? nn.lo() : 1000; for (u64 z = 0; z < m && lim > 0; z++) f(nd.a); } }; f(r0); return o + " len=" + R2.len(r0).str().substr(0, 14); };
                    fprintf(stderr, "POW k=3 c=%d x=%s n=%s i=%llu mu=%llu lam=%llu part=%llu full=%s\n  all=%s\n  cyc=%s\n  pw=%s (cyc id %u pw id %u kind %d)\n  tail=%s\n  out=%s\n", (int)c, ex(x).c_str(), n.str().substr(0,14).c_str(), (unsigned long long)i, (unsigned long long)mu, (unsigned long long)lam, (unsigned long long)part, full.str().substr(0,14).c_str(), ex(all).c_str(), ex(cyc).c_str(), ex(pw).c_str(), cyc, pw, (int)R2.nd[pw].kind, ex(tail).c_str(), ex(out).c_str());
                }
                U sum; for (auto& z : ts) sum += z;
                v.c = cs[mu + part]; v.out = out; v.steps = sum + tc * full + ttl;
                done = true; break;
            }
            seen[cur] = (int)i; cs.push_back(cur);
        }
        if (!done) {
            v.c = cur; v.out = e->R().cats(outs); U sum; for (auto& z : ts) sum += z; v.steps = sum;
        }
    }
    memo[k].insert(key, v);
    cout = v.c; rout = v.out; steps = v.steps;
}

U Side::run(u32 r, std::vector<u8>& out) {
    out = blocks; U total; size_t k = 0;
    while (r) {
        ensure(k);
        if (k >= out.size()) out.push_back(0);
        static int trace = getenv("CHAIN_TRACE") ? 1 : 0;
        static int trace3 = getenv("CHAIN_TRACE3") ? 1 : 0;
        if (trace3 && k < 8) {
            int lim = 60;
            std::function<void(u32)> ex = [&](u32 x) { if (lim <= 0) return; const RNode& nd = e->R().nd[x]; if (nd.kind == K_SYM) { fprintf(stderr, "%c", 'A' + (int)nd.a); lim--; } else if (nd.kind == K_CAT) { ex(nd.a); ex(nd.b); } else if (nd.kind == K_POW) { U n = e->R().n(x); u64 m = n.small() ? n.lo() : 1000; for (u64 z = 0; z < m && lim > 0; z++) ex(nd.a); } };
            fprintf(stderr, "[len %s] ", e->R().len(r).str().substr(0, 12).c_str());
            fprintf(stderr, "blk %zu c=%d in=", k, (int)out[k]); ex(r); fprintf(stderr, " rho[k]:"); for (int z = 0; z < 6; z++) fprintf(stderr, " %d", (int)rho[k][z]); fprintf(stderr, "\n");
        }
        if (trace && (k % 250 == 0 || k > 5700)) { if (k % 250 == 0 || k < 5800 || k > 7100) fprintf(stderr, "trace block %zu len %s\n", k, e->R().len(r).str().c_str()); }
        u8 c; u32 o; U st; process(k, out[k], r, c, o, st);
        out[k] = c; total += st; r = o; k++;
        if (k > 2000000) throw Trouble{"chain too long"};
    }
    return total;
}

static U udivmod(U a, const U& b, U& rem) { U q; divmod(a, b, q, rem); return q; }

// --fastsearch: instead of a gallop/bisect over prefix(rp, g), locate the failing symbol directly. The right side is a
// chain of streaming transducers (block k maps each input symbol to a contiguous output segment), so the largest
// prefix that runs cleanly ends at the block-0 symbol whose output chain reaches the first failing symbol.
int Side::lf(size_t k, u8& c, u32 r, U& off) {
    Ropes& R = e->R();
    if (r == 0) return 0;
    try { u8 c2; u32 o; U t; process(k, c, r, c2, o, t); c = c2; off += R.len(r); return 0; }
    catch (Trouble&) {}
    u8 kd = R.nd[r].kind;
    if (kd == K_SYM) return 1;
    if (kd == K_CAT) {
        u32 a = R.nd[r].a, bb = R.nd[r].b;
        int x = lf(k, c, a, off); if (x) return x;
        x = lf(k, c, bb, off); if (x) return x;
        return -1;
    }
    u32 x = R.nd[r].a; U n = R.n(r);
    int seen[256]; for (int i = 0; i < 256; i++) seen[i] = -1;
    seen[c] = 0; u64 i = 0;
    while (U(i) < n) {
        int z = lf(k, c, x, off); if (z) return z;
        i++;
        if (U(i) == n) break;
        if (seen[c] >= 0 || i > 300) return -1;   // the cycle repeats without failing: inconsistent
        seen[c] = (int)i;
    }
    return -1;
}

bool Side::lo_out(size_t k, u8 c, u32 r, U x, U& off) {
    Ropes& R = e->R();
    while (true) {
        u8 kd = R.nd[r].kind;
        if (kd == K_SYM) return true;
        if (kd == K_CAT) {
            u32 a = R.nd[r].a, bb = R.nd[r].b;
            u8 c1; u32 o1; U t1; process(k, c, a, c1, o1, t1);
            U L1 = R.len(o1);
            if (x < L1) { r = a; continue; }
            x -= L1; off += R.len(a); c = c1; r = bb; continue;
        }
        u32 xn = R.nd[r].a; U n = R.n(r); U lx = R.len(xn);
        int seen[256]; for (int i = 0; i < 256; i++) seen[i] = -1;
        seen[c] = 0; std::vector<U> lens; std::vector<u8> cs{c};
        u8 cur = c; u64 i = 0; bool found = false;
        while (U(i) < n) {
            u8 c2; u32 o; U tt; process(k, cur, xn, c2, o, tt);
            U L = R.len(o);
            if (x < L) { c = cur; r = xn; found = true; break; }
            x -= L; off += lx; lens.push_back(L); i++; cur = c2;
            if (U(i) == n) return false;
            if (seen[cur] >= 0) {
                u64 mu = seen[cur], lam = i - mu;
                U Lc; for (u64 z = mu; z < mu + lam; z++) Lc += lens[z];
                U rem; U qq = udivmod(x, Lc, rem);
                U reps = n - U(i); U full = reps; full.divsmall(lam);
                if (qq >= full + U(1)) return false;
                x = rem; off += qq * U(lam) * lx; i += 0;
                // continue through the cycle from state cur (= state after mu reps) until x falls in a rep
                for (u64 z = 0; z < lam + 1; z++) {
                    u8 c3; u32 o3; U t3; process(k, cur, xn, c3, o3, t3);
                    U L3 = R.len(o3);
                    if (x < L3) { c = cur; r = xn; found = true; break; }
                    x -= L3; off += lx; cur = c3;
                }
                if (!found) return false;
                break;
            }
            seen[cur] = (int)i; cs.push_back(cur);
        }
        if (!found) return false;
    }
}

int Side::find_fail_prefix(u32 r0, U& p) {
    std::vector<u8> out = blocks; std::vector<u32> ins; std::vector<u8> cin; size_t k = 0; u32 r = r0;
    while (r) {
        ensure(k);
        if (k >= out.size()) out.push_back(0);
        ins.push_back(r); cin.push_back(out[k]);
        u8 c; u32 o; U st;
        try { process(k, out[k], r, c, o, st); }
        catch (Trouble&) {
            u8 cc = cin[k]; U off;
            if (lf(k, cc, r, off) != 1) return -1;
            U x = off;
            for (long j = (long)k - 1; j >= 0; j--) { U oi; if (!lo_out((size_t)j, cin[j], ins[j], x, oi)) return -1; x = oi; }
            p = x; return 1;
        }
        out[k] = c; r = o; k++;
        if (k > 2000000) return -1;
    }
    return 0;
}

static std::string rle(const Tape& tp, long h, int q) {
    long lo = std::min(tp.mn(), h), hi = std::max(tp.mx(), h);
    std::string out; long x = lo; bool first = true;
    while (x <= hi) {
        if (!first) out += ' ';
        first = false;
        if (x == h) { out += (char)('A' + q); out += '>'; out += (char)('0' + tp.get(x)); x++; continue; }
        int v = tp.get(x); long n = 0;
        while (x <= hi && x != h && tp.get(x) == v) { n++; x++; }
        if (n == 1) out += (char)('0' + v);
        else { out += (char)('0' + v); out += '^'; out += std::to_string(n); }
    }
    return out;
}

// ---------------------------------------------------------------- driver (lrdeep.py)
static std::string ckdir() { const char* d = getenv("LR_CKPT"); std::string s = d ? d : "ckpt"; mkdir(s.c_str(), 0755); return s; }
static void atomic_write(const std::string& name, const std::string& data) {
    std::string p = ckdir() + "/" + name, tmp = p + ".tmp";
    int fd = open(tmp.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) fatal("cannot write checkpoint");
    size_t off = 0;
    while (off < data.size()) { ssize_t k = write(fd, data.data() + off, data.size() - off); if (k <= 0) fatal("write failed"); off += k; }
    fsync(fd); close(fd);
    if (rename(tmp.c_str(), p.c_str())) fatal("rename failed");
}
static bool read_file(const std::string& p, std::string& out) {
    std::ifstream f(p, std::ios::binary); if (!f) return false;
    std::stringstream ss; ss << f.rdbuf(); out = ss.str(); return true;
}
static std::string u128s(u128 x) { U u; u.w[0] = (u64)x; u.w[1] = (u64)(x >> 64); return u.str(); }
static u128 parse128(const std::string& s) { U u = U::parse(s); return ((u128)u.w[1] << 64) | u.w[0]; }

struct Args {
    std::string machine; bool mir = false; int cl = 4, cr = 4, w = 2; std::string tmax; double ropecap = 0, memcap = 0, hardmem = 0, gcmem = 0, gckeep = 0.35; long gcevery = 0; std::string fixb; long pivwin = 20000; double evcap = 0, rsmem = 0; bool capskip = false; std::string cutsarch; double cutsmax = 150e6, cutskeep = 20e6; std::string evarch; double evmax = 300e6; long evkeep = 20000; long rhofix = 0, probedepth = 400;
    bool guess = false, cold = false, check = false; std::string events_out; double report = 60;
};

static Engine* E = nullptr;
static Args A;
static std::string cuts_txt; static long ncuts = 0;
static SearchHint saved_search;
static double last_save = 0, SAVE_S = 240;
static long mem_floor = 0;
static FILE* evf = nullptr;
static double t_start = 0, last_report = 0;

static std::string fmt_g(const U& t) {
    std::string d = t.str();
    if (d.size() <= 15) { char b[64]; snprintf(b, sizeof b, "%.6g", t.dbl()); return b; }
    // mantissa from the decimal digits (doubles overflow above 1.8e308); same format as %.6g for large values
    double m = atof((d.substr(0, 1) + "." + d.substr(1, 12)).c_str());
    long ex = (long)d.size() - 1;
    char b[64]; snprintf(b, sizeof b, "%.6g", m);
    std::string ms = b;
    if (ms == "10") { ms = "1"; ex++; }
    snprintf(b, sizeof b, "%se+%02ld", ms.c_str(), ex); return b;
}

// Keep cuts.txt small enough for the checkpoint mount (files over 512 MiB are refused): when it passes
// --cutsmax bytes, append all but the newest ~20 MB of it to the gzip file --cutsarchive (gzip members
// concatenate into one valid stream) and drop that part from the checkpoint.  cuts.txt is only a log.
// If a chunk dies before its next publish, the restored checkpoint still holds those cuts, so the archive
// can contain a stretch twice; a reader should drop repeated (t, message) pairs.
static void archive_old_cuts() {
    if (A.cutsarch.empty() || cuts_txt.size() <= (size_t)A.cutsmax) return;
    size_t pos = cuts_txt.size() > (size_t)A.cutskeep ? cuts_txt.size() - (size_t)A.cutskeep : 0;
    pos = cuts_txt.find('\n', pos);
    if (pos == std::string::npos) return;
    pos++;
    if (std::count(cuts_txt.begin(), cuts_txt.begin() + pos, '\n') % 2) {      // cuts are two lines each
        size_t p2 = cuts_txt.find('\n', pos);
        if (p2 == std::string::npos) return;
        pos = p2 + 1;
    }
    std::string cmd = "gzip -c >> '" + A.cutsarch + "'";
    FILE* f = popen(cmd.c_str(), "w");
    if (!f) { fprintf(stderr, "cuts archive: popen failed\n"); return; }
    size_t w = fwrite(cuts_txt.data(), 1, pos, f);
    int rc = pclose(f);
    if (w != pos || rc != 0) { fprintf(stderr, "cuts archive: write to %s failed (rc %d); keeping cuts.txt whole\n", A.cutsarch.c_str(), rc); return; }
    fprintf(stderr, "cuts archive: moved %zu bytes of old cuts to %s\n", pos, A.cutsarch.c_str());
    cuts_txt.erase(0, pos);
}

// Same for events.txt (the mount refuses files over 512 MiB; each event line holds the full t): when the
// file would pass --evmax bytes, append all but the newest --evkeep events to the gzip file --evarchive and
// drop them from memory and the checkpoint.  ev_base counts the dropped events (saved as "evbase" in
// state.txt), so the event count stays right.  The engine only ever uses events.back() and the count.
// --evarchive is a path prefix: each archiving writes its own file PREFIX_<first event index>.txt.gz
// (overwritten, not appended, so a chunk that dies before its next publish just rewrites the same file,
// and no single file grows past the mount's limit).
static long ev_base = 0;
static void archive_old_events(Engine& e, std::string& ev) {
    if (A.evarch.empty() || ev.size() <= (size_t)A.evmax || (long)e.events.size() <= A.evkeep) return;
    size_t n = e.events.size() - (size_t)A.evkeep, pos = 0;
    for (size_t i = 0; i < n; i++) pos = ev.find('\n', pos) + 1;
    std::string path = A.evarch + "_" + std::to_string(ev_base) + ".txt.gz";
    std::string cmd = "gzip -c > '" + path + ".part' && mv '" + path + ".part' '" + path + "'";
    FILE* f = popen(cmd.c_str(), "w");
    if (!f) { fprintf(stderr, "events archive: popen failed\n"); return; }
    size_t w = fwrite(ev.data(), 1, pos, f);
    int rc = pclose(f);
    if (w != pos || rc != 0) { fprintf(stderr, "events archive: write to %s failed (rc %d); keeping events.txt whole\n", path.c_str(), rc); return; }
    fprintf(stderr, "events archive: moved events %ld..%ld (%zu bytes) to %s\n", ev_base, ev_base + (long)n - 1, pos, path.c_str());
    e.events.erase(e.events.begin(), e.events.begin() + n);
    ev_base += (long)n;
    ev.erase(0, pos);
}

static void save() {
    Engine& e = *E;
    std::string s = "chain2x-state 1\n";
    s += "m " + A.machine + "\nmirror " + std::to_string(A.mir ? 1 : 0) + "\n";
    s += "t " + e.t.str() + "\nh " + std::to_string(e.h) + "\nq " + std::to_string(e.q) + "\n";
    s += "halted " + (e.halted ? e.halted_at.str() : std::string("-")) + "\n";
    std::string tp; long n = 0;
    for (size_t i = 0; i < e.tape.c.size(); i++) if (e.tape.c[i]) { tp += " " + std::to_string((long)i - e.tape.off); n++; }
    s += "tape " + std::to_string(n) + tp + "\n";
    if (e.has_b && e.tb && e.b - e.cl <= e.h && e.h <= e.b + e.cr) {
        s += "eng " + std::to_string(e.b);
        for (int i = 0; i < 6; i++) s += " " + std::to_string((int)e.tb->core_rho[i]);
        s += " " + std::to_string(e.Rs().rho.size()) + "\n";
        for (auto& r : e.Rs().rho) { for (int i = 0; i < 6; i++) s += (i ? " " : "") + std::to_string((int)r[i]); s += "\n"; }
    } else s += "eng -\n";
    const SearchHint& sh = saved_search;
    if (sh.have) {
        s += "search " + sh.t.str() + " " + std::to_string(sh.b) + " " + std::to_string(sh.h) + " " + std::to_string(sh.q) + " " +
             sh.len.str() + " " + std::to_string(sh.h1) + " " + u128s(sh.h2) + " " + sh.lo.str() + " " + sh.hi.str() + " " +
             sh.g.str() + " " + std::to_string(sh.phase) + "\n";
    } else s += "search -\n";
    std::string ev;
    for (auto& x : e.events) ev += x.first.str() + " " + std::to_string(x.second) + "\n";
    archive_old_events(e, ev);
    s += "evbase " + std::to_string(ev_base) + "\n";
    atomic_write("events.txt", ev);
    archive_old_cuts();
    atomic_write("cuts.txt", cuts_txt);
    atomic_write("state.txt", s);
    atomic_write("PROGRESS", "t=" + fmt_g(e.t) + " events=" + std::to_string(ev_base + (long)e.events.size()) + " cuts=" + std::to_string(ncuts) + " (C++)\n");
    char buf[64]; snprintf(buf, sizeof buf, "%.3f\n", now());
    atomic_write("COMMIT", buf);
}

static void report(const char* tag) {
    Engine& e = *E;
    fprintf(stdout, "[%s %.0fs] t=%s events=%zu J=%u hint=%ld oracles=%ld exc=%ld rhochg=%ld flushes=%ld drops=%ld/%ld gcs=%ld(%.0fs) ropes=%zu nodes=%zu memo=%zu rss=%.2fGB",
            tag, now() - t_start, fmt_g(e.t).c_str(), (size_t)ev_base + e.events.size(), e.J, e.hint_used, e.oracles, e.excursions, e.rho_changes, e.flushes, e.memo_drops, e.rs_drops, e.gcs, e.gc_s,
            e.tb ? e.R().size() : 0, e.tb ? e.tb->ninfo.size() : 0, e.tb ? e.tb->memo.size() : 0, rss_bytes() / 1e9);
    if (e.fast_search) fprintf(stdout, " fs=%ld/%ld/%ld", e.fs_ok, e.fs_fallback, e.fs_iters);
    if (e.tb) {
        size_t rs = 0, rsn = 0; for (auto& m : e.Rs().memo) { rs += m.bytes(); rsn += m.size(); }
        size_t cb = 0; for (auto& c : e.cache) if (c.second != e.tb) { cb += c.second->R.bytes() + c.second->memo.bytes() + c.second->ninfo.bytes(); for (auto& m : c.second->Rs->memo) cb += m.bytes(); }
        fprintf(stdout, " MB[ropes=%.0f memo=%.0f nodes=%.0f rsmemo=%.0f(%zu) cache=%.0f(%zu) inv=%.0f]", e.R().bytes() / 1e6, e.tb->memo.bytes() / 1e6,
                e.tb->ninfo.bytes() / 1e6, rs / 1e6, rsn, cb / 1e6, e.cache.size(), (INV1.bytes() + INV2.bytes()) / 1e6);
    }
    fprintf(stdout, " rhofix=%ld/%ld/%ld", e.rho_fixes, e.rho_guesses, e.rho_cycles);
    int k = 0;
    std::vector<std::pair<long, std::string>> f;
    for (auto& x : e.fails) f.push_back({-x.second, x.first});
    std::sort(f.begin(), f.end());
    fprintf(stdout, " fails={");
    for (auto& x : f) { if (k++ >= 4) break; fprintf(stdout, "%s'%s': %ld", k > 1 ? ", " : "", x.second.c_str(), -x.first); }
    fprintf(stdout, "}\n"); fflush(stdout);
}

static std::vector<std::string> split(const std::string& s) { std::vector<std::string> v; std::istringstream is(s); std::string x; while (is >> x) v.push_back(x); return v; }

static bool load_state(Engine& e, bool& warm) {
    std::string d = ckdir(), s;
    if (!read_file(d + "/state.txt", s)) return false;
    std::istringstream is(s); std::string line; std::vector<std::string> tok;
    std::getline(is, line); if (line != "chain2x-state 1") fatal("bad state.txt header");
    bool have_eng = false; long eb = 0; Rho core = rho_empty(); std::vector<Rho> rho;
    while (std::getline(is, line)) {
        tok = split(line); if (tok.empty()) continue;
        const std::string& k = tok[0];
        if (k == "m") { if (tok[1] != A.machine) fatal("state.txt is for another machine"); }
        else if (k == "mirror") { if ((tok[1] == "1") != A.mir) fatal("state.txt mirror flag differs"); }
        else if (k == "t") e.t = U::parse(tok[1]);
        else if (k == "h") e.h = atol(tok[1].c_str());
        else if (k == "evbase") ev_base = atol(tok[1].c_str());
        else if (k == "q") e.q = atoi(tok[1].c_str());
        else if (k == "halted") { if (tok[1] != "-") { e.halted = true; e.halted_at = U::parse(tok[1]); } }
        else if (k == "tape") { long n = atol(tok[1].c_str()); if ((long)tok.size() != n + 2) fatal("tape count"); for (long i = 0; i < n; i++) e.tape.set(atol(tok[2 + i].c_str()), 1); }
        else if (k == "eng") {
            if (tok[1] != "-") {
                have_eng = true; eb = atol(tok[1].c_str());
                for (int i = 0; i < 6; i++) core[i] = (int8_t)atoi(tok[2 + i].c_str());
                long K = atol(tok[8].c_str());
                for (long r = 0; r < K; r++) {
                    std::getline(is, line); auto v = split(line); Rho x = rho_empty();
                    for (int i = 0; i < 6; i++) x[i] = (int8_t)atoi(v[i].c_str());
                    rho.push_back(x);
                }
            }
        } else if (k == "search") {
            if (tok[1] != "-") {
                SearchHint& h = saved_search; h.have = true;
                h.t = U::parse(tok[1]); h.b = atol(tok[2].c_str()); h.h = atol(tok[3].c_str()); h.q = atoi(tok[4].c_str());
                h.len = U::parse(tok[5]); h.h1 = strtoull(tok[6].c_str(), 0, 10); h.h2 = parse128(tok[7]);
                h.lo = U::parse(tok[8]); h.hi = U::parse(tok[9]); h.g = U::parse(tok[10]); h.phase = atoi(tok[11].c_str());
            }
        }
    }
    std::string ev;
    if (read_file(d + "/events.txt", ev)) {
        std::istringstream es(ev);
        while (std::getline(es, line)) { auto v = split(line); if (v.size() == 2) e.events.push_back({U::parse(v[0]), atol(v[1].c_str())}); }
    }
    if (read_file(d + "/cuts.txt", cuts_txt)) { ncuts = std::count(cuts_txt.begin(), cuts_txt.end(), '\n') / 2; }
    e.search_hint = saved_search;
    if (have_eng && !A.fixb.empty() && eb != atol(A.fixb.c_str())) have_eng = false;   // saved cut at another pivot: start cold
    if (have_eng && !A.cold) {
        e.build(eb);
        for (int i = 0; i < 8; i++) if (core[i] >= 0) e.tb->core_rho[i] = core[i];
        for (size_t k = 0; k < rho.size(); k++) {
            bool any = false; for (int i = 0; i < 6; i++) if (rho[k][i] >= 0) any = true;
            if (any) { e.Rs().ensure(k); for (int i = 0; i < 6; i++) if (rho[k][i] >= 0) e.Rs().rho[k][i] = rho[k][i]; }
        }
        e.rv_cache = -1; warm = true;
    }
    return true;
}

static char** g_argv = nullptr;
static int main2() {
    t_start = now();
    std::string mm = A.mir ? mirror(A.machine) : A.machine;
    Engine* e = new Engine(mm, A.cl, A.cr, A.w); E = e;
    if (const char* s = getenv("LRDEEP_SAVE_S")) SAVE_S = atof(s);
    e->log = [&](const std::string& msg) {
        if (!e->tape.empty()) { cuts_txt += e->t.str() + " " + msg + "\n" + rle(e->tape, e->h, e->q) + "\n"; ncuts++; }
    };
    if (A.ropecap > 0) e->rope_cap = (size_t)A.ropecap;
    e->guess_r = A.guess;
    double memcap = A.memcap > 0 ? A.memcap : 4.5e9;
    e->hard_mem = (long)(A.hardmem > 0 ? A.hardmem : 1.3 * memcap);
    e->gc_mem = (long)(A.gcmem > 0 ? A.gcmem : 0.8 * (double)e->hard_mem);
    e->gc_keep = A.gckeep; e->gc_every = A.gcevery;
    e->piv_win = A.pivwin; e->cap_skip = A.capskip; e->ev_cap = (long)A.evcap; e->rho_fix = A.rhofix; e->dump_dir = dump_dir_arg; e->search_undo = search_undo_arg; e->fast_search = fast_search_arg; probe_depth_max = A.probedepth;
    e->rs_mem = (long)(A.rsmem > 0 ? A.rsmem : 0.85 * (double)e->hard_mem);
    if (!A.fixb.empty()) { e->has_fixb = true; e->fixb = atol(A.fixb.c_str()); }
    e->log_gc = [&](const char* s) { fputs(s, stdout); fflush(stdout); };
    bool warm = false;
    bool loaded = load_state(*e, warm);   // otherwise a fresh start: blank tape, t = 0
    if (A.check) {
        if (!loaded) { printf("no state.txt\n"); return 1; }
        long span = e->tape.mx() - e->tape.mn() + 1;
        if (!e->events.empty() && (e->events.back().first > e->t || span < e->events.back().second)) { printf("events after t or tape shrank\n"); return 1; }
        printf("ok t=%s h=%ld q=%d cells=%ld events=%zu cuts=%ld warm=%d search=%d\n", e->t.str().c_str(), e->h, e->q,
               (long)std::count(e->tape.c.begin(), e->tape.c.end(), 1), (size_t)ev_base + e->events.size(), ncuts, warm, saved_search.have);
        return 0;
    }
    if (e->halted) { printf("already halted at %s\n", e->halted_at.str().c_str()); return 0; }
    last_save = now(); last_report = now();
    e->on_search = [&](const SearchHint& h) {
        saved_search = h;
        if (now() - last_save > SAVE_S) { save(); last_save = now(); }
        // ropes cannot be flushed in the middle of a failure search, and a long search can outgrow the machine:
        // save (the checkpoint keeps the search bounds) and restart this process in place, which resumes the
        // search with fresh tables
        if (e->hard_mem > 0 && g_argv && rss_bytes() > 0.9 * (double)e->hard_mem) {
            const char* c = getenv("CHAIN_REEXEC"); int n = c ? atoi(c) : 0;
            if (n < 200) {
                save();
                fprintf(stdout, "search memory %.2f GB: saved, restarting in place (%d; phase %d, g %d bits, hi-lo %d bits)\n", rss_bytes() / 1e9, n + 1, h.phase, h.g.bits(), (h.hi - h.lo).bits()); fflush(stdout);
                std::string v = std::to_string(n + 1); setenv("CHAIN_REEXEC", v.c_str(), 1);
                execv("/proc/self/exe", g_argv);
            }
        }
        if (now() - last_report > A.report) { report("search"); last_report = now(); }
    };
    // the memory-cap flush needs the old Side (its rho); do it properly here
    e->on_event = [&]() {
        if (now() - last_save > SAVE_S) { save(); last_save = now(); }
        if (now() - last_report > A.report) { report("run"); last_report = now(); }
        long rss = rss_bytes();
        if ((double)rss > std::max(memcap, (double)mem_floor + 1.5e9)) {
            std::shared_ptr<Tables> old = e->tb;
            Rho core_keep = old->core_rho;
            std::unique_ptr<Side> rs = std::move(old->Rs);
            rs->clear_memo();
            e->cache.clear(); e->tb.reset(); old.reset();
            e->tb = std::make_shared<Tables>();
            e->tb->core_rho = core_keep;
            e->tb->Rs = std::move(rs);
            e->rv_cache = -1;
            malloc_trim(0);
            e->rebuild_keep();
            e->flushes++;
            mem_floor = rss_bytes();
            fprintf(stdout, "memcap flush at rss %.2f GB -> %.2f GB\n", rss / 1e9, mem_floor / 1e9); fflush(stdout);
        }
    };
    e->event_hook = [&]() {
        if (evf) {
            Tape& tp = e->tape; long f = std::min(tp.mn(), e->h), l = std::max(tp.mx(), e->h);
            std::string cells; for (long x = f; x <= l; x++) cells += (char)('0' + tp.get(x));
            fprintf(evf, "%s %ld %d %s\n", e->t.str().c_str(), e->h - f, e->q, cells.c_str()); fflush(evf);
        }
    };
    U tmax; if (!A.tmax.empty()) tmax = U::parse(A.tmax); else { for (int i = 0; i < NW; i++) tmax.w[i] = ~0ULL; }
    int r = e->run(tmax, warm);
    report("end");
    save();
    printf(r == 1 ? "HALT %s\n" : "T\n", e->halted_at.str().c_str());
    return 0;
}

static void* thr(void* p) { *(int*)p = main2(); return nullptr; }

int main(int argc, char** argv) {
    g_argv = argv;
    if (argc < 2) { fprintf(stderr, "usage: chain2x MACHINE [options]\n"); return 2; }
    A.machine = argv[1];
    for (int i = 2; i < argc; i++) {
        std::string a = argv[i];
        auto nx = [&]() -> std::string { if (i + 1 >= argc) fatal("missing value"); return argv[++i]; };
        if (a == "--mirror") A.mir = true;
        else if (a == "--cl") A.cl = atoi(nx().c_str());
        else if (a == "--cr") A.cr = atoi(nx().c_str());
        else if (a == "--w") A.w = atoi(nx().c_str());
        else if (a == "--tmax") { std::string s = nx(); if (s.find_first_of("e.") != std::string::npos) { char b[400]; snprintf(b, sizeof b, "%.0f", atof(s.c_str())); s = b; } A.tmax = s; }
        else if (a == "--ropecap") A.ropecap = atof(nx().c_str());
        else if (a == "--memcap") A.memcap = atof(nx().c_str());
        else if (a == "--hardmem") A.hardmem = atof(nx().c_str());
        else if (a == "--guess") A.guess = true;
        else if (a == "--gcmem") A.gcmem = atof(nx().c_str());
        else if (a == "--fixb") A.fixb = nx();
        else if (a == "--rsmem") A.rsmem = atof(nx().c_str());
        else if (a == "--evcap") A.evcap = atof(nx().c_str());
        else if (a == "--cutsarchive") A.cutsarch = nx();
        else if (a == "--capskip") A.capskip = true;
        else if (a == "--cutsmax") A.cutsmax = atof(nx().c_str());
        else if (a == "--evarchive") A.evarch = nx();
        else if (a == "--evmax") A.evmax = atof(nx().c_str());
        else if (a == "--evkeep") A.evkeep = atol(nx().c_str());
        else if (a == "--rhofix") A.rhofix = atol(nx().c_str());
        else if (a == "--dumpdir") dump_dir_arg = nx();
        else if (a == "--searchundo") search_undo_arg = true;
        else if (a == "--fastsearch") fast_search_arg = true;
        else if (a == "--probedepth") A.probedepth = atol(nx().c_str());
        else if (a == "--pivwin") A.pivwin = atol(nx().c_str());
        else if (a == "--gcevery") A.gcevery = atol(nx().c_str());
        else if (a == "--gckeep") A.gckeep = atof(nx().c_str());
        else if (a == "--cold") A.cold = true;
        else if (a == "--check-ckpt") A.check = true;
        else if (a == "--events-out") { evf = fopen(nx().c_str(), "w"); }
        else if (a == "--report") A.report = atof(nx().c_str());
        else { fprintf(stderr, "unknown option %s\n", a.c_str()); return 2; }
    }
    if (A.cl + A.cr + 1 > 64 || A.w > 8) fatal("core must fit 64 cells and blocks 8 cells");
    pthread_attr_t at; pthread_attr_init(&at); pthread_attr_setstacksize(&at, (size_t)4 << 30);
    pthread_t th; int rc = 0;
    if (pthread_create(&th, &at, thr, &rc)) fatal("thread");
    pthread_join(th, nullptr);
    return rc;
}
