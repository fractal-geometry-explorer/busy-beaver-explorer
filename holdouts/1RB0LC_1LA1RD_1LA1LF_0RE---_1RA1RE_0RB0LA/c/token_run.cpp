// token_run.cpp : the runs from blank tape very far out, many equal visits at once (see py/token_run.py).
//   g++ -O3 -std=c++17 -o token_run token_run.cpp;  ./token_run A 10000000       so many tokens taken in the run of state A (or B), or until it halts;
//   steps  as third word: print them, as  number token how_often;  a file name instead of A: start from the tokens in it and number 0
//   arrivals  as third word: print each arrival at the right end (walls of the next group meet the end): tokens taken, visits to the end since the last one,
//                            how often it came to place 0 of the way to a halt (WAY in py/end_halts.py) since then | the walls, the tokens behind them, the end
//   stuck  as third word: print each group of walls that sent back 25 visits or more in a row, none of them going on to the rest of the tape: token at which it
//                         was sent, token at which the group behind it was sent, how many visits, its walls at the end  (see py/ladder_births.py)
//   long  as third word: print each group of which only a long token (01)^(3w+3) 0 is left when the next group comes: token at which it was sent, the same
//                         for the group behind it, and what it was before, five words or fewer, the newest first  (see py/stuck_walls.py)
//   sent  as third word: like arrivals, with the token at which the walls were sent in front  (see py/row_source.py)
//   With LR_CKPT=DIR the state is saved there every EVERY seconds (300), and the program goes on from it when it is started again.
//
// The tape is a list of groups of walls with settled tokens between them, as in c/far_walk.cpp, and a visit to a word is done by the machine itself and then
// looked up.  New is the order of the work.  A group gives a stream of tokens to the left, each with a time: the number of the visit after which it is there.
// A visit to a group needs only the group and the next tokens of the stream from the right, and the times say whether they are there already.  So each group
// can go on alone, further than it was visited so far.  Its walls come back again and again, and then so many rounds are done in one step as the stream
// from the right stays periodic; streams are kept as runs (a block of tokens and times that is repeated).
// If a group needs a token that is not there in time, it takes the next group in as it was at that time: that one goes back to a snapshot.
// A halt counts only when the left end needs that visit, because a group that went on alone may be ahead of what really happens.
// So it may be found many tokens after it has happened; at the end of the program all visits up to then are done (settle).
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <deque>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <sys/resource.h>
#include <unistd.h>
using std::string;
using std::vector;
const int WRITE[6][2] = {{1, 0}, {1, 1}, {1, 1}, {0, 0}, {1, 1}, {0, 0}}, MOVE[6][2] = {{1, -1}, {-1, 1}, {-1, -1}, {1, 0}, {1, 1}, {1, -1}},
          NEXT[6][2] = {{1, 2}, {0, 3}, {0, 5}, {4, 0}, {0, 4}, {1, 0}};
const string WALL = "0100101010", LEFT_BY_IT = "0101001010101010";
const size_t BLANK = 400, MANY = 800000;     // blank cells shown behind the end; words that are remembered
const long LIM = 1L << 56;                   // no limit
// a visit: more cells needed, done, the machine halts, the end of the tape is not enough
enum { MORE = 1, KNOWN = 2, HALT = 3, STUCK = 4 };
// one visit to a word; through: how often the head visited the rest
int visit(string& word, bool at_end, int& through) {
    string t = "011" + word + (at_end ? string(BLANK, '0') : "");
    long p = 3, end = t.size();
    int q = 0;
    through = 0;
    while (p >= 0) {
        long edge = through ? end - 3 : end;
        if (!at_end && !q && p >= 3 && p == edge && !t.compare(p - 3, 3, "011") && (!through || !t.compare(p, 3, "010"))) {
            end = p - 3, p -= 4, through++;
            continue;
        }
        if (p >= end) return at_end ? STUCK : MORE;
        int x = t[p] - '0';
        if (q == 3 && x) return HALT;
        t[p] = '0' + WRITE[q][x], p += MOVE[q][x], q = NEXT[q][x];
    }
    if (q) return at_end ? STUCK : MORE;
    if (through && t.compare(end - 3, 3, "010")) return MORE;
    word = "010" + t.substr(0, through ? end - 3 : end);
    if (at_end) word.erase(word.find_last_of('1') + 1);
    return KNOWN;
}
// the settled tokens at the left end of a word are cut off; what stays is empty or starts with 010
std::vector<int> cut_left(string& t) {
    std::vector<int> tokens;
    size_t i = 0;
    while (true) {
        size_t j = i;
        while (!t.compare(j, 2, "01")) j += 2;
        size_t k = (j - i) / 2;
        if (k % 3 != 2 || t.compare(j, 1, "0") || (j + 1 < t.size() && t.compare(j + 1, 3, "010"))) break;
        tokens.push_back(k / 3);
        i = j + 1;
    }
    t.erase(0, i);
    return tokens;
}

// the same at the right end
std::vector<int> cut_right(string& t) {
    std::vector<int> tokens;
    while (!t.empty() && t.back() == '0') {
        size_t i = t.size() - 1;
        while (i >= 2 && !t.compare(i - 2, 2, "01")) i -= 2;
        size_t k = (t.size() - 1 - i) / 2;
        if (k % 3 != 2 || (i && t[i - 1] != '0')) break;
        tokens.insert(tokens.begin(), k / 3);
        t.erase(i);
    }
    return tokens;
}

string cells(int x) {
    string t;
    for (int i = 0; i < 3 * x + 2; i++) t += "01";
    return t + "0";
}

struct Word;
// what a visit does to a word, with tokens to the left and behind it; the word is empty when no walls are left
struct Answer {
    int state = 0, through = 0;
    vector<int> left, behind;
    Word* walls = nullptr;
};
struct Word {
    string cells;
    Answer a[3];
    vector<std::pair<int, Word*>> longer;
};     // a visit, a new wall in front, at the right end
std::unordered_map<string, Word*> words;
Word* none;
size_t cell_count = 0;     // in all words; the end gets very long at times
const size_t MANY_CELLS = 400000000;
Word* word(const string& t) {
    Word*& w = words[t];
    if (!w) w = new Word{t, {}, {}}, cell_count += t.size();
    return w;
}
const Answer& ask(Word* w, bool front, bool at_end) {
    Answer& a = w->a[at_end ? 2 : front];
    if (a.state) return a;
    string t = (front ? WALL : "") + w->cells;
    a.state = visit(t, at_end, a.through);
    if (a.state != KNOWN) return a;
    if (front) {
        if (t.compare(0, LEFT_BY_IT.size(), LEFT_BY_IT)) {
            a.state = MORE;
            return a;
        }
        t.erase(0, LEFT_BY_IT.size());
    }
    a.left = cut_left(t);
    if (!at_end) a.behind = cut_right(t);
    a.walls = word(t);
    return a;
}
Word* longer(Word* w, int x) {
    for (auto& [y, v] : w->longer)
        if (x == y) return v;
    Word* v = word(w->cells + cells(x));
    w->longer.push_back({x, v});
    return v;
}

// token i of a stream, in the run with this start: tok[r], there from the visit t0 + q dt + dl[r] on, with i - start = q b + r
struct Block {
    vector<int> tok;
    vector<long> dl;
    long dt;
    bool operator==(const Block& o) const { return dt == o.dt && tok == o.tok && dl == o.dl; }
};
using BP = const Block*;
struct Hash {
    size_t operator()(const Block& b) const {
        size_t h = b.dt;
        for (int x : b.tok) h = h * 1000003 + x;
        for (long x : b.dl) h = h * 1000003 + x;
        return h;
    }
};
std::unordered_set<Block, Hash> blocks;
BP keep(const Block& b) { return &*blocks.insert(b).first; }
BP single(int x) {
    static vector<BP> s;
    while ((int)s.size() <= x) s.push_back(keep(Block{{(int)s.size()}, {0}, 0}));
    return s[x];
}
struct Run {
    long start, len, t0;
    BP b;
    int tok(long i) const { return b->tok[(i - start) % b->tok.size()]; }
    long time(long i) const {
        long k = i - start, m = b->tok.size();
        return t0 + k / m * b->dt + b->dl[k % m];
    }
};
struct Snap {
    long clock, T, cur, out;
    Word* w;
    vector<int> buf;
};
// clock: visits so far.  T: visits passed on to the right.  cur: next token to take from the stream on the right.  out: the own stream, up to end_out.
// cp: an earlier state to compare with.  A dead group has no walls: it only hands tokens on, with other numbers and times (pass_).
// a group that cannot go on waits for one group; its stamp changes when that one is changed from outside
vector<long> stamps;
long new_id() { return stamps.push_back(0), stamps.size() - 1; }
struct Group {
    Word* w;
    vector<int> buf;
    long clock = 0, T = 0, cur = 0, end_out = 0;
    bool end = false, dead = false;
    std::deque<Run> out;
    std::deque<Snap> snaps;
    Group* next = nullptr;
    long pass_start = 0, pass_cur = 0, pass_clock = 0, pass_T = 0;
    Snap cp{};
    long steps = 0, cap = 2, slack = LIM;
    size_t hint = 0;
    long want = 1;
    long sent = 0, passed = 0;     // token at which it was sent; the last visit that went on to the rest
    std::deque<string> was;        // its words before it became a long token, only for show_long
    long id = new_id(), waits_for = 0, since = -1;
    Group* b_asked = nullptr;
    int b_request = 0;
};
Group* L;
Group* asked;
int request;
long taken = 0, live_groups = 0, visits = 0, jumps = 0, merges = 0, snaps_made = 0;

// what the right end does since the last arrival: it was at place 0 so many times, up to this visit to it
struct Place {
    long clock, times;
};
std::deque<Place> places;
bool show_arrivals = false, show_sent = false, at_place = false;
long arrived = 0;
const string PLACE = "1001001001001001";
bool is_place(const Word* w) { return w->cells.size() >= PLACE.size() && !w->cells.compare(w->cells.size() - PLACE.size(), PLACE.size(), PLACE); }
void see_place(const Group* g) {
    bool now = is_place(g->w);
    if (now && !at_place) places.push_back({g->clock, 1});
    at_place = now;
}
void arrival(const Group* g, const Group* end) {
    long times = 0;
    for (auto& p : places) times += p.times;
    if (show_sent) printf("%ld ", g->sent);
    printf("%ld %ld %ld %s", taken, end->clock - arrived, times, g->w->cells.c_str());
    for (int x : g->buf) printf(" %d", x);
    printf(" %s\n", end->w->cells.c_str());
    places.clear(), arrived = g->clock;
}

bool show_stuck = false;
void stuck(const Group* g, long sent_behind) {
    const long LONG = 25;
    if (show_stuck && !g->end && g->clock - g->passed >= LONG)
        printf("%ld %ld %ld %s\n", g->sent, sent_behind, g->clock - g->passed, g->w->cells.c_str()), fflush(stdout);
}

bool show_long = false;
bool is_long(const string& cells) {
    size_t k = cells.size() / 2;
    if (!k || k % 3 || cells.size() % 2 == 0 || cells.back() != '0') return false;
    for (size_t i = 0; i < k; i++)
        if (cells.compare(2 * i, 2, "01")) return false;
    return true;
}
void remember(Group* g) {     // before a visit
    if (is_long(g->w->cells) || (!g->was.empty() && g->was.front() == g->w->cells)) return;
    g->was.push_front(g->w->cells);
    if (g->was.size() > 5) g->was.pop_back();
}
void only_long(const Group* g, long sent_behind) {
    if (g->end || !is_long(g->w->cells)) return;
    printf("%ld %ld", g->sent, sent_behind);
    for (auto& t : g->was) printf(" %s", t.c_str());
    puts("");
    fflush(stdout);
}

// the run with token i
const Run& at(Group* h, long i) {
    size_t& k = h->hint;
    auto& o = h->out;
    if (k < o.size() && o[k].start <= i) {
        if (i < o[k].start + o[k].len) return o[k];
        if (k + 1 < o.size() && i < o[k + 1].start + o[k + 1].len) return o[++k];
    }
    size_t a = 0, b = o.size();
    while (b - a > 1) {
        size_t m = (a + b) / 2;
        if (o[m].start <= i)
            a = m;
        else
            b = m;
    }
    k = a;
    return o[a];
}
void emit_cycles(Group* g, long m, long dt, long times);
// one more token in the stream
void emit(Group* g, int x, long t) {
    if (!g->out.empty()) {
        Run& r = g->out.back();
        if (r.tok(g->end_out) == x && r.time(g->end_out) == t) {
            r.len++, g->end_out++;
            return;
        }
    }
    g->out.push_back({g->end_out, 1, t, single(x)});
    g->end_out++;
    // two tokens a visit, or one: is it the same three times?
    if (g->out.size() < 3) return;
    for (long m = 2; m; m--) {
        long n = g->end_out;
        if (n - 3 * m < g->out.front().start) continue;
        int tk[6];
        long tm[6];
        size_t k = g->out.size() - 1;
        for (long i = 3 * m; i--;) {
            long at = n - 3 * m + i;
            while (g->out[k].start > at) k--;
            tk[i] = g->out[k].tok(at), tm[i] = g->out[k].time(at);
        }
        long dt = tm[m] - tm[0];
        bool ok = true;
        for (long i = m; ok && i < 3 * m; i++) ok = tk[i] == tk[i - m] && tm[i] - tm[i - m] == dt;
        if (ok) {
            emit_cycles(g, m, dt, 0);
            return;
        }
    }
}
void truncate(Group* g, long n) {
    while (!g->out.empty() && g->out.back().start >= n) g->out.pop_back();
    if (!g->out.empty()) g->out.back().len = std::min(g->out.back().len, n - g->out.back().start);
    g->end_out = n;
}
// the run continues with the last m tokens again and again, each time dt later
void emit_cycles(Group* g, long m, long dt, long times) {
    long from = g->end_out - m;
    vector<int> tok(m);
    vector<long> tm(m);
    for (long i = 0; i < m; i++) {
        const Run& r = at(g, from + i);
        tok[i] = r.tok(from + i), tm[i] = r.time(from + i);
    }
    Run& r = g->out.back();
    long b = r.b->tok.size();
    if (r.start <= from) {
        bool ok = true;
        for (long i = 0; ok && i < b + m; i++) ok = r.tok(from + i) == tok[i % m] && r.time(from + i) == tm[i % m] + i / m * dt;
        if (ok) {
            r.len += times * m, g->end_out += times * m;
            return;
        }
    }
    long base = from;
    while (true) {     // tokens before that fit too
        long i = base - 1;
        if (g->out.empty() || i < g->out.front().start) break;
        const Run& q = at(g, i);
        long k = from - i, u = (k + m - 1) / m;     // i = from - u m + s
        long s = u * m - k;
        if (q.tok(i) != tok[s] || q.time(i) != tm[s] - u * dt) break;
        base = i;
    }
    long total = g->end_out + times * m;
    truncate(g, base);
    Block made, *B = &made;
    B->dt = dt;
    long e = from - base, u = (e + m - 1) / m, s0 = u * m - e;
    long t0 = 0;
    for (long i = 0; i < m; i++) {
        long s = s0 + i, v = s / m;
        s %= m;
        long t = tm[s] - (u - v) * dt;
        if (!i) t0 = t;
        B->tok.push_back(tok[s]);
        B->dl.push_back(t - t0);
    }
    for (long d = 1; d < m; d++)
        if (m % d == 0 && dt % (m / d) == 0) {     // a shorter block
            bool ok = true;
            long h = dt / (m / d);
            for (long i = d; ok && i < m; i++) ok = B->tok[i] == B->tok[i - d] && B->dl[i] == B->dl[i - d] + h;
            if (ok) {
                B->tok.resize(d), B->dl.resize(d), B->dt = h;
                break;
            }
        }
    g->out.push_back({base, total - base, t0, keep(made)});
    g->end_out = total;
}
void snap(Group* g) {
    if (!g->snaps.empty() && g->snaps.back().clock == g->clock) g->snaps.pop_back();
    g->snaps.push_back({g->clock, g->T, g->cur, g->end_out, g->w, g->buf});
    snaps_made++;
}
void restart(Group* g) {
    g->cp = {g->clock, g->T, g->cur, g->end_out, g->w, g->buf};
    g->steps = 0, g->slack = LIM;
}
int ask_for(Group* g, int what) {
    asked = g, request = what;
    return what;
}
int produce(Group* g, long limit = LIM);
// one more token from the right
int pull(Group* g) {
    Group* h = g->next;
    while (true) {
        if (g->cur < h->end_out) {
            const Run& r = at(h, g->cur);
            long t = r.time(g->cur);
            if (t > g->T) return ask_for(g, MORE);
            g->slack = std::min(g->slack, g->T - t);
            g->buf.push_back(r.tok(g->cur));
            g->cur++;
            return 0;
        }
        if (h->clock >= g->T) return ask_for(g, MORE);
        if (int r = produce(h)) return r;
    }
}
// one visit to the walls of g, with as many tokens behind them as it takes
const Answer* look(Group* g, bool front, int& err) {
    Word* w = g->w;
    size_t k = 0;
    err = 0;
    while (true) {
        const Answer& a = ask(w, front, g->end);
        if (a.state == KNOWN) {
            g->buf.erase(g->buf.begin(), g->buf.begin() + k);
            g->buf.insert(g->buf.begin(), a.behind.begin(), a.behind.end());
            g->T += a.through;
            g->w = a.walls;
            return &a;
        }
        if (a.state != MORE) {
            err = ask_for(g, a.state);
            return nullptr;
        }
        if (k == g->buf.size())
            if ((err = pull(g))) return nullptr;
        w = longer(w, g->buf[k++]);
    }
}
void die(Group* g) {
    g->dead = true;
    for (int x : g->buf) emit(g, x, g->clock);
    g->buf.clear();
    g->pass_start = g->end_out, g->pass_cur = g->cur, g->pass_clock = g->clock, g->pass_T = g->T;
}
int advance(Group* g, long limit);
int produce(Group* g, long limit) {
    if (g->since == stamps[g->waits_for]) {
        asked = g->b_asked, request = g->b_request;
        return request;
    }
    int r = advance(g, limit);
    if (r) g->waits_for = asked->id, g->since = stamps[asked->id], g->b_asked = asked, g->b_request = request;
    return r;
}
// the next visit to g, or many at once; not further than limit.  0, or what is in the way: then asked and request say where
bool look_ahead = false;
int advance(Group* g, long limit) {
    if (g->dead) {
        Group* h = g->next;
        long shift = g->pass_clock - g->pass_T;
        if (g->cur == h->end_out) {
            if (h->clock + shift > g->clock) {
                g->clock = std::min(limit, h->clock + shift);
                return 0;
            }
            if (int r = produce(h)) return r;
            if (g->cur == h->end_out) {
                g->clock = std::max(g->clock, h->clock + shift);
                if (g->clock > limit) g->clock = limit;
                return 0;
            }
        }
        const Run& r = at(h, g->cur);
        long n = r.start + r.len - g->cur, m = r.b->tok.size();
        long t = r.time(g->cur) + shift;
        if (t > limit) {
            g->clock = limit;
            return 0;
        }
        if (t < g->pass_clock || limit < LIM || n < 2 * m || (g->cur - r.start) % m) {
            emit(g, r.tok(g->cur), std::max(t, g->pass_clock));
            g->cur++;
            g->clock = std::max(g->clock, t - 1);
        } else {
            Run* l = g->out.empty() ? nullptr : &g->out.back();
            bool ok = l != nullptr;
            long b = l ? l->b->tok.size() : 0;
            for (long i = 0; ok && i < std::min(n, b + m); i++)
                ok = l->tok(g->end_out + i) == r.tok(g->cur + i) && l->time(g->end_out + i) == r.time(g->cur + i) + shift;
            if (ok)
                l->len += n;
            else
                g->out.push_back({g->end_out, n, t, r.b});
            g->end_out += n;
            g->cur += n;
            g->clock = std::max(g->clock, g->out.back().time(g->end_out - 1) - 1);
        }
        return 0;
    }
    if (show_long) remember(g);
    int err;
    const Answer* a = look(g, false, err);
    if (err) return err;
    visits++;
    g->clock++;
    if (a->through) g->passed = g->clock;
    g->steps++;
    if (g->end) see_place(g);
    for (int x : a->left) emit(g, x, g->clock);
    if (g->w == none && !g->end) {
        die(g);
        return 0;
    }
    Snap& c = g->cp;
    if (c.w == g->w && c.buf == g->buf && g->steps) {
        long p = g->clock - c.clock, di = g->cur - c.cur, dT = g->T - c.T, m = g->end_out - c.out, r = (std::min(limit, LIM) - g->clock) / p;
        bool ok = true;
        if (di) {
            Group* h = g->next;
            if (limit == LIM || look_ahead) {     // look ahead, whether it will be so or not: further and further
                for (long i = 0; i < 2 * g->want + 40 && h->end_out < g->cur + di * g->want; i++) {
                    if (produce(h)) break;
                    if (g->cur < h->end_out && h->end_out >= g->cur + di) {
                        const Run& q = at(h, g->cur);
                        if (q.start + q.len < h->end_out) break;
                    }
                }
                g->want = std::min(2 * g->want, 1L << 20);
            }
            if (g->cur >= h->end_out)
                ok = false;
            else {
                const Run& q = at(h, g->cur);
                long b = q.b->tok.size();
                if (q.start > c.cur || di % b)
                    ok = false;
                else {
                    long change = dT - di / b * q.b->dt;
                    r = std::min(r, (q.start + q.len - g->cur) / di);
                    if (change < 0) r = std::min(r, g->slack / -change);
                }
            }
        }
        if (ok && r > 0) {
            snap(g);
            if (g->end) {
                long times = 0;
                for (auto& x : places) times += x.clock > c.clock ? x.times : 0;
                if (times) places.push_back({g->clock + r * p, times * r});
            }
            if (m) emit_cycles(g, m, p, r);
            g->clock += r * p, g->T += r * dT, g->cur += r * di;
            if (dT) g->passed = g->clock;
            jumps++;
            g->cap = 2;
            restart(g);
            return 0;
        }
    }
    if (g->steps >= g->cap) {
        g->want = 1;
        g->cap = std::min(2 * g->cap, 1L << 12);
        restart(g);
    }
    if (g->clock - g->snaps.back().clock >= 32) snap(g);
    return 0;
}
void fail(const char* s) {
    printf("ERROR %s after %ld tokens\n", s, taken);
    fflush(stdout);
    exit(3);
}
// g as it was after t visits
void rewind_to(Group* g, long t) {
    stamps[g->id]++, g->since = -1;
    while (!g->snaps.empty() && g->snaps.back().clock > t) g->snaps.pop_back();
    if (g->snaps.empty()) fail("no snapshot");
    Snap& s = g->snaps.back();
    g->clock = s.clock, g->T = s.T, g->cur = s.cur, g->w = s.w, g->buf = s.buf;
    g->passed = std::min(g->passed, g->clock);
    g->dead = false;
    truncate(g, s.out);
    g->cap = 2;
    restart(g);
    if (g->end) {
        while (!places.empty() && places.back().clock > g->clock) places.pop_back();
        at_place = is_place(g->w);
    }
}
void roll_back(Group* g, long t) {
    rewind_to(g, t);
    while (g->clock < t)
        if (produce(g, t)) fail("no way back");
}
// g reads the stream behind the dead group z itself
void splice(Group* g, Group* z) {
    if (g->dead) g->pass_cur += z->pass_cur - z->pass_start, g->pass_T += z->pass_T - z->pass_clock;
    g->cur += z->pass_cur - z->pass_start, g->T += z->pass_T - z->pass_clock;
}
void merge(Group* g) {     // g is certain to need what the next group is at this moment
    Group* h = g->next;
    merges++, stamps[g->id]++, stamps[h->id]++, g->since = -1;
    if (h->dead && g->T >= h->pass_clock) {
        if (g->cur < h->pass_start) fail("splice");
        splice(g, h);
        g->next = h->next;
        delete h;
        live_groups--;
        if (g != L) {
            g->snaps.clear(), snap(g), restart(g);
        }
        return;
    }
    if (h->clock > g->T) roll_back(h, g->T);
    if (g == L) fail("a wall at the left end");
    if (h->clock != g->T || g->cur != h->end_out) fail("clocks");
    if (h->end && show_arrivals) arrival(g, h);
    stuck(h, g->sent);
    if (show_long) only_long(h, g->sent);
    g->passed = g->clock;
    string t = g->w->cells;
    for (int x : g->buf) t += cells(x);
    g->w = word(t + h->w->cells);
    g->buf = h->buf, g->cur = h->cur, g->T = h->T, g->end = h->end, g->next = h->next;
    delete h;
    live_groups--;
    g->snaps.clear(), snap(g), g->cap = 2, restart(g);
}
void finish(const string& how);
// the left end needs what was asked for: do it
void serve() {
    if (request == MORE) {
        merge(asked);
        return;
    }
    finish((request == HALT ? "HALT after " : "STUCK after ") + std::to_string(taken) + " tokens, at visit " + std::to_string(asked->clock + 1) +
           " to the word " + asked->w->cells + (asked->end ? " at the right end" : ""));
}
// the left end: one token taken; one wall sent for each number
int take() {
    L->T++;
    if (L->buf.empty())
        while (pull(L)) serve();
    int x = L->buf.front();
    L->buf.erase(L->buf.begin());
    return x;
}
void send(int many) {
    Group* g = new Group{none, L->buf};
    g->sent = taken;
    live_groups++;
    g->cur = L->cur, g->T = L->T, g->next = L->next;
    L->next = g, L->buf.clear(), L->T = 0, L->cur = 0;
    while (many--) {
        const Answer* a;
        int err;
        while (!(a = look(g, true, err))) serve();
        if (a->left.empty()) continue;
        if (many) {
            string t;
            for (int x : a->left) t += cells(x);
            g->w = word(t + g->w->cells);
        } else
            L->buf.insert(L->buf.end(), a->left.begin(), a->left.end());
    }
    if (g->w == none && !g->end) die(g);
    snap(g), restart(g);
}
long sweep(Group* from) {     // what cannot be needed any more is forgotten; the size of the rest
    long cur = from->cur, T = from->T, size = 0;
    Group* y = from;
    while (Group* z = y->next) {
        if (z->dead && cur >= z->pass_start && T >= z->pass_clock) {
            for (Snap& s : y->snaps) s.cur += z->pass_cur - z->pass_start, s.T += z->pass_T - z->pass_clock;
            y->cp.cur += z->pass_cur - z->pass_start, y->cp.T += z->pass_T - z->pass_clock;
            splice(y, z);
            cur += z->pass_cur - z->pass_start, T += z->pass_T - z->pass_clock;
            y->next = z->next;
            long z_id = z->id;
            delete z;
            live_groups--, stamps[y->id]++, stamps[z_id]++, y->since = -1;
            y->cap = 2;
            if (y != L) restart(y);
            continue;
        }
        while (!z->out.empty() && z->out.front().start + z->out.front().len <= std::min(cur, z->cp.out) && z->out.size() > 1) z->out.pop_front();
        z->hint = 0;
        long e = std::min(T, z->clock);
        while (z->snaps.size() > 1 && z->snaps[1].clock <= e) z->snaps.pop_front();
        cur = z->snaps.front().cur, T = z->snaps.front().T;
        y = z;
        size += z->snaps.size() + z->out.size();
    }
    return size;
}
// the table of words gets too large
void forget() {
    std::unordered_set<Word*> keep{none};
    for (Group* g = L; g; g = g->next) {
        keep.insert(g->w);
        if (g->cp.w) keep.insert(g->cp.w);
        for (auto& s : g->snaps) keep.insert(s.w);
    }
    std::unordered_map<string, Word*> w2;
    for (auto& [t, w] : words)
        if (keep.count(w)) {
            for (auto& a : w->a) a = {};
            w->longer.clear();
            w2[t] = w;
        } else
            delete w;
    words.swap(w2);
    cell_count = 0;
    for (auto& [t, w] : words) cell_count += t.size();
}

// All visits that are owed so far are done: a halt that the left end has not met yet comes up here.  The groups lose what they know of later visits.
void settle();

// the whole state as text
void save(const string& name, long j, long rest, const vector<std::pair<long, long>>& rests) {
    std::unordered_map<const Word*, int> wn;
    std::unordered_map<const Block*, int> bn;
    vector<const Word*> wl;
    vector<const Block*> bl;
    auto W = [&](const Word* w) {
        auto [it, isnew] = wn.insert({w, (int)wl.size()});
        if (isnew) wl.push_back(w);
        return it->second;
    };
    auto B = [&](const Block* b) {
        auto [it, isnew] = bn.insert({b, (int)bl.size()});
        if (isnew) bl.push_back(b);
        return it->second;
    };
    long n = 0;
    for (Group* g = L; g; g = g->next) {
        n++;
        W(g->w);
        if (g->cp.w) W(g->cp.w);
        for (auto& x : g->snaps) W(x.w);
        for (auto& r : g->out) B(r.b);
    }
    FILE* f = fopen((name + ".tmp").c_str(), "w");
    if (!f) return;
    auto V = [&](const vector<int>& v) {
        fprintf(f, " %zu", v.size());
        for (int x : v) fprintf(f, " %d", x);
    };
    auto S = [&](const Snap& x) {
        fprintf(f, " %ld %ld %ld %ld %d", x.clock, x.T, x.cur, x.out, x.w ? W(x.w) : -1);
        V(x.buf);
    };
    fprintf(f, "%ld %ld %ld %zu", taken, j, rest, rests.size());
    for (auto& [a, b] : rests) fprintf(f, " %ld %ld", a, b);
    fprintf(f, "\n%zu\n", wl.size());
    for (auto w : wl) fprintf(f, "x%s\n", w->cells.c_str());
    fprintf(f, "%zu\n", bl.size());
    for (auto b : bl) {
        fprintf(f, "%ld", b->dt);
        V(b->tok);
        for (long x : b->dl) fprintf(f, " %ld", x);
        fputc('\n', f);
    }
    fprintf(f, "%ld\n", n);
    for (Group* g = L; g; g = g->next) {
        fprintf(f, "%d %d %d %ld %ld %ld %ld %ld %ld %ld %ld", W(g->w), g->end, g->dead, g->clock, g->T, g->cur, g->end_out, g->pass_start, g->pass_cur,
                g->pass_clock, g->pass_T);
        V(g->buf);
        fprintf(f, " %zu", g->out.size());
        for (auto& r : g->out) fprintf(f, " %ld %ld %ld %d", r.start, r.len, r.t0, B(r.b));
        fprintf(f, " %zu", g->snaps.size());
        for (auto& x : g->snaps) S(x);
        fputc('\n', f);
    }
    fprintf(f, "end\n");
    bool ok = !ferror(f);
    ok &= !fclose(f);
    if (ok) rename((name + ".tmp").c_str(), name.c_str());
}
bool load(const string& name, long& j, long& rest, vector<std::pair<long, long>>& rests) {
    FILE* f = fopen(name.c_str(), "r");
    if (!f) return false;
    auto I = [&]() {
        long x;
        if (fscanf(f, "%ld", &x) != 1) fail("bad state file");
        return x;
    };
    auto V = [&]() {
        vector<int> v(I());
        for (int& x : v) x = I();
        return v;
    };
    taken = I(), j = I(), rest = I();
    rests.resize(I());
    for (auto& [a, b] : rests) a = I(), b = I();
    vector<Word*> wl(I());
    fgetc(f);
    for (Word*& w : wl) {
        string t;
        fgetc(f);
        for (int c; (c = fgetc(f)) != '\n' && c != EOF;) t += c;
        w = word(t);
    }
    vector<BP> bl(I());
    for (BP& b : bl) {
        Block x;
        x.dt = I(), x.tok = V();
        x.dl.resize(x.tok.size());
        for (long& y : x.dl) y = I();
        b = keep(x);
    }
    Group** at = &L;
    for (long n = I(); n--;) {
        Group* g = *at = new Group{wl[I()], {}};
        g->end = I(), g->dead = I(), g->clock = I(), g->T = I(), g->cur = I(), g->end_out = I(), g->pass_start = I(), g->pass_cur = I(), g->pass_clock = I(),
        g->pass_T = I();
        g->buf = V();
        for (long k = I(); k--;) {
            Run r;
            r.start = I(), r.len = I(), r.t0 = I(), r.b = bl[I()];
            g->out.push_back(r);
        }
        for (long k = I(); k--;) {
            Snap x;
            x.clock = I(), x.T = I(), x.cur = I(), x.out = I();
            long w = I();
            x.w = w < 0 ? nullptr : wl[w];
            x.buf = V();
            g->snaps.push_back(x);
        }
        restart(g);
        at = &g->next;
        live_groups++;
    }
    char e[9];
    if (fscanf(f, "%8s", e) != 1 || strcmp(e, "end")) fail("bad state file");
    fclose(f);
    return true;
}
void write_file(const string& name, const string& text) {
    FILE* f = fopen((name + ".tmp").c_str(), "w");
    if (!f) return;
    fputs(text.c_str(), f);
    fclose(f);
    rename((name + ".tmp").c_str(), name.c_str());
}

string dir;
vector<std::pair<long, long>> rests;
long steps_j = -1, steps_z = -1, steps_n = 0;
bool show = false;
void step_out(long j, long z, long n) {
    if (!show) return;
    if (j == steps_j && z == steps_z) {
        steps_n += n;
        return;
    }
    if (steps_n) printf("%ld %ld %ld\n", steps_j, steps_z, steps_n);
    steps_j = j, steps_z = z, steps_n = n;
}
void finish(const string& how) {
    step_out(-1, -1, 1);
    printf("%s\n", how.c_str());
    fflush(stdout);
    if (!dir.empty()) {
        string t = how + "\n";
        for (auto& [a, b] : rests) t += "rest " + std::to_string(a) + " ends at " + std::to_string(b) + "\n";
        write_file(dir + "/RESULT", t);
    }
    _exit(0);
}
void settle() {
    long t = L->T, next = 0, count = 0;
    time_t saved = time(nullptr);
    for (Group* g = L->next; g; g = g->next) {
        L->next = g, L->T = t, count++;     // what is on the left is done: the state can start here
        if (g->dead && t >= g->pass_clock) {
            t += g->pass_T - g->pass_clock;
            continue;
        }
        if (g->clock > t) rewind_to(g, t);
        while (g->clock < t) {
            look_ahead = true;
            int r = produce(g, t);
            look_ahead = false;
            if (r) serve();
            if (snaps_made + visits / 8 > next || cell_count > MANY_CELLS) {
                snap(g), restart(g), g->hint = 0;
                g->snaps.erase(g->snaps.begin(), g->snaps.end() - 1);     // nobody reads this stream any more
                while (g->out.size() > 1) g->out.pop_front();
                next = snaps_made + visits / 8 + sweep(g) + 1000;
                if (words.size() > MANY || cell_count > MANY_CELLS) forget();
                if (!dir.empty() && time(nullptr) - saved >= (getenv("EVERY") ? atof(getenv("EVERY")) : 240)) {
                    long left = 0;
                    for (Group* x = g; x; x = x->next) left++;
                    save(dir + "/state", 0, 0, rests), saved = time(nullptr);
                    write_file(dir + "/PROGRESS",
                               std::to_string(left) + " groups to do, visit " + std::to_string(g->clock) + " of " + std::to_string(t) + "\n");
                }
            }
        }
        t = g->dead ? g->pass_T + t - g->pass_clock : g->T;
    }
}

int go(int argc, char** argv) {
    none = word("");
    long n = atol(argv[2]), j = 0, rest = 0;
    show = argc > 3 && !strcmp(argv[3], "steps"), show_sent = argc > 3 && !strcmp(argv[3], "sent"),
    show_arrivals = show_sent || argc > 3 && argv[3][0] == 'a', show_stuck = argc > 3 && !strcmp(argv[3], "stuck"),
    show_long = argc > 3 && !strcmp(argv[3], "long");
    if (getenv("LR_CKPT")) dir = getenv("LR_CKPT");
    double every = getenv("EVERY") ? atof(getenv("EVERY")) : 300;
    if (dir.empty() || !load(dir + "/state", j, rest, rests)) {
        L = new Group{none, {}};
        if (argv[1][0] == 'A')
            L->buf = {0, 1};
        else if (argv[1][0] == 'B')
            L->buf = {0};
        else {
            FILE* f = fopen(argv[1], "r");
            int x;
            while (fscanf(f, "%d", &x) == 1) L->buf.push_back(x);
            fclose(f);
        }
        Group* e = new Group{word("0101"), {}};
        e->end = true;
        snap(e), restart(e);
        L->next = e;
    }
    long next_sweep = 1000;
    time_t saved = time(nullptr);
    while (taken < n) {
        if (!j && L->buf.empty() && L->cur < L->next->end_out) {     // a rest: many tokens 1 at once
            const Run& r = at(L->next, L->cur);
            long b = r.b->tok.size(), k = (r.start + r.len - L->cur) / b;
            bool ones = k > 0;
            for (long i = 0; ones && i < b; i++) ones = r.b->tok[i] == 1;
            if (ones) {
                long change = 3 * b - r.b->dt;
                for (long i = 0; i < b; i++) {
                    long s = L->T + 3 * i + 1 - r.time(L->cur + i);
                    if (s < 0)
                        k = 0;
                    else if (change < 0)
                        k = std::min(k, s / -change + 1);
                }
                k = std::min(k, (n - taken) / b);
                if (k > 0) {
                    L->cur += k * b, L->T += 3 * k * b, taken += k * b, rest += k * b;
                    step_out(0, 1, k * b);
                    continue;
                }
            }
        }
        long j0 = j;
        int z = take();
        step_out(j, z, 1);
        taken++;
        if (j) send(j);
        if (j || z)
            L->T += 2, j += z - 1;
        else
            j = take();
        if (!j0 && z == 1)
            rest++;
        else {
            if (rest > taken / 5 && taken > 100) {
                rests.push_back({rest, taken - 1});
                fprintf(stderr, "rest %ld ends at %ld  groups %ld words %zu blocks %zu visits %ld jumps %ld merges %ld  %.1f s\n", rest, taken - 1, live_groups,
                        words.size(), blocks.size(), visits, jumps, merges, double(clock()) / CLOCKS_PER_SEC);
            }
            rest = 0;
        }
        if (snaps_made + visits / 8 > next_sweep || cell_count > MANY_CELLS) {
            long s = sweep(L);
            next_sweep = snaps_made + visits / 8 + s + 1000;
            if (words.size() > MANY || cell_count > MANY_CELLS) forget();
            if (!dir.empty() && time(nullptr) - saved >= every) {
                save(dir + "/state", j, rest, rests);
                saved = time(nullptr);
                write_file(dir + "/PROGRESS", std::to_string(taken) + " tokens, " + std::to_string(rests.size()) + " long rests, " +
                                                  std::to_string(live_groups) + " groups, state size " + std::to_string(s) + "\n");
            }
        }
    }
    settle();
    finish(std::to_string(taken) + " tokens taken, no halt");
    return 0;
}
int main(int argc, char** argv) {     // the search goes from group to group, so it needs a deep stack
    if (!getenv("DEEP")) {
        rlimit r;
        getrlimit(RLIMIT_STACK, &r);
        r.rlim_cur = r.rlim_max == RLIM_INFINITY ? 8L << 30 : r.rlim_max;
        setrlimit(RLIMIT_STACK, &r);
        setenv("DEEP", "1", 1);
        execv("/proc/self/exe", argv);
    }
    return go(argc, argv);
}
