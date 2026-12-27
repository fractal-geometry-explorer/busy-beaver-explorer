// The road to a halt of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC, on the run by whole cycles of queue_run.cpp.
//
// usage: halt_road ends START CYCLES     every end piece of the real run, with last sizes 0..10, 5 sizes before it and
//                                        reaches -6..14: how many of these cycles halt
//        halt_road map SECONDS SEED      from the end piece 01, free reaches -6..12: explores row ends in random order
//                                        and prints the first halt of every kind of end piece
//        halt_road rows START CYCLES     takes the reaches of the real run and counts how far each row of reaches <= -5
//                                        would bring the end piece (011)^4 0011 with last blocks 4 4 towards the halt:
//                                        17 hits are needed (-5 takes 1 off the last block, -6 off the one before)
// build: g++ -O3 -march=native -o halt_road halt_road.cpp
#define QUEUE_RUN_PARTS_ONLY
#include "queue_run.cpp"
#include <set>
#include <tuple>

static Queue begin_queue(int start) {
    Sim whole(start);
    Queue q;
    for (; q.cycles < 60; q.cycles++) if (!cycle(whole)) exit(1);
    read_left(whole, q.last, q.end);
    q.n = counter(whole);
    return q;
}

// One cycle from 24 blocks of size 20, then t, s and the end piece; false: it halts.
static bool try_cycle(Sim &x, int t, int s, const string &end, int d) {
    vector<int> part(24, 20);
    part.push_back(t);
    part.push_back(s);
    write_start(x, part, end, 2 * ((long long)part.size() + d) + 1);
    return cycle(x);
}

static int ends(int start, long limit) {
    Sim x(B_);
    Queue q = begin_queue(start);
    std::map<string, long> seen;
    while (q.cycles < limit) {
        seen[q.end]++;
        if (!q.step(x)) return 1;
    }
    long tried = 0, halts = 0;
    for (auto &e : seen)
        for (int s = 0; s <= 10; s++) for (int t : {0, 1, 2, 4, 7}) for (int d = -6; d <= 14; d++) {
            tried++;
            if (!try_cycle(x, t, s, e.first, d)) halts++;
        }
    printf("%zu end pieces, %ld cycles tried, %ld halt\n", seen.size(), tried, halts);
    return 0;
}

// The end piece with repeated words written as powers; powers above 4 are cut to 4 or 5.
static string kind(const string &e) {
    string o;
    for (size_t i = 0; i < e.size();) {
        bool done = false;
        for (const char *w : {"011", "0111"}) {
            const size_t len = strlen(w);
            int n = 0;
            while (i + (n + 1) * len <= e.size() && e.compare(i + n * len, len, w) == 0) n++;
            if (n < 2) continue;
            o += string("(") + w + ")^" + std::to_string(n > 4 ? 4 + (n & 1) : n) + " ";
            i += n * len;
            done = true;
            break;
        }
        if (!done) o += e[i++];
    }
    return o;
}

static int map(double seconds, int seed) {
    struct Node { string end; int s, t; };
    Sim x(B_);
    std::mt19937 rng(seed);
    vector<Node> open = {{"01", 4, 4}};
    std::set<std::tuple<string, int, int>> seen;
    std::map<string, int> halts;
    long tried = 0;
    const clock_t t0 = clock();
    vector<int> now;
    string end;
    while (!open.empty() && clock() - t0 < seconds * CLOCKS_PER_SEC) {
        std::swap(open[rng() % open.size()], open.back());
        const Node z = open.back();
        open.pop_back();
        for (int d = -6; d <= 12; d++) {
            tried++;
            if (!try_cycle(x, z.t, z.s, z.end, d)) {
                if (!halts[kind(z.end) + ", last block " + std::to_string(z.s)]++) printf("halts: %s, last blocks %d %d, reach %d\n", kind(z.end).c_str(), z.t, z.s, d);
                continue;
            }
            read_left(x, now, end);
            if (end.size() > 300 || now.size() < 3) continue;
            const int s = now.back(), t = now[now.size() - 2];
            const Node next = {end, std::min(s, 8 + (s & 1)), std::min(t, 4 + (t & 1))};
            if (seen.insert({kind(end), next.s, next.t}).second) open.push_back(next);
        }
    }
    printf("%ld cycles, %zu row ends, %zu not yet explored, %zu kinds halt\n", tried, seen.size(), open.size(), halts.size());
    return 0;
}

static int rows(int start, long limit) {
    Sim x(B_);
    Queue q = begin_queue(start);
    vector<short> d;
    while (q.cycles < limit) {
        d.push_back(short(std::max(-30000l, q.reach())));
        if (!q.step(x)) return 1;
    }
    vector<long> hits(41);
    for (size_t i = 0; i < d.size(); i++) {
        int last = 4, n = 0;
        for (size_t k = i; k < d.size() && d[k] <= -5; k++) {
            const bool first = last >= 0;           // the last block is not used up yet
            if (d[k] == -5) n++, last -= first;
            else if (d[k] == -6 && first) n++;
        }
        for (int k = 1; k <= std::min(n, 40); k++) hits[k]++;
    }
    printf("cycles %zu\n", d.size());
    for (int k = 1; k <= 40 && hits[k]; k++) printf("at least %d hits: %ld\n", k, hits[k]);
    return 0;
}

int main(int argc, char **argv) {
    make_table();
    const string mode = argc == 4 ? argv[1] : "";
    if (mode == "ends") return ends(argv[2][0] - 'A', atol(argv[3]));
    if (mode == "map") return map(atof(argv[2]), atoi(argv[3]));
    if (mode == "rows") return rows(argv[2][0] - 'A', atol(argv[3]));
    fprintf(stderr, "usage: see the head of halt_road.cpp\n");
    return 2;
}
