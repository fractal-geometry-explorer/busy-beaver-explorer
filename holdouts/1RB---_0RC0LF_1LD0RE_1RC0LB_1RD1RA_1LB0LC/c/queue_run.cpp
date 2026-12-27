// The run of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC as a queue of blocks, one whole cycle at a time.
//
// A cycle start is: state B on the 0 of `0 1 (001)^N` with nothing after it, and on the left (nearest cell first)
// 1 1 1, blocks (011)^k 0111, and an end piece.  Its reach is d = (N - 1) / 2 - (number of blocks).
// Rule used (proved in lean/Queue.lean, cycle_rule; this program is not proved): from one cycle start to the next
// the two nearest blocks, of sizes A and B, leave, the next counter is A + 4 B + 13, every block far from the end
// grows by 2, and the change at the end
// depends only on d and on what stands near the end.  So a cycle is run on the last blocks only, with two blocks of
// size 2 in front of them, and accepted when the first four of them have grown by 2 and the counter came out as the
// rule says; otherwise it is run again with more blocks.
//
// usage: queue_run run START CYCLES     START as in round_sim; the first 60 cycles are run on the whole tape
//        queue_run check START CYCLES   the same, and the whole tape as well; compares every cycle start
//        queue_run halt                 a made-up start on which the machine, left alone, halts in the 21st cycle
// build: g++ -O3 -march=native -o queue_run queue_run.cpp
#define CYCLE_REACH_PARTS_ONLY
#include "cycle_reach.cpp"
#include <map>

struct Queue {
    vector<int> old;     // size - 2 * (cycle number) of the blocks from `head` on
    size_t head = 0;
    vector<int> last;    // sizes of the blocks after them
    string end;
    long long n = 0;
    long cycles = 0, again = 0;

    long blocks() const { return long(old.size() - head + last.size()); }
    long reach() const { return (n - 1) / 2 - blocks(); }

    int take() {
        int size;
        if (head < old.size()) {
            size = old[head++] + 2 * cycles;
        } else {
            size = last.at(0);
            last.erase(last.begin());
        }
        if (size & 1) { printf("odd block at the front\n"); exit(1); }
        return size;
    }

    // One cycle; false: the machine halts.
    bool step(Sim &x) {
        const long d = reach();
        size_t need = 14 + (d < 0 ? -d : 0);
        for (size_t i = 0; i < last.size(); i++) if (last[i] & 1) { need = std::max(need, last.size() - i + 6); break; }
        const int a = take(), b = take();
        vector<int> now;
        string now_end;
        while (true) {
            while (last.size() < need && head < old.size()) {
                last.insert(last.begin(), old.back() + 2 * cycles);
                old.pop_back();
            }
            const size_t cut = last.size() > need ? last.size() - need : 0;
            const bool all = !cut && head == old.size();
            vector<int> part = {2, 2};
            part.insert(part.end(), last.begin() + cut, last.end());
            write_start(x, part, end, 2 * ((long long)part.size() + d) + 1);
            if (!cycle(x)) return false;
            read_left(x, now, now_end);
            bool good = all || (now.size() >= 4 && counter(x) == 2 + 4 * 2 + 13);
            for (int i = 0; !all && good && i < 4; i++) good = now[i] == last[cut + i] + 2;
            if (!good) { need += 20; again++; continue; }
            for (size_t i = 0; i < cut; i++) last[i] += 2;
            last.resize(cut);
            last.insert(last.end(), now.begin(), now.end());
            break;
        }
        end = now_end;
        n = a + 4ll * b + 13;
        cycles++;
        if (last.size() > 60) {
            size_t k = last.size() - 30;
            for (size_t i = 0; i < last.size(); i++) if (last[i] & 1) { k = i < 6 ? 0 : std::min(k, i - 6); break; }
            for (size_t i = 0; i < k; i++) old.push_back(last[i] - 2 * cycles);
            last.erase(last.begin(), last.begin() + k);
        }
        if (head > 1u << 20 && head > old.size() / 2) {
            old.erase(old.begin(), old.begin() + head);
            head = 0;
        }
        return true;
    }

    vector<int> all_blocks() const {
        vector<int> v;
        for (size_t i = head; i < old.size(); i++) v.push_back(old[i] + 2 * cycles);
        v.insert(v.end(), last.begin(), last.end());
        return v;
    }
};

static int run(int start, long limit, bool check) {
    Sim whole(start), x(B_);
    Queue q;
    for (; q.cycles < 60; q.cycles++) if (!cycle(whole)) return 1;
    read_left(whole, q.last, q.end);
    q.n = counter(whole);
    std::map<long, long> rows, tails;
    long row = 0, longest = 0, show = 1000;
    vector<int> blocks;
    string end;
    while (q.cycles < limit) {
        if (q.reach() <= -5) longest = std::max(longest, ++row); else if (row) rows[row]++, row = 0;
        const size_t ones = q.end.size() < 4 ? 0 : (q.end.size() - 4) / 3;
        if (ones >= 2 && q.end.compare(q.end.size() - 4, 4, "0011") == 0) {   // (011)^E 0011 or 1 (011)^E 0011, E >= 2
            const bool one = q.end.size() % 3 == 2;
            string w = one ? "1" : "";
            for (size_t i = 0; i < ones; i++) w += "011";
            if (q.end == w + "0011") tails[q.last.back() + (one ? 1000 : 0)]++;
        }
        if (!q.step(x)) { printf("HALT in cycle %ld\n", q.cycles + 1); return 0; }
        if (check) {
            if (!cycle(whole)) return 1;
            read_left(whole, blocks, end);
            if (counter(whole) != q.n || blocks != q.all_blocks() || end != q.end) { printf("DIFFERENT at cycle %ld\n", q.cycles); return 1; }
        }
        if (q.cycles == show || q.cycles == limit) {
            printf("cycles %ld  counter %lld  blocks %ld  longest row with reach <= -5: %ld  run again %ld\n", q.cycles, q.n, q.blocks(), longest, q.again);
            fflush(stdout);
            show *= 2;
        }
    }
    printf("rows with reach <= -5, length:count");
    for (auto &r : rows) printf(" %ld:%ld", r.first, r.second);
    printf("\nlast block at the end piece (011)^E 0011 (+1000: with a 1 in front), size:count");
    for (auto &r : tails) printf(" %ld:%ld", r.first, r.second);
    puts(check ? "\nall cycle starts equal to those of the whole tape" : "");
    return 0;
}

// 200 blocks: the front ones are chosen so that the rule A + 4 B + 13 gives the reaches 9, -5, -4, 17 times -5, 0.
static int halt() {
    vector<int> d = {9, -5, -4};
    d.insert(d.end(), 17, -5);
    d.push_back(0);
    const vector<int> twos(200, 2);
    vector<int> blocks = twos, chosen = twos;
    string end = "01";
    Sim x(B_);
    for (size_t t = 0; t < d.size(); t++) {        // the numbers of blocks along the chain, with the counters set by hand
        const long long n = 2 * ((long long)blocks.size() + d[t]) + 1;
        if (t) {                                   // the pair used up in the cycle before; it has grown 2 (t - 1) by then
            const int s = n - 13, age = 2 * int(t - 1), b = s / 5 / 2 * 2, a = s - 4 * b;
            chosen[2 * t - 2] = a - age;
            chosen[2 * t - 1] = b - age;
        }
        write_start(x, blocks, end, n);
        if (!cycle(x)) break;
        read_left(x, blocks, end);
    }
    const int n = 2 * (200 + d[0]) + 1;
    printf("start: N = %d, end piece 01, 200 blocks, nearest first:", n);
    for (int k : chosen) printf(" %d", k);
    printf("\n");
    for (int k : chosen) if (k < 0 || k & 1) return 1;
    // the machine cell by cell, nothing changed on the way
    write_start(x, chosen, "01", n);
    Plain y(B_);
    for (size_t i = 0; i < x.L.n; i++) y.t[y.p - 1 - i] = x.L.at(i);
    for (size_t i = 0; i < x.R.n; i++) y.t[y.p + 1 + i] = x.R.at(i);
    long long steps = 0;
    size_t p = y.p;
    for (int q = B_;; steps++) {
        const int c = y.t[p];
        if (NEXT[q][c] < 0) break;
        y.t[p] = WR[q][c];
        p += RIGHT[q][c] ? 1 : -1;
        q = NEXT[q][c];
    }
    printf("cell by cell: reads 1 in state A after %lld steps\n", steps);
    long long total = 0;
    for (int t = 1; t < 100; t++) {
        x.steps = 0;
        const bool on = cycle(x);
        total += (long long)x.steps;
        if (!on) { printf("with rounds jumped: the same in cycle %d after %lld steps\n", t, total); return 0; }
        read_left(x, blocks, end);
        printf("  cycle start %d: N %lld, %zu blocks, last %d %d, end %s\n", t + 1, counter(x), blocks.size(), blocks[blocks.size() - 2], blocks.back(), end.c_str());
    }
    return 1;
}

#ifndef QUEUE_RUN_PARTS_ONLY   // halt_road.cpp uses the functions above
int main(int argc, char **argv) {
    make_table();
    const string mode = argc > 1 ? argv[1] : "";
    if (mode == "halt") return halt();
    if (argc == 4 && (mode == "run" || mode == "check")) return run(argv[2][0] - 'A', atol(argv[3]), mode == "check");
    fprintf(stderr, "usage: see the head of queue_run.cpp\n");
    return 2;
}
#endif
