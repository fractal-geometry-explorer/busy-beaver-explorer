// Does the queue of blocks of queue_run.cpp repeat itself? If it did, long stretches of cycles could be done at once.
// Runs CYCLES cycles from START, takes the reaches of the cycles (in the second half of the run) and the differences
// between neighbouring blocks that never change again, cuts both into words of 1, 2, 4, ... letters, and counts the words and the
// different ones among them.
//
// usage: queue_words START CYCLES        START as in queue_run
// build: g++ -O3 -march=native -o queue_words queue_words.cpp
#define QUEUE_RUN_PARTS_ONLY
#include "queue_run.cpp"
#include <set>

static void words(const char *name, const vector<int> &v) {
    printf("%s, %zu letters\n  length    words  different\n", name, v.size());
    for (size_t n = 1; n <= 256 && n <= v.size(); n *= 2) {
        std::set<vector<int>> seen;
        const size_t m = v.size() / n;
        for (size_t i = 0; i < m; i++) seen.insert(vector<int>(v.begin() + i * n, v.begin() + (i + 1) * n));
        printf("  %6zu %8zu %10zu\n", n, m, seen.size());
    }
}

int main(int argc, char **argv) {
    if (argc != 3) { fprintf(stderr, "usage: see the head of queue_words.cpp\n"); return 2; }
    make_table();
    const long limit = atol(argv[2]);
    Sim whole(argv[1][0] - 'A'), x(B_);
    Queue q;
    for (; q.cycles < 60; q.cycles++) if (!cycle(whole)) return 1;
    read_left(whole, q.last, q.end);
    q.n = counter(whole);
    vector<int> reach, diff;
    while (q.cycles < limit) {
        if (q.cycles >= limit / 2) reach.push_back(int(q.reach()));
        if (!q.step(x)) { puts("HALT"); return 0; }
    }
    for (size_t i = q.head; i + 1 < q.old.size(); i++) diff.push_back(q.old[i + 1] - q.old[i]);
    words("reaches of the cycles", reach);
    words("differences of neighbouring blocks", diff);
    return 0;
}
