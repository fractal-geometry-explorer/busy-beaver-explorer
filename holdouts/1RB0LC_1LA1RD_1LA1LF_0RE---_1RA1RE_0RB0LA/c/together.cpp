// together.cpp : groups of walls that leave the left end together (py/together.py)
//
//     together run STEPS EVERY     standard input: the number at the left end and the cells of the row (queue_map.py)
//     together clean GROUP WALLS GAP    how many of so many single walls it takes until the right end is clean after a group
//
// The map of queue_map.py on the cells themselves.  One step of the left end takes the token z that a visit finds: from the number j to
// j + z - 1, which sends j walls, or with j = z = 0 to the next token.  The tokens *seen* are those the head finds one after the
// other if no more walls are sent.
// run: the first numbers, and for every EVERY-th group of two walls or more whether the tokens seen have, in line with the group, a pair 0 0
// before a token smaller than the group, and whether they have 0 0 0 1 anywhere.
// clean: a row of tokens 1, one wall, the group, and then single walls, GAP tokens apart.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

const int WRITE[6][2] = {{1, 0}, {1, 1}, {1, 1}, {0, 0}, {1, 1}, {0, 0}};
const int MOVE[6][2] = {{1, -1}, {-1, 1}, {-1, -1}, {1, 0}, {1, 1}, {1, -1}};
const int NEXT[6][2] = {{1, 2}, {0, 3}, {0, 5}, {4, 0}, {0, 4}, {1, 0}};
const size_t FREE = 4096;

[[noreturn]] void fail(const char *why) { puts(why); exit(1); }

struct Row {
    vector<char> cells;
    size_t start;

    explicit Row(const string &text) : cells(2 * FREE + text.size()), start(FREE) {
        for (size_t i = 0; i < text.size(); i++) cells[start + i] = text[i] - '0';
    }

    // the same row with free cells on both sides
    void recenter() {
        size_t end = cells.size();
        while (end > start && !cells[end - 1]) end--;
        vector<char> fresh(2 * FREE + end - start);
        copy(cells.begin() + start, cells.begin() + end, fresh.begin() + FREE);
        cells.swap(fresh);
        start = FREE;
    }

    void visit() {
        if (start < 100) recenter();
        cells[start - 1] = cells[start - 2] = 1;
        cells[start - 3] = 0;
        size_t left = start - 3, head = start;
        int state = 0;
        while (head >= left) {
            if (head + 4 >= cells.size()) cells.resize(2 * cells.size());
            int cell = cells[head];
            if (state == 3 && cell) fail("the machine halts");
            cells[head] = WRITE[state][cell];
            head += MOVE[state][cell];
            state = NEXT[state][cell];
        }
        if (state) fail("the head leaves in another state");
        start = left - 3;
        cells[start] = cells[start + 2] = 0;
        cells[start + 1] = 1;
    }

    int take() {
        size_t at = start;
        int pairs = 0;
        for (; !cells[at] && cells[at + 1]; at += 2) pairs++;
        if (cells[at] || pairs % 3 != 2) fail("no token in front");
        start = at + 1;
        return pairs / 3;
    }

    // one wall is sent over the row: `front` of right_end.py
    void send() {
        const char *wall = "0100101010", *left = "0101001010101010";
        if (start < 100) recenter();
        start -= strlen(wall);
        for (size_t i = 0; wall[i]; i++) cells[start + i] = wall[i] - '0';
        visit();
        for (size_t i = 0; left[i]; i++)
            if (cells[start + i] != left[i] - '0') fail("the wall does not go in");
        start += strlen(left);
    }

    // all tokens, if the row has nothing else
    bool tokens(vector<int> &list) const {
        size_t end = cells.size(), at = start;
        while (end > start && !cells[end - 1]) end--;
        list.clear();
        while (at < end) {
            int pairs = 0;
            for (; !cells[at] && cells[at + 1]; at += 2) pairs++;
            if (cells[at++] || pairs % 3 != 2) return false;
            list.push_back(pairs / 3);
        }
        return true;
    }
};

// the tokens seen; an end that never comes to rest only makes tokens 1
vector<int> seen(Row row) {
    vector<int> list, rest;
    row.recenter();
    for (int n = 0; n < 30000 && !row.tokens(rest); n++) {
        row.visit();
        list.push_back(row.take());
    }
    if (!rest.empty()) rest.pop_back();
    list.insert(list.end(), rest.begin(), rest.end());
    list.insert(list.end(), 4, 1);
    return list;
}

bool passes(const vector<int> &list, int walls) {
    for (size_t i = 0; i + 2 < list.size(); i += 2)
        if (!list[i] && !list[i + 1] && list[i + 2] < walls) return false;
    return true;
}

bool marked(const vector<int> &list) {
    const int mark[] = {0, 0, 0, 1};
    return search(list.begin(), list.end(), mark, mark + 4) != list.end();
}

void step(Row &row, int walls) {
    row.visit();
    row.take();
    while (walls--) row.send();
    row.visit();
    row.visit();
}

void run(long steps, long every) {
    int number;
    string text;
    cin >> number >> text;
    Row row(text);
    long groups = 0, looked = 0, held = 0, marks = 0;
    printf("numbers");
    for (long i = 0; i < steps; i++) {
        if (i < 200) printf(" %d", number);
        row.visit();
        int token = row.take();
        if (!number && !token) {
            row.visit();
            number = row.take();
            continue;
        }
        if (number > 1 && groups++ % every == 0) {
            vector<int> list = seen(row);
            looked++;
            held += !passes(list, number);
            marks += marked(list);
        }
        for (int j = 0; j < number; j++) row.send();
        row.visit();
        row.visit();
        number += token - 1;
    }
    printf("\ngroups %ld looked %ld held %ld marked %ld\n", groups, looked, held, marks);
}

void clean(int group, int walls, int gap) {
    string ones;
    for (int i = 0; i < 450; i++) ones += "01010101010";
    ones += "01010";
    for (int before = 20; before <= 21; before++)
        for (int after = 20; after <= 21; after++) {
            Row row(ones);
            step(row, 1);
            for (int i = 1; i < before; i++) step(row, 0);
            step(row, group);
            for (int i = 1; i < after; i++) step(row, 0);
            int last = 0;
            for (int i = 1; i <= walls; i++) {
                Row ahead = row;
                ahead.visit();
                ahead.take();
                if (!passes(seen(ahead), 1)) last = i;
                step(row, 1);
                for (int k = 1; k < gap; k++) step(row, 0);
            }
            printf("%d %d %d %d\n", group, before, after, last);
        }
}

int main(int count, char **words) {
    if (count == 4 && !strcmp(words[1], "run")) run(atol(words[2]), atol(words[3]));
    else if (count == 5 && !strcmp(words[1], "clean")) clean(atoi(words[2]), atoi(words[3]), atoi(words[4]));
    else fail("together run STEPS EVERY | together clean GROUP WALLS GAP");
}
