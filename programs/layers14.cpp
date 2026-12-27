// SPDX-License-Identifier: Apache-2.0
// No tournament on 14 vertices has Slater index 32: exhaustive search by adding one vertex at a time.
//
// This method is slower than halves.cpp (minutes instead of a tenth of a second).  It is here because it is a different
// reduction and shares no code with halves.cpp.  Proof and results: docs/layers14.md.
//
// Build:  g++ -O3 -march=native -std=c++17 -pthread programs/layers14.cpp -o layers14
// Run:    ./layers14 THREADS              the 14-vertex question   (thresholds 12 16 21 26 32)
//         ./layers14 THREADS 14 18 23     solved test case: re-proves I(12) <= 22
//         ./layers14 THREADS -o DIR       also writes S10, ..., S13 to DIR/S10.bin, ..., DIR/S13.bin (190 MB in all),
//                                         sorted, as 16-byte little-endian numbers
//
// Notation.  out[v] = bit mask of the vertices that v beats.  For an ordering, an arc is backward if it goes from
// a later to an earlier vertex.  The Slater index i(T) is the least number of backward arcs over all orderings.
//
// Reduction.  A 14-vertex tournament with index >= 32 contains nested sub-tournaments on 13, 12, 11, 10 vertices with
// index >= 26, 21, 16, 12.  So it is found by the following search:
//   S10 = all 10-vertex tournaments with index >= 12 (made from all 191536 tournaments on 9 vertices),
//   S11, S12, S13 = all one-vertex extensions of the previous set with index >= 16, 21, 26,
//   S14 = all one-vertex extensions of S13 with index >= 32.
// All sets are kept up to isomorphism.  If S14 is empty, I(14) <= 31.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
typedef unsigned __int128 Code;  // upper triangle of the adjacency matrix, row by row, first pair = top bit

static int popcount(u32 x) { return __builtin_popcount(x); }
static int lowest(u32 x) { return __builtin_ctz(x); }

// ---------------------------------------------------------------------------------------------------------------
// Encoding, extension by one vertex, regularity
// ---------------------------------------------------------------------------------------------------------------
static Code encode(int n, const u16* out, const u8* order) {
  Code c = 0;
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++) c = c << 1 | ((out[order[i]] >> order[j]) & 1);
  return c;
}
static void decode(int n, Code c, u16* out) {
  for (int i = 0; i < n; i++) out[i] = 0;
  int bit = n * (n - 1) / 2;
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++) {
      bit--;
      if ((c >> bit) & 1) out[i] |= 1u << j;
      else out[j] |= 1u << i;
    }
}
// Add vertex m; I = set of the old vertices that beat it.
static void extend(int m, const u16* out, u32 I, u16* res) {
  for (int v = 0; v < m; v++) res[v] = out[v] | (((I >> v) & 1) << m);
  res[m] = ((1u << m) - 1) & ~I;
}
static bool is_regular(int n, const u16* out) {
  for (int v = 0; v < n; v++)
    if (2 * popcount(out[v]) != n - 1) return false;
  return true;
}

// ---------------------------------------------------------------------------------------------------------------
// Slater index of ONE tournament (textbook dynamic programme over vertex subsets).  Used for tests only.
// ---------------------------------------------------------------------------------------------------------------
static int slater_index(int n, const u16* out) {
  std::vector<u8> f(1u << n, 0);
  for (u32 A = 1; A < (1u << n); A++) {
    int best = 255;
    for (u32 t = A; t; t &= t - 1) {  // v = last vertex of A: all its wins inside A are backward
      int v = lowest(t);
      best = std::min(best, f[A ^ (1u << v)] + popcount(out[v] & A));
    }
    f[A] = best;
  }
  return f[(1u << n) - 1];
}

// ---------------------------------------------------------------------------------------------------------------
// Slater index of ALL 2^m one-vertex extensions of a tournament B on m vertices (6 <= m <= 14).
// Result: D[I] = i(B + x), where I is the set of vertices that beat x.
//
// In an ordering of B + x let A be the set of vertices before x.  The backward arcs are: those inside A, those inside
// V-A, the arcs from V-A to A, the vertices of A beaten by x (|A - I|) and the vertices of V-A that beat x (|I - A|).
// So  i(B + x) = min over A of  h[A] + |A xor I|,   h[A] = f[A] + f[V-A] + e(V-A, A),
// with f[A] = Slater index of B restricted to A, and
//      e(V-A, A) = (sum of the in-degrees in B of the vertices of A) - C(|A|, 2),
// because the arcs into A that do not come from V-A are the C(|A|,2) arcs inside A.
// The minimum over A is taken one coordinate at a time: D[I] <- min(D[I], D[I xor {v}] + 1) for v = 0..m-1.
// All values are at most 13*7+13 < 200, so 8-bit numbers suffice (200 stands for "not yet known").
// ---------------------------------------------------------------------------------------------------------------
struct Extender {
  u8 f[1 << 14], D[1 << 14];
  u8 wins[64][64];  // wins[M][L] = |M & L| for 6-bit masks
  Extender() {
    for (int M = 0; M < 64; M++)
      for (int L = 0; L < 64; L++) wins[M][L] = popcount(M & L);
  }
  void run(int m, const u16* out) {
    // Subset DP for f, in blocks: A = 64 * H + L, so L = the part of A inside vertices 0..5.
    const u32 blocks = 1u << (m - 6), full = (1u << m) - 1;
    for (u32 H = 0; H < blocks; H++) {
      u8* cur = f + 64 * H;
      for (int L = 0; L < 64; L++) cur[L] = 200;
      if (H == 0) cur[0] = 0;
      for (u32 t = H; t; t &= t - 1) {  // last vertex v = k + 6 of A lies in the high part
        int k = lowest(t), v = k + 6, c = popcount((out[v] >> 6) & H);
        const u8 *prev = f + 64 * (H ^ (1u << k)), *w = wins[out[v] & 63];
        for (int L = 0; L < 64; L++) {
          u8 x = prev[L] + w[L] + c;
          cur[L] = x < cur[L] ? x : cur[L];
        }
      }
      int c[6];
      for (int v = 0; v < 6; v++) c[v] = popcount((out[v] >> 6) & H);
      for (int L = 1; L < 64; L++)  // last vertex v of A lies in the low part; L - {v} < L is already final
        for (u32 t = L; t; t &= t - 1) {
          int v = lowest(t), x = cur[L ^ (1 << v)] + wins[out[v] & 63][L] + c[v];
          if (x < cur[L]) cur[L] = x;
        }
    }
    // h[A]
    u16 indeg[1 << 14];
    indeg[0] = 0;
    for (u32 A = 1; A <= full; A++) indeg[A] = indeg[A & (A - 1)] + (m - 1 - popcount(out[lowest(A)]));
    for (u32 A = 0; A <= full; A++) {
      int s = popcount(A);
      D[A] = f[A] + f[full ^ A] + indeg[A] - s * (s - 1) / 2;
    }
    // minimum over A, one coordinate at a time
    for (int v = 0; v < m; v++) {
      const u32 step = 1u << v;
      for (u32 base = 0; base <= full; base += 2 * step) {
        u8 *p = D + base, *q = p + step;
        for (u32 j = 0; j < step; j++) {
          u8 a = p[j], b = q[j], a1 = a + 1, b1 = b + 1;
          p[j] = a < b1 ? a : b1;
          q[j] = b < a1 ? b : a1;
        }
      }
    }
  }
};

// ---------------------------------------------------------------------------------------------------------------
// Canonical form.  Ordered partitions are refined by out-degrees into cells; while a cell has several vertices, each
// vertex of the first smallest such cell is put in front in turn.  Every complete run gives an ordering of the
// vertices; the canonical code is the smallest code among them.
// The code is always the code of a relabelled copy of the input, so two non-isomorphic tournaments can never get the
// same code: a mistake here could create duplicates but could not lose a tournament.
// ---------------------------------------------------------------------------------------------------------------
struct Canon {
  int n;
  const u16* out;
  Code best;
  bool have;
  int refine(u16* cell, int k) const {
    for (int w = 0; w < k && k < n;) {
      const u16 W = cell[w];
      u16 next[17];
      int m = 0;
      for (int i = 0; i < k; i++) {
        if (!(cell[i] & (cell[i] - 1))) {
          next[m++] = cell[i];
          continue;
        }
        u16 bucket[17] = {0};
        for (u32 t = cell[i]; t; t &= t - 1) bucket[popcount(out[lowest(t)] & W)] |= t & -t;
        for (int d = 0; d <= n; d++)
          if (bucket[d]) next[m++] = bucket[d];
      }
      if (m > k) {  // something was split: start again with the first cell
        k = m;
        memcpy(cell, next, sizeof(u16) * k);
        w = 0;
      } else w++;
    }
    return k;
  }
  void search(u16* cell, int k) {
    k = refine(cell, k);
    if (k == n) {
      u8 order[16];
      for (int i = 0; i < n; i++) order[i] = lowest(cell[i]);
      Code c = encode(n, out, order);
      if (!have || c < best) best = c, have = true;
      return;
    }
    int target = -1;
    for (int i = 0; i < k; i++)
      if (popcount(cell[i]) > 1 && (target < 0 || popcount(cell[i]) < popcount(cell[target]))) target = i;
    for (u32 t = cell[target]; t; t &= t - 1) {
      u16 c[17], v = t & -t;
      memcpy(c, cell, sizeof(u16) * target);
      c[target] = v;
      c[target + 1] = cell[target] & ~v;
      memcpy(c + target + 2, cell + target + 1, sizeof(u16) * (k - target - 1));
      search(c, k + 1);
    }
  }
  Code run(int n_, const u16* out_) {
    n = n_, out = out_, have = false;
    u16 cell[17] = {(u16)((1u << n) - 1)};
    search(cell, 1);
    return best;
  }
};

// ---------------------------------------------------------------------------------------------------------------
// Set of codes: 1024 hash tables, each with its own lock.  Codes are stored + 1, so 0 means "empty slot".
// ---------------------------------------------------------------------------------------------------------------
static const int SHARDS = 1024;
static u64 hash(Code k) {
  u64 a = (u64)k ^ (u64)(k >> 64) * 0x9E3779B97F4A7C15ull;
  a = (a ^ a >> 32) * 0xD6E8FEB86659FD93ull;
  a = (a ^ a >> 32) * 0xD6E8FEB86659FD93ull;
  return a ^ a >> 32;
}
struct Table {
  std::mutex lock;
  std::vector<Code> slot = std::vector<Code>(64, 0);
  size_t used = 0;
  bool put(Code k) {
    size_t mask = slot.size() - 1, i = (hash(k) >> 10) & mask;
    while (slot[i] && slot[i] != k) i = (i + 1) & mask;
    if (slot[i]) return false;
    slot[i] = k;
    return true;
  }
  void insert(Code k) {
    if (10 * used >= 7 * slot.size()) {
      std::vector<Code> old(2 * slot.size(), 0);
      old.swap(slot);
      for (Code c : old)
        if (c) put(c);
    }
    used += put(k);
  }
};
struct CodeSet {
  std::vector<Table> table = std::vector<Table>(SHARDS);
  void add(int s, std::vector<Code>& buffer) {
    std::lock_guard<std::mutex> g(table[s].lock);
    for (Code k : buffer) table[s].insert(k);
    buffer.clear();
  }
  std::vector<Code> take() {
    std::vector<Code> all;
    for (Table& t : table) {
      for (Code k : t.slot)
        if (k) all.push_back(k - 1);
      std::vector<Code>().swap(t.slot);
    }
    return all;
  }
};

// ---------------------------------------------------------------------------------------------------------------
// One level of the search
// ---------------------------------------------------------------------------------------------------------------
struct Count {
  u64 extensions = 0, labelled = 0, top[64] = {0};                    // top[k]: bases whose best extension has index k
  u64 regular[64] = {0}, other[64] = {0};                             // surviving classes by index
};
static std::vector<Code> next_level(const std::vector<Code>& bases, int m, int threshold, int threads, Count& total) {
  CodeSet set;
  std::atomic<size_t> next(0);
  std::mutex lock;
  std::vector<std::thread> pool;
  for (int t = 0; t < threads; t++)
    pool.emplace_back([&] {
      Extender* E = new Extender;
      Canon canon;
      Count my;
      std::vector<std::vector<Code>> buffer(SHARDS);
      for (size_t from; (from = next.fetch_add(64)) < bases.size();)
        for (size_t b = from; b < std::min(bases.size(), from + 64); b++) {
          u16 out[16], ext[16];
          decode(m, bases[b], out);
          E->run(m, out);
          my.extensions += 1u << m;
          int top = 0;
          for (u32 I = 0; I < (1u << m); I++) top = std::max<int>(top, E->D[I]);
          my.top[top]++;
          if (top < threshold) continue;
          for (u32 I = 0; I < (1u << m); I++)
            if (E->D[I] >= threshold) {
              my.labelled++;
              extend(m, out, I, ext);
              Code k = canon.run(m + 1, ext) + 1;
              int s = hash(k) % SHARDS;
              buffer[s].push_back(k);
              if (buffer[s].size() == 256) set.add(s, buffer[s]);
            }
        }
      for (int s = 0; s < SHARDS; s++) set.add(s, buffer[s]);
      std::lock_guard<std::mutex> g(lock);
      total.extensions += my.extensions, total.labelled += my.labelled;
      for (int i = 0; i < 64; i++) total.top[i] += my.top[i];
      delete E;
    });
  for (auto& t : pool) t.join();
  return set.take();
}
// Recompute the index of every member with the textbook programme and count classes by index.
static void count_classes(const std::vector<Code>& set, int n, int threads, Count& total) {
  std::atomic<size_t> next(0);
  std::mutex lock;
  std::vector<std::thread> pool;
  for (int t = 0; t < threads; t++)
    pool.emplace_back([&] {
      Count my;
      for (size_t from; (from = next.fetch_add(256)) < set.size();)
        for (size_t b = from; b < std::min(set.size(), from + 256); b++) {
          u16 out[16];
          decode(n, set[b], out);
          (is_regular(n, out) ? my.regular : my.other)[slater_index(n, out)]++;
        }
      std::lock_guard<std::mutex> g(lock);
      for (int i = 0; i < 64; i++) total.regular[i] += my.regular[i], total.other[i] += my.other[i];
    });
  for (auto& t : pool) t.join();
}
// The largest possible loss of index in the step from n to n-1 vertices of the reduction: min(d+, d-) <= (n-2)/2 for
// every vertex if n is even; min(d+, d-) <= (n-3)/2 for a suitable vertex if n is odd and T is not regular.
static int loss(int n) { return n % 2 ? (n - 3) / 2 : (n - 2) / 2; }

static int number(const char* text, int low, int high) {
  char* end;
  const long x = strtol(text, &end, 10);
  if (end == text || *end || x < low || x > high) {
    puts("usage: ./layers14 THREADS [-o DIR] [thresholds for 10, 11, 12, ... vertices, at most six]");
    exit(2);
  }
  return x;
}
static void print(const char* title, const u64* c) {
  printf("    %-46s", title);
  for (int i = 0; i < 64; i++)
    if (c[i]) printf(" %d:%lu", i, c[i]);
  puts("");
}

int main(int argc, char** argv) {
  setvbuf(stdout, 0, _IONBF, 0);
  auto start = std::chrono::steady_clock::now();
  auto seconds = [&] { return std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count(); };
  const int threads = argc > 1 ? number(argv[1], 1, 1024) : 4;
  std::vector<int> thresholds = {12, 16, 21, 26, 32};
  std::string directory;
  int first = 2;
  if (argc > 3 && !strcmp(argv[2], "-o")) directory = argv[3], first = 4;
  if (argc > first) {
    thresholds.clear();
    for (int i = first; i < argc; i++) thresholds.push_back(number(argv[i], 0, i < first + 6 ? 60 : -1));
  }
  const int last = 9 + thresholds.size(), goal = thresholds.back();
  bool complete = true;  // do the thresholds satisfy the conditions of the reduction?
  for (int n = 11; n <= last; n++) complete = complete && thresholds[n - 11] <= thresholds[n - 10] - loss(n);

  // All tournaments with up to 9 vertices; the counts must agree with OEIS A000568.
  const size_t known[] = {1, 1, 1, 2, 4, 12, 56, 456, 6880, 191536};
  std::vector<Code> set = {0};
  Canon canon;
  for (int n = 2; n <= 9; n++) {
    std::vector<Code> bigger;
    for (Code c : set)
      for (u32 I = 0; I < (1u << (n - 1)); I++) {
        u16 out[16], ext[16];
        decode(n - 1, c, out);
        extend(n - 1, out, I, ext);
        bigger.push_back(canon.run(n, ext));
      }
    std::sort(bigger.begin(), bigger.end());
    bigger.erase(std::unique(bigger.begin(), bigger.end()), bigger.end());
    set.swap(bigger);
    int top = 0;
    size_t attained = 0;
    for (Code c : set) {
      u16 out[16];
      decode(n, c, out);
      int x = slater_index(n, out);
      if (x > top) top = x, attained = 0;
      attained += x == top;
    }
    printf("n = %d: %zu tournaments, largest index %d (attained by %zu)\n", n, set.size(), top, attained);
    if (set.size() != known[n]) return puts("wrong number of tournaments"), 1;
  }

  for (size_t l = 0; l < thresholds.size(); l++) {
    const int n = 10 + l;
    Count c;
    std::vector<Code> bigger = next_level(set, n - 1, thresholds[l], threads, c);
    if (c.extensions != (u64)set.size() << (n - 1)) return puts("ERROR: not all extensions were tested"), 1;
    count_classes(bigger, n, threads, c);
    printf("n = %d: %zu bases, %lu extensions tested, %lu have index >= %d, forming %zu classes   [%.0f s]\n", n,
           set.size(), c.extensions, c.labelled, thresholds[l], bigger.size(), seconds());
    print("bases by largest index of an extension:", c.top);
    print("surviving classes, not regular, by index:", c.other);
    if (n % 2) print("surviving classes, regular, by index:", c.regular);
    set.swap(bigger);
    if (!directory.empty() && !set.empty()) {
      std::sort(set.begin(), set.end());
      const std::string name = directory + "/S" + std::to_string(n) + ".bin";
      FILE* file = fopen(name.c_str(), "wb");
      if (!file || fwrite(set.data(), sizeof(Code), set.size(), file) != set.size() || fclose(file))
        return printf("cannot write %s\n", name.c_str()), 1;
    }
    if (set.empty()) break;
  }
  if (!complete)
    puts("NOTE: these thresholds violate the conditions of the reduction, so tournaments may have been missed.");
  if (set.empty()) {
    // for odd orders the reduction covers only the tournaments that are not regular
    const char* kind = last % 2 ? "non-regular " : "";
    if (complete) printf("RESULT: no %stournament on %d vertices has Slater index >= %d.\n", kind, last, goal);
    else puts("RESULT: nothing found, and nothing proved.");
    return 0;
  }
  printf("RESULT: found %zu tournaments on %d vertices with Slater index >= %d", set.size(), last, goal);
  if (complete) printf(last % 2 ? "; there are no other non-regular ones" : "; there are no others");
  puts(":");
  for (size_t b = 0; b < std::min<size_t>(set.size(), 20); b++) {
    u16 out[16];
    decode(last, set[b], out);
    printf("index %d\n", slater_index(last, out));
    for (int i = 0; i < last; i++, puts(""))
      for (int j = 0; j < last; j++) putchar('0' + ((out[i] >> j) & 1));
  }
}
