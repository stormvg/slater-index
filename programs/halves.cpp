// SPDX-License-Identifier: Apache-2.0
// The largest Slater index of a tournament with an even number of vertices: exhaustive search over pairs of halves.
//
//   Build:   g++ -O3 -march=native -Wno-psabi -std=c++17 -pthread halves.cpp -o halves        (or clang++)
//   Usage:   halves search N T [THREADS] [LOG]    all tournaments on N = 2q vertices (6 <= N <= 18) with index >= T
//            halves extend FILE T [THREADS]       all extensions by one vertex with index >= T of the tournaments in FILE
//            halves index FILE                    the Slater index of every tournament in FILE
//            halves bounds [THREADS]              upper bounds for 20 to 31 vertices
//            halves test [THREADS]                self-test, a few seconds
//
// Results are written to standard output, one tournament per line and up to isomorphism: the upper triangle of the
// adjacency matrix, row by row, 1 if the first vertex beats the second (the format of nauty's gentourng).  Counts and
// progress go to standard error.  With LOG, every finished block of work is recorded there, and the same command
// continues an interrupted run.
//
// THE METHOD.  For a ranking of the vertices, an arc is backward if the vertex further down beats the one further up.
// The Slater index i(T) is the least number of backward arcs.  Let n = 2q and h = q - 1, and call a vertex low if at
// most h vertices beat it.  T or its reverse has q low vertices; let P be q of them and Q the other q vertices.  For
// U in P, |P - U| = k, rank P - U first (in the best order) and then Q + U (in the best order).  The arcs from Q + U
// to P - U are backward; there are at most h k - k(k-1)/2 of them.  Hence
//      i(T) <= i(Q + U) + i(P - U) + h k - k(k-1)/2,
// and i(T) >= t requires
//      i(Q + U) >= tau(U) := t - i(P - U) - h k + k(k-1)/2       for every subset U of P.                       (*)
// The program runs through all pairs of isomorphism types of P and Q that satisfy (*) for the empty set U, and places
// the vertices of P one after the other: a row of p is the set of the vertices of Q that beat p.  After every step it
// checks (*) for the set U of the placed vertices together with each single vertex that is still to be placed.

#include <algorithm>
#include <atomic>
#include <cctype>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <memory>
#include <mutex>
#include <random>
#include <set>
#include <string>
#include <thread>
#include <utility>
#include <vector>

typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;

static const int MAXN = 22;                  // largest number of vertices of a tournament
static int popcount(u32 x) { return __builtin_popcount(x); }
static int lowest(u32 x) { return __builtin_ctz(x); }

// ---------------------------------------------------------------------------------------------------------------------
// Tournaments
// ---------------------------------------------------------------------------------------------------------------------
struct Tournament {
  int n = 0;
  u32 in[MAXN];                              // in[x] = the set of the vertices that beat x
  bool beats(int x, int y) const { return in[y] >> x & 1; }
  void add(u32 row) {                        // a new vertex that is beaten by the vertices in row
    for (int x = 0; x < n; x++) in[x] = (in[x] & ((1u << n) - 1)) | (~row >> x & 1) << n;
    in[n++] = row;
  }
  Tournament reversed() const {
    Tournament r;
    r.n = n;
    for (int x = 0; x < n; x++) r.in[x] = ((1u << n) - 1) & ~in[x] & ~(1u << x);
    return r;
  }
  std::string text(const int* order = nullptr) const {
    std::string s;
    for (int i = 0; i < n; i++)
      for (int j = i + 1; j < n; j++) s += beats(order ? order[i] : i, order ? order[j] : j) ? '1' : '0';
    return s;
  }
  static bool parse(const std::string& s, Tournament& T) {
    int n = 1;
    while (n * (n - 1) / 2 < (int)s.size()) n++;
    if (n * (n - 1) / 2 != (int)s.size() || n > MAXN || s.find_first_not_of("01") != std::string::npos) return false;
    T.n = n;
    for (int x = 0; x < n; x++) T.in[x] = 0;
    size_t k = 0;
    for (int i = 0; i < n; i++)
      for (int j = i + 1; j < n; j++)
        if (s[k++] == '1') T.in[j] |= 1u << i;
        else T.in[i] |= 1u << j;
    return true;
  }
};

// Subset recursion, straight from the definition: f[S] = index of the subtournament on S; the first vertex y of a
// ranking of S contributes one backward arc for every vertex of S that beats it.
static std::vector<u8> index_table(const Tournament& T) {
  std::vector<u8> f(1u << T.n, 0);
  for (u32 S = 1; S < f.size(); S++) {
    int best = 255;
    for (u32 r = S; r; r &= r - 1) {
      int y = lowest(r);
      best = std::min(best, f[S ^ 1u << y] + popcount(T.in[y] & S));
    }
    f[S] = best;
  }
  return f;
}
static int slater_index(const Tournament& T) { return index_table(T).back(); }

// ---------------------------------------------------------------------------------------------------------------------
// Isomorphism types.  The canonical form is the smallest text of T over the vertex orders that arise by repeated
// refinement of ordered partitions and by putting single vertices in front.  It is always the text of a relabelled
// copy of T, so different types can never get the same form: an error here could lead to repetitions but not to losses.
// ---------------------------------------------------------------------------------------------------------------------
class Canonical {
  const Tournament& T;
  std::string best;
  typedef std::vector<u32> Cells;            // ordered partition of the vertices
  void refine(Cells& c) const {
    for (size_t w = 0; w < c.size() && (int)c.size() < T.n;) {
      const u32 W = c[w];
      Cells next;
      for (u32 cell : c) {
        u32 part[MAXN + 1] = {0};
        for (u32 r = cell; r; r &= r - 1) part[popcount(T.in[lowest(r)] & W)] |= r & -r;
        for (u32 p : part)
          if (p) next.push_back(p);
      }
      if (next.size() > c.size()) c = next, w = 0;
      else w++;
    }
  }
  void search(Cells c) {
    refine(c);
    if ((int)c.size() == T.n) {
      int order[MAXN];
      for (int i = 0; i < T.n; i++) order[i] = lowest(c[i]);
      std::string s = T.text(order);
      if (best.empty() || s < best) best = s;
      return;
    }
    size_t k = c.size();                     // first smallest cell with more than one vertex
    for (size_t i = 0; i < c.size(); i++)
      if (popcount(c[i]) > 1 && (k == c.size() || popcount(c[i]) < popcount(c[k]))) k = i;
    for (u32 r = c[k]; r; r &= r - 1) {
      Cells d = c;
      d[k] &= ~(r & -r);
      d.insert(d.begin() + k, r & -r);
      search(d);
    }
  }
 public:
  explicit Canonical(const Tournament& T_) : T(T_) {}
  std::string form() {
    if (T.n > 1) search(Cells{(1u << T.n) - 1});
    return best;
  }
};
static std::string canonical(const Tournament& T) { return Canonical(T).form(); }

// All isomorphism types with q vertices: every type arises from one with q - 1 vertices by adding a vertex.
static std::vector<Tournament> all_types(int q) {
  std::vector<Tournament> types(1);
  types[0].add(0);
  for (int m = 1; m < q; m++) {
    std::set<std::string> forms;
    for (const Tournament& T : types)
      for (u32 row = 0; row < 1u << m; row++) {
        Tournament E = T;
        E.add(row);
        forms.insert(canonical(E));
      }
    types.clear();
    for (const std::string& s : forms) {
      Tournament E;
      Tournament::parse(s, E);
      types.push_back(E);
    }
  }
  return types;
}

// ---------------------------------------------------------------------------------------------------------------------
// Tables of bytes, indexed by vertex sets.
//
//   f[S] = index of the subtournament on S.
//   D[J] = index of T + x, where x is a further vertex that is beaten exactly by the vertices in J.
//
// In a ranking of T + x let A be the set of the vertices above x.  The best ranking with this A has
//      f[A] + f[V - A] + (arcs from V - A to A) + |A xor J|
// backward arcs, because x adds one for every vertex of A that it beats and one for every vertex outside A that beats
// it.  The arcs into A number (sum of the in-degrees of the vertices in A), and |A|(|A|-1)/2 of them start in A.  So D
// is the minimum over A of a known table h[A] plus the distance |A xor J|, and this minimum can be taken one
// coordinate after the other: D[J] <- min(D[J], D[J xor {v}] + 1).  Every value that occurs counts backward arcs of a
// ranking of at most 22 vertices, so it is at most 231 and fits into a byte.
//
// The vertices 0, ..., 5 are the position of a byte inside a vector of 64 bytes, the others the number of the vector.
// The vectors are a language extension of GCC (version 11 or later) and Clang; they are translated for whatever
// processor there is.
// ---------------------------------------------------------------------------------------------------------------------
typedef u8 V __attribute__((vector_size(64)));
static V least(V a, V b) { return a < b ? a : b; }
static bool same(const V& a, const V& b) { return !memcmp(&a, &b, sizeof(V)); }
template <int X, int... L> static V moved(V v, std::integer_sequence<int, L...>) {
#ifdef __clang__
  return __builtin_shufflevector(v, v, (L ^ X)...);
#else
  return __builtin_shuffle(v, V{(L ^ X)...});
#endif
}
template <int X> static V moved(V v) { return moved<X>(v, std::make_integer_sequence<int, 64>()); }  // byte L <- L xor X

template <int MOST> struct alignas(64) Tables {   // for tournaments with at most MOST vertices
  V common[64];                              // common[M]: byte L = |L and M|
  V outside[6];                              // outside[v]: byte L = 255 if v is not in L, else 0
  V pairs[MOST - 5];                         // pairs[k]: byte L = s(s-1)/2 with s = k + |L|
  alignas(64) u8 f[1u << MOST];

  Tables() {
    for (int L = 0; L < 64; L++) {
      for (int M = 0; M < 64; M++) common[M][L] = popcount(L & M);
      for (int v = 0; v < 6; v++) outside[v][L] = L >> v & 1 ? 0 : 255;
      for (int k = 0; k <= MOST - 6; k++) pairs[k][L] = (k + popcount(L)) * (k + popcount(L) - 1) / 2;
    }
  }

  // Straight versions, used for fewer than six vertices and in the self-test.
  void place_plain(const Tournament& T, int m) {
    for (u32 S = 1u << m; S < 2u << m; S++) {
      int best = 255;
      for (u32 r = S; r; r &= r - 1) {
        int y = lowest(r);
        best = std::min(best, f[S ^ 1u << y] + popcount(T.in[y] & S));
      }
      f[S] = best;
    }
  }
  void insert_plain(const Tournament& T, int m, u8* D) const {
    const u32 full = (1u << m) - 1;
    for (u32 J = 0; J <= full; J++) {
      int best = 255;
      for (u32 A = 0; A <= full; A++) {
        int arcs = 0;                        // from V - A to A
        for (u32 r = A; r; r &= r - 1) arcs += popcount(T.in[lowest(r)] & full & ~A);
        best = std::min(best, f[A] + f[full ^ A] + arcs + popcount(A ^ J));
      }
      D[J] = best;
    }
  }

  // f for the sets that contain vertex m; f is known for the sets of vertices below m.
  void place(const Tournament& T, int m) {
    if (m < 6) return place_plain(T, m);
    const u32 blocks = 1u << (m - 6);
    const V* old = (const V*)f;
    V* now = (V*)(f + (1u << m));
    for (u32 H = 0; H < blocks; H++) {       // the set is H (vertices 6, ..., m-1), byte L (vertices 0, ..., 5) and m
      const u32 all = H | blocks;
      V X = old[H] + common[T.in[m] & 63] + (u8)popcount(T.in[m] >> 6 & H);                              // m first
      for (u32 r = H; r; r &= r - 1) {                                                              // y in H first
        const u32 y = lowest(r), in = T.in[6 + y];
        X = least(X, now[H ^ 1u << y] + common[in & 63] + (u8)popcount(in >> 6 & all));
      }
      V cost[6];
      for (int v = 0; v < 6; v++) cost[v] = common[T.in[v] & 63] + (u8)popcount(T.in[v] >> 6 & all);
      for (V before = ~X; !same(before, X);) {                               // v < 6 first, until nothing changes
        before = X;
        X = least(X, (moved<1>(X) + cost[0]) | outside[0]);
        X = least(X, (moved<2>(X) + cost[1]) | outside[1]);
        X = least(X, (moved<4>(X) + cost[2]) | outside[2]);
        X = least(X, (moved<8>(X) + cost[3]) | outside[3]);
        X = least(X, (moved<16>(X) + cost[4]) | outside[4]);
        X = least(X, (moved<32>(X) + cost[5]) | outside[5]);
      }
      now[H] = X;
    }
  }

  // D for the first m vertices of T; f must be known for all their subsets.
  void insert(const Tournament& T, int m, u8* D8) const {
    if (m < 6) return insert_plain(T, m, D8);
    const u32 blocks = 1u << (m - 6), full = (1u << m) - 1;
    const V* F = (const V*)f;
    V* D = (V*)D8;
    V low = {};                              // byte L = sum of the in-degrees of the vertices in L
    for (int v = 0; v < 6; v++) low += (u8)popcount(T.in[v] & full) & ~outside[v];
    u8 high[1u << (MOST - 6)];
    high[0] = 0;
    for (u32 H = 1; H < blocks; H++) high[H] = high[H & (H - 1)] + popcount(T.in[6 + lowest(H)] & full);
    for (u32 H = 0; H < blocks; H++) {
      V X = F[H] + moved<63>(F[blocks - 1 - H]) + low + high[H] - pairs[popcount(H)];
      X = least(X, moved<1>(X) + 1);
      X = least(X, moved<2>(X) + 1);
      X = least(X, moved<4>(X) + 1);
      X = least(X, moved<8>(X) + 1);
      X = least(X, moved<16>(X) + 1);
      X = least(X, moved<32>(X) + 1);
      D[H] = X;
    }
    for (u32 b = 1; b < blocks; b <<= 1)
      for (u32 H = 0; H < blocks; H++)
        if (!(H & b)) {
          const V x = D[H], y = D[H | b];
          D[H] = least(x, y + 1);
          D[H | b] = least(y, x + 1);
        }
  }
};

// ---------------------------------------------------------------------------------------------------------------------
// The search
// ---------------------------------------------------------------------------------------------------------------------
struct Half {
  Tournament T;
  std::vector<u8> f;                         // index of every subtournament
  int index;
};

static Half half_of(const Tournament& T) {
  std::vector<u8> f = index_table(T);
  const int index = f.back();
  return {T, std::move(f), index};
}

struct Counts {
  static const int SIZE = MAXN / 2 + 1;
  u64 pairs = 0, found = 0, largest = 0;     // largest: most partial tournaments for one pair
  u64 placed[SIZE] = {0};                    // placed[k]: partial tournaments with k vertices of P
  u64 total() const {
    u64 s = 0;
    for (u64 x : placed) s += x;
    return s;
  }
  void operator+=(const Counts& c) {
    pairs += c.pairs, found += c.found, largest = std::max(largest, c.largest);
    for (int k = 0; k < SIZE; k++) placed[k] += c.placed[k];
  }
};

template <int MAXQ> class alignas(64) Search {   // for halves with at most MAXQ vertices
  static const u32 ROWS = 1u << MAXQ;
  alignas(64) u8 cand[MAXQ + 1][MAXQ][ROWS];  // cand[d][p][row] = 255 if p may have this row after d steps, else 0
  alignas(64) u8 few[MAXQ + 1][ROWS];         // few[k][row] = 255 if |row| <= k
  alignas(64) u8 first_f[ROWS][ROWS], first_D[ROWS][2 * ROWS];  // tables for Q and one more vertex, by its row
  alignas(64) u8 D[1u << (2 * MAXQ - 1)];
  bool known[ROWS];                           // is the entry of first_f and first_D filled?
  int number[MAXQ + 1][MAXQ];                 // number of candidates
  int order[MAXQ];                            // the vertices of P in the order in which they are placed
  Tables<2 * MAXQ - 1> table;
  Tournament T;                               // Q and the vertices of P placed so far
  const int q, h, t;
  const Half* P = nullptr;

  int tau(u32 U) const {
    const u32 rest = ((1u << q) - 1) & ~U;
    const int k = popcount(rest);
    return std::max(0, t - P->f[rest] - h * k + k * (k - 1) / 2);
  }
  // keep the candidates whose byte in the table reaches the bound; returns their number
  int keep(const u8* old, const u8* bytes, int bound, u8* now) const {
    u32 sum = 0;
    for (u32 row = 0; row < 1u << q; row++) {
      now[row] = bytes[row] >= bound ? old[row] : 0;
      sum += now[row] & 1;
    }
    return sum;
  }
  void place_next(int d, u32 U) {             // U: the set of the d placed vertices of P
    int p = -1;                               // the vertex with the fewest candidates is next
    for (int x = 0; x < q; x++)
      if (!(U >> x & 1) && (p < 0 || number[d][x] < number[d][p])) p = x;
    order[d] = p;
    const u32 U1 = U | 1u << p;
    u32 above = 0;                            // placed vertices of P that beat p
    for (int k = 0; k < d; k++) above |= (u32)P->T.beats(order[k], p) << (q + k);
    for (u32 row = 0; row < 1u << q; row++) {
      if (!cand[d][p][row]) continue;
      count.placed[d + 1]++;
      T.n = q + d;
      T.add(row | above);
      if (d + 1 == q) {                       // complete, and (*) for U = P says that the index is at least t
        count.found++;
        found.push_back(T);
        continue;
      }
      const u8* Dnow = D;
      if (d == 0) {                           // these tables depend on Q and the row only
        if (!known[row]) {
          table.place(T, q);
          memcpy(first_f[row], table.f + (1u << q), 1u << q);
          table.insert(T, q + 1, first_D[row]);
          known[row] = true;
        } else memcpy(table.f + (1u << q), first_f[row], 1u << q);
        Dnow = first_D[row];
      } else {
        table.place(T, q + d);
        table.insert(T, q + d + 1, D);
      }
      bool possible = true;
      for (int x = 0; x < q && possible; x++) {
        if (U1 >> x & 1) continue;
        u32 J = 0;                            // placed vertices of P that beat x
        for (int k = 0; k <= d; k++) J |= (u32)P->T.beats(order[k], x) << (q + k);
        number[d + 1][x] = keep(cand[d][x], Dnow + J, tau(U1 | 1u << x), cand[d + 1][x]);
        possible = number[d + 1][x] > 0;
      }
      if (possible) place_next(d + 1, U1);
    }
  }

 public:
  Counts count;
  std::vector<Tournament> found;

  Search(int q_, int t_) : q(q_), h(q_ - 1), t(t_) {
    for (int k = 0; k <= MAXQ; k++)
      for (u32 row = 0; row < ROWS; row++) few[k][row] = popcount(row) <= k ? 255 : 0;
  }
  // all P from half[0, ..., number_P - 1] with this Q
  void run(const Half& Q, const std::vector<Half>& half, size_t number_P) {
    alignas(64) u8 root[ROWS];
    T = Q.T;
    memcpy(table.f, Q.f.data(), Q.f.size());
    table.insert(T, q, root);
    memset(known, 0, sizeof known);
    for (size_t i = 0; i < number_P; i++) {
      P = &half[i];
      const u64 before = count.total();
      bool possible = Q.index >= tau(0);
      for (int p = 0; p < q && possible; p++) {
        number[0][p] = keep(few[h - popcount(P->T.in[p])], root, tau(1u << p), cand[0][p]);
        possible = number[0][p] > 0;
      }
      if (possible) place_next(0, 0);
      count.pairs++;
      count.largest = std::max(count.largest, count.total() - before);
    }
  }
};

static double seconds() {
  static const auto start = std::chrono::steady_clock::now();
  return std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
}
static void flush(FILE* file, const char* name) {   // a full disk must not go unnoticed
  if (!fflush(file) && !ferror(file)) return;
  perror(name);
  _Exit(1);
}
static void write(const std::set<std::string>& forms) {
  for (const std::string& s : forms) puts(s.c_str());
  flush(stdout, "standard output");
}

static std::set<std::string> search(int n, int t, int threads, const char* logname, bool quiet, Counts& sum) {
  const int q = n / 2;
  std::vector<Half> half;
  for (const Tournament& T : all_types(q)) half.push_back(half_of(T));
  std::stable_sort(half.begin(), half.end(), [](const Half& a, const Half& b) { return a.index > b.index; });
  // (*) for the empty set: i(P) + i(Q) >= t - q(q-1)/2.  So the admissible P for a given Q are the first ones of the list.
  auto partners = [&](const Half& Q) -> size_t {
    return std::partition_point(half.begin(), half.end(),
                                [&](const Half& P) { return P.index + Q.index >= t - q * (q - 1) / 2; }) - half.begin();
  };
  u64 pairs = 0;
  size_t number_Q = 0;
  while (number_Q < half.size() && partners(half[number_Q])) pairs += partners(half[number_Q++]);
  const size_t size = 1 + number_Q / 5000, blocks = (number_Q + size - 1) / size;               // Q per block of work
  if (!quiet)
    fprintf(stderr, "n = %d, index >= %d: %zu types of halves, %zu of them as Q, %llu pairs, %zu blocks\n", n, t,
            half.size(), number_Q, (unsigned long long)pairs, blocks);

  std::vector<char> done(blocks, 0);
  std::set<std::string> forms;
  FILE* log = nullptr;
  size_t finished = 0;
  if (logname) {                             // blocks of an earlier, interrupted run
    const std::string header = "halves search " + std::to_string(n) + " " + std::to_string(t);
    std::ifstream in(logname);
    std::string line;
    const bool fresh = !std::getline(in, line);
    if (!fresh && line != header) {
      fprintf(stderr, "%s does not start with \"%s\": it belongs to another run\n", logname, header.c_str());
      exit(1);
    }
    while (std::getline(in, line)) {
      Counts c;
      size_t block;
      int used = 0;
      unsigned long long a, b, l;
      if (line.empty() || line.back() != '.') continue;                                    // cut off while writing
      if (sscanf(line.c_str(), "block %zu pairs %llu found %llu largest %llu placed%n", &block, &a, &b, &l, &used) == 4 &&
          used && block < blocks && !done[block]) {
        c.pairs = a, c.found = b, c.largest = l;
        const char* p = line.c_str() + used;
        for (int k = 1; k <= q; k++) {
          char* end;
          c.placed[k] = strtoull(p, &end, 10);
          p = end;
        }
        sum += c, done[block] = 1, finished++;
      } else if (line.compare(0, 11, "tournament ") == 0) forms.insert(line.substr(11, line.size() - 12));
    }
    in.close();
    log = fopen(logname, "a");
    if (!log) {
      perror(logname);
      exit(1);
    }
    if (finished < blocks) {
      fprintf(log, "%s\n", fresh ? header.c_str() : "");                                  // the last line may be cut off
      flush(log, logname);
    }
    if (finished && !quiet) fprintf(stderr, "%zu blocks were finished before\n", finished);
  }

  std::atomic<size_t> next(0);
  std::mutex lock;
  std::vector<std::thread> pool;
  double told = seconds();
  for (int k = 0; k < threads; k++)
    pool.emplace_back([&] {
      std::unique_ptr<Search<9>> S(new Search<9>(q, t));
      for (size_t b; (b = next++) < blocks;) {
        if (done[b]) continue;
        S->count = Counts();
        S->found.clear();
        for (size_t i = b * size; i < std::min(number_Q, (b + 1) * size); i++) S->run(half[i], half, partners(half[i]));
        std::set<std::string> mine;
        for (const Tournament& T : S->found) mine.insert(canonical(T)), mine.insert(canonical(T.reversed()));
        std::lock_guard<std::mutex> guard(lock);
        sum += S->count, finished++;
        if (log) {
          for (const std::string& s : mine)
            if (!forms.count(s)) fprintf(log, "tournament %s.\n", s.c_str());
          const Counts& c = S->count;
          fprintf(log, "block %zu pairs %llu found %llu largest %llu placed", b, (unsigned long long)c.pairs,
                  (unsigned long long)c.found, (unsigned long long)c.largest);
          for (int i = 1; i <= q; i++) fprintf(log, " %llu", (unsigned long long)c.placed[i]);
          fprintf(log, ".\n");
          flush(log, logname);
        }
        forms.insert(mine.begin(), mine.end());
        if (!quiet && seconds() - told > 60) {
          told = seconds();
          fprintf(stderr, "%zu of %zu blocks, %.0f s\n", finished, blocks, told);
        }
      }
    });
  for (auto& th : pool) th.join();
  if (log) fclose(log);
  if (sum.pairs != pairs || finished != blocks) {
    fprintf(stderr, "INCOMPLETE: %llu of %llu pairs\n", (unsigned long long)sum.pairs, (unsigned long long)pairs);
    exit(1);
  }
  if (!quiet) {
    fprintf(stderr, "all %llu pairs searched; partial tournaments by number of placed vertices:", (unsigned long long)sum.pairs);
    for (int k = 1; k <= q; k++) fprintf(stderr, " %llu", (unsigned long long)sum.placed[k]);
    fprintf(stderr, "; together %llu, at most %llu for one pair\n", (unsigned long long)sum.total(), (unsigned long long)sum.largest);
    if (sum.found)
      fprintf(stderr, "RESULT: %zu tournaments with %d vertices and index >= %d up to isomorphism (%llu completions).", forms.size(), n, t,
              (unsigned long long)sum.found);
    else fprintf(stderr, "RESULT: no tournament with %d vertices has index >= %d.", n, t);
    fprintf(stderr, "  [%.0f s]\n", seconds());
  }
  return forms;
}

// All extensions by one vertex with index >= t, for tournaments with at most 18 vertices.
static std::set<std::string> extend(const std::vector<Tournament>& bases, int t, int threads) {
  std::set<std::string> forms;
  std::atomic<size_t> next(0);
  std::mutex lock;
  std::vector<std::thread> pool;
  for (int k = 0; k < threads; k++)
    pool.emplace_back([&] {
      std::unique_ptr<Tables<18>> table(new Tables<18>);
      std::unique_ptr<V[]> D(new V[1u << 12]);
      for (size_t i; (i = next++) < bases.size();) {
        const Tournament& T = bases[i];
        table->f[0] = 0;
        for (int m = 0; m < T.n; m++) table->place(T, m);
        table->insert(T, T.n, (u8*)D.get());
        for (u32 J = 0; J < 1u << T.n; J++)
          if (((u8*)D.get())[J] >= t) {
            Tournament E = T;
            E.add(J);
            std::string s = canonical(E);
            std::lock_guard<std::mutex> guard(lock);
            forms.insert(s);
          }
      }
    });
  for (auto& th : pool) th.join();
  return forms;
}

static std::vector<Tournament> read(const char* name) {
  std::ifstream in(name);
  if (!in) {
    perror(name);
    exit(1);
  }
  std::vector<Tournament> list;
  std::string line;
  while (std::getline(in, line)) {
    while (!line.empty() && isspace((unsigned char)line.back())) line.pop_back();
    if (line.empty() || line[0] == '#') continue;
    Tournament T;
    if (!Tournament::parse(line, T)) {
      fprintf(stderr, "%s: not a tournament with at most %d vertices: %s\n", name, MAXN, line.c_str());
      exit(1);
    }
    list.push_back(T);
  }
  if (in.bad()) {
    perror(name);
    exit(1);
  }
  return list;
}

// ---------------------------------------------------------------------------------------------------------------------
// Upper bounds for more vertices
//
// Let T have n vertices, h = floor((n-1)/2) and q = ceil(n/2).  T or its reverse has q vertices that are beaten by at
// most h others; let P be a set of q of them.  Ranking a set X of k vertices of P first gives, as above,
//      i(T) <= i(X) + I(n-k) + h k - k(k-1)/2,
// where I(m) is the largest index of a tournament with m vertices.  Hence i(T) >= t requires
//      i(X) >= need[k] := t - I(n-k) - h k + k(k-1)/2       for every subset X of P, k = |X|.
// If no tournament with q vertices has this property, then I(n) < t.  Any upper bound may be used for I(n-k).
// The tournaments with the property are built vertex by vertex, because their subtournaments have it, too; the new
// vertex is always one that is beaten by as many vertices as any other.
//
// A second step for even n = 2q: suppose that tournaments with q vertices have the property, but none with q + 1.  Then
// exactly q vertices of T are beaten by at most h others, and the same holds for the reversed tournament.  So P and the
// reverse of Q have the property.  If only few pairs are left, they are searched as above.
// ---------------------------------------------------------------------------------------------------------------------
class OneMore {                              // the rows of a new vertex for which T keeps the property
  const Tournament& T;
  const std::vector<int>& need;
  const std::vector<u8> f;                   // index of the subtournaments of T
  std::vector<u8> g;                         // g[X] = index of X together with the new vertex
  void decide(int m, u32 row) {              // the arcs between the new vertex and 0, ..., m-1 are known
    if (m == T.n) {
      int most = 0;                          // largest in-degree of the other vertices
      for (int x = 0; x < m; x++) most = std::max(most, popcount(T.in[x]) + !(row >> x & 1));
      if (popcount(row) >= most) rows.push_back(row);
      return;
    }
    for (int arc = 0; arc < 2; arc++) {
      const u32 R = row | (u32)arc << m;
      bool ok = true;
      for (u32 X = 1u << m; X < 2u << m && ok; X++) {
        int best = f[X] + popcount(X & R);                                                      // the new vertex first
        for (u32 r = X; r; r &= r - 1) {                                                        // y first
          const int y = lowest(r);
          best = std::min(best, g[X ^ 1u << y] + popcount(T.in[y] & X) + !(R >> y & 1));
        }
        g[X] = best;
        ok = best >= need[popcount(X) + 1];
      }
      if (ok) decide(m + 1, R);
    }
  }
 public:
  std::vector<u32> rows;
  OneMore(const Tournament& T_, const std::vector<int>& need_) : T(T_), need(need_), f(index_table(T_)), g(f.size(), 0) {
    decide(0, 0);
  }
};
// The types with 1, 2, 3, ... vertices, as far as need goes, that have the property; ends with the first empty list.
typedef std::vector<std::vector<Tournament>> Lists;
static Lists with_property(const std::vector<int>& need, int threads) {
  Lists lists(1, std::vector<Tournament>(1));
  lists[0][0].add(0);
  while (!lists.back().empty() && lists.size() + 1 < need.size()) {
    const std::vector<Tournament>& types = lists.back();
    std::set<std::string> forms;
    std::atomic<size_t> next(0);
    std::mutex lock;
    std::vector<std::thread> pool;
    for (int k = 0; k < threads; k++)
      pool.emplace_back([&] {
        for (size_t i; (i = next++) < types.size();) {
          std::set<std::string> mine;
          for (u32 row : OneMore(types[i], need).rows) {
            Tournament E = types[i];
            E.add(row);
            mine.insert(canonical(E));
          }
          std::lock_guard<std::mutex> guard(lock);
          forms.insert(mine.begin(), mine.end());
        }
      });
    for (auto& th : pool) th.join();
    std::vector<Tournament> bigger(forms.size());
    size_t k = 0;
    for (const std::string& s : forms) Tournament::parse(s, bigger[k++]);
    lists.push_back(bigger);
  }
  return lists;
}
static int bounds(int threads) {             // n = 20, ..., 31, from the values for n <= 19
  int I[32] = {0, 0, 0, 1, 1, 3, 4, 7, 8, 12, 15, 20, 22, 28, 31, 38, 41, 49, 55, 64, 71, 0, 88, 0, 107, 0, 128, 0, 152, 0, 177, 0};
  bool proved = true;
  for (int n = 20; n < 32 && proved; n++) {
    if (n % 2) {                             // a further vertex is put first or last
      I[n] = I[n - 1] + n / 2;
      printf("I(%d) <= %d\n", n, I[n]);
      continue;
    }
    const int q = n / 2, h = q - 1, t = I[n] + 1;
    std::vector<int> need(1, 0);
    for (int k = 1; k <= q + 1; k++) need.push_back(t - I[n - k] - h * k + k * (k - 1) / 2);
    const Lists lists = with_property(need, threads);
    const bool second = (int)lists.size() > q;                 // some types with q vertices are left, but none with q + 1
    proved = lists.back().empty() && (!second || q <= MAXN / 2);
    Counts sum;
    if (proved && second) {
      std::vector<Half> P, Q;
      for (const Tournament& T : lists[q - 1]) P.push_back(half_of(T)), Q.push_back(half_of(T.reversed()));
      std::unique_ptr<Search<MAXN / 2>> S(new Search<MAXN / 2>(q, t));
      for (const Half& H : Q) S->run(H, P, P.size());
      sum = S->count;
      proved = !sum.found;
    }
    printf("%sI(%d) <= %d   types with 1, 2, ... vertices for t = %d:", proved ? "" : "NOT PROVED: ", n, I[n], t);
    for (const auto& types : lists) printf(" %zu", types.size());
    if (sum.pairs) printf("; pairs of halves: %llu, partial tournaments: %llu", (unsigned long long)sum.pairs, (unsigned long long)sum.total());
    printf("\n");
    flush(stdout, "standard output");
  }
  flush(stdout, "standard output");
  return !proved;
}

// ---------------------------------------------------------------------------------------------------------------------
// Self-test
// ---------------------------------------------------------------------------------------------------------------------
static int failures = 0;
static void check(bool ok, const std::string& what) {
  printf("%s  %s\n", ok ? "ok    " : "FAILED", what.c_str());
  failures += !ok;
}
static int by_definition(const Tournament& T) {   // over all rankings
  std::vector<int> r(T.n);
  for (int i = 0; i < T.n; i++) r[i] = i;
  int best = 1 << 30;
  do {
    int backward = 0;
    for (int i = 0; i < T.n; i++)
      for (int j = i + 1; j < T.n; j++) backward += T.beats(r[j], r[i]);
    best = std::min(best, backward);
  } while (std::next_permutation(r.begin(), r.end()));
  return best;
}
static int self_test(int threads) {
  std::mt19937 rnd(14);
  auto random_tournament = [&](int n) {
    Tournament T;
    for (int m = 0; m < n; m++) T.add(rnd() & ((1u << m) - 1));
    return T;
  };
  const size_t types[] = {1, 1, 1, 2, 4, 12, 56, 456, 6880};
  bool ok = true;
  for (int n = 1; n <= 8; n++) {
    std::vector<Tournament> all = all_types(n);
    ok &= all.size() == types[n];
    int largest = 0;
    for (const Tournament& T : all) {
      const int i = slater_index(T);
      largest = std::max(largest, i);
      if (n <= 7) ok &= i == by_definition(T);
    }
    ok &= largest == std::vector<int>{0, 0, 0, 1, 1, 3, 4, 7, 8}[n];
  }
  check(ok, "types with up to 8 vertices: numbers, index against all rankings (up to 7), largest index");

  ok = true;
  for (int k = 0; k < 300; k++) {
    Tournament T = random_tournament(3 + k % 14), R;
    std::vector<int> p(T.n);
    for (int i = 0; i < T.n; i++) p[i] = i;
    std::shuffle(p.begin(), p.end(), rnd);
    Tournament::parse(T.text(p.data()), R);
    ok &= canonical(T) == canonical(R) && slater_index(T) == slater_index(R) && slater_index(T) == slater_index(T.reversed());
  }
  check(ok, "canonical form and index of 300 random tournaments after relabelling and reversal");

  ok = true;
  std::unique_ptr<Tables<18>> A(new Tables<18>), B(new Tables<18>);
  std::unique_ptr<V[]> D(new V[1u << 12]);
  const u8* D8 = (const u8*)D.get();
  for (int k = 0; k < 60; k++) {
    const int n = 3 + k % 8;
    Tournament T = random_tournament(n);
    A->f[0] = B->f[0] = 0;
    for (int m = 0; m < n; m++) A->place(T, m), B->place_plain(T, m);
    ok &= !memcmp(A->f, B->f, 1u << n);
    std::vector<u8> E(1u << n);
    A->insert(T, n, (u8*)D.get());
    B->insert_plain(T, n, E.data());
    ok &= !memcmp(D8, E.data(), 1u << n);
  }
  check(ok, "vector tables against the straight versions, 60 random tournaments with 3 to 10 vertices");

  ok = true;
  for (int k = 0; k < 24; k++) {
    const int n = 11 + k % 8;
    Tournament T = random_tournament(n);
    A->f[0] = 0;
    for (int m = 0; m < n; m++) A->place(T, m);
    std::vector<u8> f = index_table(T);
    ok &= !memcmp(A->f, f.data(), f.size());
    if (n == 18 && k > 8) continue;
    A->insert(T, n, (u8*)D.get());
    for (int j = 0; j < 4; j++) {
      const u32 J = rnd() & ((1u << n) - 1);
      Tournament E = T;
      E.add(J);
      ok &= D8[J] == slater_index(E);
    }
  }
  check(ok, "vector tables against the subset recursion, random tournaments with 11 to 19 vertices");

  ok = true;                                 // no transitive subtournament with 4 vertices; index of 6 vertices at least 3
  for (const std::vector<int>& need : {std::vector<int>{0, 0, 0, 0, 1, 0, 0, 0, 0}, std::vector<int>{0, 0, 0, 0, 0, 0, 3, 0, 0}}) {
    std::vector<size_t> numbers;
    for (int n = 1; n <= 8 && (n == 1 || numbers.back()); n++) {
      numbers.push_back(0);
      for (const Tournament& T : all_types(n)) {
        const std::vector<u8> f = index_table(T);
        bool has = true;
        for (u32 X = 0; X < f.size(); X++) has &= f[X] >= need[popcount(X)];
        numbers.back() += has;
      }
    }
    const Lists lists = with_property(need, threads);
    ok &= numbers.size() == lists.size();
    for (size_t k = 0; ok && k < numbers.size(); k++) ok = numbers[k] == lists[k].size();
  }
  check(ok, "tournaments with restricted subtournaments, vertex by vertex against all types with up to 8 vertices");

  const int largest[] = {0, 0, 0, 1, 1, 3, 4, 7, 8, 12, 15, 20, 22}, classes[] = {0, 0, 0, 0, 0, 0, 4, 0, 66, 0, 1, 0, 10};
  for (int n = 6; n <= 12; n += 2) {
    Counts a, b;
    std::set<std::string> found = search(n, largest[n], threads, nullptr, true, a);
    ok = (int)found.size() == classes[n] && search(n, largest[n] + 1, threads, nullptr, true, b).empty() && !b.found;
    for (const std::string& s : found) {
      Tournament T;
      ok &= Tournament::parse(s, T) && slater_index(T) == largest[n];
    }
    check(ok, "n = " + std::to_string(n) + ": " + std::to_string(classes[n]) + " tournaments of index " +
                  std::to_string(largest[n]) + ", none of larger index");
  }
  for (int q = 8; q <= 9; q++) {             // halves with 8 and 9 vertices: a known tournament is found again
    auto square = [](int d, int p) {         // is d a nonzero square modulo the prime p?
      for (int s = 1; s < p; s++)
        if ((s * s - d) % p == 0) return true;
      return false;
    };
    auto beats = [&](int x, int y) {         // q = 9: quadratic residues modulo 19, one vertex deleted; index 55
      if (q == 9) return square(y - x, 19);
      if (x >= 14) return y == 15 || (y >= 7 && y < 14);         // q = 8: D_2(Q_7) of the paper, index 41
      if (y >= 14) return x < 7;
      return x < 7 ? square(y - x, 7) : square(x - y, 7) == (y >= 7);
    };
    Tournament K;
    K.n = 2 * q;
    std::vector<int> side[2];                // the vertices of P and of Q
    for (int y = 0; y < K.n; y++) {
      K.in[y] = 0;
      for (int x = 0; x < K.n; x++) K.in[y] |= (u32)(x != y && beats(x, y)) << x;
      side[popcount(K.in[y]) >= q].push_back(y);
    }
    std::vector<Half> half;
    ok = side[0].size() == (size_t)q && slater_index(K) == (q == 8 ? 41 : 55);
    for (const std::vector<int>& vertices : side) {
      Tournament H;
      for (int y : vertices) {
        u32 row = 0;
        for (int k = 0; k < H.n; k++) row |= (u32)K.beats(vertices[k], y) << k;
        H.add(row);
      }
      half.push_back(half_of(H));
    }
    std::unique_ptr<Search<9>> S(new Search<9>(q, slater_index(K)));
    std::unique_ptr<Search<MAXN / 2>> L(new Search<MAXN / 2>(q, slater_index(K)));                   // the larger version
    if (ok) S->run(half[1], half, 1), L->run(half[1], half, 1);
    ok &= S->count.total() == L->count.total() && S->found.size() == L->found.size();
    bool again = false;
    for (const Tournament& T : S->found) ok &= slater_index(T) >= slater_index(K), again |= canonical(T) == canonical(K);
    check(ok && again, "n = " + std::to_string(2 * q) + ": a known tournament of index " + std::to_string(slater_index(K)) +
                           " is found again from its pair of halves (" + std::to_string(S->count.total()) + " partial ones)");
  }
  {                                          // every type with 8 vertices has a largest one-vertex extension
    std::vector<Tournament> all = all_types(8);
    std::set<std::string> found = extend(all, 12, threads);
    check(found.size() == 8 && extend(all, 13, threads).empty(), "n = 9 by extension: 8 tournaments of index 12, none of larger index");
  }
  printf(failures ? "%d TESTS FAILED\n" : "all tests passed\n", failures);
  return failures != 0;
}

int main(int argc, char** argv) {
  seconds();
  const std::string what = argc > 1 ? argv[1] : "";
  auto number = [&](int k, int standard, int low, int high) {
    if (k >= argc) return standard;
    char* end;
    const long x = strtol(argv[k], &end, 10);
    if (*end || end == argv[k] || x < low || x > high) {
      fprintf(stderr, "argument %s: expected a number from %d to %d\n", argv[k], low, high);
      exit(2);
    }
    return (int)x;
  };
  const int cores = std::max(1u, std::thread::hardware_concurrency());
  if (what == "search" && argc >= 4 && argc <= 6) {
    const int n = number(2, 0, 6, 18), t = number(3, 0, 1, 200), threads = number(4, cores, 1, 1024);
    if (n % 2) {
      fprintf(stderr, "N must be even\n");
      return 2;
    }
    Counts sum;
    write(search(n, t, threads, argc > 5 ? argv[5] : nullptr, false, sum));
    return 0;
  }
  if (what == "extend" && argc >= 4 && argc <= 5) {
    const int t = number(3, 0, 1, 200), threads = number(4, cores, 1, 1024);
    std::vector<Tournament> bases = read(argv[2]);
    for (const Tournament& T : bases)
      if (T.n > 18) {
        fprintf(stderr, "only tournaments with at most 18 vertices can be extended\n");
        return 2;
      }
    std::set<std::string> forms = extend(bases, t, threads);
    write(forms);
    fprintf(stderr, "RESULT: %zu extensions of %zu tournaments have index >= %d up to isomorphism.  [%.0f s]\n", forms.size(), bases.size(), t, seconds());
    return 0;
  }
  if (what == "index" && argc == 3) {
    for (const Tournament& T : read(argv[2])) printf("%d %d\n", T.n, slater_index(T));
    flush(stdout, "standard output");
    return 0;
  }
  if (what == "bounds" && argc <= 3) return bounds(number(2, cores, 1, 1024));
  if (what == "test" && argc <= 3) return self_test(number(2, cores, 1, 1024));
  fprintf(stderr,
          "usage: halves search N T [THREADS] [LOG]\n       halves extend FILE T [THREADS]\n       halves index FILE\n"
          "       halves bounds [THREADS]\n       halves test [THREADS]\n");
  return 2;
}
