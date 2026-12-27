// SPDX-License-Identifier: Apache-2.0
// The Slater index of tournaments with 7 to 28 vertices, and of the doublings of a list of tournaments.
//
//   Build:   g++ -O3 -march=native -Wno-psabi -std=c++17 more_examples.cpp -o more_examples        (or clang++)
//   Usage:   more_examples index FILE       how often every index occurs among the tournaments in FILE
//            more_examples double FILE      the same for the doublings D0(R) and D2(R) of the tournaments R in FILE
//
// FILE has one tournament per line: the upper triangle of the adjacency matrix, row by row, 1 if the first vertex beats
// the second.  This is the format of nauty's gentourng and of Brendan McKay's lists.
//
// DOUBLING.  R is regular or nearly regular with q vertices.  D0(R) has two copies x and x' of every vertex x of R:
//      x beats y and y', and y' beats x', if x beats y in R;   y' beats x if x does not beat y in R (x and y different);
//      if R is regular, x' beats x;  if R is nearly regular, x' beats x for those x that beat q/2 vertices of R, and x
//      beats x' for the others.
// D2(R), for regular R, has two more vertices a and b: every x beats a and b, which beat every x', and a beats b.
// D0(R) and D2(R) are nearly regular.  One further vertex makes them regular and raises the index by half the number of
// their vertices (Lemma 4(b) of the paper).
//
// THE INDEX.  For a set X of vertices let f(X) be the index of the subtournament on X.  If y is ranked first in X, there
// is one backward arc for every vertex of X that beats y, so f(X) = min over y in X of f(X - y) + |{x in X: x beats y}|.
// The vertices 0, ..., 5 are the position of a byte inside a vector of 64 bytes, the others the number of the vector.

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <map>
#include <string>
#include <vector>

typedef uint8_t u8;
typedef uint32_t u32;
typedef u8 V __attribute__((vector_size(64)));
typedef std::vector<std::vector<int>> Matrix;       // M[x][y] = 1 if x beats y
static const int LEAST = 7, MOST = 28;

static int popcount(u32 x) { return __builtin_popcount(x); }
static V least(V a, V b) { return a < b ? a : b; }

static int slater_index(const Matrix& M) {
  const int n = M.size();
  std::vector<u32> in(n, 0);                        // in[y] = the set of the vertices that beat y
  for (int x = 0; x < n; x++)
    for (int y = 0; y < n; y++)
      if (M[x][y]) in[y] |= 1u << x;
  std::vector<V> low(n), outside(6), f(1u << (n - 6));
  V none;                                           // 200: no value yet.  Every index is at most 28 * 27 / 4 = 189, and
  for (int L = 0; L < 64; L++) {                    // 200 + 28 still fits into a byte
    none[L] = 200;
    for (int y = 0; y < n; y++) low[y][L] = popcount(in[y] & L);
    for (int y = 0; y < 6; y++) outside[y][L] = L >> y & 1 ? 0 : 255;
  }
  for (u32 H = 0; H < f.size(); H++) {              // the set is H (vertices 6, 7, ...) and byte L (vertices 0, ..., 5)
    V X = none;
    if (!H) X[0] = 0;
    for (u32 r = H; r; r &= r - 1) {                // y in H first
      const int y = __builtin_ctz(r);
      X = least(X, f[H ^ 1u << y] + low[6 + y] + (u8)popcount(in[6 + y] >> 6 & H));
    }
    for (V before = ~X; memcmp(&before, &X, sizeof(V));) {          // y < 6 first, until nothing changes
      before = X;
      for (int y = 0; y < 6; y++) {
        V without = {};                             // byte L = X[L - y]
        for (int L = 0; L < 64; L++) without[L] = X[L & ~(1 << y)];
        X = least(X, (without + low[y] + (u8)popcount(in[y] >> 6 & H)) | outside[y]);
      }
    }
    f[H] = X;
  }
  return f.back()[63];
}

static Matrix doubling(const Matrix& R, int more) {
  const int q = R.size();
  Matrix D(2 * q + more, std::vector<int>(2 * q + more, 0));
  for (int x = 0; x < q; x++) {
    int wins = 0;
    for (int y = 0; y < q; y++) {
      wins += R[x][y];
      if (R[x][y]) D[x][y] = D[x][q + y] = D[q + y][q + x] = 1;
      else if (x != y) D[q + y][x] = 1;
    }
    (2 * wins >= q - 1 ? D[q + x][x] : D[x][q + x]) = 1;
    for (int a = 2 * q; a < 2 * q + more; a++) D[x][a] = D[a][q + x] = 1;
  }
  if (more == 2) D[2 * q][2 * q + 1] = 1;
  return D;
}

int main(int argc, char** argv) {
  const std::string what = argc == 3 ? argv[1] : "";
  if (what != "index" && what != "double") {
    fprintf(stderr, "usage: more_examples index FILE\n       more_examples double FILE\n");
    return 2;
  }
  std::ifstream in(argv[2]);
  if (!in) return perror(argv[2]), 1;
  std::map<std::string, std::map<int, int>> result;
  std::string line;
  while (in >> line) {
    int n = 1;
    while (n * (n - 1) / 2 < (int)line.size()) n++;
    Matrix M(n, std::vector<int>(n, 0));
    size_t k = 0;
    if (n * (n - 1) / 2 == (int)line.size() && line.find_first_not_of("01") == std::string::npos)
      for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) (line[k++] == '1' ? M[i][j] : M[j][i]) = 1;
    int fewest = n, most = 0;                       // vertices beaten by one vertex
    for (const auto& row : M) {
      int wins = 0;
      for (int x : row) wins += x;
      fewest = std::min(fewest, wins), most = std::max(most, wins);
    }
    if (what == "index" && (!k || n < LEAST || n > MOST)) {
      fprintf(stderr, "not a tournament with %d to %d vertices: %s\n", LEAST, MOST, line.c_str());
      return 1;
    }
    if (what == "double" && (!k || n < 4 || 2 * n + 2 > MOST || most - fewest > 1)) {
      fprintf(stderr, "not a regular or nearly regular tournament with 4 to %d vertices: %s\n", MOST / 2 - 1, line.c_str());
      return 1;
    }
    auto add = [&](const std::string& name, const Matrix& T) {
      result[name + ", " + std::to_string(T.size()) + " vertices"][slater_index(T)]++;
    };
    if (what == "index") add("T", M);
    else {
      add("D0(R)", doubling(M, 0));
      if (n % 2) add("D2(R)", doubling(M, 2));
    }
  }
  if (in.bad()) return perror(argv[2]), 1;
  if (result.empty()) return fprintf(stderr, "%s contains no tournament\n", argv[2]), 1;
  for (const auto& r : result) {
    printf("%s:", r.first.c_str());
    for (const auto& c : r.second) printf("  index %d: %d", c.first, c.second);
    printf("\n");
  }
  if (fflush(stdout) || ferror(stdout)) return perror("standard output"), 1;
  return 0;
}
