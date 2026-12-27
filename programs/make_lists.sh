#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Complete lists of the tournaments with the largest Slater index for 3 to 15 vertices, up to isomorphism, into data/.
# About a minute of processor time.     bash programs/make_lists.sh
#
# Even n >= 6: exhaustive search.  Odd n: I(n) = I(n-1) + (n-1)/2, and deleting a vertex x of a tournament T lowers the
# index by at most min(wins, losses of x) <= (n-1)/2; so all subtournaments T - x of an extremal T are extremal, and T is
# found among the extensions by one vertex.  n = 4: a tournament of positive index contains a cyclic triangle.
set -e
cd "$(dirname "$0")/.."
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
g++ -O3 -march=native -Wno-psabi -std=c++17 -pthread programs/halves.cpp -o "$tmp/halves"
index=(0 0 0 1 1 3 4 7 8 12 15 20 22 28 31 38)
echo 1 > "$tmp/before"                                           # the only tournament with two vertices
for n in $(seq 3 15); do
  if [ "$n" -ge 6 ] && [ $((n % 2)) = 0 ]; then command=(search "$n" "${index[n]}")
  else command=(extend "$tmp/before" "${index[n]}"); fi
  "$tmp/halves" "${command[@]}" > "$tmp/list" 2> "$tmp/log" || { cat "$tmp/log" >&2; exit 1; }
  mv "$tmp/list" "$tmp/before"
  cp "$tmp/before" "data/extremal_$(printf %02d "$n").txt"
  echo "n = $n: $(wc -l < "$tmp/before") tournaments of index $("$tmp/halves" index "$tmp/before" | cut -d' ' -f2 | sort -u | xargs)"
done
