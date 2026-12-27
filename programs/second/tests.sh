#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
# all tests, one after the other; outputs in logs/.  Needs gentourng, a program of nauty.
cd "$(dirname "$0")" || exit 1
G=$(command -v gentourng || command -v nauty-gentourng) || { echo "gentourng (nauty) is missing"; exit 1; }
mkdir -p lists logs
for n in 2 3 4 5 6 7 8 9; do $G -q $n > lists/t$n.txt; done
failed=0
run() {                                      # run NAME COMMAND...
  name=$1; shift
  if "$@" > logs/$name.txt 2>&1; then echo "$name: passed"; else echo "$name: FAILED"; failed=1; fi
}
run lists ./slater2 test-lists lists
run index ./slater2 test-index
run small ./slater2 test-small
# a run in blocks with a log, and the sum of the log: the 56 tournaments with n = 14 and index 31
run blocks sh -c 'rm -f lists/run.log && ./slater2 run 14 31 lists/run.log 4 7 && ./slater2 report lists/run.log > lists/report.txt &&
  cat lists/report.txt && grep -q "treated: true" lists/report.txt && grep -q "with reversals: 56" lists/report.txt'
run bounds ./slater2-check test-bounds
run audit ./slater2-check test-audit
$G -q 10 > lists/t10.txt
run ten sh -c './slater2 test-ten < lists/t10.txt'
rm -f lists/t10.txt
exit $failed
