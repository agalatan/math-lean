#!/usr/bin/env bash
set -euo pipefail
awk '/^start/{w=$2} /^COMPLETE/ && (length(w)==40 || length(w)==24){print w}' descent.txt | LC_ALL=C sort -u > final.txt
test "$(wc -l < final.txt)" -eq 5
nl -ba final.txt | xargs -P 5 -n2 bash -c 'n=8; if [ "${#1}" = 24 ]; then n=10; fi; ./search "$1" "$n" 9000000 > "terminal-$0.txt"'
cat terminal-{1..5}.txt > terminal.txt
cat terminal.txt
