#!/bin/sh
# Compiles and runs the three programs for the inequality on tangents (random vectors, 4 <= p <= 5). About four minutes on 8 cores.
set -e
cd "$(dirname "$0")"; d=$(mktemp -d); F="-O2 -std=c++17 -ffp-contract=off"
for p in tangent tangent_large tangent_check; do c++ $F -o "$d/$p" $p.cpp; done
"$d/tangent_large" tail | grep '^L=32 ' > "$d/o1"
"$d/tangent" m 4 5 0 0.5 > "$d/o2" & "$d/tangent" m 4 5 0.5 0.8 > "$d/o3" & "$d/tangent" m 4 5 1.5 4 > "$d/o4" & "$d/tangent" m 4 5 4 12 > "$d/o5" &
"$d/tangent" m 4 5 12 22 > "$d/o6" & "$d/tangent" m 4 5 22 32 > "$d/o7" & "$d/tangent" e 4 5 0.8 0.9 > "$d/o8" & "$d/tangent" e 4 4.5 0.9 1.15 > "$d/o9" & wait
"$d/tangent" e 4.5 5 0.9 1.15 > "$d/oa" & "$d/tangent" e 4 5 1.15 1.5 > "$d/ob" & "$d/tangent_check" A 4 5 0 0.5 > "$d/oc" & "$d/tangent_check" A 4 5 0.5 0.8 > "$d/od" &
"$d/tangent_check" A 4 5 1.5 4 > "$d/oe" & "$d/tangent_check" A 4 5 4 32 > "$d/of" & "$d/tangent_check" B 4 5 0.8 1.5 > "$d/og" & "$d/tangent_check" C 32 20000 > "$d/oh" & wait
cat "$d"/o?; n=$(cat "$d"/o? | grep -c OK || true); [ "$n" = 17 ] && ! grep -q FAIL "$d"/o? && echo CONFIRMED || { echo "NOT CONFIRMED ($n of 17)"; exit 1; }
