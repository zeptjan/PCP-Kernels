#!/bin/sh
# Optional reproducibility check. Writes into a fresh directory.
set -eu
cd "$(dirname "$0")"
lake build
tmp=$(mktemp -d)
mkdir "$tmp/proofs"
echo "Writing fresh formulas and certificates to $tmp/proofs"
root=$(pwd)
export LEAN_PATH="$root/.lake/build/lib/lean"
bin=$(lean --print-prefix)/bin
cd "$tmp"
"$bin/lean" --run "$root/Dump.lean"
for n in 1 2 3 4 5 6; do
  code=0
  "$bin/cadical" --lrat --no-binary "proofs/$n.cnf" "proofs/$n.txt" > "proofs/$n.log" || code=$?
  test "$code" = 20
  cmp "proofs/$n.txt" "$root/proofs/$n.txt"
  echo "Order $n matches."
done
