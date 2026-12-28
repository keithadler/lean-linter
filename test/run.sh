#!/usr/bin/env bash
# Builds the linter and the fixtures, runs the default checks on the fixtures, and compares the
# (check, declaration) pairs with test/expected.tsv. Then does the same for the opt-in checks, on
# their own fixtures, with test/expected-opt-in.tsv. Exits non-zero on any difference.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build lean-linter LeanLinterTest > /dev/null
compare() { # expected-file, then the linter's arguments
  local expected=$1 actual; shift
  actual=$(lake env .lake/build/bin/lean-linter "$@" 2> /dev/null | cut -f1,2 || true)
  if diff <(echo "$actual") "$expected"; then
    echo "ok: $(wc -l < "$expected" | tr -d ' ') findings, as expected"
  else
    echo "FAIL: findings differ from $expected (< actual, > expected)" >&2
    return 1
  fi
}
compare test/expected.tsv LeanLinterTest
compare test/expected-opt-in.tsv --checks unused-public --root LeanLinterTest.UnusedPublic LeanLinterTest
