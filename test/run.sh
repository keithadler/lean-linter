#!/usr/bin/env bash
# Builds the linter and the fixtures, runs the default checks on the fixtures, and compares the
# (check, declaration) pairs with test/expected.tsv. Then does the same for the opt-in checks, on
# their own fixtures, with test/expected-opt-in.tsv, and for two reports of `--audit`. Last, checks that `trust` names the tactic a
# proof used. Exits non-zero on any difference.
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
# The whole report has to match, except for the remark about file times, which depend on the checkout,
# and the version of Lean.
audit() { # expected-file, exit status, then the linter's arguments
  local expected=$1 status=$2 actual got=0; shift 2
  actual=$(lake env .lake/build/bin/lean-linter "$@" 2> /dev/null) || got=$?
  actual=$(sed 's/; the file is newer than the build[^)]*//; s/part of Lean .*/part of Lean/' <<< "$actual")
  if diff <(echo "$actual") "$expected" && [ "$got" = "$status" ]; then
    echo "ok: the report in $expected, with exit status $status"
  else
    echo "FAIL: the audit differs from $expected (< actual, > expected), or $got is not $status" >&2
    return 1
  fi
}
audit test/expected-audit.txt 1 --audit AuditFix.main LeanLinterTest
audit test/expected-audit-clean.txt 0 --audit AuditFix.clean LeanLinterTest
# Attempts to get a clean report for a false theorem or an unlisted definition. Each has to fail, with
# exit status 1, for the reason given.
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
linter=$PWD/.lake/build/bin/lean-linter
attack() { # folder in test/attacks, text the report must have, then the modules to compile
  local name=$1 text=$2 report got=0; shift 2
  cp -R "test/attacks/$name" lean-toolchain "$tmp/"
  mv "$tmp/lean-toolchain" "$tmp/$name/"
  report=$(cd "$tmp/$name" && export LEAN_PATH=$PWD && for m in "$@"; do lean -o "$m.olean" "$m.lean"; done \
    && "$linter" --audit target Target 2> /dev/null) || got=$?
  if [ "$got" = 1 ] && grep -qF "$text" <<< "$report"; then
    echo "ok: the audit sees through '$name'"
  else
    echo "FAIL: '$name' got past the audit (exit status $got):" >&2
    echo "$report" >&2
    return 1
  fi
}
attack unchecked 'PROOFS: REJECTED by leanchecker, 1 of 2 modules' Hidden Target
attack impostor 'definition `IsPrime` (Mathlib.Evil:' Mathlib/Evil Target
attack core 'definition `IsPrime` (Lean.Evil:' Lean/Evil Target
trust=$(lake env .lake/build/bin/lean-linter --checks trust LeanLinterTest 2> /dev/null || true)
for t in native bv; do
  if grep "Fixtures.${t}_demo" <<< "$trust" | grep -q "\`${t}_decide\`"; then
    echo "ok: ${t}_demo is reported as \`${t}_decide\`"
  else
    echo "FAIL: the trust finding for ${t}_demo does not name \`${t}_decide\`" >&2
    exit 1
  fi
done
