#!/usr/bin/env bash
# Replay the complete 77-module proof package using stock Mathlib v4.36.0.
# Usage: bash lean/scripts/replay_portable.sh <lean-dir> <mathlib4-dir>
set -euo pipefail

fail() {
  printf 'Replay stopped: %s\n' "$*" >&2
  exit 1
}

[ "$#" -eq 2 ] || fail "usage: $0 <lean-dir> <mathlib4-dir>"
workspace=$(cd -- "$1" && pwd -P) || fail "cannot open Lean package: $1"
mathlib=$(cd -- "$2" && pwd -P) || fail "cannot open Mathlib checkout: $2"
cd -- "$workspace"

module_count=77
lean_commit=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
mathlib_commit=fc4f59e577feb1a4956671bc04ac18aaaf8cd842

[ -r MODULE_ORDER ] || fail "MODULE_ORDER is missing"
[ -r SHA256SUMS ] || fail "SHA256SUMS is missing"
sources=(src/*.lean)
[ "${#sources[@]}" -eq "$module_count" ] || fail "expected $module_count Lean sources"
[ "$(awk 'END {print NR}' MODULE_ORDER)" -eq "$module_count" ] ||
  fail "MODULE_ORDER must list $module_count modules"
if grep -Evq '^[A-Za-z][A-Za-z0-9_]*$' MODULE_ORDER; then
  fail "MODULE_ORDER contains an invalid module name"
fi
cmp -s <(LC_ALL=C sort MODULE_ORDER) \
  <(printf '%s\n' "${sources[@]}" | sed -e 's|^src/||' -e 's|\.lean$||' | LC_ALL=C sort) ||
  fail "MODULE_ORDER must list each source module exactly once"
cmp -s <(awk '{print $2}' SHA256SUMS | LC_ALL=C sort) \
  <(printf '%s\n' "${sources[@]#src/}" | LC_ALL=C sort) ||
  fail "SHA256SUMS must cover each source file exactly once"

if command -v sha256sum >/dev/null 2>&1; then
  checksum=(sha256sum)
elif command -v shasum >/dev/null 2>&1; then
  checksum=(shasum -a 256)
else
  fail "install sha256sum or shasum to verify the source hashes"
fi
(cd src && "${checksum[@]}" -c ../SHA256SUMS >/dev/null) ||
  fail "a source hash does not match SHA256SUMS"

version=$(lean --version) || fail "Lean v4.36.0 is required on PATH"
case "$version" in
  *"version 4.36.0,"*"commit $lean_commit,"*) ;;
  *) fail "expected Lean v4.36.0 at $lean_commit, found: $version" ;;
esac
prefix=$(lean --print-prefix) || fail "cannot locate the Lean toolchain"
leanchecker="$prefix/bin/leanchecker"
[ -x "$leanchecker" ] || fail "leanchecker is missing from the Lean toolchain"
actual_mathlib=$(git -C "$mathlib" rev-parse --verify HEAD) ||
  fail "Mathlib is not a Git checkout"
[ "$actual_mathlib" = "$mathlib_commit" ] || fail "expected Mathlib commit $mathlib_commit"
mathlib_cache="$mathlib/.lake/build/lib/lean"
[ -f "$mathlib_cache/Mathlib/Analysis/Real/Pi/Bounds.olean" ] ||
  fail "run lake exe cache get in the pinned Mathlib checkout first"

run_dir=$(mktemp -d "$workspace/.replay.XXXXXX")
mkdir "$run_dir/build" "$run_dir/logs"
export LEAN_PATH="$run_dir/build:$mathlib_cache"
for lib in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  if [ -d "$lib" ]; then
    LEAN_PATH="$LEAN_PATH:$lib"
  fi
done
printf '%s\n' "$LEAN_PATH" > "$run_dir/LEAN_PATH"
printf '%s\n' "$version" "All source hashes match." "Replay output: $run_dir"

completed=0
while IFS= read -r module || [ -n "$module" ]; do
  printf 'Checking %s\n' "$module"
  log="$run_dir/logs/$module.log"
  if ! lean -j 1 -M 6000 --tstack=65536 --root=src \
      -o "$run_dir/build/$module.olean" "src/$module.lean" > "$log" 2>&1; then
    tail -30 "$log" >&2
    fail "Lean failed for $module. See $log"
  fi
  [ -s "$run_dir/build/$module.olean" ] || fail "Lean produced no olean for $module"

  case "$module" in
    Challenge_C0) expected_warnings=9 ;;
    Challenge_T2O) expected_warnings=5 ;;
    *) expected_warnings=0 ;;
  esac
  sorry_warnings=$(grep -c 'warning: declaration uses .sorry.' "$log" || true)
  warnings=$(grep -ic 'warning:' "$log" || true)
  if [ "$warnings" -ne "$expected_warnings" ] || [ "$sorry_warnings" -ne "$expected_warnings" ]; then
    fail "unexpected warnings in $module. See $log"
  fi
  if [ "$expected_warnings" -eq 0 ]; then
    checker_log="$run_dir/logs/$module.leanchecker"
    if ! "$leanchecker" -v "$module" > "$checker_log" 2>&1; then
      tail -30 "$checker_log" >&2
      fail "leanchecker failed for $module. See $checker_log"
    fi
  fi
  completed=$((completed + 1))
done < MODULE_ORDER

[ "$completed" -eq "$module_count" ] || fail "checked $completed of $module_count modules"
printf 'PASS: compiled %d modules and kernel-checked the 75 proof and audit modules.\n' "$completed"
