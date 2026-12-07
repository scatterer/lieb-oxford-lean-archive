#!/usr/bin/env bash
# Fresh replay of a slim package on Lean v4.36.0 / Mathlib v4.36.0 (chair, 26 Nov 2026).
#
#   bash replay_436.sh <workspace-dir> [module-order-file]
#
# <workspace-dir> holds src/*.lean, SHA256SUMS (over src/) and MODULE_ORDER. Everything is compiled from
# source into a fresh <workspace-dir>/.build with ONLY Mathlib v4.36.0 and its dependencies on LEAN_PATH:
# no project overlays, no shared Blueprint build. Per module: `sorry` warnings are reported, any other
# warning or error fails, leanchecker -v on sorry-free modules. Run it at nice 19 under guard_other_users.sh.
set -u
R=${LEAN436_ROOT:?set LEAN436_ROOT to the directory that contains mathlib/}
WS=$(cd "$1" && pwd)
export PATH=$R/toolchain/bin:$PATH TMPDIR=$R/tmp
LP=$WS/.build:$R/mathlib/.lake/build/lib/lean
for lib in "$R"/mathlib/.lake/packages/*/.lake/build/lib/lean; do LP=$LP:$lib; done
export LEAN_PATH=$LP
cd "$WS" || exit 2
rm -rf .build logs && mkdir -p .build logs
echo "== fresh replay on $(hostname -s), $(date '+%F %T')"
lean --version
echo "LEAN_PATH=$LEAN_PATH" | sed "s|$HOME|~|g"
(cd src && sha256sum -c ../SHA256SUMS --quiet) && echo "sources match SHA256SUMS" || { echo "SOURCE HASH MISMATCH"; exit 3; }
rc=0
for m in $(cat "${2:-MODULE_ORDER}"); do
  t0=$(date +%s)
  echo "=== lean $m"
  out=$(timeout 5400 lean -j 1 -M 6000 --tstack=65536 --root=src -o .build/$m.olean src/$m.lean 2>&1); r=$?
  printf '%s\n' "$out" | tee logs/$m.log
  dt=$(( $(date +%s) - t0 ))
  if [ $r -ne 0 ]; then echo "RESULT $m: ERROR (exit $r, ${dt}s)"; rc=1; break; fi
  other=$(printf '%s\n' "$out" | grep -i 'warning' | grep -vc 'declaration uses .sorry.')
  if [ "$other" -gt 0 ]; then echo "RESULT $m: FAIL ($other non-sorry warnings, ${dt}s)"; rc=1; continue; fi
  if printf '%s\n' "$out" | grep -q 'declaration uses .sorry.'; then
    echo "RESULT $m: OK (compiles; contains sorry, ${dt}s)"
  else
    t1=$(date +%s)
    if leanchecker -v $m > logs/$m.leanchecker 2>&1; then
      echo "RESULT $m: OK (no sorry; leanchecker passed, ${dt}s + $(( $(date +%s) - t1 ))s)"
    else
      echo "RESULT $m: FAIL (leanchecker)"; tail -5 logs/$m.leanchecker; rc=1
    fi
  fi
done
echo "== done rc=$rc $(date '+%F %T')"
exit $rc
