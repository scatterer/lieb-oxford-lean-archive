#!/usr/bin/env bash
# Four-kernel certification of a compiled theorem on Lean v4.36.0 (chair, 25 Nov 2026).
#
#   [CERT_OUT=<dir>] bash certify_436.sh <workspace-dir> <solution-module> <challenge-module|-> <decl> [<decl> ...]
#
# <workspace-dir> holds the compiled package in .build/ (built from source by the 4.36 compile service
# or a fresh replay). The steps:
#   1. lean4export <solution-module> -- <decls>     the transitive closure as NDJSON, with its axiom census
#   2. leanchecker --fresh <solution-module>        Lean's C++ kernel, replaying every import from scratch
#   3. nanoda_bin (Rust)                            on the export; only propext/Classical.choice/Quot.sound
#                                                   permitted, any other axiom is a hard error
#   4. lean4lean --import (Lean)                    on the export, from an empty environment
#   5. con-leche --verified (Lean, ZFC-sound mode)  on the export
#   6. con-leche --verified --compare               challenge statements vs solution, record for record
#                                                   (only if a challenge module is given)
# Each step records its exit code, wall time and peak memory in $CERT_OUT/SUMMARY.txt (default <workspace>/cert).
set -u
set -o pipefail
R=${LEAN436_ROOT:?set LEAN436_ROOT to the directory that contains mathlib/}
WS=$(cd "$1" && pwd); SOL=$2; CHAL=$3; shift 3; DECLS=("$@")
export PATH=$R/toolchain/bin:$PATH TMPDIR=$R/tmp
LP=$WS/.build:$R/mathlib/.lake/build/lib/lean
for lib in "$R"/mathlib/.lake/packages/*/.lake/build/lib/lean; do LP=$LP:$lib; done
export LEAN_PATH=$LP
OUT=${CERT_OUT:-$WS/cert}; mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd); cd "$WS" || exit 2
S=$OUT/SUMMARY.txt
echo "== certify $SOL (${DECLS[*]}) on $(hostname -s) $(date '+%F %T')" | tee "$S"
lean --version | tee -a "$S"
run() {  # run <name> <logfile> <cmd...>: record rc, wall time, max RSS
  local name=$1 logf=$2; shift 2
  /usr/bin/time -f "%e s wall, %M KB maxrss" -o "$OUT/$name.time" "$@" > "$logf" 2>&1; local rc=$?
  echo "$name: rc=$rc ($(cat "$OUT/$name.time" 2>/dev/null))" | tee -a "$S"
  return $rc
}
run lean4export "$OUT/solution.ndjson" "$R/kernels/lean4export/.lake/build/bin/lean4export" "$SOL" -- "${DECLS[@]}"
sha256sum "$OUT/solution.ndjson" | tee -a "$S"
python3 - "$OUT/solution.ndjson" <<'EOF' | tee -a "$S"
import json, sys, collections
kinds = collections.Counter(); axioms = []
for line in open(sys.argv[1]):
    try: rec = json.loads(line)
    except Exception: continue
    for k in ("axiom", "axiomInfo"):
        if k in rec:
            axioms.append(str(rec[k].get("name", rec[k]))[:80])
    for k in rec:
        if k not in ("meta",): kinds[k] += 1
print("export records by key:", dict(kinds.most_common(12)))
print("axiom records:", axioms)
EOF
run leanchecker_fresh "$OUT/leanchecker_fresh.log" leanchecker --fresh "$SOL"
cat > "$OUT/nanoda.json" <<EOF
{ "export_file_path": "$OUT/solution.ndjson", "use_stdin": false, "num_threads": 16,
  "stack_size_bytes": 1073741824,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true,
  "print_success_message": true }
EOF
run nanoda "$OUT/nanoda.log" "$R/kernels/nanoda_lib/target/release/nanoda_bin" "$OUT/nanoda.json"
run lean4lean "$OUT/lean4lean.log" "$R/kernels/lean4lean/.lake/build/bin/lean4lean" --import "$OUT/solution.ndjson"
run conleche "$OUT/conleche.log" "$R/kernels/con-leche/.lake/build/bin/con-leche" --verified --jobs=16 "$OUT/solution.ndjson"
if [ "$CHAL" != "-" ]; then
  run lean4export_challenge "$OUT/challenge.ndjson" "$R/kernels/lean4export/.lake/build/bin/lean4export" "$CHAL" -- "${DECLS[@]}"
  run conleche_compare "$OUT/conleche_compare.log" "$R/kernels/con-leche/.lake/build/bin/con-leche" \
    --verified --compare "$OUT/challenge.ndjson" "$OUT/solution.ndjson"
fi
for f in nanoda lean4lean conleche conleche_compare leanchecker_fresh; do
  [ -f "$OUT/$f.log" ] && { echo "--- tail $f"; tail -3 "$OUT/$f.log"; } >> "$S"
done
echo "== done $(date '+%F %T')" | tee -a "$S"
