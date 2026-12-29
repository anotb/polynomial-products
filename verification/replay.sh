#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)
echo "Verification output in $out"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}" LEAN_ABORT_ON_PANIC=1
python3 -B verification/check.py --sources
lake build Challenge Solution
lake env lean -DautoImplicit=false Audit.lean | tee "$out/audit.txt"
python3 -B verification/check.py --targets > "$out/targets.txt"
mapfile -t roots < "$out/targets.txt"
for module in Challenge Solution; do
    lake env leanexport "$module" -- "${roots[@]}" > "$out/$module.ndjson"
done
(cd "$out" && sha256sum Challenge.ndjson Solution.ndjson) | tee "$out/exports.sha256"

compare() {
    lake comparator --config verification/comparator.json \
        --challenge-from-export "$1" --solution-from-export "$2"
}

{
    lean --version
    bwrap --version
    compare "$out/Challenge.ndjson" "$out/Solution.ndjson"
} 2>&1 | tee "$out/comparator.txt"

# An unrelated failure must never count as a successful rejection.
reject() {
    local log=$1 expected=$2
    shift 2
    if "$@" > "$out/$log" 2>&1; then return 1; else test "$?" -eq 1; fi
    grep -Fq "$expected" "$out/$log"
}

reject missing.log "Illegal axiom detected: 'sorryAx'" compare \
    "$out/Challenge.ndjson" "$out/Challenge.ndjson"
echo "Rejected an unproved solution." > "$out/negative.txt"

sed 's/Irreducible F → //' Solution.lean > "$out/NoIrreducibility.lean"
reject changed-type.log 'Type mismatch' lake env lean -DautoImplicit=false \
    -R "$out" "$out/NoIrreducibility.lean"
echo "Rejected the proof with irreducibility removed." >> "$out/negative.txt"

sed 's/0 < F.natDegree/0 ≤ F.natDegree/' Challenge.lean > "$out/Challenge.lean"
lake env lean -DautoImplicit=false -R "$out" -o "$out/Challenge.olean" "$out/Challenge.lean"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec leanexport Challenge -- "$@"' \
    -- "$out" "${roots[@]}" > "$out/changed.ndjson"
reject changed-question.log "theorem statement do not match: 'ErdosTurk.Expanded.problem_one'" \
    compare "$out/changed.ndjson" "$out/Solution.ndjson"
echo "Rejected the question with degree zero allowed." >> "$out/negative.txt"
cat "$out/negative.txt"
python3 -B verification/check.py --receipts "$out"
for file in audit.txt exports.sha256 negative.txt; do
    if [[ -f "verification/$file" ]]; then diff -u "verification/$file" "$out/$file"; fi
done
