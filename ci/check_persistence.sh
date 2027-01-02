#!/usr/bin/env bash
# Run from the repository root with the pinned Lean toolchain.
set -euo pipefail
audit="$PWD/ci/PersistenceAudit.lean"
case "${1:-root}" in
  root)
    source=lean
    roots=(LatticeFiltration.ArithmeticPersistence LatticeFiltration.ExtremalPersistence
           LatticeFiltration.AdaptiveFlags LatticeFiltration.PrimeFlags
           LatticeFiltration.FlagRepresentatives)
    ;;
  geometry)
    cd geometry
    source=.
    roots=()
    for path in Persistence/*.lean; do
      file=${path##*/}
      roots+=("Persistence.${file%.lean}")
    done
    lake build
    ;;
  *) echo "usage: $0 [root|geometry]" >&2; exit 2 ;;
esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# Import exactly the named roots. Audit and replay their local dependency
# closure, using the module of origin rather than a declaration prefix.
lake build "${roots[@]}"
printf 'import %s\n' "${roots[@]}" > "$work/Audit.lean"
cat "$audit" >> "$work/Audit.lean"
lake env lean "$work/Audit.lean" | tee "$work/audit"
# Process substitution hides the producer's exit status from set -e.
# Validate the list that actually drives replay, including dependencies.
awk '$1 == "Replay" {if (NF != 2) exit 1; print $2}' "$work/audit" > "$work/modules"
mapfile -t modules < "$work/modules"
grep '^Replay ' "$work/audit" > "$work/expected"
printf 'Replay %s\n' "${modules[@]}" | diff -u "$work/expected" -
for root in "${roots[@]}"; do
  grep -Fxq "$root" "$work/modules"
done
# The audit is authoritative. Reject duplicate or cross-project assignments
# before splitting it. Keep the default serial on memory-constrained machines.
jobs=${REPLAY_JOBS-1}
[[ "$jobs" =~ ^[1-4]$ && "$jobs" -le "${#modules[@]}" ]] || {
  echo "Expected 1 to 4 nonempty replay workers" >&2
  exit 2
}
sort -u "$work/modules" > "$work/unique"
[[ $(wc -l < "$work/unique") -eq ${#modules[@]} ]]
for module in "${modules[@]}"; do
  [[ -f "$source/${module//.//}.lean" ]] || {
    echo "Missing local source for $module in $source" >&2
    exit 1
  }
done

# One process per residue class. Each checker must both succeed and name
# its target. A replay marker can precede a later kernel failure.
replay() {
  local i module log="$work/log-$1"
  for ((i=$1; i<${#modules[@]}; i+=jobs)); do
    module=${modules[i]}
    if ! lake env leanchecker -v "$module" > "$log" 2>&1; then
      cat "$log" >&2
      return 1
    fi
    cat "$log"
    grep -Fxq "replaying $module" "$log"
    grep '^replaying ' "$log" >> "$work/done-$1"
  done
}

echo "Replaying ${#modules[@]} modules with $jobs worker(s)"
pids=()
for ((worker=0; worker<jobs; worker++)); do
  replay "$worker" &
  pids+=("$!")
done
failed=0
for pid in "${pids[@]}"; do
  wait "$pid" || failed=1
done
[[ "$failed" == 0 ]]

# Compare the multiset of actual markers to the raw audit independently
# of the parser and partition. Each worker must contribute evidence.
for ((worker=0; worker<jobs; worker++)); do
  [[ -s "$work/done-$worker" ]]
done
sed 's/^Replay /replaying /' "$work/expected" | sort > "$work/wanted"
sort "$work"/done-* | diff -u "$work/wanted" -
echo "Verified ${#modules[@]} kernel replays against the audit."

# Negative control, isolated from the proof modules. Test the transitive
# check on a theorem using a private helper proved by native evaluation.
# An unrelated elaboration or toolchain failure cannot pass this check.
sed '/^run_cmd do$/,$d' "$audit" > "$work/Negative.lean"
cat >> "$work/Negative.lean" <<'LEAN'
private theorem byCompiler : True := by native_decide
theorem auditNegative : True := byCompiler
run_cmd do
  discard <| reviewedAxioms `auditNegative
LEAN
if lake env lean "$work/Negative.lean" > "$work/negative.log" 2>&1; then
  echo 'Audit accepted a transitive native evaluation axiom' >&2
  exit 1
fi
if ! grep -Fq 'unreviewed axiom in auditNegative via ' "$work/negative.log"; then
  cat "$work/negative.log" >&2
  exit 1
fi
echo 'Negative control rejected the transitive native evaluation axiom.'
