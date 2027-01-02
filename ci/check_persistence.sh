#!/usr/bin/env bash
# Run from the repository root with the pinned Lean toolchain.
set -euo pipefail
audit="$PWD/ci/PersistenceAudit.lean"
case "${1:-root}" in
  root)
    roots=(LatticeFiltration.ArithmeticPersistence LatticeFiltration.ExtremalPersistence
           LatticeFiltration.AdaptiveFlags LatticeFiltration.PrimeFlags
           LatticeFiltration.FlagRepresentatives)
    ;;
  geometry)
    cd geometry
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
# Bound peak memory on runners with many CPU cores.
for module in "${modules[@]}"; do
  lake env leanchecker -v "$module" 2>&1 | tee "$work/replay"
  grep -Fxq "replaying $module" "$work/replay"
done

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
