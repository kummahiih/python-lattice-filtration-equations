#!/usr/bin/env bash
set -euo pipefail
proof=$(cd "$(dirname "$0")" && pwd)
cd "${1:?supply grh-compact/}"
rev=72fead102f663d5c7a407964a13dc0cf9d977207
test "$(git rev-parse HEAD)" = "$rev"
git diff --exit-code "$rev" -- src/Lib/General/LinearAlgebra/Base.lean src/Lib/General/NumberTheory/QuadField.lean lake-manifest.json lakefile.toml lean-toolchain src/New/Heights
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT
{
  cat <<'LEAN'
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Data.FinEnum
import Mathlib.Analysis.InnerProductSpace.NormDet
open Filter Finset Real
noncomputable section
LEAN
  sed -n '65,70p' src/Lib/General/LinearAlgebra/Base.lean
  sed -n '14p' src/Lib/General/NumberTheory/QuadField.lean
  sed -n '17p;21,23p' src/New/Heights/Heights.lean
  sed -n '2,/^theorem compact_selected_floor/p' "$proof/CompactFloor.lean"
  echo '    (product : ∀ {c : ℝ}, HeightLe c 1 → 0 ≤ c)'
  echo '    (one_determinant : ∀ {Θ W S : Type} [NormedAddCommGroup W]'
  echo '        [InnerProductSpace ℂ W] [Module.Finite ℂ W]'
  sed -n '129,136p' src/New/Heights/OneDeterminant.lean |
    sed 's/^lemma one_determinant //; s/= card S/= Fintype.card S/; s/) : HeightLe/), HeightLe/; s/ := by$/)/'
  sed -n '/^    {V H : Type}/,$p' "$proof/CompactFloor.lean" | sed 's/apply HeightLe.nonneg/apply product/'
  echo 'end'
} > "$root/CompactFloor.lean"
cp "$proof/SelectedRank.lean" "$root/"
cat > "$root/Check.lean" <<'LEAN'
import CompactFloor
import SelectedRank
#print axioms compact_selected_floor
#print axioms SelectedRank.completion
#print axioms SelectedRank.finish
LEAN
lake env bash -eu -c '
  root=$1
  export LEAN_PATH="$root:$LEAN_PATH"
  opts=(-R "$root" -DmaxHeartbeats=4000000 -DmaxSynthPendingDepth=3
        -DautoImplicit=false -DrelaxedAutoImplicit=false)
  for mod in CompactFloor SelectedRank; do
    lean "${opts[@]}" -o "$root/$mod.olean" "$root/$mod.lean"
  done
  leanchecker -v CompactFloor SelectedRank
  lean "${opts[@]}" "$root/Check.lean"
' reduced-compact "$root"
