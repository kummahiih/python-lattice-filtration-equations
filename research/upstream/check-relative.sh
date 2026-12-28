#!/usr/bin/env bash
# Run with the path to the readable grh/ Lake project at the stated commit.
# Extract the actual declarations without building unrelated import trees.
set -euo pipefail
proof="$(cd "$(dirname "$0")" && pwd)/RelativeIndex.lean"
cd "${1:?supply the path to grh-lean/grh}"
rev=72fead102f663d5c7a407964a13dc0cf9d977207
test "$(git rev-parse HEAD)" = "$rev"
git diff --exit-code "$rev" -- lake-manifest.json lean-toolchain \
  src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean src/Lib/General/Algebra/AdicCompletion.lean \
  src/Lib/ClassField/Places/ValuationSubrings.lean src/New/Reduction/Lattices/{Heights,TwistedLattice}.lean \
  src/New/Spanning/SecondMoment/FewTranslates.lean
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT
mkdir -p "$root/New/Reduction/Lattices" "$root/New/Spanning/SecondMoment"
file="$root/New/Reduction/Lattices/TwistedLattice.lean"
{
  cat <<'LEAN'
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Valuation.ValuationSubring
noncomputable section
namespace New
open Padic PadicAlgCl
LEAN
  sed -n '76,80p' src/Lib/General/Algebra/AdicCompletion.lean
  echo 'variable {p : ℕ} [Fact p.Prime]'
  sed -n '431,432p' src/Lib/ClassField/Places/ValuationSubrings.lean
  sed -n '48p' src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean
  sed -n '30,34p' src/New/Reduction/Lattices/Heights.lean
  echo 'end New'
  echo 'end'
  sed -n '41,58p;75,80p;100p;109,149p;154,166p;174,181p' src/New/Reduction/Lattices/TwistedLattice.lean
  printf '%s\n' 'end Index' 'end TwistedLattice' 'end New' 'end'
} > "$file"

{
  echo 'import Mathlib.Analysis.Matrix.PosDef'
  sed -n '25,45p' src/New/Spanning/SecondMoment/FewTranslates.lean
  echo 'end New'
} > "$root/New/Spanning/SecondMoment/FewTranslates.lean"

# Shadow just these two modules inside an isolated subprocess. Do not write
# any reduced declarations to the upstream checkout or its Lake cache.
cp "$proof" "$root/RelativeIndex.lean"
cat > "$root/Check.lean" <<'LEAN'
import RelativeIndex
#print axioms New.TwistedLattice.IndexLe.extend
#print axioms New.TwistedLattice.select
#print axioms New.TwistedLattice.select_of_spread
#print axioms New.TwistedLattice.select_images
LEAN

lake env bash -eu -c '
  root=$1
  export LEAN_PATH="$root:$LEAN_PATH"
  opts=(-R "$root" -DmaxHeartbeats=4000000 -DmaxSynthPendingDepth=3
        -DautoImplicit=false -DrelaxedAutoImplicit=false)
  for mod in New/Reduction/Lattices/TwistedLattice New/Spanning/SecondMoment/FewTranslates RelativeIndex; do
    lean "${opts[@]}" -o "$root/$mod.olean" "$root/$mod.lean"
  done
  leanchecker -v RelativeIndex
  lean "${opts[@]}" "$root/Check.lean"
' check-relative "$root"
