#!/usr/bin/env bash
# Run with the path to the readable grh/ Lake project at the stated commit.
# Extract the actual declarations without building unrelated import trees.
set -euo pipefail
proof="$(cd "$(dirname "$0")" && pwd)/RelativeIndex.lean"
cd "${1:?supply the path to grh-lean/grh}"
rev=72fead102f663d5c7a407964a13dc0cf9d977207
test "$(git rev-parse HEAD)" = "$rev"
git diff --exit-code "$rev" -- lake-manifest.json lean-toolchain \
  src/Lib/General/LinearAlgebra/GramDeterminant.lean \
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
# The short determinant argument can be checked conditionally. Keep the
# definitions and turn four upstream theorem statements into explicit
# arguments, specializing the ambient lattice. No axioms or sorry terms.
floor="${proof%/*}/Untwisted.lean"
twisted=src/New/Reduction/Lattices/TwistedLattice.lean
heights=src/New/Reduction/Lattices/Heights.lean
{
  cat <<'LEAN'
import RelativeIndex
import Mathlib.Analysis.InnerProductSpace.GramMatrix
noncomputable section
namespace New
open Matrix Real Finset
LEAN
  sed -n '41,48p' "$heights"
  sed -n '97,101p' src/Lib/General/LinearAlgebra/GramDeterminant.lean
  echo 'namespace TwistedLattice'
  echo 'section'
  sed -n '261,276p' "$twisted"
  echo 'end'
  echo 'open Submodule'
  sed -n '/^theorem untwisted_floor /,/^    {L :/p' "$floor" | sed 's/untwisted_floor/conditional_floor/'
  # Convert each final result colon into a dependent function arrow.
  sed -n '450,456p' "$twisted" | sed '1s/^lemma \([^ ]*\) /    (\1 : ∀ /; s/) :$/),/; s/ := by$/)/'
  sed -n '225,226p' "$heights" | sed "1s/^lemma [^ ]* /    (product : ∀ {c c' : ℝ} /; s/) : -c/), -c/; s/ := by$/)/"
  for spec in '294,295p upper' '330,332p append'; do
    sed -n "${spec% *}" "$twisted" |
      sed "1s/^lemma [^ ]* /    (${spec#* } : ∀ {S : Type} [Fintype S] [DecidableEq S] /; s/) :$/),/; s/ := by$/)/"
  done
  # The hypotheses are local functions, so use direct calls in place
  # of the three method calls. The fourth call already uses direct syntax.
  sed -n '/^    (inj :/,/^end New.TwistedLattice/{ /^end /!p; }' "$floor" |
    sed 's/hc.sumElim (z := z) (h := 0)/append (z := z) (h := 0) hc/;
         s/height.neg_le_of_norm_map_le ne bound.norm_map_det_gram_le/product height ne (upper bound)/'
  printf '%s\n' 'end TwistedLattice' 'end New' 'end'
} > "$root/ConditionalFloor.lean"

cat > "$root/Check.lean" <<'LEAN'
import ConditionalFloor
#print axioms New.TwistedLattice.conditional_floor
#print axioms New.TwistedLattice.IndexLe.extend
#print axioms New.TwistedLattice.select
#print axioms New.TwistedLattice.select_of_spread
#print axioms New.TwistedLattice.select_images
#print axioms New.TwistedLattice.reserve_average
#print axioms New.TwistedLattice.compare_at_rank
#print axioms New.TwistedLattice.log_price
#print axioms New.TwistedLattice.compare_images
#print axioms New.TwistedLattice.round_loss
LEAN

lake env bash -eu -c '
  root=$1
  export LEAN_PATH="$root:$LEAN_PATH"
  opts=(-R "$root" -DmaxHeartbeats=4000000 -DmaxSynthPendingDepth=3
        -DautoImplicit=false -DrelaxedAutoImplicit=false)
  for mod in New/Reduction/Lattices/TwistedLattice New/Spanning/SecondMoment/FewTranslates RelativeIndex ConditionalFloor; do
    lean "${opts[@]}" -o "$root/$mod.olean" "$root/$mod.lean"
  done
  leanchecker -v RelativeIndex ConditionalFloor
  lean "${opts[@]}" "$root/Check.lean"
' check-relative "$root"
