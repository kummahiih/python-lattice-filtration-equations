#!/usr/bin/env bash
# First replay selection and the floor with unmodified imports. The optional
# second stage also imports the arithmetic and determinant developments.
set -euo pipefail
proof=$(cd "$(dirname "$0")" && pwd)
cd "${1:?supply the path to grh-lean/grh}"
case ${2:-} in ""|--application) ;; *) echo "expected --application" >&2; exit 2 ;; esac
rev=72fead102f663d5c7a407964a13dc0cf9d977207
test "$(git rev-parse HEAD)" = "$rev"
git diff --exit-code "$rev" -- src lake-manifest.json lakefile.toml lean-toolchain
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT
cp "$proof"/{RelativeIndex,Untwisted,Poincare}.lean "$root/"
cat > "$root/Check.lean" <<'LEAN'
import Untwisted
#print axioms New.TwistedLattice.select_images
#print axioms New.TwistedLattice.compare_images
#print axioms New.TwistedLattice.round_loss
#print axioms New.TwistedLattice.untwisted_floor
LEAN
cat > "$root/Apply.lean" <<'LEAN'
import Poincare
#print axioms New.Data.index_full_source
#print axioms New.Data.selected_inequality
LEAN
replay() {
  lake env bash -eu -c '
    root=$1
    check=$2
    shift 2
    export LEAN_PATH="$root:$LEAN_PATH"
    opts=(-R "$root" --tstack=400000 -DmaxHeartbeats=4000000 -DmaxSynthPendingDepth=3
          -DautoImplicit=false -DrelaxedAutoImplicit=false)
    for mod in "$@"; do
      lean "${opts[@]}" -o "$root/$mod.olean" "$root/$mod.lean"
    done
    leanchecker -v "$@"
    lean "${opts[@]}" "$root/$check.lean"
  ' check-full "$root" "$@"
}
lake build New.Reduction.Lattices.TwistedLattice New.Spanning.SecondMoment.FewTranslates
replay Check RelativeIndex Untwisted
if [[ ${2:-} == --application ]]; then
  lake build New.Reduction.ShortAndEnough New.Determinant.Twist.LongForms
  replay Apply Poincare
fi
