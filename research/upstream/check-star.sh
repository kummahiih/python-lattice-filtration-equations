#!/usr/bin/env bash
# Prepare an isolated comparison experiment at the pinned upstream revision.
# Example: bash check-star.sh /path/to/grh-lean grh /tmp/selected-readable --build
# Use a fresh destination on each run. No upstream checkout or Lake cache is edited.
set -euo pipefail
proof=$(cd "$(dirname "$0")" && pwd)
repo=${1:?supply grh-lean/}
edition=${2:?choose grh or grh-compact}
dest=${3:?supply a new destination directory}
case "$edition" in grh|grh-compact) ;; *) exit 2 ;; esac
case ${4:-} in ""|--build) ;; *) exit 2 ;; esac
rev=72fead102f663d5c7a407964a13dc0cf9d977207
git -C "$repo" cat-file -e "$rev^{commit}"
mkdir -- "$dest"
git -C "$repo" archive "$rev" LICENSE "$edition" | tar -xf - -C "$dest"
cd "$dest/$edition"
cp "$proof/SelectedRank.lean" src/New/SelectedRank.lean
if [[ $edition == grh ]]; then
  sed '1s/^import RelativeIndex$/import New.Reduction.Lattices.TwistedLattice/' \
    "$proof/Untwisted.lean" >src/New/Untwisted.lean
  # The two intervals exclude jetSize_mem_Icc.
  sed '6,10d;184,230d;251,296d' src/New/Reduction/PrimeSums.lean > edited
  mv edited src/New/Reduction/PrimeSums.lean
  main=src/New/Reduction/MainInequality.lean
  {
    echo 'import New.SelectedRank'
    echo 'import New.Untwisted'
    sed -n '1,2p;78,129p' "$main"
    cat <<'LEAN'
  have allow (ι : PrimePadicIso) : D.targetLattice.IsAllowed ι.prime 1 := by
    change Nat.Coprime ι.prime (1 : D.MFoldTwist).normQ
    simp [TameChar.normQ, toAutChar_one_and_toTwist_one_and_Q_one]
  have floor := TwistedLattice.untwisted_floor (injective_lift_targetLattice (D := D) 1)
    allow h_indep h_index h_cov
  refine SelectedRank.finish (J := indexPerDim) (E := loss) (H := D.mainAmount)
    (Nat.cast_pos.2 h_dim_pos) hn_le h_many D.le_of_hasLogBound le_rfl floor
    (integral_forms_long h_indep h_many h_index h_cov) ?_
  exact D.le_of_hasLogBound

end New
LEAN
  } > edited
  mv edited "$main"
  names='mainAmount_nonneg|le_mainAmount|directionAmount_mem_Icc|jetSize_sub_primeSum_mem_Icc|primeSum_mem_Icc|primeSum_le|lambdaKResidueClass_mul_posPart_le_ite'
  changed=("$main" src/New/Reduction/PrimeSums.lean)
  check=New.star_inequality
else
  cp "$proof/CompactFloor.lean" src/New/CompactFloor.lean
  sed '72,83d' src/New/Endgame/ShortAndEnough.lean > edited
  mv edited src/New/Endgame/ShortAndEnough.lean
  long=src/New/Endgame/LongForms.lean
  {
    echo 'import New.CompactFloor'
    cat "$long"
    cat <<'LEAN'

include i I hV in
lemma Data.selected_floor : 0 ≤ V + 2 * δ := by
  obtain ⟨e, he, carry⟩ := I
  refine compact_selected_floor (D.Θ 1) (by simp) i
    (fun _ ↦ norm_map_det_gram_le hV) he (fun _ j ↦ (integralForms ⟨j⟩).carrier)
    (fun ι j _ a _ b ↦ ?_) (fun ι j ↦ ?_)
LEAN
    # Reuse the stabilizer argument of the chosen edition verbatim.
    sed -n '56,58p' "$long" | sed '1s/^  /  · /; 2,3s/^/  /'
    cat <<'LEAN'
  · have ok : Nat.Coprime ι.1 (1 : D.MFoldTwist).levelNorm := by
      simp [Data.TameChar.levelNorm, Data.twist_one_spec]
    obtain ⟨m, hm, hy⟩ := carry _ ⟨j⟩ 1 ok
    refine ⟨(algebraMap ..).mapMatrix m, ?_, ?_⟩
    · simpa [← RingHom.map_det, -RingHom.mapMatrix_apply] using hm
    · simpa using! hy
LEAN
  } > edited
  mv edited "$long"
  main=src/New/Main.lean
  {
    echo 'import New.SelectedRank'
    sed -n '1,3p;24,25p;117,123p' "$main"
    cat <<'LEAN'
  have rank : (n : ℝ) ≤ D.rowDim := by simpa using i.fintype_card_le_finrank
  refine SelectedRank.finish (E := D.logB * D.budget) (H := D.mainHeight)
    (J := 5 * log (1 + D.b ^ 2) * D.budget) d0 rank big D.le_of_hasLogBound
    (index.trans_eq (by ring)) (selected_floor i I short) (integral_forms_long i big I short) ?_
  exact D.le_of_hasLogBound
LEAN
    sed -n '146,$p' "$main"
  } > edited
  mv edited "$main"
  names='abs_mainHeight_add_remainder_le'
  changed=("$main" "$long" src/New/Endgame/ShortAndEnough.lean)
  check=star_inequality
fi
# Identify every altered upstream source, leaving license and notice files intact.
for file in "${changed[@]}"; do
  printf '\n-- Modified locally for the selected-rank comparison experiment.\n' >> "$file"
done
# Fail on any explicit residual reference in the edited Lean sources.
if grep -rEn --include='*.lean' "\b($names)\b" src; then
  echo 'Inspect residual references before building.' >&2
  exit 1
fi
printf 'Prepared %s at %s\n' "$edition" "$PWD"
if [[ ${4:-} == --build ]]; then
  lake exe cache get
  lake build
  printf 'import Main\n#print axioms %s\n' "$check" > CheckSelected.lean
  lake env lean CheckSelected.lean
  lake env lean scripts/PrintAxioms.lean
fi
