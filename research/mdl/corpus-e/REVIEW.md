# Score-blind review of the two optimized corpora

The [operation map](OPERATION-MAP.md) fixes the entire paired
workload. Both packets have the same supplied factor data, target
statements and common mathematical identities. Neither pays for an
expanded basis or whole Gram matrix when that is unnecessary.
Conventional uses one named locality lemma based on symbolic
blocks and sparse updates. Graph-from-D uses one named locality
lemma based on weighted row meets and private components, plus
the two charged graph interface rules inherited in substance from D.
Both have a single direct rewrite/reuse pass and this correctness
review. No measurement selected the proof variants.

| Obligation | Review and negative controls |
| --- | --- |
| d01 to d04 | Read only relevant features or matrix blocks; regularizer contributes only on the diagonal. Bridges join the connected coordinate blocks only when a cross pairing is nonzero. S has equal support at both signs, with different orthogonality outcomes. |
| d05 and d06 | Projection subtracts a positive-pivot correction, unlike principal restriction. Name the B affected weights before concluding the negative quotient cross term. Do not lose the zero correction for S(-1). |
| e01 rank and saturation | Only subsets of the supplied basis are claimed primitive. Ranks of the original, quotient, and two-coordinate restriction are distinct obligations. |
| e02 determinant, covolume and degree | Ordinary low-rank update and graph local projection determinant agree exactly; do not identify determinant with covolume. Real Euclidean mean degree has a minus sign and divides by rank. No Arakelov/place formula is imported. |
| e03 quotient determinants | Full determinant after one elimination is a ratio to the pivot; the requested submatrix determinant is a separate two-dimensional value. There is no assumption their ranks or determinants coincide. |
| e04 in stages | The same orthogonal complement gives equality in either order. The bridge's second quotient has positive cross pairing on a different row pair; its pivot product is k^2-1. Equal supports do not remove the need for the S(-1) signed control. |
| e05 dual | The pairings determine the true dual basis, so Gram is the blockwise inverse. Merely reversing edges would not prove it. The verified decomposition is retained, with no arbitrary-basis classification. |

The exact Python tests use an independent dense factor and projected
vectors for all four family/sign cases, several ranks and rational
regularizers. They compare full and local quotient determinants,
one versus two elimination steps, swapped order, the dual determinant,
and positive versus negative fill. Scoped Lean arithmetic checks
sign and cancellation after clearing pivots. It does not formalize
the geometric or whole-corpus argument. This is self-review.

The one paid locality lemma is used, not copied from the packet as
background. In particular the graph proof reuses its two-step
projected block to obtain the affected determinant; the ordinary proof
uses the legitimate shorter rank-one alternative. This is a fixed
equal-opportunity design, not a proof of optimality for either
notation. The primary metric is total encoded bits. There is no
new speed or work claim from these tests; D's separate expansion
diagnostic has a different, smaller workload.
