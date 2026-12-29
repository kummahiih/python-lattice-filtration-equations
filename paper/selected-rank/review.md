# Referee checks on the selected-rank paper

[Updated manuscript](selected-rank.pdf) · [Primary references](references.bib) · [Manuscript proof guide](https://github.com/kummahiih/grh-lean-selected-rank/blob/b738c6420e2011a7289d6441b3a15de5337eaa4b/PROOFS.md) · [58 short checks at that revision](https://github.com/kummahiih/grh-lean-selected-rank/blob/b738c6420e2011a7289d6441b3a15de5337eaa4b/results/lean.txt) · [Full checks](../../research/upstream/selected-replay.md#full-checks-in-the-verification-project)

Revised 29 December 2026. This is an internal mathematical review. Separate AI
reviewers traced the two editions, checked related work and challenged
the proofs. The checks below give independent derivations and record
the limitations that survived revision. No human referee or author
approval is implied.

The published v2 paper lists the revised readable replacement as pending
on page 13. The [subsequent build log](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/results/full.txt) records its successful
completion through `Main`.

## Does the sieve really lead to the comparison?

The revision gives a mathematical route to the proof. It makes no claim
that the upstream authors used this route. Here are the checks that
separate exact identifications from changes of model.

- **Ordered sieve.** The equation uses flat terms. On every label the
  three tests exclude an outside choice, a repeated choice and an
  omitted new target. This forces the difference of the two rows.
  The [term calculation](verify.py) agrees
  with the independent set enumeration on all 4,096 possible trials.
  The trial is accepted only if both exposed label sets and the arrow set
  are empty. This is the forward problem of pruning a row.
- **Linear selection.** On axes, projecting away the old span is exactly
  deletion of old coordinates. For general vectors, distinct candidates
  can have the same class. The basis in the quotient need not be unique.
  Choosing its representatives from the short list preserves shortness.
- **Two spaces.** In the 150 site coordinates the union is the support
  of the sum of five projections. Its nonzero multiplicities are twenty
  ones and five twos. In the 30 occurrence coordinates the disjoint
  indicators have those multiplicities as their squared lengths.
  The nonzero spectra agree. The product is 32 and the sum of squares is
  40. Cauchy–Binet gives the minimum squared volume at each rank, with
  the first twenty axes attaining the minimum at the break. The overlap
  estimate alone certifies 23 directions. The table gives 25. The average
  over the three remaining shifts comes from the table.
- **Cost.** The fractions on axes 27 and 75 are added to the model.
  The new vector modulo the old lattice has order three. The two
  inclusion paths induce the same map on coordinate columns. The
  separate clearing matrix acts on the list of vectors and has
  determinant six. Testing the map equality and the Gram determinant
  separately guards against treating the graph as a metric certificate.
- **Arithmetic.** The sieve gives neither the estimate on prime sums
  nor the near-spanning threshold. The new determinant inequality
  concerns a selected family under the hypotheses of §3. Only C uses
  completion in the short comparison. The default Lean build includes five finite
  sieve lemmas. The Gram projection argument is a written proof.

## Is the extra inequality doing real work?

Eliminate $H$ first using shortness and the completed lower bound,
with $d=D-M$ and $W=V+2\delta$. One gets the exact upper envelope at
fixed $W$ by saturating both bounds.

```math
r\le E+A+\frac{2\delta}{M}+\frac{dK}{D}-\frac{dW}{MD}.
```

For $d\gt0$ the right side is strictly decreasing in $W$. Its maximum
on the feasible half-line is at zero, even if $K$ is negative. At
$d=0$ it is constant. This verifies the main theorem, the completion
theorem, its slack identity and its necessary and sufficient scalar
budget test. For $K=0$ and $M\lt D$ the choice
$H=-Mu/(D-M)$, $V=DH$, $r=u\gt0$ and $A=E=\delta=0$ violates
the conclusion if one drops $W\ge0$. This also checks the case
$D=M+1$ in the text. No scalar counterexample purports to satisfy
the integral lattice hypotheses.

## Can one take the product formula on an incomplete list?

1. In the plane example the two residue columns modulo six have
   image of order six. Their exterior product has length $1/6$.
   The square is $1/36$. One power of the index would leave $1/6$.
   In general the relevant index is that of the intersection inside
   the chosen lattice, which is finite by a common denominator.
2. Nonvanishing follows from injectivity on the span only. Rationality
   of the coordinate metric is essential to the stated proof. At
   infinity $\sigma(\overline X)=\overline{(c_0\sigma c_0)(X)}$.
   Exterior Cauchy–Schwarz bounds the resulting mixed determinant.
   Treating $\sigma$ as commuting with conjugation would be a gap.
3. At a finite place the row convention gives a conjugated matrix
   on the left and a transpose on the right. Applying $j$ converts
   the norm of the first factor to the norm at $jc_0$. Neither the
   matrices nor the integral modules need coincide. The same
   $e_\ell$ must work at all embeddings, so two determinants cost
   $2e_\ell$. Integrality at only one chosen embedding is insufficient.
4. Only the determinant must be algebraic. A transcendental value
   could be multiplied by integers under automorphisms, contradicting
   the common bound. Over the countable number field, both algebraically
   closed ambient fields have transcendence degree continuum. Extend
   embeddings along transcendence bases. In the compact edition
   compose the finite isomorphisms with the isometric inclusion into
   the completion. For the rational norm, each local product has as
   many factors as the degree, including all complex embeddings.
   Both estimates carry this same degree. No extra two arises at
   infinity. It suffices to sum over the finite support of the norm.
5. The trivial twist is allowed at every prime in both editions.
   In the restricted determinant lemma the same lift occurs in all
   slots. Its volume cancels against itself. The diagonal map in §3
   shows why a nontrivial full-space comparison cannot be restricted
   this way. The revised text explicitly retains the full index
   certificate for C, including the readable simultaneous quantifier
   and the compact per-twist quantifier.

## Do the original A, B and C suffice?

Use the original spanning set in each edition and take a basis
*from* its images. The common logarithmic bound survives this choice.
For $B=\log b\ge128$, $D/M\le2$ and both logarithms are at most
$3B$. Hence twice the index per selected form costs at most $120E$
or $60E$. Add $4E$ and compare with $BE$. There is no step bounding
$H$, $|H|$ or $|H-r+E|$. The bound on height here means the separate
product-formula statement about the Gram determinant.

The upstream arithmetic statements and the geometric structure of
their lifts are external inputs. The two definitions of the weight,
the jet order and the main term are given separately in §9. The
readable sign chain is used in the original comparison. The production
of its inputs retains the separate jet estimate. The changed proof
never calls the original final inequality. The compact project has
its own crude bound and its own index convention. Successful
elaboration of either adapter would give no check of the other.

## Does the optional selection argument survive the last step?

- A triangular clearing matrix multiplies determinants. Its lower
  left block need not vanish, but it must have integral entries.
  For the application, using zero there and summing the prime
  budgets gives the full index certificate, including when a block
  contains many selected images.
- A step of gain $g$ consumes the last $g$ prices at the current
  deficit. Each is at least the last price. The initial segment
  left at the end has average at least the overall average, with
  zero deficit handled by the sum directly. The price is defined
  below the stopping threshold as well. A jump past that threshold
  is therefore harmless. The integral bounds a right-endpoint sum
  from above. At $h=2s$ the factor is at most $2(2+2B)\le6B$.
- For fixed $n$, sum the logarithmic decrease only up to the
  penultimate step. Midpoint convexity gives the extra margin
  $Lu/2$ in the count, paying for the final $u$ since $L\ge2$.
  If $u\ge1$ feasibility bounds its size at the first step.
  The function $B e^{-2B}$ decreases for $B\ge2$, proving the last
  comparison with $4BM$. This argument would fail for step-dependent
  $n$ without further control.
- The readable restriction costs at most $nb^{-8}$ dimensions.
  The compact composite has image inside the ramified image.
  In both cases choose the new vectors among actual short images
  projecting to a quotient basis. Dimension alone cannot certify
  shortness of arbitrary lifts. The retained readable count also
  gives $6ME$ directly. The compact concave potential contains a
  reserve, but keeping that inequality alone gives a leading
  coefficient of ten. It does not imply the six.
- Before rounding in C, the compact squaring doubles *both* the
  completed estimate and the contribution from the inverse ratio.
  Dividing by two leaves the quoted cost. With $h=D/(b x_1^2)$
  the ratio $s/h$ is at most $1/2$. The numerical bound uses
  $2(1+2\cdot10^{-6}+(2+\log 2)/128)\lt2.1$.
  Thus the two error terms add to at most $4.2E+3b$ on top of
  $E+A\le3E$. This explains the conditional $8E$. The older
  denominator would still suffice for this rounded constant.
  Changing the stopping point requires the intermediate comparison,
  since the final rank need no longer satisfy the stated C.

## How do the projections and prime weights enter?

The estimate in §9.1 requires two assumptions. Cauchy–Schwarz bounds the
mean squared projection by $n\sqrt{\alpha(1+\varepsilon)}$. On the preimage
of the old span, projecting to the old span and projecting to the target
agree. The assumed lower bound on squared length there contributes exactly
one further $\varepsilon n$ to the upper bound on the preimage dimension.
Arithmetic estimates are still needed to meet both assumptions.

In §9.2 reduction of unit classes modulo $q$ is a homomorphism. Its
kernel is the set of top places. Multiplication by a unit carries this
kernel bijectively to one coset. A positive integer congruent to one
modulo $q$ is a unit modulo $N$ since both moduli have the same prime
divisors. Nonunits have been assigned the identity, which differs from
minus one since $q\gt2$. Thus the correction counts each designated
place exactly once or counts none. Only the nominal weight enters this
count. For the constant, the logarithmic derivative of the regularized
zeta function at one is Euler's constant. The remaining shift by minus
one is part of the normalization.

In the modulus-nine example the four rows give coefficients
$6/5$, $7/10$, $1/4$ and $3/70$ before weighting. Multiplying by
the prime weight kills the row for 4 because 4 is a square modulo 11.
The row for 7 has weight $2\log 7$. In the centered identity, the
coefficient of $\log(x/x_1)$ after multiplying by the number of top
places is $-\lvert T_b\rvert/\varphi(q)$. The sign follows by subtracting
the expected sum. This agrees with a separate expansion of the mean
of the log weights. The program checks 1,620 coefficients before weighting.

## Checks specific to the revision

- The opening states all three inequalities. The completion theorem
  restates them with the extra term charged only in the completed
  lower bound. In the example at the end of §8 one can keep the error
  positive and still see why the arithmetic lower bound is essential.
- The compact certificate bounds every finite subsum. At a prime choose
  the trivial twist and one embedding. Integrality bounds the determinant
  norm by one. The lower bound forces a nonnegative prime charge. In the
  reverse direction, extension by zero takes a finite sum to the sum on
  its prime subset. No charge at a nonprime is assumed nonnegative.
- Comparing the two v1 snapshots gives differences only in article files.
  Every earlier Lean source at the integration revision is unchanged.
  The revised readable patch passed its own full check. The new
  CompactBudget module belongs to the reduced check only.
- The three arcs splitting at 27, 75 and 123 are in the published
  third edition of the quantum paper, proof of Theorem 6. The translation
  calculation here is separate. The residue-class count in §9.3
  re-expresses Rubinstein (9.7) and the proof of Holtz, Lemma 4.1.
  Banks uses the centered estimate just before (8.3).
- In Banks the squared norm and index are in Theorem 7.1, the rank in
  Theorem 7.2 and the completed lower bound in Theorem 7.3. Proposition
  8.1 enlarges the positive term before division. Rubinstein (9.16)
  retains the selected rank in one error term. This explains the different
  old constants on page 8. Both calculations assume the sign of the height.

## Prior work and disposition

Nelson’s Theorem 5.4.3 already gives the independent-family determinant
bound. His hint to Problem 42.1.5 uses positivity of the main height.
The present comparison uses the former at the latter step. The example
of Rozsavolgyi with Claude in Workshop 5 tests a different omitted
hypothesis. Its numbers give the first instance of our scalar family. Both precedents are now credited in the paper.

The [bibliography](references.bib) lists the papers used for comparison
and the two published sieve examples. Banks's Theorems 7.1–7.3 give
the readable hypotheses. The compact bounds and the optional intermediate
estimates are separately stated assumptions. Brox's terminal
identity implies the displayed adjoint identity by taking the
adjoint product and dividing by the squared modulus of the scalar.
Taking determinants on the selected span gives the ratio in §8.
The integral, operator and signed estimates would still need proof.
Holtz also separates the signed arithmetic input. Neither route is
needed when C is retained.

**Assessment.** This is an expository simplification of the last comparison
in the RH proof. The completion coefficient is optimal under the scalar
hypotheses. Priority and arithmetic optimality remain open. The compact
replacement and the separate Poincaré application passed the full checks.
The revised readable replacement also passed through `Main` with nine
axiom reports, including the revised inequality and the five public
conclusions. The verification guide records the scope of each job.
