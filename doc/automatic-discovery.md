# Worked examples V: discovering coupled canonical stages

The preceding [coupled examples](coupled-lattice-examples.md) supplied
the mixed basis by hand. This experiment automatically proposes bases
and verifies the resulting flags. It is not a general higher-rank
canonical filtration algorithm.

## 24. Generate the mixed stage from the Gram matrix

Split the supplied coordinate basis into consecutive pairs. In the
current quotient, try each coordinate pair and each sum or difference
of matching generators from two pairs. Replacing one pair by this
combination and retaining the other is unimodular. Each accepted
prefix therefore remains saturated. Evaluate each proposed pair in
the actual projected metric, test its exact rank-two semistability
and order proposals by squared covolume. Backtrack if a later
quotient fails the strict slope condition.

    >>> from lattice_filtration_equations.coupled_examples import block_gram
    >>> from lattice_filtration_equations.discovery import discovered_diagram, discover_block_flag
    >>> g=block_gram(((4,3),(3,4)))
    >>> r,chain=discovered_diagram(g)
    >>> r.stop_reason
    'certified'
    >>> r.steps[0].combination
    (1, -1)
    >>> r.steps[0].generators
    ((1, 0, -1, 0), (0, 1, 0, -1))
    >>> [str(q.det_squared) for q in r.certificate.quotients]
    ['12', '147/4']
    >>> r.certificate.canonical
    True
    >>> print(chain)
    C(L0) * C(L2) * C(L4)

The negative coupling gives a sum rather than a difference:

    >>> r=discover_block_flag(block_gram(((4,-3),(-3,4))))
    >>> r.steps[0].combination
    (1, 1)
    >>> r.steps[0].generators
    ((1, 0, 1, 0), (0, 1, 0, 1))
    >>> r.certificate.canonical
    True

The labels in the chain refer to prefixes of the discovered adapted
basis. Geometry proposes the stages; the exact quotient certificate
establishes that they are canonical. The symbolic chain communicates
the resulting structure without displaying every rejected basis.

## 25. Larger examples and limits

    >>> k=((2,1,1),(1,5,2),(1,2,10))
    >>> r,chain=discovered_diagram(block_gram(k))
    >>> [str(q.det_squared) for q in r.certificate.quotients]
    ['12', '243/4', '243']
    >>> print(chain)
    C(L0) * C(L2) * C(L4) * C(L6)

The unit tests also permute the coordinate pairs and recover the same
successive quotient covolumes. The candidate generator assumes paired
coordinates; it does not search arbitrary unimodular basis changes,
higher-rank quotient blocks, or all primitive sublattices.

    >>> r,chain=discovered_diagram(block_gram(((4,0),(0,4))))
    >>> r.found, r.stop_reason, chain
    (False, 'no_certificate', None)
    >>> r=discover_block_flag(g,max_candidates=1)
    >>> r.found, r.stop_reason, r.examined
    (False, 'candidate_budget', 1)

The first failure is expected: the uncoupled equal-slope components
form one rank-four block, outside the search's rank-two quotient
restriction. Neither failure proves that the lattice is semistable.
The candidate budget counts evaluated metrics. The certifier checks
all returned flags, including unimodularity and projected determinant
identities; it is not bounded by the candidate count.

## 26. Improve the symbolic solver using the existing algebra

The original category-equations search can now optionally reconstruct
a simple chain or a one-layer diamond from its frozen edges, checking
the upstream exposed interfaces and graph equality. Use the new
`Equal.factor_diagram` rule or enable it in `EquationMap`. The
default rewrite rules and original documentation traces remain intact.

    >>> from lattice_filtration_equations.coupled_examples import coupled_diagram
    >>> from category_equations import EquationMap, simplify, Equal
    >>> d=coupled_diagram()
    >>> print(Equal.factor_diagram(d.selected,d.I,d.O,d.C))
    C(Z) * C(W) * C(L)
    >>> m=EquationMap(d.I,d.O,d.C,structural=True)
    >>> result,path=simplify(d.selected,1,m)
    >>> print(result)
    C(Z) * C(W) * C(L)
    >>> len(path)-1
    1

This step reconstructs a contextually compatible graph expression; it
does not pretend to be a sequence of elementary algebraic identities.
The upstream rule rejects unsupported shapes and category-valued atoms.
The e-graph additionally verifies contextual equality before every merge.

    >>> from lattice_filtration_equations import saturate
    >>> old=saturate(d.selected,max_rounds=3,max_nodes=1000)
    >>> new=saturate(d.selected,max_rounds=3,max_nodes=1000,structural=True)
    >>> old.cost,new.cost
    (26, 5)
    >>> print(new.expression)
    C(Z) * C(W) * C(L)
    >>> new.verify()
    True
    >>> any(w.rule=="structural-diagram" for w in new.witnesses)
    True

The opt-in rule is independent of lattice guidance, so compare tuned
and untuned versions of each mode under the same budgets. It does not
establish a runtime speedup or general optimality. It addresses a
specific gap revealed by the human-written equations.

Run:

    python -m lattice_filtration_equations.discovery

The output shows candidate choices, certificates and solver comparisons.
The geometric search and graph reconstruction are separate algorithms.

## Continue

[Collective relations and unpaired discovery](collective-relations.md).

**Python example source:** [`discovery.py`](../src/lattice_filtration_equations/discovery.py)
