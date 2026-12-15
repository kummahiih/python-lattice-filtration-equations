# CLXXIII — What does the detector keep?

**A source and a sink describe where a signal can travel. To find out what we can recover, specify what happens where the signals meet.** This is a useful question about category equations and the Fourier information in a lattice shell. Run `python -m lattice_filtration_equations.reference_phase`. See the [code](../src/lattice_filtration_equations/reference_phase.py) and [tests](../tests/test_reference_phase.py).

## Same outside, different inside

An object wave arrives at a detector together with a known reference wave. We can combine the waves and measure the brightness, or measure each brightness separately and add the numbers. Both circuits have exactly the same exposed inputs and output.

```mermaid
flowchart LR
    O["Object wave"] --> M["Mix waves"]
    R["Reference wave"] --> M
    M --> D["Measure brightness"]
    O --> P["Measure object"]
    R --> Q["Measure reference"]
    P --> S["Add readings"]
    Q --> S
```

The two rightmost boxes are alternative implementations of the same output port. The first circuit keeps interference, the second loses it.

```pycon
>>> from lattice_filtration_equations.reference_phase import wiring
>>> from lattice_filtration_equations.semantics import context_equal
>>> mix, apart = wiring()
>>> sorted(mix.sinks), sorted(mix.sources)
(['object', 'reference'], ['reading'])
>>> (mix.sinks, mix.sources) == (apart.sinks, apart.sources)
True
>>> sorted((e.source, e.sink) for e in mix.operations)
[('mix', 'reading'), ('object', 'mix'), ('reference', 'mix')]
>>> context_equal(mix, apart)
False

```

The [pinned operator](https://github.com/kummahiih/python-category-equations/blob/77fe468c8b05159eb74de25540d649afc9f26395/category_equations/term.py#L47-L116) joins the left term's `.sources` to the right term's `.sinks` for ordinary vertices. For the whole product the exposed left set is called `.sinks` and the right set `.sources`. Keep those names separate from the physical direction of travel. In `(obj + ref) * C("mix") * out` the plus groups two terms. The numerical addition of waves is separately assigned to the mixing node. Repeating an identical graph edge does not double a wave. The final square is nonlinear, outside the integral linear-map layer.

## A one-shell experiment

On the integer line take the two points of squared length one. Attach weights $a$ at $+1$ and $b$ at $-1$. The ordinary unweighted theta coefficient is two. The **weighted** coefficient $a+b$ still forgets which side carried which weight. Imagine comparing $(3,1)$ and $(1,3)$. Both give four.

Keep the positions long enough to attach opposite phase turns at the two points. The labelled shell sum is

```math
z(t)=a e^{2\pi i t}+b e^{-2\pi i t}.
```

Swapping the weights conjugates this sum for every real $t$, so even a complete picture of the brightness $|z(t)|^2$ cannot tell the two apart. At a quarter turn the two waves point straight up and down. The sum is $i(a-b)$. Here are the two possible signals with the same unit reference pointing up.

| Weights | Signal | Brightness alone | Add readings | Mix first, then measure |
| --- | --- | ---: | ---: | ---: |
| 3 and 1 | Up 2 | 4 | 5 | 9 |
| 1 and 3 | Down 2 | 4 | 5 | 1 |

A detector measures the squared length of the resulting arrow. Adding an upward step makes the first arrow longer and the second shorter. A horizontal step gives five for both. **The reference orientation matters even when the entire graph stays fixed.**

```pycon
>>> from lattice_filtration_equations.reference_phase import amplitude, intensity, coherent, separate, recover
>>> signals = [amplitude(a, b, 1) for a, b in ((3, 1), (1, 3))]
>>> signals
[(0, 2), (0, -2)]
>>> [intensity(z) for z in signals]
[4, 4]
>>> [separate(z, (0, 1)) for z in signals]
[5, 5]
>>> [coherent(z, (1, 0)) for z in signals]
[5, 5]
>>> [coherent(z, (0, 1)) for z in signals]
[9, 1]
>>> recover(4, 4, 9), recover(4, 4, 1)
((3, 1), (1, 3))

```

## What agreement is being tested?

Write the reference as $u+iv$ with integer components. The difference between the two coherent readings, before and after the swap, is

```math
\bigl(u^2+(a-b+v)^2\bigr)-\bigl(u^2+(b-a+v)^2\bigr)=4v(a-b).
```

For $v=0$ the two paths agree globally. For any nonzero $v$ they agree exactly on the diagonal $a=b$. This example has a linear difference because the quadratic terms cancel. In general comparing two nonlinear readings need not give a sublattice.

With reference $i$, subtracting the bare reading and one from the coherent reading gives twice the signed difference. Together with the signed shell total this recovers both weights. All three inputs to `recover` are supplied. Without the total, $(3,1)$ and $(4,2)$ have identical signals at the chosen frequency. Without the bare reading, $(2,2)$ and $(1,3)$ both have total four and aligned reading one. A known reference added **after** discarding the signal cannot restore it. A general complex signal needs enough independent measurements to determine both components.

This is the interference calculation behind reference measurements. It is an ideal finite example with known phase, no noise and no optical propagation. The extra positional data are unavailable from an ordinary theta series alone. There is no theta lift here.

## Can the boundary carry the interior?

Put values on three equally spaced sites. Reading the endpoints of $(3,2,1)$ and $(3,9,1)$ gives the same pair. No decoder using those endpoints can recover both interiors. Require instead that the middle value equal the mean of its neighbours. Now the endpoints determine the whole path, and the extension has integer values exactly on the [parity lattice](joint-projectors.md#the-two-point-test).

```pycon
>>> from lattice_filtration_equations.reference_phase import harmonic_extension
>>> harmonic_extension(3, 1)
(3, 2, 1)
>>> harmonic_extension(3, 0)
Traceback (most recent call last):
...
ValueError: No integer midpoint

```

Extension followed by restriction returns the input on admissible boundaries. Restriction followed by extension returns the original triple precisely on the constrained triples. This gives mutually inverse group maps between those domains. It imposes no isometry. This is an elementary boundary value problem.

## A test of the holographic principle analogy

In gravity the holographic principle concerns the information allowed by a geometric surface, under appropriate spacetime conditions. An information bound by itself is weaker than a reconstruction rule. Here is a deliberately classical test with a fixed budget of one bit per site and **one** observation of the rim.

A three-by-three square has nine sites. There are 512 binary configurations and 256 possible eight-bit rims. Whatever encoder we choose, eight bits cannot distinguish all 512 patterns. For literal restriction each rim hides exactly two choices of centre. In a larger $n$ by $n$ grid with $n\ge2$ there are $n^2$ sites but only $4n-4$ rim sites. Counting ports alone gives no such bound if each can carry arbitrarily many bits or repeated readings.

Add a local rule. The centre must equal the average of its north, south, east and west neighbours. In a binary square those four neighbours must now all agree, the four corners are free, and the centre follows. Exactly 32 full squares remain. Each can be recovered from its rim. The rule removed choices. It did not squeeze nine arbitrary bits into eight.

```pycon
>>> from lattice_filtration_equations.reference_phase import square_extension
>>> rim = (0, 1, 0, 1, 1, 0, 1, 0)
>>> square_extension(rim)
(0, 1, 0, 1, 1, 1, 0, 1, 0)
>>> square_extension((0, 1, 0, 0, 0, 0, 0, 0))
Traceback (most recent call last):
...
ValueError: No integer centre

```

For integer data, a rim extends exactly when the four neighbours sum to a multiple of four. This is a subgroup of index four because one neighbour alone realizes every residue. Restriction identifies the lattice of solutions with that subgroup. Compare [the cube](cube-filtration.md), where a full face average occurs alongside signed averages.

**A reusable test for category equations.** Specify the allowed interiors and a map from them to observable port data. A decoder on attainable observations exists exactly when two allowed interiors with the same observations must coincide. For linear observations on a lattice this asks whether the kernel is zero. For a finite record, first count the possible records. Even perfect recovery of states in a known circuit need not identify the hidden circuit itself. This is classical reconstruction under constraints. It proves no gravitational entropy bound.

## Where the analogy stops

* **Global information.** Each sampled wave involves both sites. Coverage of the sites says nothing about whether one sample, a cropped record or even all intensities are sufficient. Exhibit a decoder on specified data or produce two indistinguishable inputs.
* **Filtrations.** The [cube calculation](cube-filtration.md) gives nested domains of integral signals. Full rank alone does not make one level a lossless description of another. Even the shortest line can change when the metric changes. A phase plot has no general rule for finding the canonical chain.
* **Physics.** Optical interference, solving a boundary value problem and a proposed duality between quantum theories are different claims. An encoding theorem would have to name the allowed states, observables and reconstruction map. The graph by itself supplies none of the physical hypotheses for holographic duality.
* **Visual use.** Show the arrows meeting before squaring, or mark the pairs of inputs the detector confuses. A decorative fringe pattern hides the question.

See the [source notes](theta-source-index.md#interference-and-boundaries) for the actual optical and theoretical physics references. [ReferencePhase.lean](../lean/ReferencePhase.lean) checks the reading gap, its exact zero set, the reconstruction identities and the midpoint and square divisibility conditions. The Fourier interpretation and limits are written arguments. The Python tests include 289 signed weight pairs, 25 reference vectors per pair, 121 boundary pairs and all 512 binary squares.
