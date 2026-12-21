# Neoplatonic solids in Lean

Ideal and finite-radius realizations of triangulated spheres.

The Lean speaks for itself. The linked declarations give the exact statements.

This work was done by AI, with some human input. Anthropic and OpenAI provided support.

## Theorems

- Embedded equilateral ideal realization of every 6-net. [`IdealPrime.Nonprime.ideal_six_net_embedded`](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/IdealPrime/NonprimeEmbeddedExistence.lean#L14)
- Strictly convex embedded ideal realization of every prime 6-net. [`IdealPrime.Nonprime.idealPrime_embedded`](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/IdealPrime/NonprimePrimeEmbedding.lean#L135)
- A continuous branch of strictly convex hyperbolic realizations under large common scalings of the radii on prime 6-nets, with uniqueness near the decorated ideal limit. [`FiniteRadius.nearIdealBranch`](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/Checkpoint.lean#L54)

## Conjectures

A 6-net is a triangulated sphere of maximum degree at most six. A sphere-packing metric gives edge `ij` length `rᵢ + rⱼ` for positive vertex radii. The main problems are existence and uniqueness of neoconvex realizations.

| Metrics and nets | Existence | Uniqueness |
| --- | --- | --- |
| Euclidean equilateral, all 6-nets | [`Euclidean.conjecture_p1Existence`](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/Euclidean/Statement.lean#L65) | [`Euclidean.conjecture_p1Uniqueness`](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/Euclidean/Statement.lean#L68) |
| Euclidean packing, positive defects, all 6-nets | [`Euclidean.conjecture_positiveExistence`](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/Euclidean/Statement.lean#L36) | [`Euclidean.conjecture_positiveUniqueness`](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/Euclidean/Statement.lean#L41) |
| Euclidean packing, nonnegative defects, all 6-nets | [`Euclidean.conjecture_existence`](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/Euclidean/Statement.lean#L46) | [`Euclidean.conjecture_uniqueness`](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/Euclidean/Statement.lean#L51) |
| Hyperbolic packing, positive defects, prime 6-nets | [`FiniteRadius.conjecture_existence`](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/FiniteRadius/Statement.lean#L150) | [`FiniteRadius.conjecture_uniqueness`](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/FiniteRadius/Statement.lean#L156) |
| Hyperbolic packing, positive defects, all 6-nets | [`FiniteRadius.conjecture_sixNetPositiveExistence`](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/FiniteRadius/Weak.lean#L22) | [`FiniteRadius.conjecture_sixNetPositiveUniqueness`](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/FiniteRadius/Weak.lean#L27) |
| Hyperbolic packing, nonnegative defects, all 6-nets | [`FiniteRadius.conjecture_sixNetExistence`](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/FiniteRadius/Weak.lean#L32) | [`FiniteRadius.conjecture_sixNetUniqueness`](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/FiniteRadius/Weak.lean#L37) |

For the octahedron and the pentagonal and hexagonal bipyramids, an informal continuation argument from the ideal limit gives hyperbolic realizations with simple vertex links and strict inner support for sphere-packing metrics with positive defects. Lean states two propositions to be proved, the [hyperbolic suspension conjecture](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/Checkpoint.lean#L235) and [existence and uniqueness for these three nets among embedded undented realizations and pancakes](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/FiniteRadius/Statement.lean#L208).

A related question is whether there can be a [positive-defect metric outside the packing class with no Euclidean realization](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/NonSP/Snapping.lean#L22).

## Background

Peter Doyle and Matthew Ellison studied equilateral realizations of 6-nets and proved Euclidean existence through 50 vertices by a computer-assisted argument [1]. Igor Rivin’s characterization of convex ideal polyhedra underlies the ideal realization theorem for prime 6-nets [2].

Børge Jessen’s orthogonal icosahedron, Erich Schönhardt’s twisted octahedron, and Walter Wunderlich’s bistable octahedron provide the background for the examples of nonuniqueness outside sphere packing [3–5]. The release proves equal corresponding edge lengths and labeled noncongruence for the model pairs. The remaining geometric checks are stated in Lean for [Jessen’s icosahedra](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/Checkpoint.lean#L126) and [an octahedral pair](https://github.com/peterdoyle1717/neoplatonic-lean/blob/4dfb4529993492e3d7ff8933f49b6a40ba0aeadc/NonSP/Snapping.lean#L143). See the [interactive Jessen and Schönhardt models](https://math.dartmouth.edu/~doyle/docs/rigidity-examples/).

## Build

With Mathlib [6], run the following commands.

```sh
lake exe cache get
lake build Lob Packing FixedSep IdealPrime FiniteRadius Targets Euclidean NonSP Checkpoint \
  Lob.L1 Packing.Octahedron.FinalAssembly
```

## References

1. Peter Doyle and Matthew Ellison. *Neoplatonic solids*. arXiv (2026). DOI [10.48550/arXiv.2607.26363](https://doi.org/10.48550/arXiv.2607.26363)
2. Igor Rivin. *A characterization of ideal polyhedra in hyperbolic 3-space*. Ann. of Math. 143 (1996), 51–70. DOI [10.2307/2118652](https://doi.org/10.2307/2118652)
3. Børge Jessen. *Orthogonal icosahedra*. Nordisk Mat. Tidsskr. 15 (1967), 90–96. [JSTOR 24524998](https://www.jstor.org/stable/24524998)
4. Erich Schönhardt. *Über die Zerlegung von Dreieckspolyedern in Tetraeder*. Math. Ann. 98 (1928), 309–312. DOI [10.1007/BF01451597](https://doi.org/10.1007/BF01451597)
5. Walter Wunderlich. *Starre, kippende, wackelige und bewegliche Achtflache*. Elem. Math. 20 (1965), 25–32. DOI [10.5169/seals-23921](https://doi.org/10.5169/seals-23921)
6. The mathlib Community. *The Lean mathematical library*. CPP 2020. DOI [10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824)

Neoplatonic solids in Lean archive v0.1.0, DOI [10.5281/zenodo.25437183](https://doi.org/10.5281/zenodo.25437183)
