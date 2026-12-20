# Neoplatonic solids in Lean

[Zenodo archive (v0.1.0, DOI 10.5281/zenodo.25437183)](https://doi.org/10.5281/zenodo.25437183)

A **6-net** is a triangulation of the sphere in which at most six edges meet at each vertex. We prove in Lean that every 6-net admits an embedded realization by ideal triangles in hyperbolic space. The vertices lie at infinity, and one can choose a horosphere at each vertex so that the truncated edges all have the same length. For a prime net, meaning every three-edge cycle bounds a face, the realization given by the proof is strictly convex.

We also prove a finite-radius result for prime 6-nets. Assign a positive radius to each vertex and prescribe each edge length as the sum of its endpoint radii. Scaling all radii by a sufficiently large common factor gives a continuous branch of strictly convex hyperbolic realizations. After rescaling their hyperboloid coordinates, they approach an ideal realization. At each sufficiently large scale the branch is unique up to congruence among realizations in a fixed neighborhood of that limit. General finite-radius existence and uniqueness and their Euclidean counterparts remain open in this formalization.

## Lean

```sh
lake exe cache get
lake build Lob Packing FixedSep IdealPrime FiniteRadius Targets Euclidean NonSP Checkpoint \
  Lob.L1 Packing.Octahedron.FinalAssembly
```

| Result | Lean declaration |
| --- | --- |
| Embedded ideal existence for every 6-net | `IdealPrime.Nonprime.ideal_six_net_embedded` |
| Strictly convex ideal existence for prime 6-nets | `IdealPrime.idealPrime` |
| Near-ideal branch and local uniqueness | `FiniteRadius.nearIdealBranch` |

## Background

Doyle and Ellison [1] studied equilateral realizations of 6-nets and proved Euclidean existence for all 6-nets with up to 50 vertices using computer-assisted methods. Rivin's characterization of convex ideal polyhedra [2] underlies the proof for prime nets. The extension to all 6-nets cuts along separating triangles and places the prime pieces so their original faces form an embedded sphere.

Thanks to the Lean and Mathlib contributors, to Claude, GPT, DeepSeek, and GLM for contributions to the research, and to Anthropic and OpenAI for supporting the research program.

## References

1. Peter Doyle and Matthew Ellison. *Neoplatonic solids*. arXiv (2026). DOI [10.48550/arXiv.2607.26363](https://doi.org/10.48550/arXiv.2607.26363)
2. Igor Rivin. *A characterization of ideal polyhedra in hyperbolic 3-space*. Ann. of Math. 143 (1996), 51–70. DOI [10.2307/2118652](https://doi.org/10.2307/2118652)
