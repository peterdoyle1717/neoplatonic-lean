import FixedSep
import IdealPrime

/-!
# Target: weak to strict convexity

`FixedSep.conjecture_weakToStrict` (`FixedSep/Convex.lean`), unchanged: for a prime 6-net, every convex
decorated equilateral ideal realization is strictly convex.

    ∀ N : Net, N.IsPrimeSixNet → ∀ R : IdealRealization N, ConvexRealization R → StrictlyConvex R

Definitions: `FixedSep/Statement.lean`. See `README.md`.
-/
