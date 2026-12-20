import FixedSep
import IdealPrime

/-!
# Target: uniqueness of strictly convex realizations

`FixedSep.conjecture_strictUniqueness` (`FixedSep/Assembly.lean`), unchanged: for a prime 6-net, two
strictly convex decorated equilateral ideal realizations differ by a proper orthochronous Lorentz
transformation (Rivin's uniqueness theorem in this setting).

    ∀ N : Net, N.IsPrimeSixNet → ∀ R R' : IdealRealization N,
      StrictlyConvex R → StrictlyConvex R' → LorentzEquiv R R'

Definitions: `FixedSep/Statement.lean`. See `README.md`.
-/
