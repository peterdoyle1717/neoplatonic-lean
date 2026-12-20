import FixedSep
import IdealPrime

/-!
# Target: existence and uniqueness for every prime 6-net

`FixedSep.conjecture_allPrimeSixNets` (`FixedSep/Statement.lean`), unchanged: every prime 6-net has a
strictly convex decorated equilateral ideal realization, and every convex one is Lorentz-equivalent
to it.

    ∀ N : Net, N.IsPrimeSixNet → IdealExistence N

`Targets.allPrimeSixNets_of_parts` (`Targets/Bridge.lean`) derives it from the other two targets.
See `README.md`.
-/
