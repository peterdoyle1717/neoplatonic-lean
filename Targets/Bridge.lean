import FixedSep
import IdealPrime

/-!
# The targets and the full theorem (conditional assembly)

Existence is proved (`IdealPrime.idealPrime : IdealPrimeTarget`). With it, the two open targets
`conjecture_weakToStrict` and `conjecture_strictUniqueness` give `conjecture_allPrimeSixNets`.
-/

namespace Targets

open FixedSep

theorem allPrimeSixNets_of_parts (hW : conjecture_weakToStrict) (hU : conjecture_strictUniqueness) :
    conjecture_allPrimeSixNets := fun N hN => by
  obtain ⟨R, hR⟩ := IdealPrime.idealPrime N hN
  exact idealExistence_of_strictlyConvex hW hU hN hR

/-- Existence for separated nets, from the ideal prime theorem (any `S`; separation is not used). -/
theorem separatedExistence : SeparatedExistenceTarget :=
  ⟨0, fun N hN _ => IdealPrime.idealPrime N hN⟩

end Targets
