import IdealPrime.Informal.Assembly
import IdealPrime.CoreReal
import IdealPrime.SecondProof

/-!
# The informal-proof version with Rivin's existence theorem discharged

`rivinExistence` (CoreReal.lean) proves the hypothesis `RivinExistence`. Its proof is outside the informal text and
outside `IdealPrime/Informal/CONCORDANCE.md` and `notes/idealprime/DepCheckInformal.lean`.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg

theorem idealPrime_informal_final : IdealPrimeTarget := idealPrime_informal rivinExistence

theorem idealPrime_informal_final_nondeg :
    ∀ N : Net, N.IsPrimeSixNet → ∃ R : IdealRealization N, StrictlyConvex R ∧ Nondegenerate R :=
  idealPrime_informal_nondeg rivinExistence

theorem idealPrime_second_final : IdealPrimeTarget := idealPrime_second rivinExistence

end IdealPrime
