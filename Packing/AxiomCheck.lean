import Packing
import Packing.MetricControl

/-!
# Controls and axiom audit

This file is checked directly and is not imported by the public `Packing`
root.  The negative controls demonstrate why the corresponding hypotheses
cannot simply be deleted from the implication theorem.
-/

namespace Packing.Controls

noncomputable section

/-- The standard nondegenerate bilinear form on the one-dimensional real
vector space. -/
def realMulForm : LinearMap.BilinForm ℝ ℝ := LinearMap.lsmul ℝ ℝ

example : RadicalFree realMulForm := by
  intro z hz
  simpa [realMulForm] using hz 1

/-! A zero form with the identity bridge satisfies the bridge equation but is
not radical-free. -/

example : MapsFlexesToRadical
    (0 : LinearMap.BilinForm ℝ ℝ) LinearMap.id := by
  intro u w
  simp

example : ¬ RadicalFree (0 : LinearMap.BilinForm ℝ ℝ) := by
  intro h
  have h10 : (1 : ℝ) = 0 := h 1 (by simp)
  norm_num at h10

/-! A nondegenerate form with the zero bridge satisfies the bridge equation,
but bridge injectivity fails. -/

example : MapsFlexesToRadical realMulForm (0 : ℝ →ₗ[ℝ] ℝ) := by
  intro u w
  simp [realMulForm]

example : ¬ Function.Injective (0 : ℝ →ₗ[ℝ] ℝ) := by
  intro h
  have h01 : (0 : ℝ) = 1 := h (by simp)
  norm_num at h01

/-! Positive zero-dimensional-flex control. -/

abbrev ZeroVec := Fin 0 → ℝ

example : Subsingleton ZeroVec := by
  apply subsingleton_of_mapsFlexesToRadical
      (B := realMulForm) (φ := (0 : ZeroVec →ₗ[ℝ] ℝ))
  · intro z hz
    simpa [realMulForm] using hz 1
  · intro u w
    simp [realMulForm]
  · intro u v _
    exact Subsingleton.elim u v

/-! Positive one-sheet control and two failures obtained by dropping source
preconnectedness or source nonemptiness. -/

example : ∃ e : PUnit ≃ₜ PUnit,
    (e : PUnit → PUnit) = id := by
  apply exists_homeomorph_of_isCoveringMap
  exact IsCoveringMap.of_discreteTopology id

def twoSheetCover : Bool → PUnit := fun _ ↦ PUnit.unit

example : IsCoveringMap twoSheetCover :=
  IsCoveringMap.of_discreteTopology twoSheetCover

example : ¬ Function.Injective twoSheetCover := by
  intro h
  exact Bool.false_ne_true (h rfl)

def emptyCover : Empty → PUnit := Empty.elim

example : IsCoveringMap emptyCover :=
  IsCoveringMap.of_isEmpty emptyCover

example : ¬ Function.Surjective emptyCover := by
  intro h
  obtain ⟨e, _⟩ := h PUnit.unit
  exact nomatch e

end

end Packing.Controls

#print axioms Packing.eq_zero_of_mapsFlexesToRadical
#print axioms Packing.subsingleton_of_mapsFlexesToRadical
#print axioms Packing.isCoveringMap_of_isProperMap_isLocalHomeomorph
#print axioms Packing.exists_homeomorph_of_isCoveringMap_of_singleton_fiber
#print axioms Packing.exists_homeomorph_of_isCoveringMap
#print axioms Packing.packing_homeomorph_of_neoAF
#print axioms Packing.packing_homeomorph_of_neoAF_of_singleton_fiber
#print axioms Packing.unique_preimage_of_exists_homeomorph
#print axioms Packing.packing_unique_realization_of_neoAF
#print axioms Packing.IntrinsicMetric.ext_edges
#print axioms Packing.CPMetric.toIntrinsicMetric
#print axioms Packing.StrictCPMetric.toStrictIntrinsicMetric
#print axioms Packing.cpLength_recover_first
#print axioms Packing.cpLength_recover_second
#print axioms Packing.cpLength_recover_third
#print axioms Packing.cpCayleyMenger_det
#print axioms Packing.cpCayleyMenger_det_lorentz
#print axioms Packing.cpCayleyMenger_unit_det
#print axioms Packing.cpCayleyMenger_one_seven_det
#print axioms Packing.hyperbolicCPGram_factorization
#print axioms Packing.hyperbolicCPH_det
#print axioms Packing.hyperbolicCPGram_det
#print axioms Packing.hyperbolicCPH_two_det
#print axioms Packing.hyperbolicCPH_scaled_det
#print axioms Packing.tetra_cp_defects_pos_iff_lorentz
#print axioms Packing.tetra_cp_defects_pos_iff_cayleyMenger_pos
#print axioms Packing.tetraUnit_defect_eq_pi
#print axioms Packing.tetraUnit_lorentz
#print axioms Packing.tetraOneSeven_lorentz
#print axioms Packing.tetraOneSeven_defect_signs
