import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.Real.Basic

/-!
# The algebraic Neo-AF bridge

This file isolates the pointwise linear-algebra implication needed by the
packing argument.  `Flex` is already reduced modulo ambient infinitesimal
isometries.  The geometric work is to construct the injective map `φ` and
prove that its image lies in the radical of the Neo-AF comparison form.
-/

namespace Packing

universe u v

variable {Flex : Type u} {Comparison : Type v}
variable [AddCommGroup Flex] [Module ℝ Flex]
variable [AddCommGroup Comparison] [Module ℝ Comparison]

/-- The left radical of a bilinear form is trivial. -/
def RadicalFree (B : LinearMap.BilinForm ℝ Comparison) : Prop :=
  ∀ z, (∀ w, B z w = 0) → z = 0

/-- Every reduced flex is sent to the left radical of the comparison form. -/
def MapsFlexesToRadical
    (B : LinearMap.BilinForm ℝ Comparison)
    (φ : Flex →ₗ[ℝ] Comparison) : Prop :=
  ∀ u w, B (φ u) w = 0

/-- Neo-AF radical-freeness and the radical bridge kill each reduced flex. -/
theorem eq_zero_of_mapsFlexesToRadical
    {B : LinearMap.BilinForm ℝ Comparison}
    {φ : Flex →ₗ[ℝ] Comparison}
    (hB : RadicalFree B)
    (hφrad : MapsFlexesToRadical B φ)
    (hφinj : Function.Injective φ)
    (u : Flex) : u = 0 := by
  apply hφinj
  exact (hB (φ u) (hφrad u)).trans φ.map_zero.symm

/-- The reduced infinitesimal-flex space has at most one element. -/
theorem subsingleton_of_mapsFlexesToRadical
    {B : LinearMap.BilinForm ℝ Comparison}
    {φ : Flex →ₗ[ℝ] Comparison}
    (hB : RadicalFree B)
    (hφrad : MapsFlexesToRadical B φ)
    (hφinj : Function.Injective φ) :
    Subsingleton Flex :=
  ⟨fun u v ↦
    (eq_zero_of_mapsFlexesToRadical hB hφrad hφinj u).trans
      (eq_zero_of_mapsFlexesToRadical hB hφrad hφinj v).symm⟩

end Packing
