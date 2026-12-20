import FixedSep.Degree
import FixedSep.Conjugate

/-!
# The uniformizer, and the flat surface as a sphere (blueprint nodes C0 and B1d)

G1 spec `notes/g1-specs/2026-10-18-fixedsep-degree.md` (APPROVE WITH FIXES; the fixes in its §7).

* `uniformizerTarget`: at every vertex `v` of every prime 6-net, C0.4's dipole `U` (`exists_dipole`), C0.5's
  conjugate `Z` with `Re Z = U` and singular part `μ/ζ` (`exists_conjugate`), and `f = Z/μ`, a simple pole of residue
  one (`IsSimplePole`), give a uniformizer (`exists_isUniformizer`).
* `flatSphereTarget`: B1d's `flatSphere_of_uniformizer` applied to it (the degree audit's item 7: `FlatSphereTarget`
  is reported proved only once `uniformizerTarget` is passed to it).
-/

section Uniformizer

set_option autoImplicit false

open Complex Filter Set Topology
open scoped Real

namespace FixedSep

open Net

/-- **The uniformizer** (blueprint node C0): C0.4's dipole, C0.5's conjugate divided by the moment,
and C0.6. -/
theorem uniformizerTarget : UniformizerTarget := by
  intro N hP v
  haveI hF : Fact N.IsTriSurface := fact_isTriSurface hP
  haveI := pathConnectedSpace_flatPt hP
  obtain ⟨-, hC, -, hE, -⟩ := isPrimeSixNet_parts hP
  have hR : 0 < (√3 / 2) ^ N.coneExp v := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨U, μ, hμ, hU, hsing⟩ := exists_dipole (v := v) (r := (√3 / 2) ^ N.coneExp v / 4)
    (R := (√3 / 2) ^ N.coneExp v / 2) (by positivity) (by linarith) (by linarith)
  obtain ⟨Z, -, hZ, hZv⟩ := exists_conjugate hC hE hU hsing
  have hS : IsSimplePole v (fun x => Z x / μ) := by
    refine ⟨fun w x hx hxp => (hZ w x hx hxp).div analyticAt_const hμ, ?_⟩
    refine (hZv.div analyticAt_const hμ).congr (Eventually.of_forall fun ζ => ?_)
    rw [Pi.div_apply, sub_div, mul_div_cancel_left₀ _ hμ]
  obtain ⟨Zh, hZh⟩ := exists_isUniformizer hP hS
  exact ⟨Zh, _, hZh⟩

/-- **The flat surface is a sphere** (blueprint node B1d): `uniformizerTarget` passed to B1d's
`flatSphere_of_uniformizer`. -/
theorem flatSphereTarget : FlatSphereTarget := flatSphere_of_uniformizer uniformizerTarget

end FixedSep

end Uniformizer
