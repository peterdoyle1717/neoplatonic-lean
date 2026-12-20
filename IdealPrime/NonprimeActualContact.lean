import IdealPrime.NonprimeActualApex
import IdealPrime.NonprimeProjectiveHull
import IdealPrime.NonprimeContact

/-! The unique horosphere contact of the outward apex on the actual core. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FiniteRadius

noncomputable def idealUnitCore {N : Net} (R : IdealRealization N) : Set (Fin 4 → ℝ) :=
  {x | FutureUnitTimelike x ∧ klein x ∈ convexHull ℝ (Set.range (klein ∘ R.vec))}

private noncomputable def minkRightLinear (u : Fin 4 → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun := FixedSep.mink u
  map_add' _ _ := by simp only [FixedSep.mink,Pi.add_apply]; ring
  map_smul' c _ := mink_smul_right c u _

theorem ideal_unit_core_support {N : Net} (R : IdealRealization N) (u : Fin 4 → ℝ)
    (hs : ∀ i, FixedSep.mink u (R.vec i) ≤ 0) :
    ∀ x ∈ idealUnitCore R, FixedSep.mink u x ≤ 0 := by
  intro x hx
  obtain ⟨coeff,hcoeff,hxsum⟩ := (klein_mem_hull_iff_nonneg_sum R.vec R.future x hx.1.2).mp hx.2
  change minkRightLinear u x ≤ 0
  rw [hxsum,map_sum]
  exact Finset.sum_nonpos (fun i _ => by
    change FixedSep.mink u (coeff i • R.vec i) ≤ 0
    rw [mink_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (hcoeff i) (hs i))

theorem ideal_face_centroid_mem_core {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    (Real.sqrt 6)⁻¹ • (R.vec f.1 + R.vec f.2.1 + R.vec f.2.2) ∈ idealUnitCore R := by
  let A := R.vec f.1
  let B := R.vec f.2.1
  let C := R.vec f.2.2
  let s := (Real.sqrt 6)⁻¹
  let q := s • (A+B+C)
  have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  obtain ⟨hab,hbc,hca⟩ := face_adj hN hf
  have haa : FixedSep.mink A A = 0 := R.null _
  have hbb : FixedSep.mink B B = 0 := R.null _
  have hcc : FixedSep.mink C C = 0 := R.null _
  have hab' : FixedSep.mink A B = -1 := R.equilateral _ _ hab
  have hac' : FixedSep.mink A C = -1 := R.equilateral _ _ hca.symm
  have hbc' : FixedSep.mink B C = -1 := R.equilateral _ _ hbc
  have hsum : FixedSep.mink (A+B+C) (A+B+C) = -6 := by
    simp only [FixedSep.mink,Pi.add_apply] at haa hbb hcc hab' hac' hbc' ⊢
    linear_combination haa + hbb + hcc + 2*hab' + 2*hac' + 2*hbc'
  have hnorm : FixedSep.mink q q = -1 := by
    change FixedSep.mink (s • (A+B+C)) (s • (A+B+C)) = -1
    rw [mink_smul_right,mink_comm (s • _) _,mink_smul_right,hsum]
    have hs2 : s^2 = 1/6 := by
      rw [show s = (Real.sqrt 6)⁻¹ from rfl,inv_pow,Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith only [hs2]
  have htime : 0 < q 3 := by
    change 0 < s * (A 3+B 3+C 3)
    exact mul_pos hs (add_pos (add_pos (R.future _) (R.future _)) (R.future _))
  refine ⟨⟨hnorm,htime⟩,(klein_mem_hull_iff_nonneg_sum R.vec R.future q htime).mpr ?_⟩
  classical
  let coefficient (i : Fin N.V) := (if i = f.1 then s else 0) +
    (if i = f.2.1 then s else 0) + (if i = f.2.2 then s else 0)
  refine ⟨coefficient,fun i => ?_,?_⟩
  · dsimp [coefficient]
    positivity
  · simp [coefficient,add_smul,Finset.sum_add_distrib,ite_smul,q,A,B,C,smul_add]

theorem ideal_first_apex_unique_contact {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    let A := R.vec f.1
    let B := R.vec f.2.1
    let C := R.vec f.2.2
    let D := outwardApex A B C (idealFaceOutwardNormal R f)
    let q := (Real.sqrt 6)⁻¹ • (A+B+C)
    let k := Real.sqrt (3/2)
    q ∈ idealUnitCore R ∧ ∀ x ∈ idealUnitCore R,
      k ≤ -FixedSep.mink D x ∧ (-FixedSep.mink D x = k ↔ x = q) := by
  intro A B C D q k
  let n := idealFaceOutwardNormal R f
  obtain ⟨_,ha,hb,hc,hoff⟩ := ideal_face_outward_normal hN R hR hf
  have hs (v : Fin N.V) : FixedSep.mink n (R.vec v) ≤ 0 := by
    by_cases hv : OffFace f v
    · exact (hoff v hv).le
    · simp only [OffFace,not_and_or,not_not] at hv
      rcases hv with rfl | rfl | rfl
      · exact ((mink_comm _ _).trans ha).le
      · exact ((mink_comm _ _).trans hb).le
      · exact ((mink_comm _ _).trans hc).le
  have hq : q ∈ idealUnitCore R := ideal_face_centroid_mem_core hN R hf
  exact ⟨hq,outward_apex_contact (idealUnitCore R) A B C n ha hb hc
    (fun _ hx => hx.1) hq (ideal_unit_core_support R n hs)⟩

end IdealPrime.Nonprime
