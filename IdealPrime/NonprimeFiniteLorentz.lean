import FixedSep.Nondeg
import FixedSep.UnitCauchy

/-! Finite proper Lorentz alignment of two frames with matching Gram data. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg Matrix

theorem exists_proper_lorentz_align_rows (B C : Matrix (Fin 4) (Fin 4) ℝ)
    (hB : B.det ≠ 0) (hdet : C.det = B.det)
    (hGram : ∀ i j, FixedSep.mink (B i) (B j) = FixedSep.mink (C i) (C j))
    (α : Fin 4 → ℝ) (hBT : FutureUnitTimelike (Bᵀ *ᵥ α))
    (hCT : FutureUnitTimelike (Cᵀ *ᵥ α)) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ, IsProperLorentz L ∧ ∀ i, L *ᵥ B i = C i := by
  let L := Cᵀ * (Bᵀ)⁻¹
  have hu : IsUnit Bᵀ.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hB
  have hX (a : Fin 4 → ℝ) : L *ᵥ (Bᵀ *ᵥ a) = Cᵀ *ᵥ a := by
    rw [show L = Cᵀ * (Bᵀ)⁻¹ from rfl,mulVec_mulVec,Matrix.mul_assoc,nonsing_inv_mul _ hu,Matrix.mul_one]
  have hsurj (x : Fin 4 → ℝ) : ∃ a, x = Bᵀ *ᵥ a := by
    refine ⟨(Bᵀ)⁻¹ *ᵥ x,?_⟩
    rw [mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec]
  have hLorentz (x y : Fin 4 → ℝ) : FixedSep.mink (L *ᵥ x) (L *ᵥ y) = FixedSep.mink x y := by
    obtain ⟨a,rfl⟩ := hsurj x
    obtain ⟨b,rfl⟩ := hsurj y
    rw [hX,hX,mink_mulVec_left,mink_mulVec_left]
    refine Finset.sum_congr rfl (fun i _ => congrArg (a i * ·) ?_)
    rw [mink_comm (C i),mink_comm (B i),mink_mulVec_left,mink_mulVec_left]
    exact Finset.sum_congr rfl (fun j _ => congrArg (b j * ·) (hGram j i).symm)
  have hLdet : L.det = 1 := by
    rw [show L = Cᵀ * (Bᵀ)⁻¹ from rfl,det_mul,det_transpose,hdet,← det_transpose B,mul_comm]
    exact det_nonsing_inv_mul_det _ hu
  let e : Fin 4 → ℝ := Pi.single 3 1
  let t := L *ᵥ e
  have he (x : Fin 4 → ℝ) : FixedSep.mink x e = -x 3 := by
    simp [FixedSep.mink,e]
  have ht : FixedSep.mink t t = -1 := by
    rw [show FixedSep.mink t t = FixedSep.mink e e from hLorentz e e,he]
    simp [e]
  have ht₃ : t 3 ≠ 0 := by
    intro hz
    simp only [FixedSep.mink,hz,mul_zero,sub_zero] at ht
    nlinarith [sq_nonneg (t 0),sq_nonneg (t 1),sq_nonneg (t 2)]
  have htime : 0 < t 3 := by
    by_contra! hnonpos
    have hn : FutureUnitTimelike (-t) := by
      refine ⟨?_,neg_pos.mpr (lt_of_le_of_ne hnonpos ht₃)⟩
      change FixedSep.mink (-t) (-t) = -1
      simpa only [FixedSep.mink,Pi.neg_apply,neg_mul_neg] using ht
    have hp := FixedSep.neg_mink_ge_one_of_future_unit (Cᵀ *ᵥ α) (-t) hCT hn
    have hs : FixedSep.mink (Cᵀ *ᵥ α) t = -(Bᵀ *ᵥ α) 3 := by
      rw [← hX α,show t = L *ᵥ e from rfl,hLorentz,he]
    have hsign : -FixedSep.mink (Cᵀ *ᵥ α) (-t) = FixedSep.mink (Cᵀ *ᵥ α) t := by
      simp only [FixedSep.mink,Pi.neg_apply]
      ring
    rw [hsign,hs] at hp
    linarith [hBT.2]
  refine ⟨L,⟨hLorentz,hLdet,?_⟩,fun i => ?_⟩
  · have et : t 3 = L 3 3 := by
      change (L *ᵥ Pi.single 3 1) 3 = _
      rw [mulVec_single_one]
      rfl
    exact et ▸ htime
  · simpa only [mulVec_single_one,transpose_apply] using hX (Pi.single i 1)

end IdealPrime.Nonprime
