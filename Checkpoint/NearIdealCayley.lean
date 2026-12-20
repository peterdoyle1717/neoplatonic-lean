import Checkpoint.NearIdealGauge
import FixedSep.Tests

namespace Checkpoint.NearIdeal
open Matrix
noncomputable section

def cayley (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1+A)*(1-A)⁻¹

theorem lorentz_plus_minus (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : FixedSep.IsLorentzInfinitesimal A) (x y : Fin 4 → ℝ) :
    FixedSep.mink ((1+A) *ᵥ x) ((1+A) *ᵥ y)=FixedSep.mink ((1-A) *ᵥ x) ((1-A) *ᵥ y) := by
  have h := hA x y
  simp only [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec]
  simp only [FixedSep.mink,Pi.add_apply,Pi.sub_apply] at h ⊢
  linear_combination 2*h

theorem cayley_preserves (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : FixedSep.IsLorentzInfinitesimal A) (hu : IsUnit (1-A).det) (x y : Fin 4 → ℝ) :
    FixedSep.mink (cayley A *ᵥ x) (cayley A *ᵥ y)=FixedSep.mink x y := by
  have hm (z : Fin 4 → ℝ) : (1-A) *ᵥ ((1-A)⁻¹ *ᵥ z)=z := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,Matrix.one_mulVec]
  have h := lorentz_plus_minus A hA ((1-A)⁻¹ *ᵥ x) ((1-A)⁻¹ *ᵥ y)
  rw [hm x,hm y] at h
  simpa only [Matrix.mulVec_mulVec,cayley] using h

theorem det_rows (B : Matrix (Fin 4) (Fin 4) ℝ) :
    B.det=FixedSep.det4 (B 0) (B 1) (B 2) (B 3) := by
  unfold FixedSep.det4
  congr 1
  ext i j
  fin_cases i <;> rfl

theorem lorentz_det_plus_minus (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : FixedSep.IsLorentzInfinitesimal A) : (1+A).det=(1-A).det := by
  rw [lorentz_reconstruct A hA,det_rows,det_rows]
  simp [FixedSep.Tests.det4_eq,lieMatrix]
  ring

theorem cayley_det (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : FixedSep.IsLorentzInfinitesimal A) (hu : IsUnit (1-A).det) : (cayley A).det=1 := by
  rw [cayley,Matrix.det_mul,lorentz_det_plus_minus A hA]
  simpa only [mul_comm] using Matrix.det_nonsing_inv_mul_det (1-A) hu

theorem cayley_proper (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : FixedSep.IsLorentzInfinitesimal A) (hu : IsUnit (1-A).det)
    (ht : 0<cayley A 3 3) : FixedSep.IsProperLorentz (cayley A) :=
  ⟨cayley_preserves A hA hu,cayley_det A hA hu,ht⟩

theorem cayley_zero : cayley 0=1 := by simp [cayley]

theorem proper_inverse_time (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : FixedSep.IsProperLorentz A) : A⁻¹ 3 3=A 3 3 := by
  have hu : IsUnit A.det := hA.2.1.symm ▸ isUnit_one
  have h := hA.1 (A⁻¹ *ᵥ (Pi.single 3 1)) (Pi.single 3 1)
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,Matrix.one_mulVec] at h
  simp [FixedSep.mink] at h
  linarith

theorem proper_inverse (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : FixedSep.IsProperLorentz A) : FixedSep.IsProperLorentz A⁻¹ := by
  have hu : IsUnit A.det := hA.2.1.symm ▸ isUnit_one
  refine ⟨fun x y => ?_,?_,?_⟩
  · have h := hA.1 (A⁻¹ *ᵥ x) (A⁻¹ *ᵥ y)
    simp only [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A hu,Matrix.one_mulVec] at h
    exact h.symm
  · simpa only [hA.2.1,mul_one] using Matrix.det_nonsing_inv_mul_det A hu
  · rw [proper_inverse_time A hA]
    exact hA.2.2

theorem linear_chart_not_isometry :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, FixedSep.IsLorentzInfinitesimal A ∧
      FixedSep.mink ((1+A) *ᵥ Pi.single 0 1) ((1+A) *ᵥ Pi.single 0 1)≠
        FixedSep.mink (Pi.single 0 1) (Pi.single 0 1) := by
  refine ⟨lieMatrix ![1,0,0,0,0,0],lieMatrix_lorentz _,?_⟩
  norm_num [FixedSep.mink,lieMatrix,Matrix.add_mulVec,Matrix.one_mulVec,
    Matrix.mulVec_single_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.one_apply,Pi.single_apply]

theorem cayley_mul_denominator (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hu : IsUnit (1-A).det) : cayley A*(1-A)=1+A := by
  rw [cayley,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.mul_one]

theorem cayley_resolvent (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hu : IsUnit (1-A).det) : cayley A=1+(2:ℝ) • (A*(1-A)⁻¹) := by
  have he : 1+A=(1-A)+(2:ℝ) • A := by rw [two_smul]; abel
  change (1+A)*(1-A)⁻¹=_
  rw [he,Matrix.add_mul,Matrix.mul_nonsing_inv _ hu,Matrix.smul_mul]

end
end Checkpoint.NearIdeal
