import Checkpoint.NearIdealDerivative

namespace Checkpoint.NearIdeal
open Matrix

def lieMatrix (u : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0,u 0,u 1,u 2],![-u 0,0,u 3,u 4],![-u 1,-u 3,0,u 5],![u 2,u 4,u 5,0]]

def lieCoords (A : Matrix (Fin 4) (Fin 4) ℝ) : Fin 6 → ℝ :=
  ![A 0 1,A 0 2,A 0 3,A 1 2,A 1 3,A 2 3]

theorem lieMatrix_lorentz (u : Fin 6 → ℝ) : FixedSep.IsLorentzInfinitesimal (lieMatrix u) := by
  intro x y
  simp only [FixedSep.mink,lieMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  simp
  ring

theorem lieCoords_lieMatrix (u : Fin 6 → ℝ) : lieCoords (lieMatrix u)=u := by
  funext i
  fin_cases i <;> simp [lieCoords,lieMatrix]

theorem lorentz_reconstruct (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : FixedSep.IsLorentzInfinitesimal A) : A=lieMatrix (lieCoords A) := by
  have h00 := hA (Pi.single 0 1) (Pi.single 0 1)
  have h01 := hA (Pi.single 1 1) (Pi.single 0 1)
  have h02 := hA (Pi.single 2 1) (Pi.single 0 1)
  have h03 := hA (Pi.single 3 1) (Pi.single 0 1)
  have h11 := hA (Pi.single 1 1) (Pi.single 1 1)
  have h12 := hA (Pi.single 2 1) (Pi.single 1 1)
  have h13 := hA (Pi.single 3 1) (Pi.single 1 1)
  have h22 := hA (Pi.single 2 1) (Pi.single 2 1)
  have h23 := hA (Pi.single 3 1) (Pi.single 2 1)
  have h33 := hA (Pi.single 3 1) (Pi.single 3 1)
  simp [FixedSep.mink] at h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lieMatrix,lieCoords] <;> linarith

theorem lorentz_coords_zero (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : FixedSep.IsLorentzInfinitesimal A) (h : lieCoords A=0) : A=0 := by
  rw [lorentz_reconstruct A hA,h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lieMatrix]

theorem lorentz_coords_injective (A B : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : FixedSep.IsLorentzInfinitesimal A) (hB : FixedSep.IsLorentzInfinitesimal B)
    (h : lieCoords A=lieCoords B) : A=B := by
  rw [lorentz_reconstruct A hA,lorentz_reconstruct B hB,h]

theorem normalize_frame (A Q : Matrix (Fin 4) (Fin 4) ℝ) (hQ : IsUnit Q.det) :
    (A*Q)*Q⁻¹=A := by
  rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv Q hQ,Matrix.mul_one]

theorem frame_gauge_kills (A Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : FixedSep.IsLorentzInfinitesimal A) (hQ : IsUnit Q.det)
    (h : lieCoords ((A*Q)*Q⁻¹)=0) : A=0 := by
  rw [normalize_frame A Q hQ] at h
  exact lorentz_coords_zero A hA h

theorem positive_frame_unit (a b c d : Fin 4 → ℝ) (h : 0 < FixedSep.det4 a b c d) :
    IsUnit (Matrix.of ![a,b,c,d])ᵀ.det := by
  rw [Matrix.det_transpose]
  exact isUnit_iff_ne_zero.2 (ne_of_gt h)

theorem strict_face_frame_unit {N : Net} (R : FixedSep.IdealRealization N)
    (hR : FixedSep.StrictlyConvex R) (f : Fin N.V × Fin N.V × Fin N.V)
    (hf : f ∈ N.faces) (x : Fin N.V) (hx : FixedSep.OffFace f x) :
    IsUnit (Matrix.of ![R.vec f.1,R.vec f.2.1,R.vec f.2.2,R.vec x])ᵀ.det := by
  exact positive_frame_unit _ _ _ _ (hR f hf x hx)

theorem one_null_vector_not_gauge :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, FixedSep.IsLorentzInfinitesimal A ∧ A≠0 ∧
      A *ᵥ ![0,0,1,1]=0 := by
  refine ⟨lieMatrix ![1,0,0,0,0,0],lieMatrix_lorentz _,?_,?_⟩
  · intro h
    have hh := congrFun (congrFun h 0) 1
    norm_num [lieMatrix] at hh
  · ext i
    fin_cases i <;> norm_num [lieMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three] <;> rfl

theorem frame_motion_eq {N : Net} (X W : Fin N.V → Fin 4 → ℝ)
    (idx : Fin 4 → Fin N.V) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ v, W v=A *ᵥ X v) :
    (Matrix.of (fun j => W (idx j)))ᵀ=A*(Matrix.of (fun j => X (idx j)))ᵀ := by
  ext i j
  simpa only [Matrix.transpose_apply,Matrix.of_apply,Matrix.mul_apply,
    Matrix.mulVec,dotProduct] using congrFun (h (idx j)) i

theorem kernel_frame_gauge_zero {N : Net} (hN : N.IsPrimeSixNet)
    (R : FixedSep.IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    (idx : Fin 4 → Fin N.V)
    (hQ : IsUnit (Matrix.of (fun j => R.vec (idx j)))ᵀ.det)
    (W : Fin N.V → Fin 4 → ℝ) (hW : W ∈ FixedSep.DecoratedKernel R)
    (hg : lieCoords ((Matrix.of (fun j => W (idx j)))ᵀ *
      ((Matrix.of (fun j => R.vec (idx j)))ᵀ)⁻¹)=0) : W=0 := by
  obtain ⟨A,hA,hAW⟩ := FixedSep.Nondeg.strictNondeg N hN R hR W hW
  rw [frame_motion_eq R.vec W idx A hAW] at hg
  have h0 := frame_gauge_kills A _ hA hQ hg
  funext v
  rw [hAW v,h0,Matrix.zero_mulVec]
  rfl

theorem exists_strict_frame {N : Net} (hN : N.ClosedOriented)
    (R : FixedSep.IdealRealization N) (hR : FixedSep.StrictlyConvex R) :
    ∃ idx : Fin 4 → Fin N.V, IsUnit (Matrix.of (fun j => R.vec (idx j)))ᵀ.det := by
  obtain ⟨f,hf,-⟩ := FixedSep.exists_face_of_closedOriented hN
    ⟨0,by have := FixedSep.four_le_of_closedOriented hN; omega⟩
  obtain ⟨x,hx⟩ := FixedSep.exists_offFace_of_closedOriented hN f
  refine ⟨![f.1,f.2.1,f.2.2,x],?_⟩
  convert strict_face_frame_unit R hR f hf x hx using 1

end Checkpoint.NearIdeal
