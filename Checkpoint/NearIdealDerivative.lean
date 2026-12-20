import Checkpoint.NearIdealEquations
import FixedSep.Nondeg

namespace Checkpoint.NearIdeal
open Checkpoint.LargeSize

theorem scale_inverse (r : ℝ) (q : Fin 4 → ℝ) :
    (Real.sqrt 2*Real.exp (-r)) • ((Real.sqrt 2*Real.exp (-r))⁻¹ • q) = q := by
  rw [smul_smul,mul_inv_cancel₀ (ne_of_gt (scale_pos r)),one_smul]

theorem recover_realization (N : Net) (r : Fin N.V → ℝ) (q : Fin N.V → Fin 4 → ℝ)
    (hr : ∀ v, 0 < r v)
    (hq : ∀ v, FixedSep.mink (q v) (q v) = -2*Real.exp (-2*r v) ∧ 0 < q v 3)
    (he : ∀ e ∈ N.edges, FixedSep.mink (q e.1) (q e.2) =
      -(1+Real.exp (-2*r e.1)*Real.exp (-2*r e.2))) :
    FiniteRadius.IsRealization N r (fun v => (Real.sqrt 2*Real.exp (-r v))⁻¹ • q v) := by
  apply (realization_iff N r _).2
  simpa only [scale_inverse] using And.intro hr (And.intro hq he)

theorem self_path (q W : Fin 4 → ℝ) (t : ℝ) :
    FixedSep.mink (q+t • W) (q+t • W) =
      FixedSep.mink q q+2*t*FixedSep.mink q W+t^2*FixedSep.mink W W := by
  simp only [mink_add_left,mink_add_right,mink_smul_left,mink_smul_right,mink_comm W q]
  ring

theorem mixed_path (q p W V : Fin 4 → ℝ) (t : ℝ) :
    FixedSep.mink (q+t • W) (p+t • V) =
      FixedSep.mink q p+t*(FixedSep.mink W p+FixedSep.mink q V)+t^2*FixedSep.mink W V := by
  simp only [mink_add_left,mink_add_right,mink_smul_left,mink_smul_right]
  ring

theorem quadratic_derivative (A B C : ℝ) :
    HasDerivAt (fun t : ℝ => A+t*B+t^2*C) B 0 := by
  convert ((hasDerivAt_const 0 A).add ((hasDerivAt_id 0).mul_const B)).add
    (((hasDerivAt_id 0).pow 2).mul_const C) using 1 <;> norm_num

theorem self_derivative (q W : Fin 4 → ℝ) :
    HasDerivAt (fun t : ℝ => FixedSep.mink (q+t • W) (q+t • W))
      (2*FixedSep.mink q W) 0 := by
  convert quadratic_derivative (FixedSep.mink q q) (2*FixedSep.mink q W) (FixedSep.mink W W) using 1
  funext t
  rw [self_path]
  ring

theorem mixed_derivative (q p W V : Fin 4 → ℝ) :
    HasDerivAt (fun t : ℝ => FixedSep.mink (q+t • W) (p+t • V))
      (FixedSep.mink W p+FixedSep.mink q V) 0 := by
  convert quadratic_derivative (FixedSep.mink q p) (FixedSep.mink W p+FixedSep.mink q V)
    (FixedSep.mink W V) using 1
  funext t
  rw [mixed_path]

theorem scalar_kernel_iff {N : Net} (R : FixedSep.IdealRealization N)
    (W : Fin N.V → Fin 4 → ℝ) :
    ((∀ v, deriv (fun t : ℝ => FixedSep.mink (R.vec v+t • W v) (R.vec v+t • W v)) 0=0) ∧
      ∀ a b, N.graph.Adj a b →
        deriv (fun t : ℝ => FixedSep.mink (R.vec a+t • W a) (R.vec b+t • W b)) 0=0) ↔
    W ∈ FixedSep.DecoratedKernel R := by
  simp only [(self_derivative _ _).deriv,(mixed_derivative _ _ _ _).deriv,
    FixedSep.DecoratedKernel,Set.mem_setOf_eq]
  constructor
  · rintro ⟨hv,he⟩
    refine ⟨fun v => by have h := hv v; linarith,?_⟩
    intro a b hab
    have h := he a b hab
    linarith
  · rintro ⟨hv,he⟩
    refine ⟨fun v => by rw [hv v]; ring,?_⟩
    intro a b hab
    have h := he a b hab
    linarith

theorem lorentz_scalar_kernel {N : Net} (R : FixedSep.IdealRealization N)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : FixedSep.IsLorentzInfinitesimal A) :
    (fun v => Matrix.mulVec A (R.vec v)) ∈ FixedSep.DecoratedKernel R := by
  constructor
  · intro v
    have h := hA (R.vec v) (R.vec v)
    rw [mink_comm (Matrix.mulVec A (R.vec v)) (R.vec v)] at h
    linarith
  · intro a b _
    have h := hA (R.vec a) (R.vec b)
    linarith

theorem scalar_kernel_lorentz {N : Net} (hN : N.IsPrimeSixNet)
    (R : FixedSep.IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    (W : Fin N.V → Fin 4 → ℝ)
    (hv : ∀ v, deriv (fun t : ℝ => FixedSep.mink (R.vec v+t • W v) (R.vec v+t • W v)) 0=0)
    (he : ∀ a b, N.graph.Adj a b →
      deriv (fun t : ℝ => FixedSep.mink (R.vec a+t • W a) (R.vec b+t • W b)) 0=0) :
    ∃ A, FixedSep.IsLorentzInfinitesimal A ∧ ∀ v, W v=Matrix.mulVec A (R.vec v) := by
  exact FixedSep.Nondeg.strictNondeg N hN R hR W ((scalar_kernel_iff R W).1 ⟨hv,he⟩)

end Checkpoint.NearIdeal
