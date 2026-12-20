import Checkpoint.NearIdealCayley
import Checkpoint.NearIdealImplicit

namespace Checkpoint.NearIdeal
open Matrix Filter
open scoped Matrix.Norms.Elementwise
noncomputable section

def lieLinearMap : (Fin 6 → ℝ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun := lieMatrix
  map_add' := by
    intro u v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lieMatrix] <;> ring
  map_smul' := by
    intro t u
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lieMatrix] <;> ring

theorem lieMatrix_zero : lieMatrix 0=0 := map_zero lieLinearMap

theorem lieMatrix_smul (t : ℝ) (u : Fin 6 → ℝ) : lieMatrix (t • u)=t • lieMatrix u :=
  map_smul lieLinearMap t u

theorem lieMatrix_contDiff : ContDiff ℝ ⊤ lieMatrix :=
  (LinearMap.toContinuousLinearMap lieLinearMap).contDiff

theorem matrix_det_contDiff : ContDiff ℝ ⊤ (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.det) := by
  classical
  simp only [Matrix.det_apply']
  fun_prop

theorem matrix_adjugate_contDiff : ContDiff ℝ ⊤ (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.adjugate) := by
  classical
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  have hu : ContDiff ℝ ⊤ (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.updateRow j (Pi.single i 1)) := by
    apply contDiff_pi.2
    intro k
    apply contDiff_pi.2
    intro l
    by_cases h : k=j
    · subst k
      simp only [Matrix.updateRow_self]
      fun_prop
    · simp only [Matrix.updateRow_ne h]
      fun_prop
  simpa only [Matrix.adjugate_apply] using matrix_det_contDiff.comp hu

theorem matrix_inverse_contDiffAt (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M.det≠0) :
    ContDiffAt ℝ ⊤ (fun B : Matrix (Fin 4) (Fin 4) ℝ => B⁻¹) M := by
  have hd := matrix_det_contDiff.contDiffAt.inv hM
  apply contDiffAt_pi.2
  intro i
  apply contDiffAt_pi.2
  intro j
  have ha : ContDiffAt ℝ ⊤ (fun B : Matrix (Fin 4) (Fin 4) ℝ => B.adjugate i j) M :=
    contDiffAt_pi.1 (contDiffAt_pi.1 (matrix_adjugate_contDiff.contDiffAt (x:=M)) i) j
  simpa only [Matrix.inv_def,Ring.inverse_eq_inv',Pi.smul_apply,smul_eq_mul] using hd.mul ha

theorem matrix_mul_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Matrix (Fin 4) (Fin 4) ℝ} {x : E}
    (hf : ContDiffAt ℝ ⊤ f x) (hg : ContDiffAt ℝ ⊤ g x) :
    ContDiffAt ℝ ⊤ (fun z => f z*g z) x := by
  apply contDiffAt_pi.2
  intro i
  apply contDiffAt_pi.2
  intro j
  simp only [Matrix.mul_apply]
  fun_prop

theorem denominator_inverse_contDiffAt :
    ContDiffAt ℝ ⊤ (fun u : Fin 6 → ℝ => (1-lieMatrix u)⁻¹) 0 := by
  have hm : ContDiffAt ℝ ⊤ (fun u : Fin 6 → ℝ => (1:Matrix (Fin 4) (Fin 4) ℝ)-lieMatrix u) 0 :=
    (contDiff_const.sub lieMatrix_contDiff).contDiffAt
  exact (matrix_inverse_contDiffAt (1-lieMatrix (0:Fin 6 → ℝ))
    (by simp [lieMatrix_zero])).comp 0 hm

theorem cayley_lie_contDiffAt :
    ContDiffAt ℝ ⊤ (fun u : Fin 6 → ℝ => cayley (lieMatrix u)) 0 := by
  have hp : ContDiffAt ℝ ⊤ (fun u : Fin 6 → ℝ => (1:Matrix (Fin 4) (Fin 4) ℝ)+lieMatrix u) 0 :=
    (contDiff_const.add lieMatrix_contDiff).contDiffAt
  exact matrix_mul_contDiffAt hp denominator_inverse_contDiffAt

theorem denominator_eventually :
    ∀ᶠ u : Fin 6 → ℝ in nhds 0, IsUnit (1-lieMatrix u).det := by
  have hc : Continuous (fun u : Fin 6 → ℝ => (1-lieMatrix u).det) :=
    matrix_det_contDiff.continuous.comp (continuous_const.sub lieMatrix_contDiff.continuous)
  have ho : IsOpen {u : Fin 6 → ℝ | (1-lieMatrix u).det≠0} := isOpen_ne.preimage hc
  have hz : (0:Fin 6 → ℝ)∈{u | (1-lieMatrix u).det≠0} := by simp [lieMatrix_zero]
  filter_upwards [ho.mem_nhds hz] with u hu
  exact isUnit_iff_ne_zero.2 hu

theorem cayley_proper_eventually :
    ∀ᶠ u : Fin 6 → ℝ in nhds 0, FixedSep.IsProperLorentz (cayley (lieMatrix u)) := by
  have ht : ContinuousAt (fun u : Fin 6 → ℝ => cayley (lieMatrix u) 3 3) 0 :=
    (contDiffAt_pi.1 (contDiffAt_pi.1 cayley_lie_contDiffAt 3) 3).continuousAt
  have hp : ∀ᶠ u : Fin 6 → ℝ in nhds 0, 0<cayley (lieMatrix u) 3 3 :=
    ht.eventually (isOpen_Ioi.mem_nhds (by simp [lieMatrix_zero,cayley_zero]))
  filter_upwards [denominator_eventually,hp] with u hu ht
  exact cayley_proper _ (lieMatrix_lorentz u) hu ht

theorem cayley_direction_derivative (w : Fin 6 → ℝ) :
    HasDerivAt (fun t : ℝ => cayley (lieMatrix (t • w))) ((2:ℝ) • lieMatrix w) 0 := by
  let g : ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
    fun t => (2:ℝ) • (lieMatrix w*(1-lieMatrix (t • w))⁻¹)
  have hi : ContDiffAt ℝ ⊤ (fun t : ℝ => (1-lieMatrix (t • w))⁻¹) 0 :=
    by
    have hh : ContDiffAt ℝ ⊤ (fun t : ℝ => t • w) 0 := by fun_prop
    have hd : ContDiffAt ℝ ⊤ (fun u : Fin 6 → ℝ => (1-lieMatrix u)⁻¹) ((0:ℝ) • w) := by
      simpa only [zero_smul] using denominator_inverse_contDiffAt
    exact ContDiffAt.comp (g:=fun u : Fin 6 → ℝ => (1-lieMatrix u)⁻¹)
      (f:=fun t : ℝ => t • w) 0 hd hh
  have hg : ContDiffAt ℝ ⊤ g 0 := by
    have hh : ContDiffAt ℝ ⊤ (fun t : ℝ => lieMatrix w*(1-lieMatrix (t • w))⁻¹) 0 :=
      matrix_mul_contDiffAt contDiffAt_const hi
    exact hh.const_smul (2:ℝ)
  have hh : HasDerivAt (fun t : ℝ => (1:Matrix (Fin 4) (Fin 4) ℝ)+t • g t)
      ((2:ℝ) • lieMatrix w) 0 := by
    simpa only [g,id_eq,zero_smul,lieMatrix_zero,sub_zero,inv_one,Matrix.mul_one,
      one_smul,zero_add,add_zero] using
      (hasDerivAt_const (0:ℝ) (1:Matrix (Fin 4) (Fin 4) ℝ)).add
        ((hasDerivAt_id (0:ℝ)).smul ((hg.differentiableAt (by simp)).hasDerivAt))
  have ht : Tendsto (fun t : ℝ => t • w) (nhds 0) (nhds 0) := by
    simpa only [zero_smul] using (show ContinuousAt (fun t : ℝ => t • w) 0 by fun_prop).tendsto
  have he : (fun t : ℝ => cayley (lieMatrix (t • w))) =ᶠ[nhds 0]
      (fun t : ℝ => (1:Matrix (Fin 4) (Fin 4) ℝ)+t • g t) := by
    filter_upwards [ht.eventually denominator_eventually] with t hu
    rw [cayley_resolvent _ hu]
    simp only [g,lieMatrix_smul,Matrix.smul_mul,smul_smul]
    rw [mul_comm (2:ℝ) t]
  exact hh.congr_of_eventuallyEq he

theorem cayley_fderiv_apply (w : Fin 6 → ℝ) :
    fderiv ℝ (fun u : Fin 6 → ℝ => cayley (lieMatrix u)) 0 w=(2:ℝ) • lieMatrix w := by
  have hl : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa only [one_smul] using (hasDerivAt_id (0:ℝ)).smul_const w
  have hh := (cayley_lie_contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hl (by simp)
  exact hh.unique (cayley_direction_derivative w)

end
end Checkpoint.NearIdeal
