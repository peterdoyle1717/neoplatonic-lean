import Checkpoint.LargeSizeSphere

namespace Checkpoint.NearIdeal
open Filter Checkpoint.LargeSize

theorem scale_pos (r : ℝ) : 0 < Real.sqrt 2*Real.exp (-r) := by positivity

theorem scale_sq (r : ℝ) : (Real.sqrt 2*Real.exp (-r))^2 = 2*Real.exp (-2*r) := by
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),← Real.exp_nat_mul]
  congr 2
  ring

theorem edge_scale (r s : ℝ) :
    (Real.sqrt 2*Real.exp (-r))*(Real.sqrt 2*Real.exp (-s))*Real.cosh (r+s) =
      1+Real.exp (-2*r)*Real.exp (-2*s) := by
  have hroot : Real.sqrt 2*Real.sqrt 2 = 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hprod : (Real.sqrt 2*Real.exp (-r))*(Real.sqrt 2*Real.exp (-s)) =
      2*Real.exp (-(r+s)) := by
    rw [show -(r+s) = -r + -s by ring,Real.exp_add]
    nlinarith only [congrArg (fun z => z*Real.exp (-r)*Real.exp (-s)) hroot]
  rw [hprod,Real.cosh_eq]
  have h1 : Real.exp (-(r+s))*Real.exp (r+s)=1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (-(r+s))*Real.exp (-(r+s))=Real.exp (-2*r)*Real.exp (-2*s) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  nlinarith only [h1,h2]

theorem compactified_norm_iff (r : ℝ) (X : Fin 4 → ℝ) :
    FixedSep.mink ((Real.sqrt 2*Real.exp (-r)) • X) ((Real.sqrt 2*Real.exp (-r)) • X) =
      -2*Real.exp (-2*r) ↔ FixedSep.mink X X = -1 := by
  simp only [mink_smul_left,mink_smul_right]
  have hs := scale_sq r
  have hp := Real.exp_pos (-2*r)
  constructor <;> intro h <;> nlinarith only [h,hs,hp]

theorem compactified_edge_iff (r s : ℝ) (X Y : Fin 4 → ℝ) :
    FixedSep.mink ((Real.sqrt 2*Real.exp (-r)) • X) ((Real.sqrt 2*Real.exp (-s)) • Y) =
      -(1+Real.exp (-2*r)*Real.exp (-2*s)) ↔
      FixedSep.mink X Y = -Real.cosh (r+s) := by
  simp only [mink_smul_left,mink_smul_right]
  have h := edge_scale r s
  have hp := mul_pos (scale_pos r) (scale_pos s)
  constructor <;> intro he <;> nlinarith only [h,he,hp]

theorem compactified_future_iff (r : ℝ) (X : Fin 4 → ℝ) :
    0 < ((Real.sqrt 2*Real.exp (-r)) • X) 3 ↔ 0 < X 3 := by
  change 0 < (Real.sqrt 2*Real.exp (-r))*X 3 ↔ _
  exact mul_pos_iff_of_pos_left (scale_pos r)

theorem realization_iff (N : Net) (r : Fin N.V → ℝ) (X : Fin N.V → Fin 4 → ℝ) :
    FiniteRadius.IsRealization N r X ↔
    (∀ v, 0 < r v) ∧
    (∀ v, FixedSep.mink ((Real.sqrt 2*Real.exp (-r v)) • X v)
      ((Real.sqrt 2*Real.exp (-r v)) • X v) = -2*Real.exp (-2*r v) ∧
      0 < ((Real.sqrt 2*Real.exp (-r v)) • X v) 3) ∧
    ∀ e ∈ N.edges, FixedSep.mink ((Real.sqrt 2*Real.exp (-r e.1)) • X e.1)
      ((Real.sqrt 2*Real.exp (-r e.2)) • X e.2) =
      -(1+Real.exp (-2*r e.1)*Real.exp (-2*r e.2)) := by
  change ((∀ v, FutureUnitTimelike (X v)) ∧ (∀ v, 0 < r v) ∧
    ∀ e ∈ N.edges, mink (X e.1) (X e.2) = -Real.cosh (r e.1+r e.2)) ↔ _
  constructor
  · rintro ⟨hX,hr,hE⟩
    exact ⟨hr,fun v => ⟨(compactified_norm_iff _ _).2 (hX v).1,
      (compactified_future_iff _ _).2 (hX v).2⟩,
      fun e he => (compactified_edge_iff _ _ _ _).2 (hE e he)⟩
  · rintro ⟨hr,hX,hE⟩
    exact ⟨fun v => ⟨(compactified_norm_iff _ _).1 (hX v).1,
      (compactified_future_iff _ _).1 (hX v).2⟩,hr,
      fun e he => (compactified_edge_iff _ _ _ _).1 (hE e he)⟩

theorem parameter_tendsto (r : ℝ) (hr : 0 < r) :
    Tendsto (fun t : ℝ => Real.exp (-2*t*r)) atTop (nhds 0) := by
  have h : Tendsto (fun t : ℝ => t*(2*r)) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos (by linarith : 0 < 2*r)).2 tendsto_id
  convert Real.tendsto_exp_neg_atTop_nhds_zero.comp h using 1
  ext t
  congr 1
  ring

theorem parameter_box {I : Type*} [Finite I] (r : I → ℝ) (hr : ∀ v, 0 < r v)
    (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ t : ℝ in atTop, ∀ v, 0 < Real.exp (-2*t*r v) ∧ Real.exp (-2*t*r v) < eps := by
  apply eventually_all.2
  intro v
  have h := (tendsto_order.1 (parameter_tendsto (r v) (hr v))).2 eps heps
  exact h.mono (fun t ht => ⟨Real.exp_pos _,ht⟩)

end Checkpoint.NearIdeal
