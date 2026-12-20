import Checkpoint.NearIdealDerivative
import FixedSep.Tests

namespace Checkpoint.NearIdeal
open Filter

theorem det4_row_scale (a b c d : ℝ) (X Y Z W : Fin 4 → ℝ) :
    FixedSep.det4 (a • X) (b • Y) (c • Z) (d • W) =
      (a*b*c*d)*FixedSep.det4 X Y Z W := by
  simp only [FixedSep.Tests.det4_eq,Pi.smul_apply,smul_eq_mul]
  ring

theorem continuous_face_det (N : Net) (f : Fin N.V × Fin N.V × Fin N.V) (x : Fin N.V) :
    Continuous (fun X : Fin N.V → Fin 4 → ℝ =>
      FixedSep.det4 (X f.1) (X f.2.1) (X f.2.2) (X x)) := by
  simp only [FixedSep.Tests.det4_eq]
  fun_prop

theorem strictlyConvex_isOpen (N : Net) :
    IsOpen {X : Fin N.V → Fin 4 → ℝ | FiniteRadius.StrictlyConvex N X} := by
  classical
  unfold FiniteRadius.StrictlyConvex
  simp only [Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro f
  apply isOpen_iInter_of_finite
  intro hf
  apply isOpen_iInter_of_finite
  intro x
  apply isOpen_iInter_of_finite
  intro hx
  exact isOpen_lt continuous_const (continuous_face_det N f x)

theorem future_isOpen (N : Net) :
    IsOpen {X : Fin N.V → Fin 4 → ℝ | ∀ v, 0 < X v 3} := by
  simp only [Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro v
  exact isOpen_lt continuous_const (by fun_prop)

theorem convex_future_eventually {ι : Type*} {F : Filter ι} {N : Net}
    (R : FixedSep.IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    (q : ι → Fin N.V → Fin 4 → ℝ) (hq : Tendsto q F (nhds R.vec)) :
    ∀ᶠ t in F, FiniteRadius.StrictlyConvex N (q t) ∧ ∀ v, 0 < q t v 3 := by
  have ho := (strictlyConvex_isOpen N).inter (future_isOpen N)
  have hm : R.vec ∈ {X | FiniteRadius.StrictlyConvex N X} ∩ {X | ∀ v, 0 < X v 3} :=
    ⟨hR,R.future⟩
  exact hq.eventually (ho.mem_nhds hm)

theorem strictlyConvex_rescale_iff (N : Net) (X : Fin N.V → Fin 4 → ℝ)
    (s : Fin N.V → ℝ) (hs : ∀ v, 0 < s v) :
    FiniteRadius.StrictlyConvex N (fun v => s v • X v) ↔ FiniteRadius.StrictlyConvex N X := by
  have hp (f : Fin N.V × Fin N.V × Fin N.V) (x : Fin N.V) :
      0 < s f.1*s f.2.1*s f.2.2*s x :=
    mul_pos (mul_pos (mul_pos (hs _) (hs _)) (hs _)) (hs _)
  constructor
  · intro h f hf x hx
    have hh := h f hf x hx
    rw [det4_row_scale] at hh
    exact (mul_pos_iff_of_pos_left (hp f x)).1 hh
  · intro h f hf x hx
    change 0 < FixedSep.det4 (s f.1 • X f.1) (s f.2.1 • X f.2.1)
      (s f.2.2 • X f.2.2) (s x • X x)
    rw [det4_row_scale]
    exact mul_pos (hp f x) (h f hf x hx)

theorem convex_recover_eventually {ι : Type*} {F : Filter ι} {N : Net}
    (R : FixedSep.IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    (q : ι → Fin N.V → Fin 4 → ℝ) (r : ι → Fin N.V → ℝ)
    (hq : Tendsto q F (nhds R.vec))
    (hparams : ∀ᶠ t in F, (∀ v, 0 < r t v) ∧
      (∀ v, FixedSep.mink (q t v) (q t v) = -2*Real.exp (-2*r t v)) ∧
      ∀ e ∈ N.edges, FixedSep.mink (q t e.1) (q t e.2) =
        -(1+Real.exp (-2*r t e.1)*Real.exp (-2*r t e.2))) :
    ∀ᶠ t in F, FiniteRadius.IsRealization N (r t)
        (fun v => (Real.sqrt 2*Real.exp (-r t v))⁻¹ • q t v) ∧
      FiniteRadius.StrictlyConvex N (fun v => (Real.sqrt 2*Real.exp (-r t v))⁻¹ • q t v) := by
  filter_upwards [convex_future_eventually R hR q hq,hparams] with t ht hp
  refine ⟨recover_realization N (r t) (q t) hp.1
    (fun v => ⟨hp.2.1 v,ht.2 v⟩) hp.2.2,?_⟩
  exact (strictlyConvex_rescale_iff N (q t) _
    (fun v => inv_pos.mpr (scale_pos (r t v)))).2 ht.1

end Checkpoint.NearIdeal
