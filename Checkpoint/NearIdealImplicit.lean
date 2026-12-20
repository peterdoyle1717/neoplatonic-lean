import Checkpoint.NearIdealConstraints
import Checkpoint.NearIdealConvexity
import IdealPrime.InformalFinal

namespace Checkpoint.NearIdeal
open Filter Matrix
noncomputable section

theorem augmented_partial {N : Net} (idx : Fin 4 → Fin N.V)
    (R : FixedSep.IdealRealization N) :
    fderiv ℝ (fun p : (Fin N.V → ℝ) × (Fin N.V → Fin 4 → ℝ) => augmented idx R p.1 p.2)
      (0,R.vec) ∘L ContinuousLinearMap.inr ℝ (Fin N.V → ℝ) (Fin N.V → Fin 4 → ℝ) =
      fderiv ℝ (augmented idx R 0) R.vec := by
  have hd := (((augmented_contDiff idx R).differentiable (by simp)) (0,R.vec)).hasFDerivAt
  have he : HasFDerivAt (fun q : Fin N.V → Fin 4 → ℝ => ((0:Fin N.V → ℝ),q))
      (ContinuousLinearMap.inr ℝ (Fin N.V → ℝ) (Fin N.V → Fin 4 → ℝ)) R.vec :=
    (hasFDerivAt_const (0:Fin N.V → ℝ) R.vec).prodMk (hasFDerivAt_id R.vec)
  exact (hd.comp R.vec he).fderiv.symm

theorem local_solver {N : Net} (hN : N.IsPrimeSixNet) (idx : Fin 4 → Fin N.V)
    (R : FixedSep.IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    (hQ : IsUnit (Matrix.of (fun j => R.vec (idx j)))ᵀ.det) :
    ∃ psi : (Fin N.V → ℝ) → (Fin N.V → Fin 4 → ℝ),
      psi 0=R.vec ∧ ContinuousAt psi 0 ∧
      (∀ᶠ sigma in nhds 0, augmented idx R sigma (psi sigma)=0) ∧
      ∀ᶠ p : (Fin N.V → ℝ) × (Fin N.V → Fin 4 → ℝ) in nhds (0,R.vec),
        augmented idx R p.1 p.2=0 ↔ psi p.1=p.2 := by
  have hc := (augmented_contDiff idx R).contDiffAt (x:=(0,R.vec))
  have hi : (fderiv ℝ (fun p : (Fin N.V → ℝ) × (Fin N.V → Fin 4 → ℝ) => augmented idx R p.1 p.2)
      (0,R.vec) ∘L ContinuousLinearMap.inr ℝ (Fin N.V → ℝ) (Fin N.V → Fin 4 → ℝ)).IsInvertible := by
    rw [augmented_partial]
    have hb := augmented_fderiv_bijective hN idx R hR hQ 0
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hb.1)
      (LinearMap.range_eq_top.2 hb.2),rfl⟩
  let psi := hc.implicitFunction (by simp) hi
  refine ⟨psi,hc.implicitFunction_apply_self (by simp) hi,
    (hc.contDiffAt_implicitFunction (by simp) hi).continuousAt,?_,?_⟩
  · simpa only [augmented_base_zero hN.1 idx R] using hc.eventually_apply_implicitFunction (by simp) hi
  · simpa only [augmented_base_zero hN.1 idx R] using hc.eventually_apply_eq_iff_implicitFunction (by simp) hi

theorem nearIdeal_of_ideal {N : Net} (hN : N.IsPrimeSixNet)
    (R : FixedSep.IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    (r : Fin N.V → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ T : ℝ, ∀ t, T<t → ∃ X, FiniteRadius.IsRealization N (fun v => t*r v) X ∧
      FiniteRadius.StrictlyConvex N X := by
  obtain ⟨idx,hQ⟩ := exists_strict_frame hN.1 R hR
  obtain ⟨psi,hpsi,hc,he,-⟩ := local_solver hN idx R hR hQ
  let sigma : ℝ → Fin N.V → ℝ := fun t v => Real.exp (-2*t*r v)
  let q : ℝ → Fin N.V → Fin 4 → ℝ := fun t => psi (sigma t)
  have hs : Tendsto sigma atTop (nhds 0) :=
    tendsto_pi_nhds.2 (fun v => parameter_tendsto (r v) (hr v))
  have hq : Tendsto q atTop (nhds R.vec) := by
    rw [← hpsi]
    exact hc.tendsto.comp hs
  have hz : ∀ᶠ t in atTop, augmented idx R (sigma t) (q t)=0 := hs.eventually he
  have hp : ∀ᶠ t in atTop, (∀ v, 0<t*r v) ∧
      (∀ v, FixedSep.mink (q t v) (q t v) = -2*Real.exp (-2*(t*r v))) ∧
      ∀ e ∈ N.edges, FixedSep.mink (q t e.1) (q t e.2) =
        -(1+Real.exp (-2*(t*r e.1))*Real.exp (-2*(t*r e.2))) := by
    filter_upwards [eventually_gt_atTop (0:ℝ),hz] with t ht hz
    refine ⟨fun v => mul_pos ht (hr v),fun v => ?_,fun e he => ?_⟩
    · have hv := congrFun hz (Sum.inl (Sum.inl v))
      change FixedSep.mink (q t v) (q t v)+2*Real.exp (-2*t*r v)=0 at hv
      rw [← mul_assoc]
      linarith
    · have hv := congrFun hz (Sum.inl (Sum.inr ⟨e,he⟩))
      change FixedSep.mink (q t e.1) (q t e.2)+1+
        Real.exp (-2*t*r e.1)*Real.exp (-2*t*r e.2)=0 at hv
      simp only [← mul_assoc]
      linarith
  have hrec := convex_recover_eventually R hR q (fun t v => t*r v) hq hp
  obtain ⟨T,hT⟩ := eventually_atTop.1 hrec
  exact ⟨T,fun t ht => ⟨_,hT t (le_of_lt ht)⟩⟩

theorem nearIdeal : FiniteRadius.conjecture_nearIdeal := by
  intro N hN r hr
  obtain ⟨R,hR,-⟩ := IdealPrime.idealPrime_informal_final_nondeg N hN
  exact nearIdeal_of_ideal hN R hR r hr

end
end Checkpoint.NearIdeal
