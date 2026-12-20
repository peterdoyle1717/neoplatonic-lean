import Checkpoint.NearIdealLocal

namespace Checkpoint.NearIdeal
open Matrix Filter
noncomputable section

set_option maxHeartbeats 1000000 in
theorem nearIdealBranch_of_ideal {N : Net} (hN : N.IsPrimeSixNet)
    (R : FixedSep.IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    (r : Fin N.V → ℝ) (hr : ∀ v, 0<r v) :
    ∃ T : ℝ, 0<T ∧ ∃ X : ℝ → Fin N.V → Fin 4 → ℝ,
      ContinuousOn X (Set.Ioi T) ∧
      (∃ U : Set (Fin N.V → Fin 4 → ℝ), IsOpen U ∧ R.vec∈U ∧
        ∀ t, T<t → FiniteRadius.IsRealization N (fun v => t*r v) (X t) ∧
          FiniteRadius.StrictlyConvex N (X t) ∧
          (fun v => (Real.sqrt 2*Real.exp (-(t*r v))) • X t v)∈U ∧
          ∀ Y, FiniteRadius.IsRealization N (fun v => t*r v) Y →
            (fun v => (Real.sqrt 2*Real.exp (-(t*r v))) • Y v)∈U →
              FiniteRadius.Congruent N (X t) Y) ∧
      Tendsto (fun t v => (Real.sqrt 2*Real.exp (-(t*r v))) • X t v) atTop (nhds R.vec) := by
  obtain ⟨psi,hpsi,hc,⟨V,hV,h0V,hVc⟩,he,U,hU,hRU,hun⟩ := local_compact_uniqueness hN R hR
  let sigma : ℝ → Fin N.V → ℝ := fun t v => Real.exp (-2*t*r v)
  let q : ℝ → Fin N.V → Fin 4 → ℝ := fun t => psi (sigma t)
  let X : ℝ → Fin N.V → Fin 4 → ℝ :=
    fun t v => (Real.sqrt 2*Real.exp (-(t*r v)))⁻¹ • q t v
  have hs : Tendsto sigma atTop (nhds 0) :=
    tendsto_pi_nhds.2 (fun v => parameter_tendsto (r v) (hr v))
  have hq : Tendsto q atTop (nhds R.vec) := by
    rw [← hpsi]
    exact hc.tendsto.comp hs
  have hz : ∀ᶠ t in atTop, constraints N (sigma t) (q t)=0 := hs.eventually he
  have hp : ∀ᶠ t in atTop, (∀ v,0<t*r v) ∧
      (∀ v,FixedSep.mink (q t v) (q t v) = -2*Real.exp (-2*(t*r v))) ∧
      ∀ e∈N.edges, FixedSep.mink (q t e.1) (q t e.2) =
        -(1+Real.exp (-2*(t*r e.1))*Real.exp (-2*(t*r e.2))) := by
    filter_upwards [eventually_gt_atTop (0:ℝ),hz] with t ht hzt
    refine ⟨fun v => mul_pos ht (hr v),?_⟩
    apply (constraints_parameter_iff N (fun v => t*r v) (q t)).1
    simpa only [← mul_assoc] using hzt
  have hrec := convex_recover_eventually R hR q (fun t v => t*r v) hq hp
  have hdec (t : ℝ) : (fun v => (Real.sqrt 2*Real.exp (-(t*r v))) • X t v)=q t := by
    funext v
    exact scale_inverse (t*r v) (q t v)
  have hall : ∀ᶠ t in atTop,
      FiniteRadius.IsRealization N (fun v => t*r v) (X t) ∧
      FiniteRadius.StrictlyConvex N (X t) ∧ sigma t∈V ∧ q t∈U ∧
      (∀ z∈U, constraints N (sigma t) z=0 →
        ∃ B : Matrix (Fin 4) (Fin 4) ℝ, FixedSep.IsProperLorentz B ∧ ∀ v,B *ᵥ q t v=z v) := by
    filter_upwards [hrec,hs.eventually (hV.mem_nhds h0V),hq.eventually (hU.mem_nhds hRU),
      hs.eventually hun] with t hrt hvt hut hunt
    exact ⟨hrt.1,hrt.2,hvt,hut,hunt⟩
  obtain ⟨T0,hT0⟩ := eventually_atTop.1 hall
  let T := max T0 1
  have hT : 0<T := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_right T0 1)
  have htail (t : ℝ) (ht : T<t) := hT0 t (le_trans (le_max_left T0 1) (le_of_lt ht))
  have hsc : Continuous sigma := by
    apply continuous_pi
    intro v
    dsimp only [sigma]
    fun_prop
  have hqc : ContinuousOn q (Set.Ioi T) :=
    hVc.comp hsc.continuousOn (fun t ht => (htail t ht).2.2.1)
  refine ⟨T,hT,X,?_,⟨U,hU,hRU,?_⟩,?_⟩
  · apply continuousOn_pi.2
    intro v
    apply continuousOn_pi.2
    intro i
    have hqi := continuousOn_pi.1 (continuousOn_pi.1 hqc v) i
    have hsi : Continuous (fun t : ℝ => (Real.sqrt 2*Real.exp (-(t*r v)))⁻¹) := by
      apply Continuous.inv₀
      · fun_prop
      · intro t
        exact ne_of_gt (scale_pos (t*r v))
    exact hsi.continuousOn.mul hqi
  · intro t ht
    have hh := htail t ht
    refine ⟨hh.1,hh.2.1,?_,?_⟩
    · rw [hdec]
      exact hh.2.2.2.1
    · intro Y hY hYU
      have hcy : constraints N (sigma t)
          (fun v => (Real.sqrt 2*Real.exp (-(t*r v))) • Y v)=0 := by
        simpa only [← mul_assoc] using constraints_of_realization N (fun v => t*r v) Y hY
      obtain ⟨B,hB,hBy⟩ := hh.2.2.2.2 _ hYU hcy
      exact rescale_congruent N (fun v => t*r v) (q t) Y B hB hBy
  · have hf : (fun t v => (Real.sqrt 2*Real.exp (-(t*r v))) • X t v)=q := funext hdec
    rw [hf]
    exact hq

end
end Checkpoint.NearIdeal
