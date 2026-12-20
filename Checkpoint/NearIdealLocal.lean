import Checkpoint.NearIdealOrbit

namespace Checkpoint.NearIdeal
open Matrix Filter
open scoped Matrix.Norms.Elementwise
noncomputable section

theorem constraints_lorentz {N : Net} (sigma : Fin N.V → ℝ)
    (q : Fin N.V → Fin 4 → ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : ∀ x y, FixedSep.mink (A *ᵥ x) (A *ᵥ y)=FixedSep.mink x y) :
    constraints N sigma (fun v => A *ᵥ q v)=constraints N sigma q := by
  ext i
  cases i <;> simp only [constraints,Sum.elim_inl,Sum.elim_inr,hA]

theorem augmented_zero_of {N : Net} (idx : Fin 4 → Fin N.V)
    (R : FixedSep.IdealRealization N) (sigma : Fin N.V → ℝ) (q : Fin N.V → Fin 4 → ℝ)
    (hc : constraints N sigma q=0)
    (hg : gaugeRows idx (Matrix.of (fun j => R.vec (idx j)))ᵀ (q-R.vec)=0) :
    augmented idx R sigma q=0 := by
  ext i
  cases i <;> simp only [augmented,Sum.elim_inl,Sum.elim_inr,hc,hg,Pi.zero_apply]

theorem action_continuousAt {n : ℕ} (q : Fin n → Fin 4 → ℝ)
    (A : (Fin n → Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (hA : ContinuousAt A q) :
    ContinuousAt (fun p => fun v => A p *ᵥ p v) q := by
  apply continuousAt_pi.2
  intro v
  apply continuousAt_pi.2
  intro i
  have hAi (j : Fin 4) : ContinuousAt (fun p => A p i j) q :=
    continuousAt_pi.1 (continuousAt_pi.1 hA i) j
  have hpj (j : Fin 4) : ContinuousAt (fun p : Fin n → Fin 4 → ℝ => p v j) q :=
    ((continuous_apply j).comp (continuous_apply v)).continuousAt
  simpa only [Matrix.mulVec,dotProduct,Fin.sum_univ_four] using
    (((hAi 0).mul (hpj 0)).add ((hAi 1).mul (hpj 1))).add
      ((hAi 2).mul (hpj 2)) |>.add ((hAi 3).mul (hpj 3))

set_option maxHeartbeats 800000 in
theorem local_compact_uniqueness {N : Net} (hN : N.IsPrimeSixNet)
    (R : FixedSep.IdealRealization N) (hR : FixedSep.StrictlyConvex R) :
    ∃ psi : (Fin N.V → ℝ) → (Fin N.V → Fin 4 → ℝ),
      psi 0=R.vec ∧ ContinuousAt psi 0 ∧
      (∃ V : Set (Fin N.V → ℝ), IsOpen V ∧ 0∈V ∧ ContinuousOn psi V) ∧
      (∀ᶠ sigma in nhds 0, constraints N sigma (psi sigma)=0) ∧
      ∃ U : Set (Fin N.V → Fin 4 → ℝ), IsOpen U ∧ R.vec∈U ∧
        ∀ᶠ sigma in nhds 0, ∀ q∈U, constraints N sigma q=0 →
          ∃ B : Matrix (Fin 4) (Fin 4) ℝ, FixedSep.IsProperLorentz B ∧
            ∀ v, B *ᵥ psi sigma v=q v := by
  obtain ⟨idx,hQ⟩ := exists_strict_frame hN.1 R hR
  obtain ⟨psi,hpsi,hcont,hreg,hzero,hunique⟩ := local_solver_regular hN idx R hR hQ
  obtain ⟨A,hA,hAc,horbit⟩ := local_orbit_matrix idx R hQ
  let P : (Fin N.V → Fin 4 → ℝ) → (Fin N.V → Fin 4 → ℝ) := fun q v => A q *ᵥ q v
  have hP : ContinuousAt P R.vec := action_continuousAt R.vec A hAc
  have hPR : P R.vec=R.vec := by simp [P,hA]
  have hpair : ContinuousAt
      (fun p : (Fin N.V → ℝ) × (Fin N.V → Fin 4 → ℝ) => (p.1,P p.2)) (0,R.vec) :=
    continuousAt_fst.prodMk (ContinuousAt.comp
      (f:=fun p : (Fin N.V → ℝ) × (Fin N.V → Fin 4 → ℝ) => p.2)
      (g:=P) hP continuousAt_snd)
  have ht : Tendsto (fun p : (Fin N.V → ℝ) × (Fin N.V → Fin 4 → ℝ) => (p.1,P p.2))
      (nhds (0,R.vec)) (nhds (0,R.vec)) := by simpa only [hPR] using hpair.tendsto
  have he := ht.eventually hunique
  obtain ⟨S,U,hS,h0S,hU,hRU,hrect⟩ := mem_nhds_prod_iff'.1 he
  obtain ⟨U0,hU0sub,hU0,hRU0⟩ := mem_nhds_iff.1 horbit
  refine ⟨psi,hpsi,hcont,hreg,?_,U∩U0,hU.inter hU0,⟨hRU,hRU0⟩,?_⟩
  · filter_upwards [hzero] with sigma hs
    ext i
    exact congrFun hs (Sum.inl i)
  · filter_upwards [hS.mem_nhds h0S] with sigma hs
    intro q hq hqzero
    have hoa := hU0sub hq.2
    have hcz : constraints N sigma (P q)=0 := by
      rw [constraints_lorentz sigma q (A q) hoa.1.1]
      exact hqzero
    have haz : augmented idx R sigma (P q)=0 := augmented_zero_of idx R sigma (P q) hcz hoa.2
    have hrel : augmented idx R sigma (P q)=0 ↔ psi sigma=P q :=
      hrect (show (sigma,q)∈S ×ˢ U from ⟨hs,hq.1⟩)
    have hmatch : psi sigma=P q := hrel.1 haz
    have hu : IsUnit (A q).det := hoa.1.2.1.symm ▸ isUnit_one
    refine ⟨(A q)⁻¹,proper_inverse (A q) hoa.1,fun v => ?_⟩
    rw [congrFun hmatch v]
    change (A q)⁻¹ *ᵥ (A q *ᵥ q v)=q v
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hu,Matrix.one_mulVec]

theorem constraints_parameter_iff (N : Net) (r : Fin N.V → ℝ) (q : Fin N.V → Fin 4 → ℝ) :
    constraints N (fun v => Real.exp (-2*r v)) q=0 ↔
      (∀ v, FixedSep.mink (q v) (q v) = -2*Real.exp (-2*r v)) ∧
      ∀ e∈N.edges, FixedSep.mink (q e.1) (q e.2) =
        -(1+Real.exp (-2*r e.1)*Real.exp (-2*r e.2)) := by
  constructor
  · intro h
    constructor
    · intro v
      have hv := congrFun h (Sum.inl v)
      change FixedSep.mink (q v) (q v)+2*Real.exp (-2*r v)=0 at hv
      linarith
    · intro e he
      have hv := congrFun h (Sum.inr ⟨e,he⟩)
      change FixedSep.mink (q e.1) (q e.2)+1+
        Real.exp (-2*r e.1)*Real.exp (-2*r e.2)=0 at hv
      linarith
  · rintro ⟨hn,he⟩
    ext i
    cases i with
    | inl v =>
      change FixedSep.mink (q v) (q v)+2*Real.exp (-2*r v)=0
      rw [hn v]
      ring
    | inr e =>
      change FixedSep.mink (q e.1.1) (q e.1.2)+1+
        Real.exp (-2*r e.1.1)*Real.exp (-2*r e.1.2)=0
      rw [he e.1 e.2]
      ring

theorem constraints_of_realization (N : Net) (r : Fin N.V → ℝ) (Y : Fin N.V → Fin 4 → ℝ)
    (hY : FiniteRadius.IsRealization N r Y) :
    constraints N (fun v => Real.exp (-2*r v))
      (fun v => (Real.sqrt 2*Real.exp (-r v)) • Y v)=0 := by
  have h := (realization_iff N r Y).1 hY
  exact (constraints_parameter_iff N r _).2 ⟨fun v => (h.2.1 v).1,h.2.2⟩

theorem rescale_congruent (N : Net) (r : Fin N.V → ℝ) (q Y : Fin N.V → Fin 4 → ℝ)
    (B : Matrix (Fin 4) (Fin 4) ℝ) (hB : FixedSep.IsProperLorentz B)
    (he : ∀ v, B *ᵥ q v=(Real.sqrt 2*Real.exp (-r v)) • Y v) :
    FiniteRadius.Congruent N (fun v => (Real.sqrt 2*Real.exp (-r v))⁻¹ • q v) Y := by
  refine ⟨B,hB,fun v => ?_⟩
  rw [Matrix.mulVec_smul,he v,smul_smul,
    inv_mul_cancel₀ (ne_of_gt (scale_pos (r v))),one_smul]

end
end Checkpoint.NearIdeal
