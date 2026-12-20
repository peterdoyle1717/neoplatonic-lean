import Checkpoint.NearIdealSmooth

namespace Checkpoint.NearIdeal
open Matrix Filter
open scoped Matrix.Norms.Elementwise
noncomputable section

def actionLinearMap {n : ℕ} (q : Fin n → Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] (Fin n → Fin 4 → ℝ) where
  toFun := fun A v => A *ᵥ q v
  map_add' := by intro A B; funext v; exact Matrix.add_mulVec A B (q v)
  map_smul' := by intro t A; funext v; exact Matrix.smul_mulVec t A (q v)

def orbitGauge {N : Net} (idx : Fin 4 → Fin N.V) (R : FixedSep.IdealRealization N)
    (q : Fin N.V → Fin 4 → ℝ) (u : Fin 6 → ℝ) : Fin 6 → ℝ :=
  gaugeRows idx (Matrix.of (fun j => R.vec (idx j)))ᵀ
    (fun v => cayley (lieMatrix u) *ᵥ q v-R.vec v)

theorem gauge_lie_motion {N : Net} (idx : Fin 4 → Fin N.V) (R : FixedSep.IdealRealization N)
    (hQ : IsUnit (Matrix.of (fun j => R.vec (idx j)))ᵀ.det) (w : Fin 6 → ℝ) :
    gaugeRows idx (Matrix.of (fun j => R.vec (idx j)))ᵀ
      (fun v => lieMatrix w *ᵥ R.vec v)=w := by
  unfold gaugeRows
  rw [frame_motion_eq R.vec _ idx (lieMatrix w) (fun _ => rfl),normalize_frame _ _ hQ,
    lieCoords_lieMatrix]

theorem orbitGauge_base {N : Net} (idx : Fin 4 → Fin N.V) (R : FixedSep.IdealRealization N) :
    orbitGauge idx R R.vec 0=0 := by
  simp only [orbitGauge,lieMatrix_zero,cayley_zero,Matrix.one_mulVec,sub_self]
  exact map_zero (gaugeLinearMap idx (Matrix.of (fun j => R.vec (idx j)))ᵀ)

theorem orbitGauge_contDiffAt {N : Net} (idx : Fin 4 → Fin N.V) (R : FixedSep.IdealRealization N) :
    ContDiffAt ℝ ⊤ (fun p : (Fin N.V → Fin 4 → ℝ) × (Fin 6 → ℝ) =>
      orbitGauge idx R p.1 p.2) (R.vec,0) := by
  have hc : ContDiffAt ℝ ⊤ (fun p : (Fin N.V → Fin 4 → ℝ) × (Fin 6 → ℝ) =>
      cayley (lieMatrix p.2)) (R.vec,0) :=
    cayley_lie_contDiffAt.comp (R.vec,0) contDiffAt_snd
  have hm : ContDiffAt ℝ ⊤ (fun p : (Fin N.V → Fin 4 → ℝ) × (Fin 6 → ℝ) =>
      fun v => cayley (lieMatrix p.2) *ᵥ p.1 v-R.vec v) (R.vec,0) := by
    apply contDiffAt_pi.2
    intro v
    apply contDiffAt_pi.2
    intro i
    simp only [Matrix.mulVec,dotProduct,Pi.sub_apply]
    fun_prop
  exact (LinearMap.toContinuousLinearMap
    (gaugeLinearMap idx (Matrix.of (fun j => R.vec (idx j)))ᵀ)).contDiff.contDiffAt.comp (R.vec,0) hm

theorem orbitGauge_direction_derivative {N : Net} (idx : Fin 4 → Fin N.V)
    (R : FixedSep.IdealRealization N)
    (hQ : IsUnit (Matrix.of (fun j => R.vec (idx j)))ᵀ.det) (w : Fin 6 → ℝ) :
    HasDerivAt (fun t : ℝ => orbitGauge idx R R.vec (t • w)) ((2:ℝ) • w) 0 := by
  have hm := (LinearMap.toContinuousLinearMap (actionLinearMap R.vec)).hasFDerivAt.comp_hasDerivAt
    0 (cayley_direction_derivative w)
  have hg := (LinearMap.toContinuousLinearMap
    (gaugeLinearMap idx (Matrix.of (fun j => R.vec (idx j)))ᵀ)).hasFDerivAt.comp_hasDerivAt
    0 (hm.sub_const R.vec)
  change HasDerivAt (fun t : ℝ => orbitGauge idx R R.vec (t • w))
    (gaugeRows idx (Matrix.of (fun j => R.vec (idx j)))ᵀ
      (fun v => ((2:ℝ) • lieMatrix w) *ᵥ R.vec v)) 0 at hg
  simp only [Matrix.smul_mulVec] at hg
  change HasDerivAt (fun t : ℝ => orbitGauge idx R R.vec (t • w))
    (gaugeRows idx (Matrix.of (fun j => R.vec (idx j)))ᵀ
      ((2:ℝ) • (fun v => lieMatrix w *ᵥ R.vec v))) 0 at hg
  rw [gaugeRows_smul,gauge_lie_motion idx R hQ] at hg
  exact hg

theorem orbitGauge_fderiv_apply {N : Net} (idx : Fin 4 → Fin N.V)
    (R : FixedSep.IdealRealization N)
    (hQ : IsUnit (Matrix.of (fun j => R.vec (idx j)))ᵀ.det) (w : Fin 6 → ℝ) :
    fderiv ℝ (orbitGauge idx R R.vec) 0 w=(2:ℝ) • w := by
  have he : ContDiffAt ℝ ⊤ (fun u : Fin 6 → ℝ => (R.vec,u)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  have hc : ContDiffAt ℝ ⊤ (orbitGauge idx R R.vec) 0 :=
    (orbitGauge_contDiffAt idx R).comp 0 he
  have hl : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa only [one_smul] using (hasDerivAt_id (0:ℝ)).smul_const w
  have hh := (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact hh.unique (orbitGauge_direction_derivative idx R hQ w)

theorem orbitGauge_partial {N : Net} (idx : Fin 4 → Fin N.V)
    (R : FixedSep.IdealRealization N) :
    fderiv ℝ (fun p : (Fin N.V → Fin 4 → ℝ) × (Fin 6 → ℝ) => orbitGauge idx R p.1 p.2)
      (R.vec,0) ∘L ContinuousLinearMap.inr ℝ (Fin N.V → Fin 4 → ℝ) (Fin 6 → ℝ) =
      fderiv ℝ (orbitGauge idx R R.vec) 0 := by
  have hd := ((orbitGauge_contDiffAt idx R).differentiableAt (by simp)).hasFDerivAt
  have he : HasFDerivAt (fun u : Fin 6 → ℝ => (R.vec,u))
      (ContinuousLinearMap.inr ℝ (Fin N.V → Fin 4 → ℝ) (Fin 6 → ℝ)) 0 :=
    (hasFDerivAt_const R.vec (0:Fin 6 → ℝ)).prodMk (hasFDerivAt_id 0)
  exact (hd.comp 0 he).fderiv.symm

theorem orbitGauge_bijective {N : Net} (idx : Fin 4 → Fin N.V)
    (R : FixedSep.IdealRealization N)
    (hQ : IsUnit (Matrix.of (fun j => R.vec (idx j)))ᵀ.det) :
    Function.Bijective (fderiv ℝ (orbitGauge idx R R.vec) 0) := by
  constructor
  · intro u v h
    rw [orbitGauge_fderiv_apply idx R hQ,orbitGauge_fderiv_apply idx R hQ] at h
    ext i
    have hi := congrFun h i
    change 2*u i=2*v i at hi
    linarith
  · intro w
    refine ⟨(1/2:ℝ) • w,?_⟩
    rw [orbitGauge_fderiv_apply idx R hQ]
    ext i
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

theorem local_orbit {N : Net} (idx : Fin 4 → Fin N.V)
    (R : FixedSep.IdealRealization N)
    (hQ : IsUnit (Matrix.of (fun j => R.vec (idx j)))ᵀ.det) :
    ∃ u : (Fin N.V → Fin 4 → ℝ) → (Fin 6 → ℝ),
      u R.vec=0 ∧ ContinuousAt u R.vec ∧
      ∀ᶠ q in nhds R.vec,
        FixedSep.IsProperLorentz (cayley (lieMatrix (u q))) ∧ orbitGauge idx R q (u q)=0 := by
  have hc := orbitGauge_contDiffAt idx R
  have hi : (fderiv ℝ (fun p : (Fin N.V → Fin 4 → ℝ) × (Fin 6 → ℝ) => orbitGauge idx R p.1 p.2)
      (R.vec,0) ∘L ContinuousLinearMap.inr ℝ (Fin N.V → Fin 4 → ℝ) (Fin 6 → ℝ)).IsInvertible := by
    rw [orbitGauge_partial]
    have hb := orbitGauge_bijective idx R hQ
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hb.1)
      (LinearMap.range_eq_top.2 hb.2),rfl⟩
  let u := hc.implicitFunction (by simp) hi
  have hu : u R.vec=0 := hc.implicitFunction_apply_self (by simp) hi
  have hcont : ContinuousAt u R.vec := (hc.contDiffAt_implicitFunction (by simp) hi).continuousAt
  have he : ∀ᶠ q in nhds R.vec, orbitGauge idx R q (u q)=0 := by
    simpa only [orbitGauge_base] using hc.eventually_apply_implicitFunction (by simp) hi
  refine ⟨u,hu,hcont,?_⟩
  have hp := (hu ▸ hcont.tendsto).eventually cayley_proper_eventually
  filter_upwards [hp,he] with q hq heq
  exact ⟨hq,heq⟩

theorem local_orbit_matrix {N : Net} (idx : Fin 4 → Fin N.V)
    (R : FixedSep.IdealRealization N)
    (hQ : IsUnit (Matrix.of (fun j => R.vec (idx j)))ᵀ.det) :
    ∃ A : (Fin N.V → Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ,
      A R.vec=1 ∧ ContinuousAt A R.vec ∧
      ∀ᶠ q in nhds R.vec, FixedSep.IsProperLorentz (A q) ∧
        gaugeRows idx (Matrix.of (fun j => R.vec (idx j)))ᵀ
          (fun v => A q *ᵥ q v-R.vec v)=0 := by
  obtain ⟨u,hu,hc,he⟩ := local_orbit idx R hQ
  let A := fun q => cayley (lieMatrix (u q))
  have hA : A R.vec=1 := by simp [A,hu,lieMatrix_zero,cayley_zero]
  have hC : ContinuousAt (fun z : Fin 6 → ℝ => cayley (lieMatrix z)) (u R.vec) := by
    simpa only [hu] using cayley_lie_contDiffAt.continuousAt
  exact ⟨A,hA,hC.comp hc,he⟩

theorem local_solver_regular {N : Net} (hN : N.IsPrimeSixNet) (idx : Fin 4 → Fin N.V)
    (R : FixedSep.IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    (hQ : IsUnit (Matrix.of (fun j => R.vec (idx j)))ᵀ.det) :
    ∃ psi : (Fin N.V → ℝ) → (Fin N.V → Fin 4 → ℝ),
      psi 0=R.vec ∧ ContinuousAt psi 0 ∧
      (∃ V : Set (Fin N.V → ℝ), IsOpen V ∧ 0∈V ∧ ContinuousOn psi V) ∧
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
  have hd : ContDiffAt ℝ ⊤ psi 0 := hc.contDiffAt_implicitFunction (by simp) hi
  obtain ⟨V,hV,hcont⟩ := hd.contDiffOn (m:=1) (by simp) (by simp)
  obtain ⟨U,hUV,hU,h0U⟩ := mem_nhds_iff.1 hV
  refine ⟨psi,hc.implicitFunction_apply_self (by simp) hi,hd.continuousAt,
    ⟨U,hU,h0U,hcont.continuousOn.mono hUV⟩,?_,?_⟩
  · simpa only [augmented_base_zero hN.1 idx R] using hc.eventually_apply_implicitFunction (by simp) hi
  · simpa only [augmented_base_zero hN.1 idx R] using hc.eventually_apply_eq_iff_implicitFunction (by simp) hi

end
end Checkpoint.NearIdeal
