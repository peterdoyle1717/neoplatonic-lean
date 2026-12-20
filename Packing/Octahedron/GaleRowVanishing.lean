import Packing.Octahedron.TwoTieKernel
import Packing.Octahedron.KernelPatterns
import Packing.Octahedron.InertiaCount
import Mathlib

/-!
# `n_2 = 0` kills a Gale row; the Lorentz rank drop; the planar closure lemma

The algebraic half of the paper's `n_2 ≠ 0` argument (Section 8, after
(8.7)).  In the displayed two-tie Gale basis `u = tiedDiff = (1,1,-1,-1,0,0)`,
`v = pairVector p q`, `n_2 = (p_2+q_2)(p_2-q_2) = 0` makes `v` vanish at
`A_2` or `B_2`; `u` vanishes on pair 2, so when the kernel is spanned by
`u, v` every kernel vector vanishes at that vertex
(`kernel_vanishes_of_n2_zero`).  Under the Lorentz factorization
`Ĝ = Λᵀ J Λ` with `Λ` of full row rank, `ker Ĝ = ker Λ`
(`LorentzGram.kerSpace_eq_ker`), so a two-dimensional kernel vanishing at
`v₀` forces the five other columns of `Λ` to have rank at most three
(`five_columns_rank_le_three`).  The planar closure lemma
(`closed_link_sum_eq_two_pi`): four unit complex numbers with positive
turns of angles in `(0, π)` that close up have angle sum `2π`.  The
geometric bridge (tangent directions, face angles, the assembled
`n_2 ≠ 0`) is a separate packet; nothing here asserts `n_2 ≠ 0`.
-/

namespace Packing.Octahedron

open Matrix

noncomputable section

/-! ## The kernel spanned by the displayed basis -/

section kernelSpan

variable (x : OctVertex → ℝ) (A : OppositeParams)

/-- A two-dimensional kernel containing two independent vectors is their span. -/
theorem kerSpace_eq_span_of_finrank_two (hfin : Module.finrank ℝ (kerSpace x A) = 2)
    {u v : OctVertex → ℝ} (hu : u ∈ kerSpace x A) (hv : v ∈ kerSpace x A)
    (hind : LinearIndependent ℝ ![u, v]) :
    kerSpace x A = Submodule.span ℝ (Set.range ![u, v]) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro w ⟨j, rfl⟩
    fin_cases j
    · exact hu
    · exact hv
  · rw [finrank_span_eq_card hind, hfin]; simp

theorem n2_eq_zero_iff (p q : Fin 3 → ℝ) :
    (p 2 + q 2) * (p 2 - q 2) = 0 ↔
      pairVector p q (OctVertex.A 2) = 0 ∨ pairVector p q (OctVertex.B 2) = 0 := by
  rw [pairVector_A, pairVector_B, mul_eq_zero]

theorem tiedDiff_pair_two (b : Bool) : tiedDiff (2, b) = 0 := by
  cases b <;> simp [tiedDiff, pairVector]

/-- `n_2 = 0`: every kernel vector vanishes at a vertex of pair 2. -/
theorem kernel_vanishes_of_n2_zero (p q : Fin 3 → ℝ)
    (hspan : kerSpace x A = Submodule.span ℝ (Set.range ![tiedDiff, pairVector p q]))
    (hn2 : (p 2 + q 2) * (p 2 - q 2) = 0) :
    ∃ v₀ : OctVertex, v₀.1 = 2 ∧ ∀ v ∈ kerSpace x A, v v₀ = 0 := by
  have key : ∀ v₀ : OctVertex, v₀.1 = 2 → pairVector p q v₀ = 0 →
      ∀ v ∈ kerSpace x A, v v₀ = 0 := by
    intro v₀ h2 hpq v hv
    rw [hspan, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, rfl⟩ := hv
    have ht : tiedDiff v₀ = 0 := by
      obtain ⟨i, b⟩ := v₀
      simp only at h2
      subst h2
      exact tiedDiff_pair_two b
    simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, ht, hpq, mul_zero, add_zero]
  rcases (n2_eq_zero_iff p q).mp hn2 with h | h
  · exact ⟨OctVertex.A 2, rfl, key _ rfl h⟩
  · exact ⟨OctVertex.B 2, rfl, key _ rfl h⟩

end kernelSpan

/-! ## The Lorentz rank drop -/

section lorentzRank

variable {x : OctVertex → ℝ} {A : OppositeParams}

/-- Under full row rank of `Λ`, `ker Ĝ = ker Λ`. -/
theorem LorentzGram.kerSpace_eq_ker (h : LorentzGram x A) (hsurj : Function.Surjective h.Λ.mulVec) :
    kerSpace x A = LinearMap.ker (Matrix.toLin' h.Λ) := by
  ext v
  rw [mem_kerSpace_iff, LinearMap.mem_ker, Matrix.toLin'_apply]
  constructor
  · intro hv
    rw [h.gram, ← mulVec_mulVec, ← mulVec_mulVec] at hv
    have hy0 : lorentzJ *ᵥ (h.Λ *ᵥ v) = 0 := by
      funext k
      obtain ⟨u, hu⟩ := hsurj (Pi.single k 1)
      have hdot : (lorentzJ *ᵥ (h.Λ *ᵥ v)) ⬝ᵥ (h.Λ *ᵥ u) = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hv, zero_dotProduct]
      rw [hu, dotProduct_single, mul_one] at hdot
      simpa using hdot
    funext k
    have hk := congrFun hy0 k
    simp only [lorentzJ, mulVec_diagonal, Pi.zero_apply] at hk
    fin_cases k <;> simpa using hk
  · intro hv
    rw [h.gram, ← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_zero, mulVec_zero]

theorem card_ne_vertex (v₀ : OctVertex) : Fintype.card {w : OctVertex // w ≠ v₀} = 5 := by
  revert v₀; decide

/-- The five columns of `Λ` other than `v₀`. -/
def restrictColumns (Λ : Matrix (Fin 4) OctVertex ℝ) (v₀ : OctVertex) :
    Matrix (Fin 4) {w : OctVertex // w ≠ v₀} ℝ :=
  Matrix.of fun a w => Λ a w

/-- The restriction to the coordinates other than `v₀`. -/
def restrictCoords (v₀ : OctVertex) : (OctVertex → ℝ) →ₗ[ℝ] ({w : OctVertex // w ≠ v₀} → ℝ) :=
  LinearMap.pi fun w => LinearMap.proj w.1

theorem restrictCoords_apply (v₀ : OctVertex) (v : OctVertex → ℝ) (w : {w : OctVertex // w ≠ v₀}) :
    restrictCoords v₀ v w = v w := rfl

/-- A two-dimensional kernel vanishing at `v₀` forces the other five columns to rank `≤ 3`. -/
theorem five_columns_rank_le_three (h : LorentzGram x A) (hsurj : Function.Surjective h.Λ.mulVec)
    (hfin : Module.finrank ℝ (kerSpace x A) = 2) (v₀ : OctVertex)
    (hvan : ∀ v ∈ kerSpace x A, v v₀ = 0) : (restrictColumns h.Λ v₀).rank ≤ 3 := by
  -- kernel vectors restrict into the kernel of the five-column matrix
  have hres : ∀ v ∈ kerSpace x A,
      restrictCoords v₀ v ∈ LinearMap.ker (restrictColumns h.Λ v₀).mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hΛ : h.Λ *ᵥ v = 0 := by
      have := hv
      rw [h.kerSpace_eq_ker hsurj, LinearMap.mem_ker, Matrix.toLin'_apply] at this
      exact this
    funext a
    have hfull : ∑ w, h.Λ a w * v w = 0 := by
      have := congrFun hΛ a
      simpa [mulVec, dotProduct] using this
    have hsplit := Finset.add_sum_erase Finset.univ (fun w => h.Λ a w * v w) (Finset.mem_univ v₀)
    simp only [hvan v hv, mul_zero, zero_add] at hsplit
    simp only [mulVec, dotProduct, restrictColumns, Matrix.of_apply, restrictCoords_apply,
      Pi.zero_apply]
    rw [← Finset.sum_subtype (Finset.univ.erase v₀) (fun w => by simp) (fun w => h.Λ a w * v w),
      hsplit]
    exact hfull
  -- the restriction is injective on the kernel
  let f : kerSpace x A →ₗ[ℝ] LinearMap.ker (restrictColumns h.Λ v₀).mulVecLin :=
    (restrictCoords v₀).restrict hres
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ⟨v, hv⟩ hfv
    have h0 : restrictCoords v₀ v = 0 := by
      have := congrArg Subtype.val hfv
      simpa [f, LinearMap.restrict_apply] using this
    apply Subtype.ext
    funext w
    by_cases hw : w = v₀
    · subst hw; exact hvan v hv
    · have := congrFun h0 ⟨w, hw⟩
      simpa [restrictCoords_apply] using this
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [hfin] at hle
  have hrn := LinearMap.finrank_range_add_finrank_ker (restrictColumns h.Λ v₀).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, card_ne_vertex] at hrn
  unfold Matrix.rank
  omega

end lorentzRank

/-! ## The planar closure lemma -/

section planar

open Complex

/-- A unit complex number with real part `cos θ` and positive imaginary part, `0 < θ < π`,
is the turn `exp (θ i)`. -/
theorem unit_turn_eq_exp {w : ℂ} {θ : ℝ} (hw : ‖w‖ = 1) (hre : w.re = Real.cos θ) (him : 0 < w.im)
    (h0 : 0 < θ) (hπ : θ < Real.pi) : w = Complex.exp (θ * Complex.I) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hnorm : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw]; norm_num
  have h1 : w.im ^ 2 = Real.sin θ ^ 2 := by
    rw [hre] at hnorm
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have him' : w.im = Real.sin θ := (sq_eq_sq₀ him.le hsin.le).mp h1
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, hre]
  · rw [Complex.exp_ofReal_mul_I_im, him']

/-- The turn from `z j` to `z (j+1)`. -/
def turn (z : Fin 4 → ℂ) (j : Fin 4) : ℂ := (starRingEnd ℂ) (z j) * z (j + 1)

theorem turn_prod_eq_one (z : Fin 4 → ℂ) (hz : ∀ j, ‖z j‖ = 1) :
    turn z 0 * turn z 1 * turn z 2 * turn z 3 = 1 := by
  have hmc : ∀ j, z j * (starRingEnd ℂ) (z j) = 1 := fun j => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have : turn z 0 * turn z 1 * turn z 2 * turn z 3 =
      (z 1 * (starRingEnd ℂ) (z 1)) * (z 2 * (starRingEnd ℂ) (z 2)) *
        (z 3 * (starRingEnd ℂ) (z 3)) * (z 0 * (starRingEnd ℂ) (z 0)) := by
    simp only [turn, show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
      show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl]
    ring
  rw [this, hmc, hmc, hmc, hmc]; ring

/-- Four unit complex numbers with consecutive counterclockwise turns of angles `θ_j ∈ (0, π)`
that close up have `Σ θ_j = 2π`. -/
theorem closed_link_sum_eq_two_pi (z : Fin 4 → ℂ) (θ : Fin 4 → ℝ) (hz : ∀ j, ‖z j‖ = 1)
    (h0 : ∀ j, 0 < θ j) (hπ : ∀ j, θ j < Real.pi)
    (hre : ∀ j, (turn z j).re = Real.cos (θ j)) (him : ∀ j, 0 < (turn z j).im) :
    θ 0 + θ 1 + θ 2 + θ 3 = 2 * Real.pi := by
  have hturn : ∀ j, turn z j = Complex.exp (θ j * Complex.I) := fun j =>
    unit_turn_eq_exp (by simp only [turn]; rw [norm_mul, Complex.norm_conj, hz, hz, one_mul])
      (hre j) (him j) (h0 j) (hπ j)
  have hprod := turn_prod_eq_one z hz
  rw [hturn, hturn, hturn, hturn, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add] at hprod
  rw [Complex.exp_eq_one_iff] at hprod
  obtain ⟨n, hn⟩ := hprod
  have hsum : ((θ 0 + θ 1 + θ 2 + θ 3 : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h' : ((θ 0 + θ 1 + θ 2 + θ 3 : ℝ) : ℂ) * Complex.I =
        (n : ℂ) * (2 * Real.pi) * Complex.I := by
      push_cast; linear_combination hn
    exact mul_right_cancel₀ hI h'
  have hreal : θ 0 + θ 1 + θ 2 + θ 3 = n * (2 * Real.pi) := by exact_mod_cast hsum
  have hpos := Real.pi_pos
  have hlow : 0 < θ 0 + θ 1 + θ 2 + θ 3 := by linarith [h0 0, h0 1, h0 2, h0 3]
  have hhigh : θ 0 + θ 1 + θ 2 + θ 3 < 4 * Real.pi := by linarith [hπ 0, hπ 1, hπ 2, hπ 3]
  have hn0 : (0 : ℝ) < n := by nlinarith
  have hn2 : (n : ℝ) < 2 := by nlinarith
  have hn0' : (0 : ℤ) < n := by exact_mod_cast hn0
  have hn2' : n < 2 := by exact_mod_cast hn2
  have hn1 : n = 1 := by omega
  rw [hreal, hn1]; push_cast; ring

/-- The clockwise orientation: all turns with negative imaginary part give the same conclusion
(conjugating the chart reverses the orientation). -/
theorem closed_link_sum_eq_two_pi_neg (z : Fin 4 → ℂ) (θ : Fin 4 → ℝ) (hz : ∀ j, ‖z j‖ = 1)
    (h0 : ∀ j, 0 < θ j) (hπ : ∀ j, θ j < Real.pi)
    (hre : ∀ j, (turn z j).re = Real.cos (θ j)) (him : ∀ j, (turn z j).im < 0) :
    θ 0 + θ 1 + θ 2 + θ 3 = 2 * Real.pi := by
  apply closed_link_sum_eq_two_pi (fun j => (starRingEnd ℂ) (z j)) θ
  · intro j; rw [Complex.norm_conj]; exact hz j
  · exact h0
  · exact hπ
  · intro j
    have : turn (fun j => (starRingEnd ℂ) (z j)) j = (starRingEnd ℂ) (turn z j) := by
      simp [turn]
    rw [this, Complex.conj_re]; exact hre j
  · intro j
    have : turn (fun j => (starRingEnd ℂ) (z j)) j = (starRingEnd ℂ) (turn z j) := by
      simp [turn]
    rw [this, Complex.conj_im]; linarith [him j]

/-- The form consumed by the bridge: a closed positively turning link is not short. -/
theorem closed_link_not_short (z : Fin 4 → ℂ) (θ : Fin 4 → ℝ) (hz : ∀ j, ‖z j‖ = 1)
    (h0 : ∀ j, 0 < θ j) (hπ : ∀ j, θ j < Real.pi)
    (hre : ∀ j, (turn z j).re = Real.cos (θ j)) (him : ∀ j, 0 < (turn z j).im) :
    ¬ (θ 0 + θ 1 + θ 2 + θ 3 < 2 * Real.pi) := by
  rw [closed_link_sum_eq_two_pi z θ hz h0 hπ hre him]; exact lt_irrefl _

end planar

/-! ## The finite combinatorial bridge -/

/-- The vertices other than `v₀` are `opposite v₀` and its four link corners. -/
theorem ne_vertex_iff_opposite_or_link (v₀ w : OctVertex) :
    w ≠ v₀ ↔ w = OctVertex.opposite v₀ ∨ ∃ j : Fin 4, w = octLink (OctVertex.opposite v₀) j := by
  revert v₀ w; decide

end

end Packing.Octahedron
