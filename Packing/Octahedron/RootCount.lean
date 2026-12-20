import Packing.Octahedron.SelectedRootAlgebra
import Mathlib

/-!
# Root count and the largest admitted root (lemma C4, root part)

Descartes' rule of signs (Mathlib's `Polynomial.roots_countP_pos_le_signVariations`)
bounds the positive roots of the cleared quartic `P(z) = c₄ z⁴ + c₃ z³ + c₂ z² + c₁ z + c₀`
with `c₄ > 0`, `c₀ ≥ 0`, and `c₃ < 0 → c₂ < 0` (paper (3.2h)) by two, counted with multiplicity.  An
upward crossing (a root with positive derivative) is then the largest positive root
(`largest_root_of_upward`): any root above it would force either a third root or a
double root.  Two upward crossings are impossible (`no_two_upward_roots`).
-/

namespace Packing.Octahedron

open Polynomial Filter Topology

noncomputable section

/-! ## Upward crossings -/

theorem eventually_pos_right_of_deriv_pos {f : ℝ → ℝ} {z f' : ℝ} (hf : HasDerivAt f f' z)
    (h0 : f z = 0) (hpos : 0 < f') : ∀ᶠ x in 𝓝[>] z, 0 < f x := by
  rw [hasDerivAt_iff_tendsto_slope] at hf
  have hslope : ∀ᶠ x in 𝓝[≠] z, 0 < slope f z x := hf.eventually (lt_mem_nhds hpos)
  have hle : 𝓝[>] z ≤ 𝓝[≠] z := nhdsWithin_mono z fun x hx => ne_of_gt hx
  filter_upwards [hle hslope, self_mem_nhdsWithin] with x hx hxz
  rw [slope_def_field, h0, sub_zero] at hx
  have hxz' : 0 < x - z := sub_pos.mpr hxz
  rcases div_pos_iff.mp hx with h | h
  · exact h.1
  · linarith [h.2]

theorem eventually_neg_left_of_deriv_pos {f : ℝ → ℝ} {z f' : ℝ} (hf : HasDerivAt f f' z)
    (h0 : f z = 0) (hpos : 0 < f') : ∀ᶠ x in 𝓝[<] z, f x < 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hf
  have hslope : ∀ᶠ x in 𝓝[≠] z, 0 < slope f z x := hf.eventually (lt_mem_nhds hpos)
  have hle : 𝓝[<] z ≤ 𝓝[≠] z := nhdsWithin_mono z fun x hx => ne_of_lt hx
  filter_upwards [hle hslope, self_mem_nhdsWithin] with x hx hxz
  rw [slope_def_field, h0, sub_zero] at hx
  have hxz' : x - z < 0 := sub_neg.mpr hxz
  rcases div_pos_iff.mp hx with h | h
  · linarith [h.2]
  · exact h.1

/-- Between two upward-crossing zeros there is another zero. -/
theorem exists_zero_between_of_upward {f : ℝ → ℝ} {z₁ z₂ f₁ f₂ : ℝ} (hlt : z₁ < z₂)
    (hc : ContinuousOn f (Set.Icc z₁ z₂)) (h1 : HasDerivAt f f₁ z₁) (h2 : HasDerivAt f f₂ z₂)
    (hz1 : f z₁ = 0) (hz2 : f z₂ = 0) (hf1 : 0 < f₁) (hf2 : 0 < f₂) :
    ∃ z, z₁ < z ∧ z < z₂ ∧ f z = 0 := by
  obtain ⟨a, ⟨ha1, ha2⟩, hfa⟩ := ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT hlt)).and
    (eventually_pos_right_of_deriv_pos h1 hz1 hf1)).exists
  obtain ⟨b, ⟨hb1, hb2⟩, hfb⟩ := ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT ha2)).and
    (eventually_neg_left_of_deriv_pos h2 hz2 hf2)).exists
  have hab : a ≤ b := hb1.le
  have hsub : Set.Icc a b ⊆ Set.Icc z₁ z₂ := Set.Icc_subset_Icc ha1.le hb2.le
  have hivt := intermediate_value_Ioo' hab (hc.mono hsub)
  have h0 : (0 : ℝ) ∈ Set.Ioo (f b) (f a) := ⟨hfb, hfa⟩
  obtain ⟨z, ⟨hza, hzb⟩, hz⟩ := hivt h0
  exact ⟨z, lt_trans ha1 hza, lt_trans hzb hb2, hz⟩

/-! ## The explicit quartic and Descartes' rule -/

/-- The quartic `c₄ X⁴ + c₃ X³ + c₂ X² + c₁ X + c₀`. -/
def chartQuartic (c₄ c₃ c₂ c₁ c₀ : ℝ) : ℝ[X] :=
  C c₄ * X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀

theorem quartic_eval (c₄ c₃ c₂ c₁ c₀ z : ℝ) :
    (chartQuartic c₄ c₃ c₂ c₁ c₀).eval z = c₄ * z ^ 4 + c₃ * z ^ 3 + c₂ * z ^ 2 + c₁ * z + c₀ := by
  simp [chartQuartic]

theorem quartic_derivative_eval (c₄ c₃ c₂ c₁ c₀ z : ℝ) :
    (derivative (chartQuartic c₄ c₃ c₂ c₁ c₀)).eval z =
      4 * c₄ * z ^ 3 + 3 * c₃ * z ^ 2 + 2 * c₂ * z + c₁ := by
  simp [chartQuartic]
  ring

theorem quartic_coeff (c₄ c₃ c₂ c₁ c₀ : ℝ) (n : ℕ) :
    (chartQuartic c₄ c₃ c₂ c₁ c₀).coeff n =
      if n = 4 then c₄ else if n = 3 then c₃ else if n = 2 then c₂ else if n = 1 then c₁
        else if n = 0 then c₀ else 0 := by
  simp only [chartQuartic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  rcases n with _ | _ | _ | _ | _ | n <;> simp

theorem quartic_natDegree_le (c₄ c₃ c₂ c₁ c₀ : ℝ) : (chartQuartic c₄ c₃ c₂ c₁ c₀).natDegree ≤ 4 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [quartic_coeff]
  have : n ≠ 4 := by omega
  have : n ≠ 3 := by omega
  have : n ≠ 2 := by omega
  have : n ≠ 1 := by omega
  have : n ≠ 0 := by omega
  simp [*]

theorem quartic_degree (c₄ c₃ c₂ c₁ c₀ : ℝ) (h₄ : c₄ ≠ 0) : (chartQuartic c₄ c₃ c₂ c₁ c₀).degree = 4 := by
  apply le_antisymm
  · exact (degree_le_of_natDegree_le (quartic_natDegree_le c₄ c₃ c₂ c₁ c₀))
  · apply le_degree_of_ne_zero
    rw [quartic_coeff]; simpa using h₄

theorem quartic_ne_zero (c₄ c₃ c₂ c₁ c₀ : ℝ) (h₄ : c₄ ≠ 0) : chartQuartic c₄ c₃ c₂ c₁ c₀ ≠ 0 := by
  intro h
  have := quartic_degree c₄ c₃ c₂ c₁ c₀ h₄
  rw [h, degree_zero] at this
  exact absurd this (by decide)

theorem quartic_coeffList (c₄ c₃ c₂ c₁ c₀ : ℝ) (h₄ : c₄ ≠ 0) :
    (chartQuartic c₄ c₃ c₂ c₁ c₀).coeffList = [c₄, c₃, c₂, c₁, c₀] := by
  unfold coeffList
  rw [quartic_degree c₄ c₃ c₂ c₁ c₀ h₄]
  simp [List.range_succ, quartic_coeff]

/-- Descartes' sign count of the quartic with `c₄ > 0`, `c₀ ≥ 0`, and `c₃ < 0 → c₂ < 0`
(paper (3.2h)) is at most two. -/
theorem signVariations_quartic_le_two (c₄ c₃ c₂ c₁ c₀ : ℝ) (h₄ : 0 < c₄) (h₀ : 0 ≤ c₀)
    (h32 : c₃ < 0 → c₂ < 0) : (chartQuartic c₄ c₃ c₂ c₁ c₀).signVariations ≤ 2 := by
  unfold signVariations
  rw [quartic_coeffList c₄ c₃ c₂ c₁ c₀ h₄.ne']
  have s4 : SignType.sign c₄ = 1 := sign_pos h₄
  have key : ∀ s3 s2 s1 s0 : SignType, s0 ≠ -1 → (s3 = -1 → s2 = -1) →
      (([1, s3, s2, s1, s0].filter (· ≠ 0)).destutter (· ≠ ·)).length - 1 ≤ 2 := by
    decide
  have hs0 : SignType.sign c₀ ≠ -1 := by
    intro h
    have := sign_eq_neg_one_iff.mp h
    linarith
  have hs32 : SignType.sign c₃ = -1 → SignType.sign c₂ = -1 := fun h =>
    sign_neg (h32 (sign_eq_neg_one_iff.mp h))
  have := key (SignType.sign c₃) (SignType.sign c₂) (SignType.sign c₁) (SignType.sign c₀) hs0 hs32
  simpa [s4] using this

theorem countP_pos_roots_quartic_le_two (c₄ c₃ c₂ c₁ c₀ : ℝ) (h₄ : 0 < c₄) (h₀ : 0 ≤ c₀)
    (h32 : c₃ < 0 → c₂ < 0) : (chartQuartic c₄ c₃ c₂ c₁ c₀).roots.countP (fun x => 0 < x) ≤ 2 :=
  (roots_countP_pos_le_signVariations _).trans (signVariations_quartic_le_two c₄ c₃ c₂ c₁ c₀ h₄ h₀ h32)

/-! ## Root multiplicities -/

theorem two_le_rootMultiplicity_of_derivative {p : ℝ[X]} {t : ℝ} (h0 : p.IsRoot t)
    (h1 : (derivative p).IsRoot t) (hp : p ≠ 0) : 2 ≤ rootMultiplicity t p := by
  have hder : derivative p ≠ 0 := by
    intro hd
    have hdeg := natDegree_eq_zero_of_derivative_eq_zero hd
    rw [natDegree_eq_zero] at hdeg
    obtain ⟨c, hc⟩ := hdeg
    rw [← hc] at h0 hp
    simp [IsRoot] at h0
    simp [h0] at hp
  have hpos : 0 < (derivative p).rootMultiplicity t := (rootMultiplicity_pos hder).mpr h1
  have := derivative_rootMultiplicity_of_root h0
  omega

theorem three_le_countP_of_double {p : ℝ[X]} (hp : p ≠ 0) {z₀ z₁ : ℝ} (hne : z₀ ≠ z₁) (h0 : 0 < z₀)
    (h1 : 0 < z₁) (r0 : p.IsRoot z₀) (m1 : 2 ≤ rootMultiplicity z₁ p) :
    3 ≤ p.roots.countP (fun x => 0 < x) := by
  classical
  rw [Multiset.countP_eq_card_filter]
  have hle : ({z₀} + Multiset.replicate 2 z₁ : Multiset ℝ) ≤ p.roots.filter (fun x => 0 < x) := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_filter, Multiset.count_add, Multiset.count_singleton, Multiset.count_replicate]
    by_cases h0a : a = z₀
    · subst h0a
      rw [if_pos h0, count_roots]
      simp only [if_true, Ne.symm hne, if_false, add_zero]
      exact (rootMultiplicity_pos hp).mpr r0
    · by_cases h1a : a = z₁
      · subst h1a
        rw [if_pos h1, count_roots]
        simp only [h0a, if_false, if_true, zero_add]
        exact m1
      · simp [h0a, Ne.symm h1a]
  have := Multiset.card_le_card hle
  simpa using this

theorem three_le_countP_of_three_roots {p : ℝ[X]} (hp : p ≠ 0) {z₀ z₁ z₂ : ℝ} (h01 : z₀ < z₁)
    (h12 : z₁ < z₂) (h0 : 0 < z₀) (r0 : p.IsRoot z₀) (r1 : p.IsRoot z₁) (r2 : p.IsRoot z₂) :
    3 ≤ p.roots.countP (fun x => 0 < x) := by
  classical
  rw [Multiset.countP_eq_card_filter]
  have hsub : ({z₀, z₁, z₂} : Finset ℝ) ⊆ (p.roots.filter (fun x => 0 < x)).toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset, Multiset.mem_filter, mem_roots hp]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨r0, h0⟩
    · exact ⟨r1, lt_trans h0 h01⟩
    · exact ⟨r2, lt_trans (lt_trans h0 h01) h12⟩
  have hcard : ({z₀, z₁, z₂} : Finset ℝ).card = 3 :=
    Finset.card_eq_three.mpr ⟨z₀, z₁, z₂, h01.ne, (lt_trans h01 h12).ne, h12.ne, rfl⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Multiset.toFinset_card_le (p.roots.filter (fun x => 0 < x))
  omega

/-! ## The largest admitted root -/

/-- Two upward-crossing positive roots of the chartQuartic are impossible. -/
theorem no_two_upward_roots (c₄ c₃ c₂ c₁ c₀ : ℝ) (h₄ : 0 < c₄) (h₀ : 0 ≤ c₀) (h32 : c₃ < 0 → c₂ < 0)
    {z₁ z₂ : ℝ} (hz1 : 0 < z₁) (hlt : z₁ < z₂)
    (r1 : (chartQuartic c₄ c₃ c₂ c₁ c₀).eval z₁ = 0) (r2 : (chartQuartic c₄ c₃ c₂ c₁ c₀).eval z₂ = 0)
    (d1 : 0 < (derivative (chartQuartic c₄ c₃ c₂ c₁ c₀)).eval z₁)
    (d2 : 0 < (derivative (chartQuartic c₄ c₃ c₂ c₁ c₀)).eval z₂) : False := by
  set p := chartQuartic c₄ c₃ c₂ c₁ c₀ with hp
  have hp0 : p ≠ 0 := quartic_ne_zero c₄ c₃ c₂ c₁ c₀ h₄.ne'
  obtain ⟨z, hz1', hz2', hz⟩ := exists_zero_between_of_upward hlt
    (p.continuous_aeval.continuousOn) (p.hasDerivAt z₁) (p.hasDerivAt z₂) r1 r2 d1 d2
  have h3 := three_le_countP_of_three_roots hp0 hz1' hz2' hz1 r1 hz r2
  have hcount : Multiset.countP (fun x => 0 < x) p.roots ≤ 2 :=
    countP_pos_roots_quartic_le_two c₄ c₃ c₂ c₁ c₀ h₄ h₀ h32
  omega

/-- The chartQuartic tends to `+∞`. -/
theorem quartic_tendsto_atTop (c₄ c₃ c₂ c₁ c₀ : ℝ) (h₄ : 0 < c₄) :
    Tendsto (fun z => (chartQuartic c₄ c₃ c₂ c₁ c₀).eval z) atTop atTop := by
  rw [tendsto_atTop_iff_leadingCoeff_nonneg]
  refine ⟨?_, ?_⟩
  · rw [quartic_degree c₄ c₃ c₂ c₁ c₀ h₄.ne']; decide
  · rw [leadingCoeff, natDegree_eq_of_degree_eq_some (quartic_degree c₄ c₃ c₂ c₁ c₀ h₄.ne'), quartic_coeff]
    simpa using h₄.le

/-- An upward-crossing positive root is the largest positive root. -/
theorem largest_root_of_upward (c₄ c₃ c₂ c₁ c₀ : ℝ) (h₄ : 0 < c₄) (h₀ : 0 ≤ c₀)
    (h32 : c₃ < 0 → c₂ < 0) {z₀ : ℝ} (hz0 : 0 < z₀) (r0 : (chartQuartic c₄ c₃ c₂ c₁ c₀).eval z₀ = 0)
    (d0 : 0 < (derivative (chartQuartic c₄ c₃ c₂ c₁ c₀)).eval z₀) {z' : ℝ}
    (r' : (chartQuartic c₄ c₃ c₂ c₁ c₀).eval z' = 0) : z' ≤ z₀ := by
  set p := chartQuartic c₄ c₃ c₂ c₁ c₀ with hp
  have hp0 : p ≠ 0 := quartic_ne_zero c₄ c₃ c₂ c₁ c₀ h₄.ne'
  have hcount : Multiset.countP (fun x => 0 < x) p.roots ≤ 2 :=
    countP_pos_roots_quartic_le_two c₄ c₃ c₂ c₁ c₀ h₄ h₀ h32
  by_contra hgt
  have hgt : z₀ < z' := not_le.mp hgt
  have hcont : Continuous fun z => p.eval z := p.continuous_aeval
  -- a point `a` just above `z₀` with `f > 0` on `(z₀, a]`
  obtain ⟨δ, hδ, hpos⟩ : ∃ δ > 0, ∀ x ∈ Set.Ioo z₀ (z₀ + δ), 0 < p.eval x := by
    have := eventually_pos_right_of_deriv_pos (p.hasDerivAt z₀) r0 d0
    rw [Filter.eventually_iff, mem_nhdsGT_iff_exists_Ioo_subset] at this
    obtain ⟨u, hu, hsub⟩ := this
    exact ⟨u - z₀, by simpa using hu, fun x hx => hsub ⟨hx.1, by linarith [hx.2]⟩⟩
  set a := z₀ + min (δ / 2) ((z' - z₀) / 2) with ha
  have ha1 : z₀ < a := by
    have : 0 < min (δ / 2) ((z' - z₀) / 2) := lt_min (by linarith) (by linarith)
    linarith
  have ha2 : a < z' := by
    have : min (δ / 2) ((z' - z₀) / 2) ≤ (z' - z₀) / 2 := min_le_right _ _
    linarith
  have haδ : a < z₀ + δ := by
    have : min (δ / 2) ((z' - z₀) / 2) ≤ δ / 2 := min_le_left _ _
    linarith
  have hfa : 0 < p.eval a := hpos a ⟨ha1, haδ⟩
  -- the smallest zero in `[a, z']`
  set Z := {z | z ∈ Set.Icc a z' ∧ p.eval z = 0} with hZ
  have hZne : Z.Nonempty := ⟨z', ⟨ha2.le, le_rfl⟩, r'⟩
  have hZbdd : BddBelow Z := ⟨a, fun z hz => hz.1.1⟩
  have hZclosed : IsClosed Z := isClosed_Icc.inter (isClosed_eq hcont continuous_const)
  set z₁ := sInf Z with hz₁
  have hz₁mem : z₁ ∈ Z := hZclosed.csInf_mem hZne hZbdd
  have hz₁a : a ≤ z₁ := hz₁mem.1.1
  have hz₁root : p.eval z₁ = 0 := hz₁mem.2
  have hz₁gt : z₀ < z₁ := lt_of_lt_of_le ha1 hz₁a
  have hz₁pos : 0 < z₁ := lt_trans hz0 hz₁gt
  -- no zero in `[a, z₁)`, hence `f > 0` there
  have hposbelow : ∀ y, a ≤ y → y < z₁ → 0 < p.eval y := by
    intro y hay hyz
    by_contra hle
    have hle : p.eval y ≤ 0 := not_lt.mp hle
    have hivt := intermediate_value_Icc' hay hcont.continuousOn
    have h0 : (0 : ℝ) ∈ Set.Icc (p.eval y) (p.eval a) := ⟨hle, hfa.le⟩
    obtain ⟨w, ⟨hwa, hwy⟩, hw⟩ := hivt h0
    have hwZ : w ∈ Z := ⟨⟨hwa, by linarith [hz₁mem.1.2]⟩, hw⟩
    have := csInf_le hZbdd hwZ
    linarith
  have hpos_all : ∀ y, z₀ < y → y < z₁ → 0 < p.eval y := by
    intro y hy1 hy2
    by_cases hya : y < a
    · exact hpos y ⟨hy1, by linarith⟩
    · exact hposbelow y (not_lt.mp hya) hy2
  -- the derivative at `z₁` is `≤ 0`
  have hd1 : (derivative p).eval z₁ ≤ 0 := by
    by_contra hd
    have hd : 0 < (derivative p).eval z₁ := not_le.mp hd
    have := eventually_neg_left_of_deriv_pos (p.hasDerivAt z₁) hz₁root hd
    obtain ⟨y, ⟨hy1, hy2⟩, hyneg⟩ := ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT hz₁gt)).and this).exists
    linarith [hpos_all y hy1 hy2]
  rcases hd1.lt_or_eq with hneg | hzero
  · -- downward crossing at `z₁`: `f < 0` just right, `f → +∞`, so a third root
    have hright : ∀ᶠ x in 𝓝[>] z₁, p.eval x < 0 := by
      have hneg2 := eventually_pos_right_of_deriv_pos (f := fun x => -p.eval x) (z := z₁)
        (f' := -(derivative p).eval z₁) (p.hasDerivAt z₁).neg (by simp [hz₁root]) (by linarith)
      filter_upwards [hneg2] with x hx
      linarith
    obtain ⟨b, hbneg, hb1⟩ := (hright.and self_mem_nhdsWithin).exists
    obtain ⟨big, hbig1, hbigpos⟩ : ∃ big, b < big ∧ 0 < p.eval big := by
      have := (quartic_tendsto_atTop c₄ c₃ c₂ c₁ c₀ h₄).eventually_gt_atTop 0
      obtain ⟨big, hbig⟩ := (this.and (eventually_gt_atTop b)).exists
      exact ⟨big, hbig.2, hbig.1⟩
    have hivt := intermediate_value_Ioo hbig1.le hcont.continuousOn
    obtain ⟨z₂, ⟨hz2b, hz2big⟩, hz2⟩ := hivt ⟨hbneg, hbigpos⟩
    have := three_le_countP_of_three_roots hp0 hz₁gt (lt_trans hb1 hz2b) hz0 r0 hz₁root hz2
    omega
  · -- double root at `z₁`
    have hm := two_le_rootMultiplicity_of_derivative (p := p) (t := z₁) hz₁root hzero hp0
    have := three_le_countP_of_double hp0 hz₁gt.ne hz0 hz₁pos r0 hm
    omega

/-! ## The chart chartQuartic -/

/-- `PChart` is the evaluation of the explicit chartQuartic with the coefficients of `PChart_expand`. -/
theorem PChart_eq_quartic_eval (α b0 u0 v0 w0 A B C D z : ℝ) :
    PChart α b0 u0 v0 w0 A B C D z =
      (chartQuartic (α * B * D) (α * (A * D + B * C) + b0 * (B * D))
        (α * (A * C) + b0 * (A * D + B * C) + u0 * D + v0 * (B * D) - w0 * B)
        (b0 * (A * C) + u0 * C + v0 * (A * D + B * C) - w0 * A) (v0 * (A * C))).eval z := by
  rw [quartic_eval, PChart_expand]

/-- At a root of `f` the derivative of `P = z(A+Bz)(C+Dz) f` is the positive prefactor times `f'`. -/
theorem PChart_deriv_at_root (α b0 u0 v0 w0 A B C D z : ℝ) (hz : 0 < z) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) (hf : fChart α b0 u0 v0 w0 A B C D z = 0) :
    HasDerivAt (fun t => PChart α b0 u0 v0 w0 A B C D t)
      (z * (A + B * z) * (C + D * z) * fChartDeriv α u0 v0 w0 A B C D z) z := by
  have hAB : ∀ t, 0 < t → A + B * t ≠ 0 := fun t ht => by positivity
  have hCD : ∀ t, 0 < t → C + D * t ≠ 0 := fun t ht => by positivity
  have hg : HasDerivAt (fun t => t * (A + B * t) * (C + D * t))
      ((A + B * z) * (C + D * z) + z * B * (C + D * z) + z * (A + B * z) * D) z := by
    have h1 : HasDerivAt (fun t => A + B * t) B z := by
      simpa using ((hasDerivAt_id' z).const_mul B).const_add A
    have h2 : HasDerivAt (fun t => C + D * t) D z := by
      simpa using ((hasDerivAt_id' z).const_mul D).const_add C
    have := ((hasDerivAt_id' z).mul h1).mul h2
    convert this using 1
    simp only [Pi.mul_apply]
    ring
  have hfd := hasDerivAt_fChart α b0 u0 v0 w0 A B C D z hz.ne' (hAB z hz) (hCD z hz)
  have hprod := hg.mul hfd
  have heq : (fun t => PChart α b0 u0 v0 w0 A B C D t) =ᶠ[𝓝 z]
      fun t => t * (A + B * t) * (C + D * t) * fChart α b0 u0 v0 w0 A B C D t := by
    filter_upwards [lt_mem_nhds hz] with t ht
    exact PChart_eq_mul_fChart α b0 u0 v0 w0 A B C D t ht.ne' (hAB t ht) (hCD t ht)
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [hf]; ring

/-- Corollary of `PChart_deriv_at_root` and `PChart_eq_quartic_eval`: at a positive root of `f` with
`f' > 0` (and positive chart constants) the derivative of the explicit quartic is positive, so the
chart root is a simple root of `chartQuartic`. -/
theorem chartQuartic_derivative_pos_at_root (α b0 u0 v0 w0 A B C D z : ℝ) (hz : 0 < z) (hA : 0 < A)
    (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hf : fChart α b0 u0 v0 w0 A B C D z = 0)
    (hf' : 0 < fChartDeriv α u0 v0 w0 A B C D z) :
    0 < (Polynomial.derivative (chartQuartic (α * B * D) (α * (A * D + B * C) + b0 * (B * D))
        (α * (A * C) + b0 * (A * D + B * C) + u0 * D + v0 * (B * D) - w0 * B)
        (b0 * (A * C) + u0 * C + v0 * (A * D + B * C) - w0 * A) (v0 * (A * C)))).eval z := by
  set q := chartQuartic (α * B * D) (α * (A * D + B * C) + b0 * (B * D))
        (α * (A * C) + b0 * (A * D + B * C) + u0 * D + v0 * (B * D) - w0 * B)
        (b0 * (A * C) + u0 * C + v0 * (A * D + B * C) - w0 * A) (v0 * (A * C)) with hq
  have h1 := PChart_deriv_at_root α b0 u0 v0 w0 A B C D z hz hA hB hC hD hf
  have h2 : HasDerivAt (fun t => q.eval t) ((Polynomial.derivative q).eval z) z := q.hasDerivAt z
  have hfun : (fun t => PChart α b0 u0 v0 w0 A B C D t) = fun t => q.eval t :=
    funext fun t => PChart_eq_quartic_eval α b0 u0 v0 w0 A B C D t
  rw [hfun] at h1
  rw [h2.unique h1]
  have hAB : 0 < A + B * z := by positivity
  have hCD : 0 < C + D * z := by positivity
  exact mul_pos (mul_pos (mul_pos hz hAB) hCD) hf'


end

end Packing.Octahedron
