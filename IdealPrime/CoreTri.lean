import IdealPrime.RivinCore

/-!
# The variational core, packet C1: the Lobachevsky function and the triangle function

Springborn (arXiv 1707.06848, §7.1). `lob` is Milnor's Lobachevsky function
`L(a) = −∫₀^a log |2 sin t|`, written as an integral from `π/2` (where `L` vanishes) of `log 2 + log sin t` (`Real.log` is even
and `log 0 = 0`, so this agrees with `log |2 sin t|` off a null set), so that its
derivative on `(0, π)` comes from the fundamental theorem of calculus; `L(0) = L(π) = 0` from
Mathlib's `∫₀^{π/2} log sin = −(π/2) log 2`. For log side lengths `x` (sides `exp xᵢ`) satisfying
the strict triangle inequalities (`TriIneq`, open: `isOpen_triIneq`), `triAng` is the angle opposite the first side and
`triF x = Σ αᵢ xᵢ + Σ L(αᵢ)` is Springborn's triangle function (eq. (22)), continuous on all of `ℝ³` (`continuous_triF`), with `∂f/∂xᵢ = αᵢ`
(`triF_hasDerivAt_line`, along every line) and `f(x + h) = f(x) + πh` (`triF_add`).
G1 spec `notes/g1-specs/2026-11-06-idealprime-core-c1.md`.
-/

namespace IdealPrime.Core

open Real Filter Topology

noncomputable def lob (a : ℝ) : ℝ := -∫ t in (π / 2)..a, (Real.log 2 + Real.log (Real.sin t))

lemma lobIntegrand_ii (a b : ℝ) :
    IntervalIntegrable (fun t => Real.log 2 + Real.log (Real.sin t)) MeasureTheory.volume a b :=
  (_root_.intervalIntegrable_const (c := Real.log 2)).add (intervalIntegrable_log_sin (a := a) (b := b))

theorem continuous_lob : Continuous lob :=
  (intervalIntegral.continuous_primitive lobIntegrand_ii (π / 2)).neg

theorem lob_pi_sub (a : ℝ) : lob (π - a) = -lob a := by
  unfold lob
  have h := intervalIntegral.integral_comp_sub_left
    (fun t => Real.log 2 + Real.log (Real.sin t)) (a := π / 2) (b := a) π
  simp only [Real.sin_pi_sub] at h
  have : π - π / 2 = π / 2 := by ring
  rw [neg_neg, h, this, intervalIntegral.integral_symm, neg_neg]

theorem lob_zero : lob 0 = 0 := by
  unfold lob
  rw [intervalIntegral.integral_symm, neg_neg, intervalIntegral.integral_add (f := fun _ => Real.log 2)
    (g := fun x => Real.log (Real.sin x)) _root_.intervalIntegrable_const intervalIntegrable_log_sin,
    intervalIntegral.integral_const, integral_log_sin_zero_pi_div_two]
  simp only [smul_eq_mul]; ring

theorem lob_pi : lob π = 0 := by
  have := lob_pi_sub 0; rw [sub_zero, lob_zero, neg_zero] at this; exact this

theorem hasDerivAt_lob {a : ℝ} (h₀ : 0 < a) (h₁ : a < π) :
    HasDerivAt lob (-(Real.log 2 + Real.log (Real.sin a))) a := by
  have hs : Real.sin a ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h₀ h₁).ne'
  have hc : ContinuousAt (fun t => Real.log 2 + Real.log (Real.sin t)) a :=
    continuousAt_const.add ((Real.continuousAt_log hs).comp Real.continuous_sin.continuousAt)
  exact (intervalIntegral.integral_hasDerivAt_right (lobIntegrand_ii _ _)
    (((measurable_const.add (Real.measurable_log.comp Real.measurable_sin)).aestronglyMeasurable
      ).stronglyMeasurableAtFilter) hc).neg

theorem lob_pi_div_two : lob (π / 2) = 0 := by
  simp [lob]

theorem lob_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Set.Icc 0 π, |lob a| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := π)).exists_bound_of_continuousOn
    continuous_lob.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun a ha => (by simpa using hC a ha : |lob a| ≤ C).trans
    (le_max_left _ _)⟩

noncomputable def angOpp (a b c : ℝ) : ℝ := Real.arccos ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c))

/-- Sixteen times the squared area (Heron). -/
def heron (a b c : ℝ) : ℝ := (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)

/-- Strict triangle inequalities for positive sides. -/
def Tri3 (a b c : ℝ) : Prop := 0 < a ∧ 0 < b ∧ 0 < c ∧ a < b + c ∧ b < c + a ∧ c < a + b

lemma Tri3.rot {a b c : ℝ} (h : Tri3 a b c) : Tri3 b c a :=
  ⟨h.2.1, h.2.2.1, h.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.2.1⟩

lemma Tri3.heron_pos {a b c : ℝ} (h : Tri3 a b c) : 0 < heron a b c := by
  obtain ⟨ha, hb, hc, h1, h2, h3⟩ := h
  unfold heron
  have : 0 < -a + b + c := by linarith
  have : 0 < a - b + c := by linarith
  have : 0 < a + b - c := by linarith
  positivity

lemma Tri3.arg_mem {a b c : ℝ} (h : Tri3 a b c) :
    -1 < (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) ∧ (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) < 1 := by
  obtain ⟨ha, hb, hc, h1, h2, h3⟩ := h
  have hbc : 0 < 2 * b * c := by positivity
  constructor
  · rw [lt_div_iff₀ hbc]; nlinarith
  · rw [div_lt_iff₀ hbc]; nlinarith

lemma Tri3.sin_angOpp {a b c : ℝ} (h : Tri3 a b c) :
    Real.sin (angOpp a b c) = √(heron a b c) / (2 * b * c) := by
  obtain ⟨ha, hb, hc, -⟩ := h
  unfold angOpp
  rw [Real.sin_arccos]
  have hbc : 0 < 2 * b * c := by positivity
  rw [show 1 - ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)) ^ 2 = heron a b c / (2 * b * c) ^ 2 by
    unfold heron; field_simp; ring, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hbc.le]

lemma Tri3.angOpp_pos {a b c : ℝ} (h : Tri3 a b c) : 0 < angOpp a b c :=
  Real.arccos_pos.2 h.arg_mem.2

lemma Tri3.angOpp_lt_pi {a b c : ℝ} (h : Tri3 a b c) : angOpp a b c < π :=
  Real.arccos_lt_pi.2 h.arg_mem.1

lemma Tri3.angOpp_sum {a b c : ℝ} (h : Tri3 a b c) :
    angOpp a b c + angOpp b c a + angOpp c a b = π := by
  have h' := h.rot; have h'' := h'.rot
  have s1 := h.sin_angOpp; have s2 := h'.sin_angOpp; have s3 := h''.sin_angOpp
  have c1 : Real.cos (angOpp a b c) = (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) :=
    Real.cos_arccos h.arg_mem.1.le h.arg_mem.2.le
  have c2 : Real.cos (angOpp b c a) = (c ^ 2 + a ^ 2 - b ^ 2) / (2 * c * a) :=
    Real.cos_arccos h'.arg_mem.1.le h'.arg_mem.2.le
  have c3 : Real.cos (angOpp c a b) = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) :=
    Real.cos_arccos h''.arg_mem.1.le h''.arg_mem.2.le
  have hH : heron b c a = heron a b c := by unfold heron; ring
  have hH' : heron c a b = heron a b c := by unfold heron; ring
  rw [hH] at s2; rw [hH'] at s3
  have ha := h.1; have hb := h.2.1; have hc := h.2.2.1
  have hsq : √(heron a b c) ^ 2 = heron a b c := Real.sq_sqrt h.heron_pos.le
  -- cos (α + β) = -cos γ and sin (α + β) = sin γ > 0
  have hcos : Real.cos (angOpp a b c + angOpp b c a) = -Real.cos (angOpp c a b) := by
    rw [Real.cos_add, c1, c2, s1, s2, c3]
    field_simp
    rw [hsq]; unfold heron; ring
  have hsin : Real.sin (angOpp a b c + angOpp b c a) = Real.sin (angOpp c a b) := by
    rw [Real.sin_add, c1, c2, s1, s2, s3]
    field_simp
    ring
  have hγ := h''.angOpp_pos; have hγ' := h''.angOpp_lt_pi
  have hs : 0 < Real.sin (angOpp a b c + angOpp b c a) := by
    rw [hsin]; exact Real.sin_pos_of_pos_of_lt_pi hγ hγ'
  have hpos : 0 < angOpp a b c + angOpp b c a := by linarith [h.angOpp_pos, h'.angOpp_pos]
  have hlt : angOpp a b c + angOpp b c a < π := by
    by_contra hge; push Not at hge
    have : angOpp a b c + angOpp b c a < 2 * π := by linarith [h.angOpp_lt_pi, h'.angOpp_lt_pi]
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := angOpp a b c + angOpp b c a - 2 * π)
      (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi] at this; linarith
  have : angOpp a b c + angOpp b c a = π - angOpp c a b := by
    have e1 := Real.arccos_cos hpos.le hlt.le
    have e2 := Real.arccos_cos (by linarith : 0 ≤ π - angOpp c a b) (by linarith)
    rw [Real.cos_pi_sub, ← hcos] at e2
    rw [← e1, e2]
  linarith



/-- The angle `angOpp` along a line of log lengths has a derivative where the triangle is strict. -/
lemma Tri3.exists_deriv_line {x₁ x₂ x₃ a₁ a₂ a₃ : ℝ} (h : Tri3 (exp x₁) (exp x₂) (exp x₃)) :
    ∃ d, HasDerivAt (fun s => angOpp (exp (x₁ + s * a₁)) (exp (x₂ + s * a₂)) (exp (x₃ + s * a₃)))
      d 0 := by
  have hm := h.arg_mem
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => ((exp (x₂ + s * a₂)) ^ 2 + (exp (x₃ + s * a₃)) ^ 2 -
      (exp (x₁ + s * a₁)) ^ 2) / (2 * exp (x₂ + s * a₂) * exp (x₃ + s * a₃))) 0 := by
    apply DifferentiableAt.div (by fun_prop) (by fun_prop); positivity
  refine ⟨_, (Real.hasDerivAt_arccos ?_ ?_).comp 0 hdiff.hasDerivAt⟩
  · simp only [zero_mul, add_zero]; exact hm.1.ne'
  · simp only [zero_mul, add_zero]; exact hm.2.ne

lemma Tri3.eventually_line {x₁ x₂ x₃ a₁ a₂ a₃ : ℝ} (h : Tri3 (exp x₁) (exp x₂) (exp x₃)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), Tri3 (exp (x₁ + s * a₁)) (exp (x₂ + s * a₂)) (exp (x₃ + s * a₃)) := by
  obtain ⟨-, -, -, h1, h2, h3⟩ := h
  have e : ∀ x a : ℝ, ContinuousAt (fun s : ℝ => exp (x + s * a)) 0 := fun x a => by fun_prop
  have k1 := (e x₁ a₁).eventually_lt ((e x₂ a₂).add (e x₃ a₃)) (by simpa using h1)
  have k2 := (e x₂ a₂).eventually_lt ((e x₃ a₃).add (e x₁ a₁)) (by simpa using h2)
  have k3 := (e x₃ a₃).eventually_lt ((e x₁ a₁).add (e x₂ a₂)) (by simpa using h3)
  filter_upwards [k1, k2, k3] with s s1 s2 s3
  exact ⟨exp_pos _, exp_pos _, exp_pos _, s1, s2, s3⟩

/-- The angle opposite the side `exp x₁` of the triangle with sides `exp xᵢ`. -/
noncomputable def triAng (x₁ x₂ x₃ : ℝ) : ℝ := angOpp (exp x₁) (exp x₂) (exp x₃)

/-- Strict triangle inequalities for log side lengths. -/
def TriIneq (x₁ x₂ x₃ : ℝ) : Prop :=
  exp x₁ < exp x₂ + exp x₃ ∧ exp x₂ < exp x₃ + exp x₁ ∧ exp x₃ < exp x₁ + exp x₂

lemma triIneq_iff (x₁ x₂ x₃ : ℝ) : TriIneq x₁ x₂ x₃ ↔ Tri3 (exp x₁) (exp x₂) (exp x₃) :=
  ⟨fun h => ⟨exp_pos _, exp_pos _, exp_pos _, h⟩, fun h => h.2.2.2⟩

theorem isOpen_triIneq : IsOpen {x : ℝ × ℝ × ℝ | TriIneq x.1 x.2.1 x.2.2} := by
  have c1 : Continuous fun x : ℝ × ℝ × ℝ => exp x.1 := by fun_prop
  have c2 : Continuous fun x : ℝ × ℝ × ℝ => exp x.2.1 := by fun_prop
  have c3 : Continuous fun x : ℝ × ℝ × ℝ => exp x.2.2 := by fun_prop
  exact (isOpen_lt c1 (c2.add c3)).inter ((isOpen_lt c2 (c3.add c1)).inter (isOpen_lt c3 (c1.add c2)))

lemma continuous_triAng_of {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun x => triAng (f x) (g x) (h x) := by
  unfold IdealPrime.Core.triAng angOpp
  refine Real.continuous_arccos.comp (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_)
  positivity

theorem continuous_triAng : Continuous fun x : ℝ × ℝ × ℝ => triAng x.1 x.2.1 x.2.2 :=
  continuous_triAng_of continuous_fst continuous_snd.fst continuous_snd.snd

/-- Springborn's triangle function `f(x) = Σ αᵢ xᵢ + Σ L(αᵢ)` (his Def. 7.1, eq. (22)); off the
triangle domain the angles are clamped (`arccos`), e.g. `f = π x₁` where `exp x₁ ≥ exp x₂ + exp x₃`. -/
noncomputable def triF (x₁ x₂ x₃ : ℝ) : ℝ :=
  triAng x₁ x₂ x₃ * x₁ + triAng x₂ x₃ x₁ * x₂ + triAng x₃ x₁ x₂ * x₃ +
    (lob (triAng x₁ x₂ x₃) + lob (triAng x₂ x₃ x₁) + lob (triAng x₃ x₁ x₂))

theorem continuous_triF : Continuous fun x : ℝ × ℝ × ℝ => triF x.1 x.2.1 x.2.2 := by
  have h1 := continuous_triAng
  have h2 : Continuous fun x : ℝ × ℝ × ℝ => triAng x.2.1 x.2.2 x.1 :=
    continuous_triAng_of continuous_snd.fst continuous_snd.snd continuous_fst
  have h3 : Continuous fun x : ℝ × ℝ × ℝ => triAng x.2.2 x.1 x.2.1 :=
    continuous_triAng_of continuous_snd.snd continuous_fst continuous_snd.fst
  unfold triF
  exact (((h1.mul continuous_fst).add (h2.mul continuous_snd.fst)).add (h3.mul continuous_snd.snd)).add
    (((continuous_lob.comp h1).add (continuous_lob.comp h2)).add (continuous_lob.comp h3))

/-- `x − log (2 sin α)` is the same at every corner: `x₁ + x₂ + x₃ − log √H`. -/
lemma Tri3.log_sin_corner {x₁ x₂ x₃ : ℝ} (h : Tri3 (exp x₁) (exp x₂) (exp x₃)) :
    x₁ - (Real.log 2 + Real.log (Real.sin (triAng x₁ x₂ x₃))) =
      x₁ + x₂ + x₃ - Real.log √(heron (exp x₁) (exp x₂) (exp x₃)) := by
  unfold triAng
  rw [h.sin_angOpp, Real.log_div (Real.sqrt_pos.2 h.heron_pos).ne' (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_exp, Real.log_exp]
  ring

/-- **The gradient of `f` along a line**: `∂f/∂xᵢ = αᵢ` (Springborn, Prop. 7.2). -/
theorem triF_hasDerivAt_line {x₁ x₂ x₃ : ℝ} (a₁ a₂ a₃ : ℝ) (hT : TriIneq x₁ x₂ x₃) :
    HasDerivAt (fun s => triF (x₁ + s * a₁) (x₂ + s * a₂) (x₃ + s * a₃))
      (triAng x₁ x₂ x₃ * a₁ + triAng x₂ x₃ x₁ * a₂ + triAng x₃ x₁ x₂ * a₃) 0 := by
  have h := (triIneq_iff _ _ _).1 hT
  have h' := h.rot; have h'' := h'.rot
  obtain ⟨d₁, hd₁⟩ := h.exists_deriv_line (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)
  obtain ⟨d₂, hd₂⟩ := h'.exists_deriv_line (a₁ := a₂) (a₂ := a₃) (a₃ := a₁)
  obtain ⟨d₃, hd₃⟩ := h''.exists_deriv_line (a₁ := a₃) (a₂ := a₁) (a₃ := a₂)
  -- the angle sum is constant near `0`, so `d₁ + d₂ + d₃ = 0`
  have hsum : d₁ + d₂ + d₃ = 0 := by
    have hs := (hd₁.add hd₂).add hd₃
    have hc : (fun s => angOpp (exp (x₁ + s * a₁)) (exp (x₂ + s * a₂)) (exp (x₃ + s * a₃)) +
        angOpp (exp (x₂ + s * a₂)) (exp (x₃ + s * a₃)) (exp (x₁ + s * a₁)) +
        angOpp (exp (x₃ + s * a₃)) (exp (x₁ + s * a₁)) (exp (x₂ + s * a₂))) =ᶠ[𝓝 0]
        fun _ => π := by
      filter_upwards [h.eventually_line (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)] with s hs
      exact hs.angOpp_sum
    exact (hs.congr_of_eventuallyEq hc.symm).unique (hasDerivAt_const 0 π)
  have line : ∀ x a : ℝ, HasDerivAt (fun s : ℝ => x + s * a) a 0 := fun x a => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add x
  have p₁ := hd₁.mul (line x₁ a₁); have p₂ := hd₂.mul (line x₂ a₂); have p₃ := hd₃.mul (line x₃ a₃)
  have q₁ := (hasDerivAt_lob h.angOpp_pos h.angOpp_lt_pi).comp_of_eq (0 : ℝ) hd₁ (by simp)
  have q₂ := (hasDerivAt_lob h'.angOpp_pos h'.angOpp_lt_pi).comp_of_eq (0 : ℝ) hd₂ (by simp)
  have q₃ := (hasDerivAt_lob h''.angOpp_pos h''.angOpp_lt_pi).comp_of_eq (0 : ℝ) hd₃ (by simp)
  have k₁ := h.log_sin_corner
  have k₂ := h'.log_sin_corner
  have k₃ := h''.log_sin_corner
  have hH : heron (exp x₂) (exp x₃) (exp x₁) = heron (exp x₁) (exp x₂) (exp x₃) := by
    unfold heron; ring
  have hH' : heron (exp x₃) (exp x₁) (exp x₂) = heron (exp x₁) (exp x₂) (exp x₃) := by
    unfold heron; ring
  rw [hH] at k₂; rw [hH'] at k₃
  unfold triF
  convert ((p₁.add p₂).add p₃).add ((q₁.add q₂).add q₃) using 1
  simp only [zero_mul, add_zero, triAng, Function.comp_def] at *
  set K := Real.log √(heron (exp x₁) (exp x₂) (exp x₃))
  have e₁ : Real.log 2 + Real.log (Real.sin (angOpp (exp x₁) (exp x₂) (exp x₃))) = x₁ - (x₁ + x₂ + x₃ - K) := by linarith
  have e₂ : Real.log 2 + Real.log (Real.sin (angOpp (exp x₂) (exp x₃) (exp x₁))) = x₂ - (x₁ + x₂ + x₃ - K) := by linarith
  have e₃ : Real.log 2 + Real.log (Real.sin (angOpp (exp x₃) (exp x₁) (exp x₂))) = x₃ - (x₁ + x₂ + x₃ - K) := by linarith
  rw [e₁, e₂, e₃]
  linear_combination (-(x₁ + x₂ + x₃ - K)) * hsum

/-- The angle is unchanged when all sides are scaled. -/
lemma angOpp_mul {a b c k : ℝ} (hb : 0 < b) (hc : 0 < c) (hk : 0 < k) :
    angOpp (k * a) (k * b) (k * c) = angOpp a b c := by
  unfold angOpp; congr 1; field_simp

lemma triAng_add (x₁ x₂ x₃ h : ℝ) : triAng (x₁ + h) (x₂ + h) (x₃ + h) = triAng x₁ x₂ x₃ := by
  unfold triAng; simp only [Real.exp_add]
  rw [mul_comm (exp x₁), mul_comm (exp x₂), mul_comm (exp x₃)]
  exact angOpp_mul (exp_pos _) (exp_pos _) (exp_pos _)

/-- The scaling relation `f(x + h) = f(x) + πh`. -/
theorem triF_add {x₁ x₂ x₃ : ℝ} (hT : TriIneq x₁ x₂ x₃) (s : ℝ) :
    triF (x₁ + s) (x₂ + s) (x₃ + s) = triF x₁ x₂ x₃ + π * s := by
  have h := (triIneq_iff _ _ _).1 hT
  unfold triF
  rw [triAng_add, triAng_add, triAng_add]
  have := h.angOpp_sum
  unfold triAng
  linear_combination s * this

/-- `RivinCore.cornerAng` is `angOpp` of the opposite edge and the two adjacent ones. -/
lemma cornerAng_eq {V : ℕ} (u : Fin V → ℝ) (lift : Fin V × Fin V × Fin V → Z2 × Z2 × Z2)
    (t : Fin V × Fin V × Fin V) (i : ℕ) :
    cornerAng u lift t i = angOpp (elen u lift t (i + 1)) (elen u lift t i) (elen u lift t (i + 2)) :=
  rfl

end IdealPrime.Core
