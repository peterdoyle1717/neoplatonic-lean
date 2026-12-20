import FixedSep.Discrete

/-!
# The discrete conformal packet, part 2: margins, the remainder, the contraction

Blueprint nodes D3, D4 (G1 spec `notes/g1-specs/2026-10-17-fixedsep-discrete.md`, revised after
the G1 audit), statements (12)–(14):

* `face_margin_persist` (12): moving the row by `s • φ`, `s ∈ [0, 1]`, where `φ` oscillates by
  at most `B ≤ τ²/16` on a face with sines at least `τ`, keeps the face's sines at least `3τ/4`
  and moves its angles by at most `(4/τ) s B` (a first-exit argument);
* `remainder_dualLe` (13, the proof's (36)): `R(φ) = F(q + φ) − F(q) + A φ` has dual size at most
  `(48/τ⁶)(√D(φ) + √D(ψ)) √D(φ − ψ)` on differences, for `√D(φ), √D(ψ) ≤ τ³/16`;
* `exists_flat_near` (14, the proof's (37)): if `F(q) − σ` has dual size `e ≤ τ⁶/384`, there is
  exactly one row `q'` with the pins of `q`, angle excess `σ` at the free vertices and
  `√D(q' − q) ≤ 2e`; its sines stay at least `τ/2` and its angles move by at most `8e/τ²`.

`A` is inverted on the free coordinates (`freeLap`, injective by `energy_pos`, hence a linear
equivalence); the fixed point of `Φ φ = A⁻¹[F(q) − σ + R(φ)]` is a minimiser of
`φ ↦ D(Φ φ − φ)` on the compact energy ball, where `Φ` halves energy distances.
-/

namespace Net

noncomputable section

open Real

variable (N : Net)

/-- `φ ↦ lap q φ`, a linear map (`lap_add`, `lap_smul`). -/
def lapL (q : Fin N.V → ℝ) : (Fin N.V → ℝ) →ₗ[ℝ] (Fin N.V → ℝ) where
  toFun φ := N.lap q φ
  map_add' φ ψ := by
    funext v
    simp only [lap, angleD, Pi.add_apply]
    rw [← neg_add, ← List.sum_map_add]
    congr 1
    refine FixedSep.lsum_congr fun f _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  map_smul' c φ := by
    funext v
    simp only [lap, angleD, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_neg, ← List.sum_map_mul_left]
    congr 1
    refine FixedSep.lsum_congr fun f _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

/-- Free coordinates extended by zero. -/
def extendZero (free : Finset (Fin N.V)) (x : ↥free → ℝ) : Fin N.V → ℝ :=
  fun v => if h : v ∈ free then x ⟨v, h⟩ else 0

/-- `extendZero` as a linear map. -/
def extendZeroL (free : Finset (Fin N.V)) : (↥free → ℝ) →ₗ[ℝ] (Fin N.V → ℝ) where
  toFun := N.extendZero free
  map_add' x y := by
    funext v
    simp only [extendZero, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    funext v
    simp only [extendZero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- `lap q` on the free coordinates: extend by zero, apply `lap q`, restrict. -/
def freeLap (q : Fin N.V → ℝ) (free : Finset (Fin N.V)) : (↥free → ℝ) →ₗ[ℝ] (↥free → ℝ) :=
  LinearMap.funLeft ℝ ℝ (Subtype.val : ↥free → Fin N.V) ∘ₗ N.lapL q ∘ₗ N.extendZeroL free

end

end Net

namespace FixedSep

open Real Net Set Filter Topology

variable {N : Net}

/-! ## Linearity and continuity -/

theorem lap_add (q φ ψ : Fin N.V → ℝ) (v : Fin N.V) :
    N.lap q (φ + ψ) v = N.lap q φ v + N.lap q ψ v :=
  congrFun ((N.lapL q).map_add φ ψ) v

theorem lap_smul (q φ : Fin N.V → ℝ) (c : ℝ) (v : Fin N.V) :
    N.lap q (c • φ) v = c * N.lap q φ v :=
  congrFun ((N.lapL q).map_smul c φ) v

theorem lap_sub (q φ ψ : Fin N.V → ℝ) (v : Fin N.V) :
    N.lap q (φ - ψ) v = N.lap q φ v - N.lap q ψ v :=
  congrFun ((N.lapL q).map_sub φ ψ) v

theorem lap_zero (q : Fin N.V → ℝ) (v : Fin N.V) : N.lap q 0 v = 0 :=
  congrFun (N.lapL q).map_zero v

theorem energy_zero (q : Fin N.V → ℝ) : N.energy q 0 = 0 := by
  rw [energy, ← lap_pairing]
  simp

theorem remainder_zero (q : Fin N.V → ℝ) : N.remainder q 0 = 0 := by
  funext v
  simp [remainder, lap_zero]

theorem continuous_angle {X : Type*} [TopologicalSpace X] {g : X → Fin N.V → ℝ}
    (hg : Continuous g) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    Continuous fun x => N.angle (g x) f j := by
  unfold Net.angle triAngle
  refine Real.continuous_arccos.comp (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_)
  positivity

theorem continuous_angleExcess {X : Type*} [TopologicalSpace X] {g : X → Fin N.V → ℝ}
    (hg : Continuous g) (v : Fin N.V) : Continuous fun x => N.angleExcess (g x) v := by
  unfold Net.angleExcess
  refine Continuous.sub (continuous_list_sum _ fun f _ => ?_) continuous_const
  refine continuous_finset_sum _ fun j _ => ?_
  by_cases h : N.faceVertex f j = v
  · simpa only [h, if_true] using continuous_angle hg f j
  · simpa only [h, if_false] using continuous_const

theorem continuous_lap (q : Fin N.V → ℝ) (v : Fin N.V) : Continuous fun φ => N.lap q φ v :=
  (continuous_apply v).comp (N.lapL q).continuous_of_finiteDimensional

theorem continuous_energy (q : Fin N.V → ℝ) : Continuous fun φ => N.energy q φ := by
  have : (fun φ => N.energy q φ) = fun φ => ∑ v, N.lap q φ v * φ v :=
    funext fun φ => (lap_pairing q φ φ).symm
  rw [this]
  exact continuous_finset_sum _ fun v _ => (continuous_lap q v).mul (continuous_apply v)

theorem continuous_remainder (q : Fin N.V → ℝ) : Continuous fun φ => N.remainder q φ := by
  refine continuous_pi fun v => ?_
  unfold Net.remainder
  exact ((continuous_angleExcess (g := fun φ => q + φ) (by fun_prop) v).sub continuous_const).add
    (continuous_lap q v)

/-! ## D3: margin persistence (12) -/

/-- A cotangent is at most `1/m` in size where the sine is at least `m > 0`. -/
theorem abs_cot_le {a m : ℝ} (hm : 0 < m) (h : m ≤ Real.sin a) : |Real.cot a| ≤ 1 / m := by
  have hs : 0 < Real.sin a := hm.trans_le h
  rw [Real.cot_eq_cos_div_sin, abs_div, abs_of_pos hs, div_le_div_iff₀ hs hm]
  nlinarith [Real.abs_cos_le_one a, abs_nonneg (Real.cos a)]

/-- The angle derivative is at most `(4/τ) B` where the sines are at least `τ/2` and `φ`
oscillates by at most `B` on the face. -/
theorem abs_angleD_le {q φ : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V} {τ B : ℝ}
    (hτ : 0 < τ) (hs : ∀ k, τ / 2 ≤ Real.sin (N.angle q f k))
    (hB : ∀ j k, |φ (N.faceVertex f j) - φ (N.faceVertex f k)| ≤ B) (j : Fin 3) :
    |N.angleD q φ f j| ≤ 4 / τ * B := by
  have h1 := abs_cot_le (half_pos hτ) (hs (j + 2))
  have h2 := abs_cot_le (half_pos hτ) (hs (j + 1))
  unfold Net.angleD
  calc _ ≤ |Real.cot (N.angle q f (j + 2))| *
          |φ (N.faceVertex f (j + 1)) - φ (N.faceVertex f j)| +
        |Real.cot (N.angle q f (j + 1))| *
          |φ (N.faceVertex f (j + 2)) - φ (N.faceVertex f j)| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 / (τ / 2) * B + 1 / (τ / 2) * B :=
        add_le_add (mul_le_mul h1 (hB _ _) (abs_nonneg _) (by positivity))
          (mul_le_mul h2 (hB _ _) (abs_nonneg _) (by positivity))
    _ = 4 / τ * B := by field_simp; ring

/-- **(12)** Margin persistence on one face, by first exit: along `q + s • φ`, `s ∈ [0, 1]`,
the angles move by at most `(4/τ) s B` and the sines stay at least `3τ/4`. -/
theorem face_margin_persist {q φ : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V} {τ B s : ℝ}
    (hτ : 0 < τ) (hf : ∀ j, τ ≤ Real.sin (N.angle q f j))
    (hB : ∀ j k, |φ (N.faceVertex f j) - φ (N.faceVertex f k)| ≤ B) (hBτ : B ≤ τ ^ 2 / 16)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (∀ j, 3 * τ / 4 ≤ Real.sin (N.angle (q + s • φ) f j)) ∧
      ∀ j, |N.angle (q + s • φ) f j - N.angle q f j| ≤ 4 / τ * s * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  let a : Fin 3 → ℝ → ℝ := fun j t => N.angle (q + t • φ) f j
  have ha0 : ∀ j, a j 0 = N.angle q f j := fun j => by simp [a]
  have hcont : ∀ j, Continuous (a j) := fun j => continuous_angle (by fun_prop) f j
  let S : Set ℝ := {t | ∀ j, |a j t - a j 0| ≤ 4 / τ * t * B}
  -- inside `S ∩ [0, 1]` the sines are at least `3τ/4`
  have key : ∀ t ∈ S, 0 ≤ t → t ≤ 1 → ∀ j, 3 * τ / 4 ≤ Real.sin (a j t) := by
    intro t ht h0 h1 j
    have h4 : 4 / τ * t * B ≤ τ / 4 := by
      calc 4 / τ * t * B ≤ 4 / τ * 1 * (τ ^ 2 / 16) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hBτ hB0 (by positivity)
        _ = τ / 4 := by field_simp; ring
    have h5 := (abs_le.mp (Real.abs_sin_sub_sin_le (a j t) (a j 0))).1
    have h6 := hf j
    rw [← ha0 j] at h6
    have h7 := ht j
    have h8 : |a j t - a j 0| ≤ τ / 4 := h7.trans h4
    linarith
  have hS : Icc (0 : ℝ) 1 ⊆ S := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    · refine IsClosed.inter ?_ isClosed_Icc
      simp only [S, Set.setOf_forall]
      exact isClosed_iInter fun j =>
        isClosed_le ((hcont j).sub continuous_const).abs (by fun_prop)
    · intro j; simp
    · rintro x ⟨hxS, hx0, hx1⟩
      have hx := key x hxS hx0 hx1.le
      have hopen : IsOpen {t | ∀ j, τ / 2 < Real.sin (a j t)} := by
        simp only [Set.setOf_forall]
        exact isOpen_iInter_of_finite fun j =>
          isOpen_lt continuous_const (Real.continuous_sin.comp (hcont j))
      have hmem : x ∈ {t | ∀ j, τ / 2 < Real.sin (a j t)} := fun j => by linarith [hx j]
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x hmem
      have hnear : ∀ u, x ≤ u → u < x + δ → ∀ k, τ / 2 < Real.sin (a k u) := by
        intro u hxu huδ
        refine hball ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      refine mem_of_superset (Ioo_mem_nhdsGT (show x < x + δ by linarith)) ?_
      rintro z ⟨hxz, hzδ⟩ j
      have hderiv : ∀ u ∈ Icc x z,
          HasDerivWithinAt (a j) (N.angleD (q + u • φ) φ f j) (Icc x z) u := by
        intro u hu
        have hu' := hnear u hu.1 (by linarith [hu.2])
        exact (hasDerivAt_angle j (by linarith [hu' 0, half_pos hτ])).hasDerivWithinAt
      have hbound : ∀ u ∈ Ico x z, ‖N.angleD (q + u • φ) φ f j‖ ≤ 4 / τ * B := by
        intro u hu
        have hu' := hnear u hu.1 (by linarith [hu.2])
        rw [Real.norm_eq_abs]
        exact abs_angleD_le hτ (fun k => (hu' k).le) hB j
      have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound z ⟨hxz.le, le_rfl⟩
      rw [Real.norm_eq_abs] at hmv
      calc |a j z - a j 0| ≤ |a j z - a j x| + |a j x - a j 0| := abs_sub_le _ _ _
        _ ≤ 4 / τ * B * (z - x) + 4 / τ * x * B := add_le_add hmv (hxS j)
        _ = 4 / τ * z * B := by ring
  have hsS := hS hs
  refine ⟨key s hsS hs.1 hs.2, fun j => ?_⟩
  have := hsS j
  rw [ha0] at this
  exact this

/-! ## D3: the remainder (13) -/

theorem cot_sub_cot {a b : ℝ} (ha : Real.sin a ≠ 0) (hb : Real.sin b ≠ 0) :
    Real.cot a - Real.cot b = Real.sin (b - a) / (Real.sin a * Real.sin b) := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_sub]
  field_simp

/-- `|cot a − cot b| ≤ |a − b| / (m₁ m₂)` where the sines are at least `m₁, m₂ > 0`. -/
theorem abs_cot_sub_cot_le {a b m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (ha : m₁ ≤ Real.sin a)
    (hb : m₂ ≤ Real.sin b) : |Real.cot a - Real.cot b| ≤ |a - b| / (m₁ * m₂) := by
  have hsa : 0 < Real.sin a := h₁.trans_le ha
  have hsb : 0 < Real.sin b := h₂.trans_le hb
  rw [cot_sub_cot hsa.ne' hsb.ne', abs_div, abs_of_pos (mul_pos hsa hsb)]
  have : |Real.sin (b - a)| ≤ |a - b| := by
    rw [abs_sub_comm a b]; exact Real.abs_sin_le_abs
  exact div_le_div₀ (abs_nonneg _) this (mul_pos h₁ h₂) (mul_le_mul ha hb h₂.le hsa.le)

theorem abs_lsum_le {ι : Type*} {l : List ι} {g h : ι → ℝ} (e : ∀ i ∈ l, |g i| ≤ h i) :
    |(l.map g).sum| ≤ (l.map h).sum := by
  rw [abs_le]
  constructor
  · rw [← lsum_neg]
    exact lsum_le_lsum fun i hi => by linarith [(abs_le.mp (e i hi)).1]
  · exact lsum_le_lsum fun i hi => (le_abs_self _).trans (e i hi)

/-- Along `q + ψ + t • (φ − ψ)`, `t ∈ [0, 1]`, a face with sines at least `τ` keeps sines at
least `3τ/4`, and its angles move by at most `(4/τ) B`, `B = max(√D_f φ, √D_f ψ)/τ ≤ τ²/16`. -/
theorem face_path_margin {q φ ψ : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V} {τ t : ℝ}
    (hτ : 0 < τ) (hf : ∀ j, τ ≤ Real.sin (N.angle q f j))
    (hBτ : max (√(N.energyFormT q φ φ f)) (√(N.energyFormT q ψ ψ f)) / τ ≤ τ ^ 2 / 16)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (∀ j, 3 * τ / 4 ≤ Real.sin (N.angle (q + ψ + t • (φ - ψ)) f j)) ∧
      ∀ j, |N.angle (q + ψ + t • (φ - ψ)) f j - N.angle q f j| ≤
        4 / τ * (max (√(N.energyFormT q φ φ f)) (√(N.energyFormT q ψ ψ f)) / τ) := by
  set Bf := max (√(N.energyFormT q φ φ f)) (√(N.energyFormT q ψ ψ f)) / τ with hBf
  have hpath : q + ψ + t • (φ - ψ) = q + (1 : ℝ) • (ψ + t • (φ - ψ)) := by
    rw [one_smul, add_assoc]
  have hosc : ∀ j k, |(ψ + t • (φ - ψ)) (N.faceVertex f j) -
      (ψ + t • (φ - ψ)) (N.faceVertex f k)| ≤ Bf := by
    intro j k
    have h1' : |φ (N.faceVertex f j) - φ (N.faceVertex f k)| ≤ Bf :=
      (abs_sub_le_sqrt_energyFormT φ hτ hf j k).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) hτ.le)
    have h2' : |ψ (N.faceVertex f j) - ψ (N.faceVertex f k)| ≤ Bf :=
      (abs_sub_le_sqrt_energyFormT ψ hτ hf j k).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) hτ.le)
    have e : (ψ + t • (φ - ψ)) (N.faceVertex f j) - (ψ + t • (φ - ψ)) (N.faceVertex f k) =
        (1 - t) * (ψ (N.faceVertex f j) - ψ (N.faceVertex f k)) +
          t * (φ (N.faceVertex f j) - φ (N.faceVertex f k)) := by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [e]
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    calc _ ≤ |(1 - t) * (ψ (N.faceVertex f j) - ψ (N.faceVertex f k))| +
          |t * (φ (N.faceVertex f j) - φ (N.faceVertex f k))| := abs_add_le _ _
      _ = (1 - t) * |ψ (N.faceVertex f j) - ψ (N.faceVertex f k)| +
          t * |φ (N.faceVertex f j) - φ (N.faceVertex f k)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht.1]
      _ ≤ (1 - t) * Bf + t * Bf :=
        add_le_add (mul_le_mul_of_nonneg_left h2' h1t) (mul_le_mul_of_nonneg_left h1' ht.1)
      _ = Bf := by ring
  have h := face_margin_persist (s := 1) hτ hf hosc hBτ ⟨zero_le_one, le_rfl⟩
  rw [← hpath] at h
  refine ⟨h.1, fun j => ?_⟩
  have h2 := h.2 j
  rwa [mul_one] at h2

/-- The local energy forms at `q` and along the path differ by at most
`(48/τ⁶)(√D_f φ + √D_f ψ) √D_f(φ − ψ) √D_f w`. -/
theorem abs_energyFormT_sub_le {q φ ψ w : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    {τ t : ℝ} (hτ : 0 < τ) (hf : ∀ j, τ ≤ Real.sin (N.angle q f j))
    (hBτ : max (√(N.energyFormT q φ φ f)) (√(N.energyFormT q ψ ψ f)) / τ ≤ τ ^ 2 / 16)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |N.energyFormT q (φ - ψ) w f - N.energyFormT (q + ψ + t • (φ - ψ)) (φ - ψ) w f| ≤
      48 / τ ^ 6 * (√(N.energyFormT q φ φ f) + √(N.energyFormT q ψ ψ f)) *
        (√(N.energyFormT q (φ - ψ) (φ - ψ) f) * √(N.energyFormT q w w f)) := by
  obtain ⟨hsin, hang⟩ := face_path_margin hτ hf hBτ ht
  have hτ0 : τ ≠ 0 := hτ.ne'
  set x := q + ψ + t • (φ - ψ) with hx
  set η := φ - ψ with hη
  set Bf := max (√(N.energyFormT q φ φ f)) (√(N.energyFormT q ψ ψ f)) / τ with hBf
  have hterm : ∀ j : Fin 3, |(Real.cot (N.angle q f j) - Real.cot (N.angle x f j)) *
      (η (N.faceVertex f (j + 1)) - η (N.faceVertex f (j + 2))) *
      (w (N.faceVertex f (j + 1)) - w (N.faceVertex f (j + 2)))| ≤
      4 / τ * Bf / (τ * (3 * τ / 4)) * (√(N.energyFormT q η η f) / τ) *
        (√(N.energyFormT q w w f) / τ) := by
    intro j
    rw [abs_mul, abs_mul]
    have hc := abs_cot_sub_cot_le hτ (by positivity : (0 : ℝ) < 3 * τ / 4) (hf j) (hsin j)
    rw [abs_sub_comm (N.angle q f j)] at hc
    have hc' := hc.trans (div_le_div_of_nonneg_right (hang j) (by positivity))
    exact mul_le_mul (mul_le_mul hc' (abs_sub_le_sqrt_energyFormT η hτ hf _ _) (abs_nonneg _)
      (by positivity)) (abs_sub_le_sqrt_energyFormT w hτ hf _ _) (abs_nonneg _) (by positivity)
  have hdiff : N.energyFormT q η w f - N.energyFormT x η w f = ∑ j : Fin 3,
      (Real.cot (N.angle q f j) - Real.cot (N.angle x f j)) *
        (η (N.faceVertex f (j + 1)) - η (N.faceVertex f (j + 2))) *
        (w (N.faceVertex f (j + 1)) - w (N.faceVertex f (j + 2))) := by
    unfold Net.energyFormT
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hBf' : Bf ≤ (√(N.energyFormT q φ φ f) + √(N.energyFormT q ψ ψ f)) / τ := by
    rw [hBf]
    gcongr
    exact max_le_add_of_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc 3 * (4 / τ * Bf / (τ * (3 * τ / 4)) * (√(N.energyFormT q η η f) / τ) *
        (√(N.energyFormT q w w f) / τ))
      = 16 / τ ^ 5 * Bf * (√(N.energyFormT q η η f) * √(N.energyFormT q w w f)) := by
        field_simp; ring
    _ ≤ 16 / τ ^ 5 * ((√(N.energyFormT q φ φ f) + √(N.energyFormT q ψ ψ f)) / τ) *
        (√(N.energyFormT q η η f) * √(N.energyFormT q w w f)) := by gcongr
    _ = 16 / τ ^ 6 * (√(N.energyFormT q φ φ f) + √(N.energyFormT q ψ ψ f)) *
        (√(N.energyFormT q η η f) * √(N.energyFormT q w w f)) := by field_simp
    _ ≤ 48 / τ ^ 6 * (√(N.energyFormT q φ φ f) + √(N.energyFormT q ψ ψ f)) *
        (√(N.energyFormT q η η f) * √(N.energyFormT q w w f)) := by gcongr; norm_num

/-- **(13)** The remainder estimate (36): on `√D(φ), √D(ψ) ≤ τ³/16`, the dual size of
`R(φ) − R(ψ)` is at most `(48/τ⁶)(√D(φ) + √D(ψ)) √D(φ − ψ)` (a mean value argument along
`q + ψ + t • (φ − ψ)`). -/
theorem remainder_dualLe {q φ ψ : Fin N.V → ℝ} {free : Finset (Fin N.V)} {τ : ℝ}
    (hτ : 0 < τ) (_hτ1 : τ ≤ 1) (hq : N.SineMargin q τ)
    (hφ : √(N.energy q φ) ≤ τ ^ 3 / 16) (hψ : √(N.energy q ψ) ≤ τ ^ 3 / 16) :
    N.DualLe free q (N.remainder q φ - N.remainder q ψ)
      (48 / τ ^ 6 * (√(N.energy q φ) + √(N.energy q ψ)) * √(N.energy q (φ - ψ))) := by
  intro w _
  have hBτ : ∀ f ∈ N.faces,
      max (√(N.energyFormT q φ φ f)) (√(N.energyFormT q ψ ψ f)) / τ ≤ τ ^ 2 / 16 := by
    intro f hf
    have h1 : √(N.energyFormT q φ φ f) ≤ τ ^ 3 / 16 :=
      (Real.sqrt_le_sqrt (energyFormT_le_energy hτ hq φ hf)).trans hφ
    have h2 : √(N.energyFormT q ψ ψ f) ≤ τ ^ 3 / 16 :=
      (Real.sqrt_le_sqrt (energyFormT_le_energy hτ hq ψ hf)).trans hψ
    rw [div_le_iff₀ hτ]
    calc max _ _ ≤ τ ^ 3 / 16 := max_le h1 h2
      _ = τ ^ 2 / 16 * τ := by ring
  set η := φ - ψ with hη
  set C := 48 / τ ^ 6 * (√(N.energy q φ) + √(N.energy q ψ)) * √(N.energy q η) *
    √(N.energy q w) with hC
  set g : ℝ → ℝ := fun t => ∑ v, N.angleExcess (q + ψ + t • η) v * w v +
    t * N.energyForm q η w with hg
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (N.energyForm q η w - N.energyForm (q + ψ + t • η) η w) t := by
    intro t ht
    have hpos : ∀ f ∈ N.faces, 0 < Real.sin (N.angle (q + ψ + t • η) f 0) := fun f hf => by
      have := (face_path_margin hτ (hq f hf) (hBτ f hf) ht).1 0
      linarith
    have h1 : HasDerivAt (fun s => ∑ v, N.angleExcess (q + ψ + s • η) v * w v)
        (∑ v, -N.lap (q + ψ + t • η) η v * w v) t :=
      HasDerivAt.fun_sum fun v _ => (hasDerivAt_angleExcess hpos v).mul_const (w v)
    have h2 : HasDerivAt (fun s : ℝ => s * N.energyForm q η w) (1 * N.energyForm q η w) t :=
      (hasDerivAt_id t).mul_const _
    convert h1.add h2 using 1
    simp only [neg_mul, Finset.sum_neg_distrib, lap_pairing, one_mul]
    ring
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖N.energyForm q η w - N.energyForm (q + ψ + t • η) η w‖ ≤ C := by
    intro t ht
    rw [Real.norm_eq_abs]
    unfold Net.energyForm
    rw [← lsum_sub]
    refine (abs_lsum_le fun f hf =>
      abs_energyFormT_sub_le hτ (hq f hf) (hBτ f hf) (Ico_subset_Icc_self ht)).trans ?_
    have hs1 : ∀ f ∈ N.faces,
        48 / τ ^ 6 * (√(N.energyFormT q φ φ f) + √(N.energyFormT q ψ ψ f)) *
          (√(N.energyFormT q η η f) * √(N.energyFormT q w w f)) ≤
        48 / τ ^ 6 * (√(N.energy q φ) + √(N.energy q ψ)) *
          (√(N.energyFormT q η η f) * √(N.energyFormT q w w f)) := by
      intro f hf
      gcongr
      · exact energyFormT_le_energy hτ hq φ hf
      · exact energyFormT_le_energy hτ hq ψ hf
    refine (lsum_le_lsum hs1).trans ?_
    rw [lsum_mul_left]
    have hcs := lsum_mul_le_sqrt_mul_sqrt N.faces (fun f => √(N.energyFormT q η η f))
      (fun f => √(N.energyFormT q w w f))
    have hsq : ∀ u : Fin N.V → ℝ,
        (N.faces.map fun f => √(N.energyFormT q u u f) ^ 2).sum = N.energy q u := by
      intro u
      calc (N.faces.map fun f => √(N.energyFormT q u u f) ^ 2).sum
          = (N.faces.map fun f => N.energyFormT q u u f).sum :=
            lsum_congr fun f hf => Real.sq_sqrt (energyFormT_nonneg u fun k =>
              hτ.trans_le (hq f hf k))
        _ = N.energy q u := rfl
    rw [hsq, hsq] at hcs
    calc _ ≤ 48 / τ ^ 6 * (√(N.energy q φ) + √(N.energy q ψ)) *
          (√(N.energy q η) * √(N.energy q w)) := by gcongr
      _ = C := by rw [hC]; ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound 1 ⟨zero_le_one, le_rfl⟩
  rw [Real.norm_eq_abs, sub_zero, mul_one] at hmv
  have hpair : g 1 - g 0 = ∑ v, (N.remainder q φ - N.remainder q ψ) v * w v := by
    have h1 : q + ψ + η = q + φ := by rw [hη]; abel
    simp only [hg, one_smul, zero_smul, add_zero, one_mul, zero_mul, h1]
    rw [← lap_pairing, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Pi.sub_apply, Net.remainder, hη, lap_sub]
    ring
  rw [← hpair]
  exact (le_abs_self _).trans hmv

/-! ## D4: the free-coordinate solver -/

theorem freeRow_extendZero (free : Finset (Fin N.V)) (x : ↥free → ℝ) :
    N.FreeRow free (N.extendZero free x) :=
  fun v hv => by simp [Net.extendZero, hv]

theorem freeRow_sub {free : Finset (Fin N.V)} {φ ψ : Fin N.V → ℝ} (hφ : N.FreeRow free φ)
    (hψ : N.FreeRow free ψ) : N.FreeRow free (φ - ψ) :=
  fun v hv => by simp [hφ v hv, hψ v hv]

theorem dualLe_add {free : Finset (Fin N.V)} {q x y : Fin N.V → ℝ} {M₁ M₂ : ℝ}
    (hx : N.DualLe free q x M₁) (hy : N.DualLe free q y M₂) :
    N.DualLe free q (x + y) (M₁ + M₂) := by
  intro w hw
  have h1 := hx w hw
  have h2 := hy w hw
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  linarith

theorem dualLe_mono {free : Finset (Fin N.V)} {q x : Fin N.V → ℝ} {M M' : ℝ}
    (hx : N.DualLe free q x M) (h : M ≤ M') : N.DualLe free q x M' := fun w hw =>
  (hx w hw).trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))

/-- Pairing with a free row sees only the free values of `lap`. -/
theorem energyForm_eq_of_lap {q φ ψ b : Fin N.V → ℝ} {free : Finset (Fin N.V)}
    (hψ : N.FreeRow free ψ) (hb : ∀ v ∈ free, N.lap q φ v = b v) :
    N.energyForm q φ ψ = ∑ v, b v * ψ v := by
  rw [← lap_pairing]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ free
  · rw [hb v hv]
  · rw [hψ v hv, mul_zero, mul_zero]

theorem eq_zero_of_energy_eq_zero {q φ : Fin N.V → ℝ} {τ : ℝ} {free : Finset (Fin N.V)}
    (hτ : 0 < τ) (hq : N.SineMargin q τ) (hP : N.PinnedConnected free)
    (hφ : N.FreeRow free φ) (h0 : N.energy q φ = 0) : φ = 0 := by
  by_contra hne
  exact (energy_pos hτ hq hP hφ hne).ne' h0

/-- Free rows with the same free values of `lap q` are equal. -/
theorem eq_of_lap_eq {q φ ψ : Fin N.V → ℝ} {τ : ℝ} {free : Finset (Fin N.V)} (hτ : 0 < τ)
    (hq : N.SineMargin q τ) (hP : N.PinnedConnected free) (hφ : N.FreeRow free φ)
    (hψ : N.FreeRow free ψ) (h : ∀ v ∈ free, N.lap q φ v = N.lap q ψ v) : φ = ψ := by
  have hd := freeRow_sub hφ hψ
  have h0 : N.energy q (φ - ψ) = 0 := by
    rw [Net.energy, energyForm_eq_of_lap (b := 0) hd fun v hv => by
      rw [lap_sub, h v hv, sub_self, Pi.zero_apply]]
    simp
  exact sub_eq_zero.mp (eq_zero_of_energy_eq_zero hτ hq hP hd h0)

/-- `freeLap q` is injective on pinned-connected free sets (by `energy_pos`). -/
theorem freeLap_injective {q : Fin N.V → ℝ} {τ : ℝ} {free : Finset (Fin N.V)} (hτ : 0 < τ)
    (hq : N.SineMargin q τ) (hP : N.PinnedConnected free) :
    Function.Injective (N.freeLap q free) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hlap : ∀ v ∈ free, N.lap q (N.extendZero free x) v = N.lap q 0 v := by
    intro v hv
    have h := congrFun hx ⟨v, hv⟩
    rw [lap_zero]
    simpa [Net.freeLap, Net.lapL, Net.extendZeroL, LinearMap.funLeft] using h
  have h0 := eq_of_lap_eq hτ hq hP (freeRow_extendZero free x) (fun v _ => rfl) hlap
  funext i
  have h := congrFun h0 i.1
  simpa [Net.extendZero, i.2] using h

/-- The solver: a linear map to free rows solving `lap q (S b) = b` at the free vertices. -/
theorem exists_solver {q : Fin N.V → ℝ} {τ : ℝ} {free : Finset (Fin N.V)} (hτ : 0 < τ)
    (hq : N.SineMargin q τ) (hP : N.PinnedConnected free) :
    ∃ S : (Fin N.V → ℝ) →ₗ[ℝ] (Fin N.V → ℝ),
      (∀ b, N.FreeRow free (S b)) ∧ ∀ b, ∀ v ∈ free, N.lap q (S b) v = b v := by
  let E := LinearEquiv.ofInjectiveEndo (N.freeLap q free) (freeLap_injective hτ hq hP)
  let R : (Fin N.V → ℝ) →ₗ[ℝ] (↥free → ℝ) :=
    LinearMap.funLeft ℝ ℝ (Subtype.val : ↥free → Fin N.V)
  refine ⟨N.extendZeroL free ∘ₗ E.symm.toLinearMap ∘ₗ R, fun b => ?_, fun b v hv => ?_⟩
  · exact freeRow_extendZero free _
  · have h : N.freeLap q free (E.symm (R b)) = R b := by
      have h0 := E.apply_symm_apply (R b)
      simp only [E, LinearEquiv.coe_ofInjectiveEndo] at h0
      exact h0
    have h2 := congrFun h ⟨v, hv⟩
    simpa [R, Net.freeLap, Net.lapL, Net.extendZeroL, LinearMap.funLeft] using h2

/-- A solution's energy is bounded by the dual size of its right-hand side. -/
theorem sqrt_energy_le_of_lap {q φ b : Fin N.V → ℝ} {free : Finset (Fin N.V)} {τ M : ℝ}
    (hτ : 0 < τ) (hq : N.SineMargin q τ) (hφ : N.FreeRow free φ)
    (hb : ∀ v ∈ free, N.lap q φ v = b v) (hM : 0 ≤ M) (hD : N.DualLe free q b M) :
    √(N.energy q φ) ≤ M := by
  have h1 : N.energy q φ = ∑ v, b v * φ v := energyForm_eq_of_lap hφ hb
  have h2 := hD φ hφ
  rw [← h1] at h2
  have hs := Real.sq_sqrt (energy_nonneg hτ hq φ)
  have hs0 := Real.sqrt_nonneg (N.energy q φ)
  nlinarith

/-! ## D4: the contraction (14) -/

/-- **(14)** The contraction (37). If `F(q) − σ` has dual size `e ≤ τ⁶/384` over the free rows
of a pinned-connected free set, there is exactly one row `q'` with the pins of `q`, angle excess
`σ` at every free vertex and `√D(q' − q) ≤ 2e`; its sines are at least `τ/2` and each angle
moves by at most `8e/τ²`. -/
theorem exists_flat_near {q σ : Fin N.V → ℝ} {free : Finset (Fin N.V)} {τ e : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hq : N.SineMargin q τ) (hP : N.PinnedConnected free)
    (he : 0 ≤ e) (hF : N.DualLe free q (N.angleExcess q - σ) e) (heτ : e ≤ τ ^ 6 / 384) :
    ∃ q' : Fin N.V → ℝ, (∀ v ∉ free, q' v = q v) ∧ (∀ v ∈ free, N.angleExcess q' v = σ v) ∧
      √(N.energy q (q' - q)) ≤ 2 * e ∧ N.SineMargin q' (τ / 2) ∧
      (∀ f ∈ N.faces, ∀ j, |N.angle q' f j - N.angle q f j| ≤ 8 * e / τ ^ 2) ∧
      ∀ q'' : Fin N.V → ℝ, (∀ v ∉ free, q'' v = q v) →
        (∀ v ∈ free, N.angleExcess q'' v = σ v) → √(N.energy q (q'' - q)) ≤ 2 * e → q'' = q' := by
  obtain ⟨S, hSfree, hSlap⟩ := exists_solver hτ hq hP
  obtain ⟨C, hC0, hC⟩ := exists_coord_bound' hτ hq hP
  have hτ0 : τ ≠ 0 := hτ.ne'
  -- constants
  have hτ63 : τ ^ 6 ≤ τ ^ 3 := pow_le_pow_of_le_one hτ.le hτ1 (by norm_num)
  have hτ3 : 0 ≤ τ ^ 3 := by positivity
  have h2e : 2 * e ≤ τ ^ 3 / 16 := by linarith
  have hk : 48 / τ ^ 6 * (4 * e) ≤ 1 / 2 := by
    rw [show 48 / τ ^ 6 * (4 * e) = 192 * e / τ ^ 6 by ring, div_le_iff₀ (by positivity)]
    linarith
  -- the map `Φ φ = A⁻¹[F(q) − σ + R(φ)]` and the ball `K`
  let b : (Fin N.V → ℝ) → (Fin N.V → ℝ) := fun φ => (N.angleExcess q - σ) + N.remainder q φ
  let Φ : (Fin N.V → ℝ) → (Fin N.V → ℝ) := fun φ => S (b φ)
  let K : Set (Fin N.V → ℝ) := {φ | N.FreeRow free φ ∧ √(N.energy q φ) ≤ 2 * e}
  have hΦfree : ∀ φ, N.FreeRow free (Φ φ) := fun φ => hSfree _
  have hΦlap : ∀ φ, ∀ v ∈ free, N.lap q (Φ φ) v = b φ v := fun φ => hSlap _
  have hrem : ∀ φ ∈ K, ∀ ψ ∈ K, N.DualLe free q (N.remainder q φ - N.remainder q ψ)
      (48 / τ ^ 6 * (√(N.energy q φ) + √(N.energy q ψ)) * √(N.energy q (φ - ψ))) :=
    fun φ hφ ψ hψ => remainder_dualLe hτ hτ1 hq (hφ.2.trans h2e) (hψ.2.trans h2e)
  have hK0 : (0 : Fin N.V → ℝ) ∈ K :=
    ⟨fun v _ => rfl, by rw [energy_zero, Real.sqrt_zero]; linarith⟩
  -- `Φ` maps `K` into itself
  have hmaps : ∀ φ ∈ K, Φ φ ∈ K := by
    intro φ hφ
    refine ⟨hΦfree φ, sqrt_energy_le_of_lap hτ hq (hΦfree φ) (hΦlap φ) (by linarith) ?_⟩
    have hR := hrem φ hφ 0 hK0
    rw [remainder_zero, sub_zero, sub_zero, energy_zero, Real.sqrt_zero, add_zero] at hR
    refine dualLe_mono (dualLe_add hF hR) ?_
    have h0 := Real.sqrt_nonneg (N.energy q φ)
    have h1 : 48 / τ ^ 6 * √(N.energy q φ) * √(N.energy q φ) ≤
        48 / τ ^ 6 * (2 * e) * (2 * e) := by gcongr <;> exact hφ.2
    have h2 : 48 / τ ^ 6 * (2 * e) * (2 * e) ≤ e / 2 :=
      calc 48 / τ ^ 6 * (2 * e) * (2 * e) = 48 / τ ^ 6 * (4 * e) * e := by ring
        _ ≤ 1 / 2 * e := mul_le_mul_of_nonneg_right hk he
        _ = e / 2 := by ring
    linarith
  -- `Φ` halves energy distances on `K`
  have hcontr : ∀ φ ∈ K, ∀ ψ ∈ K,
      √(N.energy q (Φ φ - Φ ψ)) ≤ 1 / 2 * √(N.energy q (φ - ψ)) := by
    intro φ hφ ψ hψ
    have hsub : Φ φ - Φ ψ = S (N.remainder q φ - N.remainder q ψ) := by
      show S (b φ) - S (b ψ) = _
      rw [← map_sub]
      congr 1
      simp only [b]
      abel
    rw [hsub]
    refine sqrt_energy_le_of_lap hτ hq (hSfree _) (hSlap _) (by positivity)
      (dualLe_mono (hrem φ hφ ψ hψ) ?_)
    have h1 : 48 / τ ^ 6 * (√(N.energy q φ) + √(N.energy q ψ)) ≤ 1 / 2 :=
      calc _ ≤ 48 / τ ^ 6 * (4 * e) := by gcongr; linarith [hφ.2, hψ.2]
        _ ≤ 1 / 2 := hk
    exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  -- `K` is compact and `φ ↦ D(Φ φ − φ)` is continuous, so it has a minimiser on `K`
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have hK : K = {φ | N.FreeRow free φ} ∩ {φ | √(N.energy q φ) ≤ 2 * e} := rfl
      rw [hK]
      refine IsClosed.inter ?_ ?_
      · simp only [Net.FreeRow, Set.setOf_forall]
        exact isClosed_iInter fun v => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply v) continuous_const
      · exact isClosed_le (Real.continuous_sqrt.comp (continuous_energy q)) continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨C * (2 * e), fun φ hφ => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      intro v
      rw [Real.norm_eq_abs]
      exact (hC φ hφ.1 v).trans (mul_le_mul_of_nonneg_left hφ.2 hC0)
  have hΦcont : Continuous Φ :=
    (LinearMap.continuous_of_finiteDimensional S).comp
      (continuous_const.add (continuous_remainder q))
  have hcont : Continuous fun φ => N.energy q (Φ φ - φ) :=
    (continuous_energy q).comp (hΦcont.sub continuous_id)
  obtain ⟨φs, hφsK, hmin⟩ := hKc.exists_isMinOn ⟨0, hK0⟩ hcont.continuousOn
  -- the minimiser is a fixed point
  have hfix : Φ φs = φs := by
    have hΦK := hmaps φs hφsK
    have h1 := isMinOn_iff.mp hmin _ hΦK
    have h2 := hcontr (Φ φs) hΦK φs hφsK
    have hE1 := energy_nonneg hτ hq (Φ (Φ φs) - Φ φs)
    have hE2 := energy_nonneg hτ hq (Φ φs - φs)
    have h3 : N.energy q (Φ (Φ φs) - Φ φs) ≤ 1 / 4 * N.energy q (Φ φs - φs) := by
      have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      rwa [Real.sq_sqrt hE1, mul_pow, Real.sq_sqrt hE2,
        show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num] at h4
    have h5 : N.energy q (Φ φs - φs) = 0 := by linarith
    exact sub_eq_zero.mp
      (eq_zero_of_energy_eq_zero hτ hq hP (freeRow_sub (hΦfree φs) hφsK.1) h5)
  -- flatness at the free vertices
  have hflat : ∀ v ∈ free, N.angleExcess (q + φs) v = σ v := by
    intro v hv
    have h := hΦlap φs v hv
    rw [hfix] at h
    simp only [b, Pi.add_apply, Pi.sub_apply, Net.remainder] at h
    linarith
  -- margins and angle closeness, by (12) with `B = √D(φs)/τ`
  have hosc : ∀ f ∈ N.faces, ∀ j k,
      |φs (N.faceVertex f j) - φs (N.faceVertex f k)| ≤ √(N.energy q φs) / τ :=
    fun f hf j k => (abs_sub_le_sqrt_energyFormT φs hτ (hq f hf) j k).trans
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (energyFormT_le_energy hτ hq φs hf)) hτ.le)
  have hBτ : √(N.energy q φs) / τ ≤ τ ^ 2 / 16 := by
    rw [div_le_iff₀ hτ]
    calc √(N.energy q φs) ≤ τ ^ 3 / 16 := hφsK.2.trans h2e
      _ = τ ^ 2 / 16 * τ := by ring
  have hpers := fun f (hf : f ∈ N.faces) =>
    face_margin_persist (s := 1) hτ (hq f hf) (hosc f hf) hBτ ⟨zero_le_one, le_rfl⟩
  refine ⟨q + φs, fun v hv => ?_, hflat, ?_, fun f hf j => ?_, fun f hf j => ?_, ?_⟩
  · simp [hφsK.1 v hv]
  · rw [add_sub_cancel_left]
    exact hφsK.2
  · have h := (hpers f hf).1 j
    rw [one_smul] at h
    linarith
  · have h := (hpers f hf).2 j
    rw [one_smul, mul_one] at h
    calc _ ≤ 4 / τ * (√(N.energy q φs) / τ) := h
      _ ≤ 4 / τ * (2 * e / τ) := by gcongr; exact hφsK.2
      _ = 8 * e / τ ^ 2 := by field_simp; ring
  -- uniqueness: any such row is a second fixed point in `K`
  · intro q'' hpin hfl hdist
    have hfree'' : N.FreeRow free (q'' - q) := fun v hv => by simp [hpin v hv]
    have hK'' : q'' - q ∈ K := ⟨hfree'', hdist⟩
    have hq'' : q + (q'' - q) = q'' := add_sub_cancel q q''
    have hfix'' : Φ (q'' - q) = q'' - q := by
      refine eq_of_lap_eq hτ hq hP (hΦfree _) hfree'' fun v hv => ?_
      rw [hΦlap _ v hv]
      simp only [b, Pi.add_apply, Pi.sub_apply, Net.remainder, hq'', hfl v hv]
      ring
    have h := hcontr _ hK'' φs hφsK
    rw [hfix'', hfix] at h
    have h0 : √(N.energy q (q'' - q - φs)) = 0 := by
      linarith [Real.sqrt_nonneg (N.energy q (q'' - q - φs))]
    rw [Real.sqrt_eq_zero (energy_nonneg hτ hq _)] at h0
    have h1 := sub_eq_zero.mp
      (eq_zero_of_energy_eq_zero hτ hq hP (freeRow_sub hfree'' hφsK.1) h0)
    rw [← h1, hq'']

end FixedSep
