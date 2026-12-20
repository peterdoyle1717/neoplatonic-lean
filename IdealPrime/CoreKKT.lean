import IdealPrime.CoreMin

/-!
# The variational core, packet C10 (first part): the degenerate face, the margin, two cases of KKT

G1 spec `notes/g1-specs/2026-11-07-idealprime-core-c10.md` with its verdict. Along `u_t = u + t e_v`:
a flat face whose long side grows slower to first order becomes strict (`deg_face_strict`), and
`2 triF − 2π x₃ ≤ ε t` for small `t > 0` (`deg_face_small`, the mean-value theorem). At a label without spokes the
pair lambda lengths stay above some `ρ > 1` (`margin`, from `spoke_of_eq`). At a minimizer, no spoke at `v` gives
`c_v = 0` (`coef_eq_zero`, a two-sided local minimum), and every spoke at `v` is impossible (`not_all_spokes`:
the shift `shiftOff vinf u_t (−t)` gives `c_v ≥ 2π`, against `c_v = π (2 − k) − Θ ≤ π`).
-/

set_option linter.unusedSectionVars false

namespace IdealPrime.Core

open IdealPrime FixedSep Real Finset Filter Topology

lemma triAng_deg (p₁ p₂ p₃ : ℝ) (h : exp p₃ = exp p₁ + exp p₂) :
    triAng p₁ p₂ p₃ = 0 ∧ triAng p₂ p₃ p₁ = 0 ∧ triAng p₃ p₁ p₂ = π := by
  have p1 := exp_pos p₁; have p2 := exp_pos p₂
  refine ⟨?_, ?_, ?_⟩
  · unfold triAng angOpp; rw [h]
    rw [show ((exp p₂) ^ 2 + (exp p₁ + exp p₂) ^ 2 - (exp p₁) ^ 2) / (2 * exp p₂ * (exp p₁ + exp p₂)) = 1 by
      field_simp; ring, Real.arccos_one]
  · unfold triAng angOpp; rw [h]
    rw [show ((exp p₁ + exp p₂) ^ 2 + (exp p₁) ^ 2 - (exp p₂) ^ 2) / (2 * (exp p₁ + exp p₂) * exp p₁) = 1 by
      field_simp; ring, Real.arccos_one]
  · unfold triAng angOpp; rw [h]
    rw [show ((exp p₁) ^ 2 + (exp p₂) ^ 2 - (exp p₁ + exp p₂) ^ 2) / (2 * exp p₁ * exp p₂) = -1 by
      field_simp; ring, Real.arccos_neg_one]

/-- (G)(i): a flat face whose long side grows slower (to first order) becomes strict. -/
theorem deg_face_strict {p₁ p₂ p₃ κ₁ κ₂ κ₃ : ℝ} (hdeg : exp p₃ = exp p₁ + exp p₂)
    (hκ : exp p₃ * κ₃ < exp p₁ * κ₁ + exp p₂ * κ₂) :
    ∀ᶠ t in 𝓝[>] 0, TriIneq (p₁ + t * κ₁) (p₂ + t * κ₂) (p₃ + t * κ₃) := by
  have q1 := exp_pos p₁; have q2 := exp_pos p₂
  -- the two inequalities with the long side on the right: open at `0`
  have hc : Continuous fun t : ℝ => (p₁ + t * κ₁, p₂ + t * κ₂, p₃ + t * κ₃) := by fun_prop
  have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), exp (p₁ + t * κ₁) < exp (p₂ + t * κ₂) + exp (p₃ + t * κ₃) ∧
      exp (p₂ + t * κ₂) < exp (p₃ + t * κ₃) + exp (p₁ + t * κ₁) := by
    have c1 : Continuous fun t : ℝ => exp (p₁ + t * κ₁) := by fun_prop
    have c2 : Continuous fun t : ℝ => exp (p₂ + t * κ₂) := by fun_prop
    have c3 : Continuous fun t : ℝ => exp (p₃ + t * κ₃) := by fun_prop
    refine (((isOpen_lt c1 (c2.add c3)).inter (isOpen_lt c2 (c3.add c1))).mem_nhds ?_)
    show exp (p₁ + 0 * κ₁) < exp (p₂ + 0 * κ₂) + exp (p₃ + 0 * κ₃) ∧
      exp (p₂ + 0 * κ₂) < exp (p₃ + 0 * κ₃) + exp (p₁ + 0 * κ₁)
    simp only [zero_mul, add_zero]; constructor <;> linarith
  -- the third: `φ = e^{x₁} + e^{x₂} − e^{x₃}` vanishes at `0` with positive derivative
  have hd : HasDerivAt (fun t : ℝ => exp (p₁ + t * κ₁) + exp (p₂ + t * κ₂) - exp (p₃ + t * κ₃))
      (exp p₁ * κ₁ + exp p₂ * κ₂ - exp p₃ * κ₃) 0 := by
    have l : ∀ p κ : ℝ, HasDerivAt (fun t : ℝ => exp (p + t * κ)) (exp p * κ) 0 := by
      intro p κ
      have := ((hasDerivAt_id (0 : ℝ)).mul_const κ).const_add p |>.exp
      simpa using this
    exact ((l p₁ κ₁).add (l p₂ κ₂)).sub (l p₃ κ₃)
  have hs := hd.tendsto_slope_zero_right
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • ((exp (p₁ + (0 + t) * κ₁) + exp (p₂ + (0 + t) * κ₂) -
      exp (p₃ + (0 + t) * κ₃)) - (exp (p₁ + 0 * κ₁) + exp (p₂ + 0 * κ₂) - exp (p₃ + 0 * κ₃))) :=
    hs.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hpos, self_mem_nhdsWithin, nhdsWithin_le_nhds h0] with t ht ht0 h2
  simp only [zero_add, zero_mul, add_zero, smul_eq_mul] at ht
  rw [hdeg, sub_self, sub_zero] at ht
  have : 0 < exp (p₁ + t * κ₁) + exp (p₂ + t * κ₂) - exp (p₃ + t * κ₃) :=
    (mul_pos_iff_of_pos_left (inv_pos.2 ht0)).1 ht
  exact ⟨h2.1, h2.2, by linarith⟩

/-- The derivative of `triF` along the line `p + t κ` at a strict point `t₀`. -/
lemma triF_hasDerivAt_at {p₁ p₂ p₃ κ₁ κ₂ κ₃ t₀ : ℝ}
    (hT : TriIneq (p₁ + t₀ * κ₁) (p₂ + t₀ * κ₂) (p₃ + t₀ * κ₃)) :
    HasDerivAt (fun t => triF (p₁ + t * κ₁) (p₂ + t * κ₂) (p₃ + t * κ₃))
      (triAng (p₁ + t₀ * κ₁) (p₂ + t₀ * κ₂) (p₃ + t₀ * κ₃) * κ₁ +
        triAng (p₂ + t₀ * κ₂) (p₃ + t₀ * κ₃) (p₁ + t₀ * κ₁) * κ₂ +
        triAng (p₃ + t₀ * κ₃) (p₁ + t₀ * κ₁) (p₂ + t₀ * κ₂) * κ₃) t₀ := by
  have h := triF_hasDerivAt_line κ₁ κ₂ κ₃ hT
  rw [← sub_self t₀] at h
  have h' := h.comp_sub_const t₀ t₀
  refine h'.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only
  rw [show p₁ + t₀ * κ₁ + (t - t₀) * κ₁ = p₁ + t * κ₁ by ring,
    show p₂ + t₀ * κ₂ + (t - t₀) * κ₂ = p₂ + t * κ₂ by ring,
    show p₃ + t₀ * κ₃ + (t - t₀) * κ₃ = p₃ + t * κ₃ by ring]

/-- (G)(ii): `2 triF − 2π x₃ = o(t)` along the line from the flat face. -/
theorem deg_face_small {p₁ p₂ p₃ κ₁ κ₂ κ₃ : ℝ} (hdeg : exp p₃ = exp p₁ + exp p₂)
    (hκ : exp p₃ * κ₃ < exp p₁ * κ₁ + exp p₂ * κ₂) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] 0, 2 * triF (p₁ + t * κ₁) (p₂ + t * κ₂) (p₃ + t * κ₃) - 2 * π * (p₃ + t * κ₃) ≤ ε * t := by
  set G : ℝ → ℝ := fun t => 2 * triF (p₁ + t * κ₁) (p₂ + t * κ₂) (p₃ + t * κ₃) - 2 * π * (p₃ + t * κ₃) with hG
  set D : ℝ → ℝ := fun t => 2 * (triAng (p₁ + t * κ₁) (p₂ + t * κ₂) (p₃ + t * κ₃) * κ₁ +
        triAng (p₂ + t * κ₂) (p₃ + t * κ₃) (p₁ + t * κ₁) * κ₂ +
        triAng (p₃ + t * κ₃) (p₁ + t * κ₁) (p₂ + t * κ₂) * κ₃) - 2 * π * κ₃ with hD
  have cl : ∀ p κ : ℝ, Continuous fun t : ℝ => p + t * κ := fun p κ => by fun_prop
  have hDc : Continuous D := by
    have a1 := continuous_triAng_of (cl p₁ κ₁) (cl p₂ κ₂) (cl p₃ κ₃)
    have a2 := continuous_triAng_of (cl p₂ κ₂) (cl p₃ κ₃) (cl p₁ κ₁)
    have a3 := continuous_triAng_of (cl p₃ κ₃) (cl p₁ κ₁) (cl p₂ κ₂)
    exact ((((a1.mul continuous_const).add (a2.mul continuous_const)).add
      (a3.mul continuous_const)).const_smul (2 : ℝ)).sub continuous_const
  have hD0 : D 0 = 0 := by
    obtain ⟨b1, b2, b3⟩ := triAng_deg p₁ p₂ p₃ hdeg
    simp only [hD, zero_mul, add_zero, b1, b2, b3]; ring
  have hGc : Continuous G := by
    have := continuous_triF.comp (((cl p₁ κ₁).prodMk ((cl p₂ κ₂).prodMk (cl p₃ κ₃))))
    exact (this.const_smul (2 : ℝ)).sub (continuous_const.mul (cl p₃ κ₃))
  have hG0 : G 0 = 0 := by
    simp only [hG, zero_mul, add_zero]; rw [triF_degenerate hdeg]; ring
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), D t ≤ ε := by
    have := hDc.tendsto 0; rw [hD0] at this
    exact nhdsWithin_le_nhds (this.eventually (ge_mem_nhds hε))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((deg_face_strict hdeg hκ).and hsmall)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope G D ht.1 hGc.continuousOn fun x hx => by
    have hx' := hsub ⟨hx.1, hx.2.trans ht.2⟩
    have := ((triF_hasDerivAt_at (t₀ := x) hx'.1).const_mul 2).sub
      ((((hasDerivAt_id x).mul_const κ₃).const_add p₃).const_mul (2 * π))
    simp only [id, one_mul] at this
    exact this.congr_deriv (by simp only [hD])
  have hcD := (hsub ⟨hc.1, hc.2.trans ht.2⟩).2
  rw [hG0, sub_zero, sub_zero] at hcs
  have : G t = D c * t := by rw [hcs]; field_simp [ht.1.ne']
  show G t ≤ ε * t
  rw [this]; exact mul_le_mul_of_nonneg_right hcD ht.1.le

namespace ITri

variable {N : Net} {lab : Z2 → Fin N.V} {vinf : Fin N.V} (T : ITri N lab vinf)

/-- (M) **The margin**. -/
theorem margin {u : Fin N.V → ℝ} (hu0 : u vinf = 0) (hA : T.Adm u 1) (hLD : T.LD u)
    (hmin : PairMin lab vinf u 1) (f₀ : Fin N.faces.length) {w : Fin N.V} (hw : w ≠ vinf)
    (hns : ∀ s, T.IsSpoke s → T.vert s ≠ w) :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ P Z : Z2, Primitive P → Primitive Z → lab P = vinf → lab Z = w →
      ρ ≤ |(det2 P Z : ℝ)| * exp (u w / 2) := by
  classical
  let Q : ℕ → Prop := fun n => ∃ P Z : Z2, Primitive P ∧ Primitive Z ∧ lab P = vinf ∧ lab Z = w ∧
    (det2 P Z).natAbs = n
  by_cases hQ : ∃ n, Q n
  · refine ⟨(Nat.find hQ : ℝ) * exp (u w / 2), ?_, fun P Z hP hZ hPv hZw => ?_⟩
    · obtain ⟨P, Z, hP, hZ, hPv, hZw, hn⟩ := Nat.find_spec hQ
      have hd : |(det2 P Z : ℝ)| = (Nat.find hQ : ℝ) := by
        rw [← hn, Nat.cast_natAbs, Int.cast_abs]
      have h1 := hmin P Z hP hZ hPv (hZw ▸ hw)
      rw [hZw, hd] at h1
      refine lt_of_le_of_ne h1 fun heq => ?_
      obtain ⟨s, hs, hsv⟩ := T.spoke_of_eq hu0 one_pos hA hLD hmin f₀ hP hZ hPv (hZw ▸ hw)
        (by rw [hZw, hd]; exact heq.symm)
      exact hns s hs (hsv.trans hZw)
    · have hle : Nat.find hQ ≤ (det2 P Z).natAbs := Nat.find_min' hQ ⟨P, Z, hP, hZ, hPv, hZw, rfl⟩
      have : (Nat.find hQ : ℝ) ≤ |(det2 P Z : ℝ)| := by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hle
      exact mul_le_mul_of_nonneg_right this (exp_pos _).le
  · exact ⟨2, one_lt_two, fun P Z hP hZ hPv hZw => (hQ ⟨_, P, Z, hP, hZ, hPv, hZw, rfl⟩).elim⟩


omit T in
lemma ut_apply (u : Fin N.V → ℝ) (v w : Fin N.V) (t : ℝ) :
    (u + t • (Pi.single v 1 : Fin N.V → ℝ)) w = u w + if w = v then t else 0 := by
  by_cases h : w = v <;> simp [h]

/-- Strictness of the off faces persists along any line. -/
theorem eventually_strict {u : Fin N.V → ℝ} (hS : ∀ f, T.IsOff f → T.Strict u f) (e : Fin N.V → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ f, T.IsOff f → T.Strict (u + t • e) f := by
  rw [Filter.eventually_all]
  intro f
  by_cases hf : T.IsOff f
  · have hc : Continuous fun t : ℝ => (T.x (u + t • e) (f, 0), T.x (u + t • e) (f, 1), T.x (u + t • e) (f, 2)) := by
      simp only [T.x_line]; fun_prop
    have := (isOpen_triIneq.preimage hc).mem_nhds (show (0 : ℝ) ∈ _ by
      simp only [Set.mem_preimage, Set.mem_setOf_eq, zero_smul, add_zero]; exact hS f hf)
    filter_upwards [this] with t ht _
    exact ht
  · exact Eventually.of_forall fun t h => (hf h).elim

/-- A spoke avoiding `v` keeps its length along `u_t`. -/
theorem len_ut_spoke (u : Fin N.V → ℝ) {v : Fin N.V} (hv : v ≠ vinf) {s : Side N.faces.length}
    (hs : T.IsSpoke s) (hsv : T.vert s ≠ v) (t : ℝ) :
    T.len (u + t • (Pi.single v 1 : Fin N.V → ℝ)) s = T.len u s := by
  rw [← T.exp_x, ← T.exp_x, T.x_line, hs.2, Pi.single_eq_of_ne hsv, Pi.single_eq_of_ne hv.symm]
  simp

/-- The PairMin margin at `v` survives `u_t` for `t > −2 log ρ`. -/
theorem pairMin_ut {u : Fin N.V → ℝ} (hm : PairMin lab vinf u 1) {v : Fin N.V} {ρ : ℝ} (hρ : 1 < ρ)
    (hρm : ∀ P Z : Z2, Primitive P → Primitive Z → lab P = vinf → lab Z = v →
      ρ ≤ |(det2 P Z : ℝ)| * exp (u v / 2)) {t : ℝ} (ht : -(2 * Real.log ρ) < t) :
    PairMin lab vinf (u + t • (Pi.single v 1 : Fin N.V → ℝ)) 1 := by
  intro P Z hP hZ hPv hZv
  rw [ut_apply]
  split_ifs with h
  · have h1 := hρm P Z hP hZ hPv h
    rw [h]
    have hρ0 : 0 < ρ := by linarith
    have h2 : ρ⁻¹ ≤ exp (t / 2) := by
      rw [← Real.exp_log hρ0, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)
    rw [show (u v + t) / 2 = u v / 2 + t / 2 by ring, Real.exp_add, ← mul_assoc]
    calc (1 : ℝ) = ρ * ρ⁻¹ := (mul_inv_cancel₀ hρ0.ne').symm
      _ ≤ |(det2 P Z : ℝ)| * exp (u v / 2) * exp (t / 2) :=
        mul_le_mul h1 h2 (inv_pos.2 hρ0).le (by positivity)
  · rw [add_zero]; exact hm P Z hP hZ hPv hZv

/-- **(A)** No spoke at `v`: `c_v = 0`. -/
theorem coef_eq_zero (hF : FareyLabelling N lab) {u : Fin N.V → ℝ} (hu0 : u vinf = 0) (hA : T.Adm u 1)
    (hLD : T.LD u) (hm : PairMin lab vinf u 1) (f₀ : Fin N.faces.length)
    (hmin : ∀ u', u' vinf = 0 → T.Adm u' 1 → PairMin lab vinf u' 1 → T.energy u ≤ T.energy u')
    {v : Fin N.V} (hv : v ≠ vinf) (h0 : T.nSpoke v = 0) : T.coef u v = 0 := by
  set e : Fin N.V → ℝ := Pi.single v 1 with he
  have hns : ∀ s, T.IsSpoke s → T.vert s ≠ v := by
    intro s hs hsv
    have : s ∈ univ.filter (fun s => T.IsSpoke s ∧ T.vert s = v) := mem_filter.2 ⟨mem_univ _, hs, hsv⟩
    unfold nSpoke at h0; rw [Finset.card_eq_zero] at h0; rw [h0] at this; simp at this
  obtain ⟨ρ, hρ, hρm⟩ := T.margin hu0 hA hLD hm f₀ hv hns
  have hgt : ∀ᶠ t in 𝓝 (0 : ℝ), -(2 * Real.log ρ) < t := lt_mem_nhds (by linarith [Real.log_pos hρ])
  have hloc : IsLocalMin (fun t : ℝ => T.energy (u + t • e)) 0 := by
    filter_upwards [T.eventually_strict hA.1 e, hgt] with t hS ht
    simp only [zero_smul, add_zero]
    refine hmin _ ?_ ⟨hS, fun s hs => ?_⟩ (pairMin_ut hm hρ hρm ht)
    · rw [ut_apply, if_neg hv.symm, hu0, add_zero]
    · rw [T.len_ut_spoke u hv hs (hns s hs)]; exact hA.2 s hs
  exact hloc.hasDerivAt_eq_zero (T.hasDerivAt_energy hF hA.1 hv)

omit T in
lemma triIneq_add {a b c : ℝ} (h : ℝ) (hT : TriIneq a b c) : TriIneq (a + h) (b + h) (c + h) := by
  obtain ⟨h1, h2, h3⟩ := hT
  have e := exp_pos h
  simp only [TriIneq, Real.exp_add]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- **(B1)** Every spoke at `v` is impossible at a minimizer: `c_v ≥ 2π` against `c_v ≤ π`. -/
theorem not_all_spokes (hF : FareyLabelling N lab) (hFL : N.faces.length + 4 = 2 * N.V) {u : Fin N.V → ℝ}
    (hu0 : u vinf = 0) (hA : T.Adm u 1) (hLD : T.LD u) (hm : PairMin lab vinf u 1) (f₀ : Fin N.faces.length)
    (hmin : ∀ u', u' vinf = 0 → T.Adm u' 1 → PairMin lab vinf u' 1 → T.energy u ≤ T.energy u')
    {v : Fin N.V} (hv : v ≠ vinf) (hpos : 0 < T.nSpoke v) (hall : ∀ s, T.IsSpoke s → T.vert s = v) : False := by
  set e : Fin N.V → ℝ := Pi.single v 1 with he
  set U : ℝ → Fin N.V → ℝ := fun t => shiftOff vinf (u + t • e) (-t) with hU
  have hUv : ∀ t, U t v = u v := fun t => by simp only [hU, shiftOff, if_neg hv, he, ut_apply, if_true]; ring
  have hUw : ∀ t w, w ≠ v → w ≠ vinf → U t w = u w - t := fun t w h1 h2 => by
    simp only [hU, shiftOff, if_neg h2, he, ut_apply, if_neg h1]; ring
  have hUinf : ∀ t, U t vinf = 0 := fun t => by simp only [hU, shiftOff, he, ut_apply, if_neg hv.symm, hu0, add_zero, if_true]
  -- PairMin at the other labels, uniformly
  have hw : ∀ w : Fin N.V, ∀ᶠ t in 𝓝 (0 : ℝ), w ≠ v → w ≠ vinf → ∀ P Z : Z2, Primitive P → Primitive Z →
      lab P = vinf → lab Z = w → 1 ≤ |(det2 P Z : ℝ)| * exp ((u w - t) / 2) := by
    intro w
    by_cases h1 : w = v
    · exact Eventually.of_forall fun _ h => (h h1).elim
    by_cases h2 : w = vinf
    · exact Eventually.of_forall fun _ _ h => (h h2).elim
    obtain ⟨ρ, hρ, hρm⟩ := T.margin hu0 hA hLD hm f₀ h2 fun s hs hsw => h1 (hsw ▸ hall s hs)
    have hρ0 : 0 < ρ := by linarith
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 2 * Real.log ρ by linarith [Real.log_pos hρ])] with t ht _ _ P Z hP hZ hPv hZw
    have h2' : ρ⁻¹ ≤ exp (-t / 2) := by
      rw [← Real.exp_log hρ0, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)
    rw [show (u w - t) / 2 = u w / 2 + -t / 2 by ring, Real.exp_add, ← mul_assoc]
    calc (1 : ℝ) = ρ * ρ⁻¹ := (mul_inv_cancel₀ hρ0.ne').symm
      _ ≤ |(det2 P Z : ℝ)| * exp (u w / 2) * exp (-t / 2) :=
        mul_le_mul (hρm P Z hP hZ hPv hZw) h2' (inv_pos.2 hρ0).le (by positivity)
  rw [← Filter.eventually_all] at hw
  -- the comparison `E(u) ≤ E(U t) = E(u_t) − 2πt`
  have hcmp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 * π ≤ t⁻¹ • (T.energy (u + (0 + t) • e) - T.energy (u + (0 : ℝ) • e)) := by
    filter_upwards [nhdsWithin_le_nhds (T.eventually_strict hA.1 e), nhdsWithin_le_nhds hw,
      self_mem_nhdsWithin] with t hS hW ht
    have hSU : ∀ f, T.IsOff f → T.Strict (U t) f := by
      intro f hf
      have := triIneq_add (-t) (hS f hf)
      unfold Strict
      rwa [T.x_shift _ _ (T.isOffSide_of_isOff hf 0), T.x_shift _ _ (T.isOffSide_of_isOff hf 1),
        T.x_shift _ _ (T.isOffSide_of_isOff hf 2)]
    have hspk : ∀ s, T.IsSpoke s → T.len (U t) s = 1 := by
      intro s hs
      rw [← hA.2 s hs, ← T.exp_x, ← T.exp_x, T.x_eq', T.x_eq', hs.2, hall s hs, hUv, hUinf, hu0]
    have hpm : PairMin lab vinf (U t) 1 := by
      intro P Z hP hZ hPv hZv
      by_cases h1 : lab Z = v
      · rw [h1, hUv]; have := hm P Z hP hZ hPv hZv; rwa [h1] at this
      · rw [hUw t _ h1 hZv]; exact hW (lab Z) h1 hZv P Z hP hZ hPv rfl
    have hE := hmin (U t) (hUinf t) ⟨hSU, hspk⟩ hpm
    rw [hU, T.energy_shift hFL hS] at hE
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hE ⊢
    rw [le_inv_mul_iff₀ ht]; linarith
  have hc := ge_of_tendsto (T.hasDerivAt_energy hF hA.1 hv).tendsto_slope_zero_right hcmp
  rw [T.coef_eq_spoke hF u hv] at hc
  have hΘ : 0 ≤ T.Θ u v := Finset.sum_nonneg fun c _ => T.ang_nonneg u c
  have hk : (1 : ℝ) ≤ T.nSpoke v := by exact_mod_cast hpos
  nlinarith [Real.pi_pos]

end ITri

end IdealPrime.Core
