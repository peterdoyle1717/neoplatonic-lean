import FixedSep.NetDiscs

set_option autoImplicit false

namespace FixedSep.LongCyl

noncomputable section

open FixedSep Net Complex Fin.NatCast Seam LatChart LatDev LatBand ConeChart DiscBound Deck Sweep
  NetDiscs
open scoped Real

variable {N : Net}

/-! ## T1, T2: a vertex far from the cones is thin or has an injective disc -/

theorem thin_or_injOn (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s) (hs : 4 ≤ s)
    {x₀ : Fin N.V} (h6 : N.deg x₀ = 6) {d : ℝ} (hd8 : 8 ≤ d)
    (hd : ∀ c : Fin N.V, N.deg c ≠ 6 →
      ENNReal.ofReal d ≤ edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 c)) (k₀ : ℕ) :
    Set.InjOn (latChart hP.1 (devLabel N x₀ k₀)) (Metric.ball 0 ((d - 5) / 3)) ∨
      (3 * s / 2 + 2 < d ∧ ∃ t : ℤ × ℤ, t ≠ 0 ∧ s ≤ ‖latZ t‖ ∧ ‖latZ t‖ < (2 * d - 4) / 3 ∧
        devLabel N x₀ k₀ t = x₀ ∧ devLabel N x₀ k₀ (t + ustep 0) = N.lv x₀ k₀) := by
  have hcone := hcone_of_le_dist hP hd le_rfl
  rcases le_or_gt d (3 * s / 2 + 2) with hds | hds
  · left
    exact injOn_latChart_of_flatSep hP hsep h6 hcone (by linarith) (by linarith) (by linarith) k₀
  · by_cases hinj : Set.InjOn (latChart hP.1 (devLabel N x₀ k₀)) (Metric.ball 0 ((d - 5) / 3))
    · exact Or.inl hinj
    · right
      have h := isTriSurface_of_isPrimeSixNet hP
      obtain ⟨t, ht0, htr, hc1, hc2⟩ := exists_close_of_not_injOn h h6 hcone (by linarith) hinj
      refine ⟨hds, t, ht0, ?_, by linarith, hc1, hc2⟩
      by_contra hlt
      have hlt' := not_le.1 hlt
      exact hshort_of_flatSep hP h6 hsep (r := s / 2 - 1) (by linarith) (by linarith)
        (fun v hv => hcone v (lt_of_lt_of_le hv (ENNReal.ofReal_le_ofReal (by linarith))))
        t ht0 (by linarith) ⟨hc1, hc2⟩

theorem le_of_closing (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s)
    {x₀ : Fin N.V} {k₀ : ℕ} (h6 : N.deg x₀ = 6) {d : ℝ}
    (hd : ∀ c : Fin N.V, N.deg c ≠ 6 →
      ENNReal.ofReal d ≤ edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 c))
    {t : ℤ × ℤ} (ht : t ≠ 0) (htd : ‖latZ t‖ + 1 ≤ d)
    (hmargin : (‖latZ t‖ / 2 + 1) ^ 2 + (‖latZ t‖ / (2 * √3) + 3) ^ 2 ≤ (d - 1) ^ 2)
    (hclose : devLabel N x₀ k₀ t = x₀ ∧ devLabel N x₀ k₀ (t + ustep 0) = N.lv x₀ k₀) :
    s ≤ ‖latZ t‖ := by
  by_contra hlt
  have hconeM := hconeM_of_flatSep hP hsep (le_refl s)
  exact not_closing hP h6 (hcone_of_le_dist hP hd le_rfl) hconeM (hretM_of_hconeM hP hconeM) ht
    (not_le.1 hlt) htd hmargin hclose

/-! ## The level step of a closing vector -/

/-- The largest change of the level `cH c` along a unit step. -/
def cStep (c : ℤ × ℤ) : ℤ := max (max |c.1| |c.2|) |c.1 + c.2|

theorem abs_cH_ustep_le (c : ℤ × ℤ) (k : Fin 6) : |cH c (ustep k)| ≤ cStep c := by
  have h1 : |c.1| ≤ cStep c := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : |c.2| ≤ cStep c := le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : |c.1 + c.2| ≤ cStep c := le_max_right _ _
  obtain ⟨a1, b1⟩ := abs_le.1 h1
  obtain ⟨a2, b2⟩ := abs_le.1 h2
  obtain ⟨a3, b3⟩ := abs_le.1 h3
  rw [abs_le]
  fin_cases k <;> simp [cH, ustep] <;> constructor <;> linarith

theorem exists_ustep_cH_eq (c : ℤ × ℤ) : ∃ i : Fin 6, cH c (ustep i) = cStep c := by
  unfold cStep
  rcases max_choice (max |c.1| |c.2|) |c.1 + c.2| with e | e <;> rw [e]
  · rcases max_choice |c.1| |c.2| with e' | e' <;> rw [e']
    · rcases abs_choice c.1 with e'' | e'' <;> rw [e'']
      · exact ⟨1, by simp [cH, ustep]⟩
      · exact ⟨4, by simp [cH, ustep]⟩
    · rcases abs_choice c.2 with e'' | e'' <;> rw [e'']
      · exact ⟨3, by simp [cH, ustep]⟩
      · exact ⟨0, by simp [cH, ustep]⟩
  · rcases abs_choice (c.1 + c.2) with e'' | e'' <;> rw [e'']
    · exact ⟨2, by simp [cH, ustep]⟩
    · exact ⟨5, by simp [cH, ustep]; ring⟩

theorem cStep_pos {c : ℤ × ℤ} (hc : c ≠ 0) : 0 < cStep c := by
  have h1 : |c.1| ≤ cStep c := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : |c.2| ≤ cStep c := le_trans (le_max_right _ _) (le_max_left _ _)
  by_contra hle
  have hle := not_lt.1 hle
  exact hc (Prod.ext (abs_nonpos_iff.1 (h1.trans hle)) (abs_nonpos_iff.1 (h2.trans hle)))

theorem sqrt3_mul_cStep_le {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) :
    √3 * (cStep c : ℝ) ≤ 2 * ‖latZ c‖ := by
  obtain ⟨i, hi⟩ := exists_ustep_cH_eq c
  have h1 := abs_bandY_le hc (latZ (ustep i))
  rw [bandY_latZ, hi, latZ_ustep, norm_ω_pow] at h1
  have h2 := (abs_le.1 h1).2
  rw [div_le_one (by positivity)] at h2
  exact h2

theorem cStep_secPt_le (j : Fin 6) (a b : ℕ) : cStep (secPt j a b) ≤ a + b := by
  obtain ⟨i, hi⟩ := exists_ustep_cH_eq (secPt j a b)
  have e : ustep i = stripCoord j (ustep (i - (j + 1))) := by
    show ustep i = rotZ (j + 1) (ustep (i - (j + 1)))
    rw [rotZ_ustep, sub_add_cancel]
  rw [← hi, e, cH_stripCoord]
  exact (lev_ustep a b _).2

theorem cStep_neg (c : ℤ × ℤ) : cStep (-c) = cStep c := by
  unfold cStep
  simp only [Prod.fst_neg, Prod.snd_neg, abs_neg]
  rw [← neg_add, abs_neg]

/-! ## The zigzag keeps between its ends, up to one level step -/

theorem smul_zz (j : Fin 6) (a b m : ℕ) :
    ((a : ℤ) + b) • zz j a b m =
      (m : ℤ) • secPt j a b + ((m * a % (a + b) : ℕ) : ℤ) • ustep (j + 1 + 1) := by
  have hq : m * a / (a + b) ≤ m := Nat.div_le_of_le_mul (by nlinarith)
  have hdm : ((a : ℤ) + b) * ((m * a / (a + b) : ℕ) : ℤ) + ((m * a % (a + b) : ℕ) : ℤ) =
      (m : ℤ) * a := by
    exact_mod_cast Nat.div_add_mod (m * a) (a + b)
  have e2 : ustep (j + 1 + 1) = ustep (j + 1) - ustep j := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact ustep_add_two j
  unfold zz secPt
  rw [e2, Nat.cast_sub hq]
  ext
  · simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_sub, smul_eq_mul]
    linear_combination ((ustep j).1 - (ustep (j + 1)).1) * hdm
  · simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_sub, smul_eq_mul]
    linear_combination ((ustep j).2 - (ustep (j + 1)).2) * hdm

theorem cH_zz_mem {c u : ℤ × ℤ} {j : Fin 6} {a b m : ℕ} (hab : 0 < a + b) (hm : m ≤ a + b)
    {lo hi : ℤ} (h0 : lo ≤ cH c u ∧ cH c u ≤ hi)
    (h1 : lo ≤ cH c (u + secPt j a b) ∧ cH c (u + secPt j a b) ≤ hi) :
    lo - cStep c ≤ cH c (u + zz j a b m) ∧ cH c (u + zz j a b m) ≤ hi + cStep c := by
  have e := congrArg (cH c) (smul_zz j a b m)
  rw [cH_add, cH_zsmul, cH_zsmul, cH_zsmul] at e
  rw [cH_add] at h1 ⊢
  have ht := abs_le.1 (abs_cH_ustep_le c (j + 1 + 1))
  have hr0 : (0 : ℤ) ≤ ((m * a % (a + b) : ℕ) : ℤ) := Nat.cast_nonneg _
  have hr1 : ((m * a % (a + b) : ℕ) : ℤ) < (a : ℤ) + b := by
    exact_mod_cast Nat.mod_lt _ hab
  have hm' : (m : ℤ) ≤ (a : ℤ) + b := by exact_mod_cast hm
  have hab' : (0 : ℤ) < (a : ℤ) + b := by exact_mod_cast hab
  have hA : 0 ≤ cStep c := le_trans (abs_nonneg _) (abs_cH_ustep_le c 0)
  have hm0 : (0 : ℤ) ≤ m := Nat.cast_nonneg _
  set x := cH c u
  set S := cH c (secPt j a b)
  set z := cH c (zz j a b m)
  set t := cH c (ustep (j + 1 + 1))
  set r := ((m * a % (a + b) : ℕ) : ℤ)
  set A := cStep c
  constructor
  · have key : ((a : ℤ) + b) * (lo - A) ≤ ((a : ℤ) + b) * (x + z) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hm') (sub_nonneg.2 h0.1),
        mul_nonneg hm0 (sub_nonneg.2 h1.1), mul_nonneg hr0 (by linarith : (0 : ℤ) ≤ t + A),
        mul_nonneg (by linarith : (0 : ℤ) ≤ (a : ℤ) + b - r) hA]
    exact le_of_mul_le_mul_left key hab'
  · have key : ((a : ℤ) + b) * (x + z) ≤ ((a : ℤ) + b) * (hi + A) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hm') (sub_nonneg.2 h0.2),
        mul_nonneg hm0 (sub_nonneg.2 h1.2), mul_nonneg hr0 (by linarith : (0 : ℤ) ≤ A - t),
        mul_nonneg (by linarith : (0 : ℤ) ≤ (a : ℤ) + b - r) hA]
    exact le_of_mul_le_mul_left key hab'

/-! ## The deck motion between two charts -/

theorem star_rot_eq₂ (h : N.IsTriSurface) {φ ψ : ℤ × ℤ → Fin N.V} {𝓡 𝓢 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) (hψ : IsLatChart N ψ 𝓢) {v v' : ℤ × ℤ} {k : Fin 6}
    (hv : v ∈ latInt 𝓡) (hv' : v' ∈ latInt 𝓢) (hd : N.deg (φ v) = 6)
    (e0 : ψ v' = φ v) {j : Fin 6} (ej : ψ (v' + ustep (j + k)) = φ (v + ustep j)) (i : Fin 6) :
    ψ (v' + ustep (i + k)) = φ (v + ustep i) := by
  obtain ⟨k₁, -, hk₁⟩ := exists_lv_eq h.1 hφ hv (h.2.1 _)
  obtain ⟨k₂, -, hk₂⟩ := exists_lv_eq h.1 hψ hv' (h.2.1 _)
  rw [e0] at hk₂
  have hL := h.2.1 (φ v)
  have a1 := hk₁ j.val
  have a2 := hk₂ (j + k).val
  rw [Fin.cast_val_eq_self] at a1 a2
  rw [← a1, ← a2, lv_eq_lv_iff h.1 hL, hd] at ej
  have b1 := hk₁ i.val
  have b2 := hk₂ (i + k).val
  rw [Fin.cast_val_eq_self] at b1 b2
  rw [← b1, ← b2, lv_eq_lv_iff h.1 hL, hd]
  rw [Fin.val_add] at ej ⊢
  omega

/-- **Propagation along a zigzag, between two charts.** -/
theorem deck_line (h : N.IsTriSurface) {φ ψ : ℤ × ℤ → Fin N.V} {𝓡 𝓢 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) (hψ : IsLatChart N ψ 𝓢) {u u' : ℤ × ℤ} {k : Fin 6}
    (e0 : ψ u' = φ u) (hstar : ∀ i, ψ (u' + ustep (i + k)) = φ (u + ustep i))
    {j : Fin 6} {a b : ℕ}
    (hgood : ∀ m < a + b, u + zz j a b m ∈ latInt 𝓡 ∧ N.deg (φ (u + zz j a b m)) = 6 ∧
      u' + zz (j + k) a b m ∈ latInt 𝓢) :
    ψ (u' + secPt (j + k) a b) = φ (u + secPt j a b) ∧
      ∃ i, ψ (u' + secPt (j + k) a b + ustep (i + k)) = φ (u + secPt j a b + ustep i) := by
  have key : ∀ m ≤ a + b,
      ψ (u' + rotZ k (zz j a b m)) = φ (u + zz j a b m) ∧
        ∃ i, ψ (u' + rotZ k (zz j a b m) + ustep (i + k)) = φ (u + zz j a b m + ustep i) := by
    intro m hm
    induction m with
    | zero =>
      rw [zz_zero, rotZ_zero_right, add_zero, add_zero]
      exact ⟨e0, 0, hstar 0⟩
    | succ m ih =>
      obtain ⟨e1, i, ei⟩ := ih (by omega)
      obtain ⟨hv, hd, hv'⟩ := hgood m (by omega)
      rw [← rotZ_zz] at hv'
      have hs := star_rot_eq₂ h hφ hψ hv hv' hd e1 ei
      have step : ∀ i₀ : Fin 6, zz j a b (m + 1) = zz j a b m + ustep i₀ →
          ψ (u' + rotZ k (zz j a b (m + 1))) = φ (u + zz j a b (m + 1)) ∧
            ∃ i, ψ (u' + rotZ k (zz j a b (m + 1)) + ustep (i + k)) =
              φ (u + zz j a b (m + 1) + ustep i) := by
        intro i₀ e
        rw [e, rotZ_add, rotZ_ustep, ← add_assoc, ← add_assoc]
        refine ⟨hs i₀, i₀ + 3, ?_⟩
        have e1' : u' + rotZ k (zz j a b m) + ustep (i₀ + k) + ustep (i₀ + 3 + k) =
            u' + rotZ k (zz j a b m) := by
          rw [add_right_comm i₀ 3 k, add_assoc _ (ustep (i₀ + k)), ustep_add_ustep_add_three,
            add_zero]
        have e2' : u + zz j a b m + ustep i₀ + ustep (i₀ + 3) = u + zz j a b m := by
          rw [add_assoc _ (ustep i₀), ustep_add_ustep_add_three, add_zero]
        rw [e1', e2']
        exact e1
      rcases zz_succ j a b m with e | e
      · exact step j e
      · exact step (j + 1) e
  obtain ⟨e1, i, ei⟩ := key (a + b) le_rfl
  rw [zz_end, rotZ_secPt] at e1 ei
  exact ⟨e1, i, ei⟩

/-- **The deck motion between two charts**, along a zigzag through good points. -/
theorem deck_eq₂ (h : N.IsTriSurface) {φ ψ : ℤ × ℤ → Fin N.V} {𝓡 𝓢 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) (hψ : IsLatChart N ψ 𝓢) {G G' : Set (ℤ × ℤ)}
    (hG : ∀ v ∈ G, v ∈ latInt 𝓡 ∧ N.deg (φ v) = 6) (hG' : ∀ v ∈ G', v ∈ latInt 𝓢)
    {u u' : ℤ × ℤ} {k : Fin 6}
    (e0 : ψ u' = φ u) (hstar : ∀ i, ψ (u' + ustep (i + k)) = φ (u + ustep i)) {w : ℤ × ℤ}
    (hzz : ∀ (j : Fin 6) (a b : ℕ), w - u = secPt j a b → ∀ m ≤ a + b,
      u + zz j a b m ∈ G ∧ u' + zz (j + k) a b m ∈ G') :
    ψ (u' + rotZ k (w - u)) = φ w ∧
      ∀ i, ψ (u' + rotZ k (w - u) + ustep (i + k)) = φ (w + ustep i) := by
  obtain ⟨j, a, b, hab⟩ := exists_secPt (w - u)
  have hg := hzz j a b hab
  obtain ⟨e1, i, ei⟩ := deck_line h hφ hψ e0 hstar (j := j) (a := a) (b := b)
    (fun m hm => ⟨(hG _ (hg m hm.le).1).1, (hG _ (hg m hm.le).1).2, hG' _ (hg m hm.le).2⟩)
  obtain ⟨hw, hw'⟩ := hg (a + b) le_rfl
  rw [zz_end] at hw hw'
  have ew : u + secPt j a b = w := by rw [← hab, add_sub_cancel]
  rw [ew] at e1 ei hw
  rw [hab, rotZ_secPt]
  exact ⟨e1, star_rot_eq₂ h hφ hψ (hG _ hw).1 (hG' _ hw') (hG _ hw).2 e1 ei⟩


/-! ## The cylinder -/

/-- The faces of the cylinder: lattice faces with corners at levels in `[L₀, L₁]` of `cH c`. -/
def cylFaces (c : ℤ × ℤ) (L₀ L₁ : ℤ) : Set LatFace :=
  {F | IsLatFace F ∧ ∀ i, L₀ ≤ cH c (corner F i) ∧ cH c (corner F i) ≤ L₁}

/-- **A cylinder of the net**: a lattice chart `σ` on the levels `[L₀, L₁]` of `cH c`, periodic
under `c`, of degree six strictly inside, with a cone point on each boundary level, `c` primitive
at level `0`, and level `0` two unit steps inside. -/
structure IsCyl (N : Net) (σ : ℤ × ℤ → Fin N.V) (c : ℤ × ℤ) (L₀ L₁ : ℤ) : Prop where
  ne : c ≠ 0
  chart : IsLatChart N σ (cylFaces c L₀ L₁)
  per : ∀ u, σ (u + c) = σ u
  deg : ∀ u, L₀ < cH c u → cH c u < L₁ → N.deg (σ u) = 6
  bot : ∃ w, cH c w = L₀ ∧ N.deg (σ w) ≠ 6
  top : ∃ w, cH c w = L₁ ∧ N.deg (σ w) ≠ 6
  prim : ∀ t, cH c t = 0 → σ t = σ 0 → σ (t + ustep 0) = σ (ustep 0) → ∃ n : ℤ, t = n • c
  zero : L₀ + 2 * cStep c ≤ 0 ∧ 2 * cStep c ≤ L₁

theorem cH_neg_left (c v : ℤ × ℤ) : cH (-c) v = -cH c v := by
  simp only [cH, Prod.fst_neg, Prod.snd_neg]
  ring

theorem latZ_neg (c : ℤ × ℤ) : latZ (-c) = -latZ c := by
  rw [show -c = (-1 : ℤ) • c by simp, latZ_zsmul]
  push_cast
  ring

theorem bandY_neg (c : ℤ × ℤ) (w : ℂ) : bandY (-c) w = -bandY c w := by
  simp only [bandY, latZ_neg, Complex.neg_re, Complex.neg_im, norm_neg]
  ring

theorem bandFaces_neg (c : ℤ × ℤ) (Y : ℝ) : bandFaces (-c) Y = bandFaces c Y := by
  ext F
  simp only [bandFaces, Set.mem_setOf_eq, bandY_neg, abs_neg]

theorem rotZ_rotZ (k k' : Fin 6) (v : ℤ × ℤ) : rotZ k (rotZ k' v) = rotZ (k' + k) v := by
  show rotZ k (v.1 • ustep k' + v.2 • ustep (k' + 1)) = _
  rw [rotZ_add, rotZ_zsmul, rotZ_zsmul, rotZ_ustep, rotZ_ustep, add_right_comm k' 1 k]
  rfl

/-- The inverse of `stripCoord j`. -/
def stripInv (j : Fin 6) (v : ℤ × ℤ) : ℤ × ℤ := rotZ (-(j + 1)) v

theorem stripCoord_stripInv (j : Fin 6) (v : ℤ × ℤ) : stripCoord j (stripInv j v) = v := by
  show rotZ (j + 1) (rotZ (-(j + 1)) v) = v
  rw [rotZ_rotZ, neg_add_cancel, rotZ_zero_left]

theorem stripInv_stripCoord (j : Fin 6) (P : ℤ × ℤ) : stripInv j (stripCoord j P) = P := by
  show rotZ (-(j + 1)) (rotZ (j + 1) P) = P
  rw [rotZ_rotZ, add_neg_cancel, rotZ_zero_left]

theorem stripInv_add (j : Fin 6) (v w : ℤ × ℤ) :
    stripInv j (v + w) = stripInv j v + stripInv j w :=
  rotZ_add _ _ _

theorem stripInv_zsmul (j : Fin 6) (n : ℤ) (v : ℤ × ℤ) : stripInv j (n • v) = n • stripInv j v :=
  rotZ_zsmul _ _ _

theorem stripInv_ustep (j k : Fin 6) : stripInv j (ustep k) = ustep (k - (j + 1)) := by
  rw [stripInv, rotZ_ustep, sub_eq_add_neg]

theorem lev_stripInv (j : Fin 6) (a b : ℕ) (v : ℤ × ℤ) :
    lev a b (stripInv j v) = cH (secPt j a b) v := by
  rw [← cH_stripCoord, stripCoord_stripInv]

theorem stripInv_secPt (j : Fin 6) (a b : ℕ) :
    stripInv j (secPt j a b) = ((a : ℤ) + b, -(a : ℤ)) := by
  rw [← stripCoord_per, stripInv_stripCoord]

theorem secPt_add_three (j : Fin 6) (a b : ℕ) : secPt (j + 3) a b = -secPt j a b := by
  unfold secPt
  rw [ustep_add_three, add_right_comm j 3 1, ustep_add_three, smul_neg, smul_neg, neg_add]

theorem upArc_of_secArc {φ : ℤ × ℤ → Fin N.V} {p r : ℤ} (h : SecArc N φ (p, r) 0) :
    UpArc N φ p r := by
  have e1 : ((p, r) : ℤ × ℤ) + ustep 0 = (p + 1, r) := by simp [ustep]
  have e2 : ((p, r) : ℤ × ℤ) + ustep (0 + 1) = (p, r + 1) := by simp [ustep]
  unfold SecArc at h
  rw [e1, e2] at h
  exact h

theorem downArc_of_secArc {φ : ℤ × ℤ → Fin N.V} {p r : ℤ} (h : SecArc N φ (p + 1, r) 1) :
    DownArc N φ p r := by
  have e1 : ((p + 1, r) : ℤ × ℤ) + ustep 1 = (p + 1, r + 1) := by simp [ustep]
  have e2 : ((p + 1, r) : ℤ × ℤ) + ustep (1 + 1) = (p, r + 1) := by simp [ustep]
  unfold SecArc at h
  rw [e1, e2] at h
  exact h

/-- The sweep keeps the base labels below the level `Yh`. -/
theorem stripLabel_eq_of_lt (hN : N.ClosedOriented) {β : ℤ × ℤ → Fin N.V} {a b : ℕ} {Yh : ℤ}
    (ha : 1 ≤ a) (hYh : (a : ℤ) + b ≤ Yh) (hB : SweepBase N β a b Yh) :
    ∀ P : ℤ × ℤ, lev a b P < Yh → stripLabel N β a b P = β P := by
  suffices H : ∀ n : ℕ, ∀ P : ℤ × ℤ, (lev a b P).toNat = n → lev a b P < Yh →
      stripLabel N β a b P = β P from fun P hP => H _ P rfl hP
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro ⟨x, y⟩ hn hP
    rcases le_or_gt (lev a b (x, y)) 0 with h0 | h0
    · exact stripLabel_of_le h0
    · rw [stripLabel_of_pos ha h0]
      show N.linkNext (stripLabel N β a b (x - 1, y)) (stripLabel N β a b (x, y - 1)) = β (x, y)
      have e1 : lev a b (x - 1, y) = lev a b (x, y) - a := lev_left a b (x, y)
      have e2 : lev a b (x, y - 1) = lev a b (x, y) - (a + b) := lev_down a b (x, y)
      have e3 : lev a b (x - 1, y - 1) = lev a b (x, y) - 2 * a - b := by
        simp only [lev]
        ring
      have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
      have hb' : (0 : ℤ) ≤ b := Nat.cast_nonneg b
      rw [ih _ (by omega) (x - 1, y) rfl (by omega), ih _ (by omega) (x, y - 1) rfl (by omega)]
      have hr : Rule N β x y :=
        rule_of_downArc hN (hB.down (x - 1) (y - 1) (by omega) (by omega))
      exact hr.symm

/-- The labels of a sweep, in lattice coordinates. -/
def sweepLab (N : Net) (ψ : ℤ × ℤ → Fin N.V) (j : Fin 6) (a b : ℕ) (v : ℤ × ℤ) : Fin N.V :=
  stripLabel N (fun P => ψ (stripCoord j P)) a b (stripInv j v)

/-- **One sweep** from a periodic band chart: the labels continue the band up to the first cone
level `L ≥ Yh`, as a chart on the levels `(-Yh + a, L]`, of degree six on `[-Yh, L)`, periodic. -/
theorem sweep_props (hP : N.IsPrimeSixNet) {j : Fin 6} {a b : ℕ} (ha : 1 ≤ a) {Yh : ℤ}
    (hYh : Yh = (a : ℤ) * b + 3 * a + 3 * b) (hn : 0 < ‖latZ (secPt j a b)‖)
    {ψ : ℤ × ℤ → Fin N.V} (hper : ∀ u, ψ (u + secPt j a b) = ψ u)
    (hψ : IsLatChart N ψ (bandFaces (secPt j a b) (√3 * Yh / (2 * ‖latZ (secPt j a b)‖))))
    (hdeg : ∀ u, |bandY (secPt j a b) (latZ u)| ≤ √3 * Yh / (2 * ‖latZ (secPt j a b)‖) →
      N.deg (ψ u) = 6) :
    ∃ L : ℤ, Yh ≤ L ∧
      (∀ v, cH (secPt j a b) v < Yh → sweepLab N ψ j a b v = ψ v) ∧
      (∀ (X : ℤ × ℤ) (k : Fin 6),
        -Yh + a < cH (secPt j a b) X → cH (secPt j a b) X ≤ L →
        -Yh + a < cH (secPt j a b) (X + ustep k) → cH (secPt j a b) (X + ustep k) ≤ L →
        -Yh + a < cH (secPt j a b) (X + ustep (k + 1)) →
        cH (secPt j a b) (X + ustep (k + 1)) ≤ L → SecArc N (sweepLab N ψ j a b) X k) ∧
      (∀ v, -Yh ≤ cH (secPt j a b) v → cH (secPt j a b) v < L →
        N.deg (sweepLab N ψ j a b v) = 6) ∧
      (∃ w, cH (secPt j a b) w = L ∧ N.deg (sweepLab N ψ j a b w) ≠ 6) ∧
      (∀ v (n : ℤ), sweepLab N ψ j a b (v + n • secPt j a b) = sweepLab N ψ j a b v) := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hB := base_band (Yh := Yh) h.1 hn hper hψ hdeg
  have hYh' : (a : ℤ) * b + 3 * a + 3 * b ≤ Yh := hYh.ge
  obtain ⟨w₁, hw₁, hw₁d, hmin₁⟩ := exists_first_cone hP ha hYh' hB
  have hab0 : (0 : ℤ) ≤ (a : ℤ) * b := by positivity
  have hab : (a : ℤ) + b ≤ Yh := by omega
  have heq := stripLabel_eq_of_lt h.1 ha hab hB
  have hL : Yh ≤ lev a b w₁ := by
    by_contra hlt
    have hlt := not_le.1 hlt
    apply hw₁d
    rw [heq w₁ hlt]
    exact hB.deg w₁ (by omega) hlt.le
  refine ⟨lev a b w₁, hL, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    unfold sweepLab
    rw [heq _ (by rw [lev_stripInv]; exact hv)]
    show ψ (stripCoord j (stripInv j v)) = ψ v
    rw [stripCoord_stripInv]
  · intro X k h0 h0' h1 h1' h2 h2'
    have l0 : lev a b (stripInv j X) = cH (secPt j a b) X := lev_stripInv j a b X
    have l1 : lev a b (stripInv j X) + lev a b (ustep (k - (j + 1))) =
        cH (secPt j a b) (X + ustep k) := by
      rw [← lev_add, ← stripInv_ustep, ← stripInv_add, lev_stripInv]
    have l2 : lev a b (stripInv j X) + lev a b (ustep (k - (j + 1) + 1)) =
        cH (secPt j a b) (X + ustep (k + 1)) := by
      rw [← lev_add, sub_add_eq_add_sub, ← stripInv_ustep, ← stripInv_add, lev_stripInv]
    have s := secArc_stripLabel h ha hYh' hB hmin₁ (X := stripInv j X) (k := k - (j + 1))
      ⟨by rw [l0]; exact h0, by rw [l0]; exact h0'⟩ ⟨by rw [l1]; exact h1, by rw [l1]; exact h1'⟩
      ⟨by rw [l2]; exact h2, by rw [l2]; exact h2'⟩
    unfold SecArc at s ⊢
    unfold sweepLab
    rw [stripInv_add, stripInv_add, stripInv_ustep, stripInv_ustep, ← sub_add_eq_add_sub]
    exact s
  · intro v hv0 hv1
    unfold sweepLab
    rcases le_or_gt (lev a b (stripInv j v)) 0 with h0 | h0
    · rw [stripLabel_of_le h0]
      exact hB.deg _ (by rw [lev_stripInv]; exact hv0) (by omega)
    · exact hmin₁ _ h0 (by rw [lev_stripInv]; exact hv1)
  · refine ⟨stripCoord j w₁, cH_stripCoord j a b w₁, ?_⟩
    unfold sweepLab
    rw [stripInv_stripCoord]
    exact hw₁d
  · intro v n
    unfold sweepLab
    rw [stripInv_add, stripInv_zsmul, stripInv_secPt]
    exact stripLabel_add_zsmul ha hB.per _ n

/-- A shortest nonzero vector with a given property. -/
theorem exists_min_closing {p : ℤ × ℤ → Prop} (hex : ∃ t, t ≠ 0 ∧ p t) :
    ∃ c, c ≠ 0 ∧ p c ∧ ∀ t, t ≠ 0 → p t → ‖latZ c‖ ≤ ‖latZ t‖ := by
  classical
  let q : ℤ × ℤ → ℕ := fun t => (t.1 ^ 2 + t.1 * t.2 + t.2 ^ 2).toNat
  have hq : ∀ t : ℤ × ℤ, ‖latZ t‖ ^ 2 = (q t : ℝ) := by
    intro t
    have h0 : 0 ≤ t.1 ^ 2 + t.1 * t.2 + t.2 ^ 2 := by
      nlinarith [sq_nonneg (t.1 + t.2), sq_nonneg t.1, sq_nonneg t.2]
    have e : ((q t : ℕ) : ℤ) = t.1 ^ 2 + t.1 * t.2 + t.2 ^ 2 := Int.toNat_of_nonneg h0
    have e' : ((q t : ℕ) : ℝ) = ((t.1 ^ 2 + t.1 * t.2 + t.2 ^ 2 : ℤ) : ℝ) := by
      rw [← e]
      norm_cast
    rw [e', latZ, norm_latPt_sq]
    push_cast
    ring
  have hex' : ∃ n, ∃ t, t ≠ 0 ∧ p t ∧ q t = n := by
    obtain ⟨t, ht, hp⟩ := hex
    exact ⟨_, t, ht, hp, rfl⟩
  obtain ⟨c, hc, hpc, hqc⟩ := Nat.find_spec hex'
  refine ⟨c, hc, hpc, fun t ht hpt => ?_⟩
  have hle : Nat.find hex' ≤ q t := Nat.find_min' hex' ⟨t, ht, hpt, rfl⟩
  have h1 : ‖latZ c‖ ^ 2 ≤ ‖latZ t‖ ^ 2 := by
    rw [hq, hq, hqc]
    exact_mod_cast hle
  exact le_of_sq_le_sq h1 (norm_nonneg _)

/-- The two sweeps glued: below level `0` the down sweep, from level `0` the up sweep. -/
def cylLab (N : Net) (ψ : ℤ × ℤ → Fin N.V) (j : Fin 6) (a b : ℕ) (v : ℤ × ℤ) : Fin N.V :=
  if 0 ≤ cH (secPt j a b) v then sweepLab N ψ j a b v else sweepLab N ψ (j + 3) a b v

/-- **T3: the cylinder through a thin vertex.** A shortest closing vector `c` of the development
at `x₀`, with the margin of `not_closing` on the cone-free disc of radius `R`, is the period of a
cylinder whose labels at level `0` are those of the band, `σ 0 = x₀`. -/
theorem exists_cyl (hP : N.IsPrimeSixNet) {x₀ : Fin N.V} {k₀ : ℕ} (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    {c : ℤ × ℤ} (hc : c ≠ 0) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hmargin : (‖latZ c‖ / 2 + 1) ^ 2 + (‖latZ c‖ / (2 * √3) + 3) ^ 2 ≤ (R - 1) ^ 2)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀)
    (hmin : ∀ t : ℤ × ℤ, ‖latZ t‖ < ‖latZ c‖ → devLabel N x₀ k₀ t = x₀ →
      devLabel N x₀ k₀ (t + ustep 0) = N.lv x₀ k₀ → t = 0) :
    ∃ (σ : ℤ × ℤ → Fin N.V) (L₀ L₁ : ℤ), IsCyl N σ c L₀ L₁ ∧ σ 0 = x₀ := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hn : 0 < ‖latZ c‖ := norm_latZ_pos hc
  obtain ⟨j, a, b, ha, rfl⟩ := exists_secPt_pos hc
  set Yh : ℤ := (a : ℤ) * b + 3 * a + 3 * b with hYh
  have hab0 : (0 : ℤ) ≤ (a : ℤ) * b := by positivity
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℤ) ≤ b := Nat.cast_nonneg b
  have hYh3 : 3 * (a : ℤ) + 3 * b ≤ Yh := by omega
  have hA := cStep_secPt_le j a b
  have hApos := cStep_pos hc
  -- the band
  have hn2 : ‖latZ (secPt j a b)‖ ^ 2 = (a : ℝ) ^ 2 + a * b + b ^ 2 := by
    rw [norm_latZ_secPt, norm_latPt_sq]
    push_cast
    ring
  have hY₀ := bandY_margin hn hn2
  have hYhR : ((Yh : ℤ) : ℝ) = (a : ℝ) * b + 3 * a + 3 * b := by
    rw [hYh]
    push_cast
    ring
  have hY₀nn : 0 ≤ √3 * (Yh : ℝ) / (2 * ‖latZ (secPt j a b)‖) := by
    rw [hYhR]
    positivity
  rw [← hYhR] at hY₀
  have hband : (‖latZ (secPt j a b)‖ / 2 + 1) ^ 2 +
      (√3 * (Yh : ℝ) / (2 * ‖latZ (secPt j a b)‖)) ^ 2 ≤ (R - 1) ^ 2 := by
    have := pow_le_pow_left₀ hY₀nn hY₀ 2
    linarith
  have hband1 : (‖latZ (secPt j a b)‖ / 2 + 1) ^ 2 + 1 ^ 2 ≤ (R - 1) ^ 2 := by
    have : (1 : ℝ) ^ 2 ≤ (‖latZ (secPt j a b)‖ / (2 * √3) + 3) ^ 2 := by
      have : 0 ≤ ‖latZ (secPt j a b)‖ / (2 * √3) := by positivity
      nlinarith
    linarith
  have hR2 : ‖latZ (secPt j a b)‖ / 2 + 2 ≤ R := by
    have h1 : (‖latZ (secPt j a b)‖ / 2 + 1) ^ 2 ≤ (R - 1) ^ 2 := by
      nlinarith [sq_nonneg (‖latZ (secPt j a b)‖ / (2 * √3) + 3)]
    have := le_of_sq_le_sq h1 (by linarith [norm_nonneg (latZ (secPt j a b))])
    linarith
  set ψ := bandLabel N x₀ k₀ (secPt j a b) with hψdef
  have hψ := isLatChart_band h h6 hcone hn hcR hclose hband (k₀ := k₀)
  have hψdeg : ∀ u, |bandY (secPt j a b) (latZ u)| ≤
      √3 * (Yh : ℝ) / (2 * ‖latZ (secPt j a b)‖) → N.deg (ψ u) = 6 :=
    fun u hu => deg_bandLabel h h6 hcone hn hcR hband hu
  have hper : ∀ u, ψ (u + secPt j a b) = ψ u := bandLabel_add hn
  -- the two sweeps
  obtain ⟨L₁, hL₁, hup_eq, hup_sec, hup_deg, hup_top, hup_per⟩ :=
    sweep_props hP ha hYh hn hper hψ hψdeg
  have hcm : ∀ v, cH (secPt (j + 3) a b) v = -cH (secPt j a b) v := fun v => by
    rw [secPt_add_three, cH_neg_left]
  have hn3 : 0 < ‖latZ (secPt (j + 3) a b)‖ := by
    rw [secPt_add_three, latZ_neg, norm_neg]
    exact hn
  have hper3 : ∀ u, ψ (u + secPt (j + 3) a b) = ψ u := by
    intro u
    rw [secPt_add_three]
    have := hper (u + -secPt j a b)
    rw [neg_add_cancel_right] at this
    exact this.symm
  have hψ3 : IsLatChart N ψ (bandFaces (secPt (j + 3) a b)
      (√3 * Yh / (2 * ‖latZ (secPt (j + 3) a b)‖))) := by
    rw [secPt_add_three, bandFaces_neg, latZ_neg, norm_neg]
    exact hψ
  have hdeg3 : ∀ u, |bandY (secPt (j + 3) a b) (latZ u)| ≤
      √3 * Yh / (2 * ‖latZ (secPt (j + 3) a b)‖) → N.deg (ψ u) = 6 := by
    intro u hu
    rw [secPt_add_three, bandY_neg, abs_neg, latZ_neg, norm_neg] at hu
    exact hψdeg u hu
  obtain ⟨L₀', hL₀', hdn_eq, hdn_sec, hdn_deg, hdn_bot, hdn_per⟩ :=
    sweep_props hP ha hYh hn3 hper3 hψ3 hdeg3
  -- the glued labels
  set σ := cylLab N ψ j a b with hσdef
  have hσup : ∀ v, -Yh < cH (secPt j a b) v → σ v = sweepLab N ψ j a b v := by
    intro v hv
    simp only [hσdef, cylLab]
    split_ifs with h0
    · rfl
    · rw [hdn_eq v (by rw [hcm]; omega), hup_eq v (by omega)]
  have hσdn : ∀ v, cH (secPt j a b) v < Yh → σ v = sweepLab N ψ (j + 3) a b v := by
    intro v hv
    simp only [hσdef, cylLab]
    split_ifs with h0
    · rw [hdn_eq v (by rw [hcm]; omega), hup_eq v hv]
    · rfl
  -- the chart
  have hsec : ∀ (X : ℤ × ℤ) (k : Fin 6),
      -L₀' ≤ cH (secPt j a b) X → cH (secPt j a b) X ≤ L₁ →
      -L₀' ≤ cH (secPt j a b) (X + ustep k) → cH (secPt j a b) (X + ustep k) ≤ L₁ →
      -L₀' ≤ cH (secPt j a b) (X + ustep (k + 1)) → cH (secPt j a b) (X + ustep (k + 1)) ≤ L₁ →
      SecArc N σ X k := by
    intro X k h0 h0' h1 h1' h2 h2'
    have e1 := cH_add (secPt j a b) X (ustep k)
    have e2 := cH_add (secPt j a b) X (ustep (k + 1))
    have t1 := abs_le.1 (abs_cH_ustep_le (secPt j a b) k)
    have t2 := abs_le.1 (abs_cH_ustep_le (secPt j a b) (k + 1))
    have t3 := abs_le.1 (abs_cH_ustep_le (secPt j a b) (k + 1 + 1))
    have e3 : cH (secPt j a b) (ustep (k + 1 + 1)) =
        cH (secPt j a b) (ustep (k + 1)) - cH (secPt j a b) (ustep k) := by
      rw [← cH_sub, ← ustep_add_two k, add_sub_cancel_left]
    by_cases hup : -Yh + a < cH (secPt j a b) X ∧ -Yh + a < cH (secPt j a b) (X + ustep k) ∧
        -Yh + a < cH (secPt j a b) (X + ustep (k + 1))
    · obtain ⟨u0, u1, u2⟩ := hup
      have s := hup_sec X k u0 h0' u1 h1' u2 h2'
      unfold SecArc at s ⊢
      rw [hσup X (by omega), hσup _ (by omega), hσup _ (by omega)]
      exact s
    · simp only [not_and_or, not_lt] at hup
      have hlo : cH (secPt j a b) X < Yh - a ∧ cH (secPt j a b) (X + ustep k) < Yh - a ∧
          cH (secPt j a b) (X + ustep (k + 1)) < Yh - a := by
        rcases hup with hh | hh | hh <;> omega
      obtain ⟨l0, l1, l2⟩ := hlo
      have s := hdn_sec X k (by rw [hcm]; omega) (by rw [hcm]; omega) (by rw [hcm]; omega)
        (by rw [hcm]; omega) (by rw [hcm]; omega) (by rw [hcm]; omega)
      unfold SecArc at s ⊢
      rw [hσdn X (by omega), hσdn _ (by omega), hσdn _ (by omega)]
      exact s
  have hchart : IsLatChart N σ (cylFaces (secPt j a b) (-L₀') L₁) := by
    rintro F ⟨hF, hlev⟩
    refine ⟨hF, ?_⟩
    obtain ⟨p, r, rfl | rfl⟩ := hF
    · have c0 := hlev 0
      have c1 := hlev 1
      have c2 := hlev 2
      simp only [corner_zero, corner_one, corner_two, upFace] at c0 c1 c2
      have e1 : ((p, r) : ℤ × ℤ) + ustep 0 = (p + 1, r) := by simp [ustep]
      have e2 : ((p, r) : ℤ × ℤ) + ustep (0 + 1) = (p, r + 1) := by simp [ustep]
      exact upArc_of_secArc (hsec (p, r) 0 c0.1 c0.2 (by rw [e1]; exact c1.1)
        (by rw [e1]; exact c1.2) (by rw [e2]; exact c2.1) (by rw [e2]; exact c2.2))
    · have c0 := hlev 0
      have c1 := hlev 1
      have c2 := hlev 2
      simp only [corner_zero, corner_one, corner_two, downFace] at c0 c1 c2
      have e1 : ((p + 1, r) : ℤ × ℤ) + ustep 1 = (p + 1, r + 1) := by simp [ustep]
      have e2 : ((p + 1, r) : ℤ × ℤ) + ustep (1 + 1) = (p, r + 1) := by simp [ustep]
      exact downArc_of_secArc (hsec (p + 1, r) 1 c0.1 c0.2 (by rw [e1]; exact c1.1)
        (by rw [e1]; exact c1.2) (by rw [e2]; exact c2.1) (by rw [e2]; exact c2.2))
  -- the labels at level `0` are the band's
  have hσψ : ∀ v, |cH (secPt j a b) v| < Yh → σ v = ψ v := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := abs_lt.1 hv
    rw [hσup v hv1, hup_eq v hv2]
  have hψ0 : ψ 0 = x₀ := by
    have e := bandLabel_eq h h6 hcone hn hcR hclose hband1 (k₀ := k₀) (u := 0) (n := 0)
      (by rw [latZ_zero, bandY]; simp) (by rw [zero_smul, sub_zero, latZ_zero, norm_zero]; linarith)
    rw [hψdef, e, zero_smul, sub_zero, devLabel_zero]
  refine ⟨σ, -L₀', L₁, ⟨hc, hchart, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- periodicity
    intro u
    have e : cH (secPt j a b) (u + secPt j a b) = cH (secPt j a b) u := by
      rw [cH_add, cH_self, add_zero]
    by_cases h0 : 0 ≤ cH (secPt j a b) u
    · rw [hσup _ (by omega), hσup _ (by omega)]
      have := hup_per u 1
      rwa [one_smul] at this
    · rw [hσdn _ (by omega), hσdn _ (by omega)]
      have := hdn_per u (-1)
      rwa [secPt_add_three, neg_smul, one_smul, neg_neg] at this
  · -- degree six inside
    intro u h0 h1
    by_cases hu : 0 ≤ cH (secPt j a b) u
    · rw [hσup _ (by omega)]
      exact hup_deg u (by omega) h1
    · rw [hσdn _ (by omega)]
      exact hdn_deg u (by rw [hcm]; omega) (by rw [hcm]; omega)
  · -- the bottom cone point
    obtain ⟨w, hw, hwd⟩ := hdn_bot
    rw [hcm] at hw
    refine ⟨w, by omega, ?_⟩
    rw [hσdn _ (by omega)]
    exact hwd
  · -- the top cone point
    obtain ⟨w, hw, hwd⟩ := hup_top
    refine ⟨w, hw, ?_⟩
    rw [hσup _ (by omega)]
    exact hwd
  · -- primitivity
    intro t ht e1 e2
    have t0 := abs_le.1 (abs_cH_ustep_le (secPt j a b) 0)
    have q1 : σ t = ψ t := hσψ t (by rw [ht]; simp; omega)
    have q2 : σ 0 = ψ 0 := hσψ 0 (by simp [cH]; omega)
    have q3 : σ (t + ustep 0) = ψ (t + ustep 0) :=
      hσψ _ (by rw [cH_add, ht, zero_add, abs_lt]; constructor <;> omega)
    have q4 : σ (ustep 0) = ψ (ustep 0) := hσψ _ (by rw [abs_lt]; constructor <;> omega)
    rw [q1, q2] at e1
    rw [q3, q4] at e2
    set m := bandShift (secPt j a b) t with hm
    have hY0 : bandY (secPt j a b) (latZ t) = 0 := by
      rw [bandY_latZ, ht]
      simp
    have hX := abs_bandX_rep_le hn t
    have hnorm : ‖latZ (t - m • secPt j a b)‖ ≤ ‖latZ (secPt j a b)‖ / 2 := by
      have e := sq_norm_eq_band hn (latZ (t - m • secPt j a b))
      rw [bandY_latZ_sub_zsmul, hY0] at e
      have h1 := sq_le_sq' (abs_le.1 hX).1 (abs_le.1 hX).2
      have h2 : ‖latZ (t - m • secPt j a b)‖ ^ 2 ≤ (‖latZ (secPt j a b)‖ / 2) ^ 2 := by
        rw [e]
        linarith
      exact le_of_sq_le_sq h2 (by positivity)
    have hu1 : ‖latZ (ustep 0)‖ = 1 := by rw [latZ_ustep, norm_ω_pow]
    have b1 : ψ t = devLabel N x₀ k₀ (t - m • secPt j a b) :=
      bandLabel_eq h h6 hcone hn hcR hclose hband1 (by rw [hY0, abs_zero]; norm_num)
        (by linarith)
    have hbu : |bandY (secPt j a b) (latZ (t + ustep 0))| ≤ 1 := by
      rw [latZ_add, bandY_add, hY0, zero_add, ← hu1]
      exact abs_bandY_le hn _
    have e3 : t + ustep 0 - m • secPt j a b = t - m • secPt j a b + ustep 0 := by abel
    have b3 : ψ (t + ustep 0) = devLabel N x₀ k₀ (t + ustep 0 - m • secPt j a b) := by
      refine bandLabel_eq h h6 hcone hn hcR hclose hband1 hbu ?_
      rw [e3, latZ_add]
      have := norm_add_le (latZ (t - m • secPt j a b)) (latZ (ustep 0))
      linarith
    have b4 : ψ (ustep 0) = N.lv x₀ k₀ := by
      have hb : |bandY (secPt j a b) (latZ (ustep 0))| ≤ 1 := by
        rw [← hu1]
        exact abs_bandY_le hn _
      rw [hψdef, bandLabel_eq h h6 hcone hn hcR hclose hband1 hb (n := 0)
        (by rw [zero_smul, sub_zero, hu1]; linarith [norm_nonneg (latZ (secPt j a b))]),
        zero_smul, sub_zero, devLabel_ustep_zero]
    rw [b1, hψ0] at e1
    rw [b3, b4, e3] at e2
    have ht0 := hmin _ (by linarith) e1 e2
    exact ⟨m, sub_eq_zero.1 ht0⟩
  · -- level `0` is two unit steps inside
    constructor <;> omega
  · rw [hσψ 0 (by simp [cH]; omega), hψ0]

/-! ## T4: the deep part of a cylinder is embedded modulo `c` -/

/-- The lattice points at least `r` level steps `cStep c` inside the levels `[L₀, L₁]`. -/
def cylIn (c : ℤ × ℤ) (L₀ L₁ r : ℤ) (v : ℤ × ℤ) : Prop :=
  L₀ + r * cStep c ≤ cH c v ∧ cH c v ≤ L₁ - r * cStep c

theorem cStep_nonneg (c : ℤ × ℤ) : 0 ≤ cStep c := le_trans (abs_nonneg _) (abs_cH_ustep_le c 0)

theorem cylIn_mono {c : ℤ × ℤ} {L₀ L₁ r r' : ℤ} (hr : r' ≤ r) {v : ℤ × ℤ}
    (hv : cylIn c L₀ L₁ r v) : cylIn c L₀ L₁ r' v := by
  have := mul_le_mul_of_nonneg_right hr (cStep_nonneg c)
  obtain ⟨h1, h2⟩ := hv
  constructor <;> linarith

theorem cylIn_flip {c : ℤ × ℤ} {L₀ L₁ r : ℤ} {v : ℤ × ℤ} (hv : cylIn c L₀ L₁ r v) :
    cylIn (-c) (-L₁) (-L₀) r v := by
  unfold cylIn at hv ⊢
  rw [cStep_neg, cH_neg_left]
  constructor <;> linarith [hv.1, hv.2]

theorem mem_latInt_cylFaces {c : ℤ × ℤ} {L₀ L₁ : ℤ} {v : ℤ × ℤ} (hv : cylIn c L₀ L₁ 1 v) :
    v ∈ latInt (cylFaces c L₀ L₁) := by
  intro k
  refine ⟨isLatFace_sector v k, ?_⟩
  apply (forall_corner_sector (p := fun w => L₀ ≤ cH c w ∧ cH c w ≤ L₁) v k).2
  obtain ⟨h1, h2⟩ := hv
  have hA := cStep_nonneg c
  obtain ⟨t1, t1'⟩ := abs_le.1 (abs_cH_ustep_le c k)
  obtain ⟨t2, t2'⟩ := abs_le.1 (abs_cH_ustep_le c (k + 1))
  have e1 := cH_add c v (ustep k)
  have e2 := cH_add c v (ustep (k + 1))
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem IsCyl.deg_in {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ} (hC : IsCyl N σ c L₀ L₁)
    {v : ℤ × ℤ} (hv : cylIn c L₀ L₁ 1 v) : N.deg (σ v) = 6 := by
  have hA := cStep_pos hC.ne
  exact hC.deg v (by linarith [hv.1]) (by linarith [hv.2])

theorem IsCyl.per_zsmul {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ} (hC : IsCyl N σ c L₀ L₁)
    (u : ℤ × ℤ) (n : ℤ) : σ (u + n • c) = σ u :=
  (Function.Periodic.zsmul hC.per n) u

/-- The cylinder read from the other end. -/
theorem IsCyl.flip {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ} (hC : IsCyl N σ c L₀ L₁) :
    IsCyl N σ (-c) (-L₁) (-L₀) := by
  have e : cylFaces (-c) (-L₁) (-L₀) = cylFaces c L₀ L₁ := by
    ext F
    simp only [cylFaces, Set.mem_setOf_eq, cH_neg_left]
    constructor
    · rintro ⟨hF, hi⟩
      exact ⟨hF, fun i => ⟨by linarith [(hi i).2], by linarith [(hi i).1]⟩⟩
    · rintro ⟨hF, hi⟩
      exact ⟨hF, fun i => ⟨by linarith [(hi i).2], by linarith [(hi i).1]⟩⟩
  refine ⟨neg_ne_zero.2 hC.ne, by rw [e]; exact hC.chart, fun u => ?_, fun u h0 h1 => ?_, ?_, ?_,
    ?_, ?_⟩
  · have := hC.per (u + -c)
    rw [neg_add_cancel_right] at this
    exact this.symm
  · rw [cH_neg_left] at h0 h1
    exact hC.deg u (by linarith) (by linarith)
  · obtain ⟨w, hw, hwd⟩ := hC.top
    exact ⟨w, by rw [cH_neg_left, hw], hwd⟩
  · obtain ⟨w, hw, hwd⟩ := hC.bot
    exact ⟨w, by rw [cH_neg_left, hw], hwd⟩
  · intro t ht e1 e2
    rw [cH_neg_left, neg_eq_zero] at ht
    obtain ⟨n, hn⟩ := hC.prim t ht e1 e2
    exact ⟨-n, by rw [hn, neg_smul, smul_neg, neg_neg]⟩
  · rw [cStep_neg]
    obtain ⟨h1, h2⟩ := hC.zero
    constructor <;> linarith

/-- The star of a repeated label of degree six turns by some `k`, for one chart. -/
theorem exists_star_rot₂ (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {u u' : ℤ × ℤ} (hu : u ∈ latInt 𝓡) (hu' : u' ∈ latInt 𝓡)
    (hd : N.deg (φ u) = 6) (e : φ u' = φ u) :
    ∃ k : Fin 6, ∀ i : Fin 6, φ (u' + ustep (i + k)) = φ (u + ustep i) := by
  obtain ⟨k₁, -, hk₁⟩ := exists_lv_eq h.1 hφ hu (h.2.1 _)
  obtain ⟨k₂, -, hk₂⟩ := exists_lv_eq h.1 hφ hu' (h.2.1 _)
  rw [e] at hk₂
  have hL := h.2.1 (φ u)
  refine ⟨((k₁ + 5 * k₂ : ℕ) : Fin 6), fun i => ?_⟩
  have b1 := hk₁ i.val
  have b2 := hk₂ (i + ((k₁ + 5 * k₂ : ℕ) : Fin 6)).val
  rw [Fin.cast_val_eq_self] at b1 b2
  rw [← b1, ← b2, lv_eq_lv_iff h.1 hL, hd, Fin.val_add, Fin.val_natCast]
  omega

/-- A chart never repeats a label along a unit step at an interior point. -/
theorem chart_ne_ustep (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {v : ℤ × ℤ} (hv : v ∈ latInt 𝓡) (i : Fin 6) :
    φ (v + ustep i) ≠ φ v := by
  obtain ⟨k₁, -, hk₁⟩ := exists_lv_eq h.1 hφ hv (h.2.1 _)
  have b := hk₁ i.val
  rw [Fin.cast_val_eq_self] at b
  rw [← b]
  exact (lv_ne h.1 (h.2.1 _) (k₁ + i.val)).1.symm

/-- **The deck motion in the deep part of a cylinder.** -/
theorem IsCyl.deck (h : N.IsTriSurface) {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ}
    (hC : IsCyl N σ c L₀ L₁) {u u' : ℤ × ℤ} {k : Fin 6}
    (e0 : σ u' = σ u) (hstar : ∀ i, σ (u' + ustep (i + k)) = σ (u + ustep i))
    (hu : cylIn c L₀ L₁ 2 u) (hu' : cylIn c L₀ L₁ 2 u') {w : ℤ × ℤ} (hw : cylIn c L₀ L₁ 2 w)
    (hgw : cylIn c L₀ L₁ 2 (u' + rotZ k (w - u))) :
    σ (u' + rotZ k (w - u)) = σ w ∧
      ∀ i, σ (u' + rotZ k (w - u) + ustep (i + k)) = σ (w + ustep i) := by
  apply deck_eq₂ h hC.chart hC.chart (G := cylIn c L₀ L₁ 1) (G' := cylIn c L₀ L₁ 1)
    (fun v hv => ⟨mem_latInt_cylFaces hv, hC.deg_in hv⟩) (fun v hv => mem_latInt_cylFaces hv)
    e0 hstar
  intro j a b hab m hm
  show cylIn c L₀ L₁ 1 (u + zz j a b m) ∧ cylIn c L₀ L₁ 1 (u' + zz (j + k) a b m)
  have ew : u + secPt j a b = w := by rw [← hab]; abel
  have ew' : u' + secPt (j + k) a b = u' + rotZ k (w - u) := by rw [hab, rotZ_secPt]
  rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
  · have hm0 : m = 0 := by omega
    subst hm0
    rw [zz_zero, zz_zero, add_zero, add_zero]
    exact ⟨cylIn_mono (by norm_num) hu, cylIn_mono (by norm_num) hu'⟩
  · have z1 := cH_zz_mem (c := c) (u := u) (j := j) h0 hm (lo := L₀ + 2 * cStep c)
      (hi := L₁ - 2 * cStep c) hu (by rw [ew]; exact hw)
    have z2 := cH_zz_mem (c := c) (u := u') (j := j + k) h0 hm (lo := L₀ + 2 * cStep c)
      (hi := L₁ - 2 * cStep c) hu' (by rw [ew']; exact hgw)
    exact ⟨⟨by linarith [z1.1], by linarith [z1.2]⟩, ⟨by linarith [z2.1], by linarith [z2.2]⟩⟩

theorem rotZ_three (v : ℤ × ℤ) : rotZ 3 v = -v := by
  obtain ⟨p, r⟩ := v
  ext <;> simp [rotZ, ustep]

theorem cH_neg_right (c v : ℤ × ℤ) : cH c (-v) = -cH c v := by
  simp only [cH, Prod.fst_neg, Prod.snd_neg]
  ring

/-- **The bottom cone point is not moved inside.** A deck motion of the deep part that carries the
bottom cone point `w₀` strictly inside, with room for two unit steps, puts a cone point at a
vertex of degree six. -/
theorem IsCyl.cone_bot (h : N.IsTriSurface) {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ}
    (hC : IsCyl N σ c L₀ L₁) {P Q : ℤ × ℤ} {k : Fin 6}
    (e : σ P = σ Q) (hstar : ∀ i, σ (P + ustep (i + k)) = σ (Q + ustep i))
    (hP : cylIn c L₀ L₁ 2 P) (hQ : cylIn c L₀ L₁ 2 Q) {w₀ : ℤ × ℤ} (hw₀ : cH c w₀ = L₀)
    (hw₀d : N.deg (σ w₀) ≠ 6)
    (hy : (k = 0 ∧ L₀ < cH c (P + rotZ k (w₀ - Q)) ∧
        cH c (P + rotZ k (w₀ - Q)) ≤ L₁ - 4 * cStep c) ∨
      (L₀ + 4 * cStep c ≤ cH c (P + rotZ k (w₀ - Q)) ∧
        cH c (P + rotZ k (w₀ - Q)) ≤ L₁ - 4 * cStep c)) :
    False := by
  obtain ⟨j₁, hj₁⟩ := exists_ustep_cH_eq c
  have hA := cStep_pos hC.ne
  obtain ⟨hz1, hz2⟩ := hC.zero
  have ht := abs_le.1 (abs_cH_ustep_le c (j₁ + k))
  have hsk : (L₀ < cH c (P + rotZ k (w₀ - Q)) ∧ cH c (P + rotZ k (w₀ - Q)) ≤ L₁ - 4 * cStep c ∧
        cH c (ustep (j₁ + k)) = cStep c) ∨
      (L₀ + 4 * cStep c ≤ cH c (P + rotZ k (w₀ - Q)) ∧
        cH c (P + rotZ k (w₀ - Q)) ≤ L₁ - 4 * cStep c) := by
    rcases hy with ⟨hk, h1, h2⟩ | h12
    · left
      refine ⟨h1, h2, ?_⟩
      rw [hk, add_zero]
      exact hj₁
    · exact Or.inr h12
  have eX : P + rotZ k (w₀ + (2 : ℤ) • ustep j₁ - Q) =
      P + rotZ k (w₀ - Q) + (2 : ℤ) • ustep (j₁ + k) := by
    rw [show w₀ + (2 : ℤ) • ustep j₁ - Q = (w₀ - Q) + (2 : ℤ) • ustep j₁ by abel, rotZ_add,
      rotZ_zsmul, rotZ_ustep, add_assoc]
  have lX₀ : cylIn c L₀ L₁ 2 (w₀ + (2 : ℤ) • ustep j₁) := by
    unfold cylIn
    rw [cH_add, cH_zsmul, hj₁, hw₀]
    constructor <;> linarith
  have lX : cylIn c L₀ L₁ 2 (P + rotZ k (w₀ + (2 : ℤ) • ustep j₁ - Q)) := by
    unfold cylIn
    rw [eX, cH_add, cH_zsmul]
    rcases hsk with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · rw [h3]
      constructor <;> linarith
    · constructor <;> linarith [ht.1, ht.2]
  obtain ⟨e1, e2⟩ := hC.deck h e hstar hQ hP lX₀ lX
  have ustep3 : ustep (j₁ + 3) = -ustep j₁ := ustep_add_three j₁
  have ustep3k : ustep (j₁ + 3 + k) = -ustep (j₁ + k) := by
    rw [add_right_comm j₁ 3 k, ustep_add_three]
  have ev : σ (P + rotZ k (w₀ - Q) + ustep (j₁ + k)) = σ (w₀ + ustep j₁) := by
    have := e2 (j₁ + 3)
    rw [eX, ustep3k, ustep3] at this
    convert this using 2 <;> abel
  have en : σ (P + rotZ k (w₀ - Q) + ustep (j₁ + k) + ustep (j₁ + k)) =
      σ (w₀ + ustep j₁ + ustep j₁) := by
    rw [eX] at e1
    convert e1 using 2 <;> abel
  have hv₀ : cylIn c L₀ L₁ 1 (w₀ + ustep j₁) := by
    unfold cylIn
    rw [cH_add, hj₁, hw₀]
    constructor <;> linarith
  have hgv₀ : cylIn c L₀ L₁ 1 (P + rotZ k (w₀ - Q) + ustep (j₁ + k)) := by
    unfold cylIn
    rw [cH_add]
    rcases hsk with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · rw [h3]
      constructor <;> linarith
    · constructor <;> linarith [ht.1, ht.2]
  have sr := star_rot_eq₂ h hC.chart hC.chart (mem_latInt_cylFaces hv₀)
    (mem_latInt_cylFaces hgv₀) (hC.deg_in hv₀) ev en (j₁ + 3)
  rw [ustep3k, ustep3, add_neg_cancel_right, add_neg_cancel_right] at sr
  apply hw₀d
  rw [← sr]
  apply hC.deg
  · rcases hsk with ⟨h1, -, -⟩ | ⟨h1, -⟩ <;> linarith
  · rcases hsk with ⟨-, h2, -⟩ | ⟨-, h2⟩ <;> linarith

/-- Every lattice vector is `2 T + e` with `e ∈ {0, ustep 0, ustep 1, ustep 2}`. -/
theorem exists_half (S : ℤ × ℤ) : ∃ T e : ℤ × ℤ, S = (2 : ℤ) • T + e ∧
    (e = 0 ∨ e = ustep 0 ∨ e = ustep 1 ∨ e = ustep 2) := by
  obtain ⟨x, y⟩ := S
  rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
    rcases Int.emod_two_eq_zero_or_one y with hy | hy
  · exact ⟨(x / 2, y / 2), 0, by ext <;> simp <;> omega, Or.inl rfl⟩
  · exact ⟨(x / 2, y / 2), ustep 1, by ext <;> simp [ustep] <;> omega,
      Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨(x / 2, y / 2), ustep 0, by ext <;> simp [ustep] <;> omega, Or.inr (Or.inl rfl)⟩
  · exact ⟨(x / 2 + 1, y / 2), ustep 2, by ext <;> simp [ustep] <;> omega,
      Or.inr (Or.inr (Or.inr rfl))⟩

/-- An arithmetic progression of step `s` meets every window of `|s|` consecutive integers. -/
theorem exists_window {y s lo hi : ℤ} (hs : s ≠ 0) (hlen : |s| ≤ hi - lo + 1) :
    ∃ m : ℤ, lo ≤ y + m * s ∧ y + m * s ≤ hi := by
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · have hlen' : -s ≤ hi - lo + 1 := by rwa [abs_of_neg hneg] at hlen
    have h1 := Int.emod_nonneg (y - lo) (by omega : -s ≠ 0)
    have h2 := Int.lt_iff_add_one_le.1 (Int.emod_lt_of_pos (y - lo) (by omega : 0 < -s))
    have h3 := Int.mul_ediv_add_emod (y - lo) (-s)
    have key : y + (y - lo) / -s * s = lo + (y - lo) % -s := by linear_combination (-1 : ℤ) * h3
    exact ⟨(y - lo) / -s, by rw [key]; linarith, by rw [key]; linarith⟩
  · have hlen' : s ≤ hi - lo + 1 := by rwa [abs_of_pos hpos] at hlen
    have h1 := Int.emod_nonneg (y - lo) (by omega : s ≠ 0)
    have h2 := Int.lt_iff_add_one_le.1 (Int.emod_lt_of_pos (y - lo) hpos)
    have h3 := Int.mul_ediv_add_emod (y - lo) s
    have key : y + -((y - lo) / s) * s = lo + (y - lo) % s := by linear_combination (-1 : ℤ) * h3
    exact ⟨-((y - lo) / s), by rw [key]; linarith, by rw [key]; linarith⟩

theorem cH_rotZ_self_of_ne {c : ℤ × ℤ} {k : Fin 6} (h0 : k ≠ 0) (h3 : k ≠ 3) :
    cH c (rotZ k c) = c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 ∨
      cH c (rotZ k c) = -(c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2) := by
  fin_cases k
  · exact absurd rfl h0
  · left
    simp [rotZ, cH, ustep]
    ring
  · left
    simp [rotZ, cH, ustep]
    ring
  · exact absurd rfl h3
  · right
    simp [rotZ, cH, ustep]
    ring
  · right
    simp [rotZ, cH, ustep]
    ring

theorem sq_norm_latZ_eq (c : ℤ × ℤ) :
    ‖latZ c‖ ^ 2 = ((c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 : ℤ) : ℝ) := by
  rw [latZ, norm_latPt_sq]
  norm_num

/-- **T4: the deep part of a cylinder is embedded modulo `c`.** On a cylinder at least
`|c|² + 12 cStep c` levels high, two points at least two level steps inside with the same label
differ by a multiple of `c`. -/
theorem cyl_embedded (h : N.IsTriSurface) {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ}
    (hC : IsCyl N σ c L₀ L₁) (hH : c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 + 12 * cStep c ≤ L₁ - L₀)
    {P Q : ℤ × ℤ} (hP : cylIn c L₀ L₁ 2 P) (hQ : cylIn c L₀ L₁ 2 Q) (e : σ P = σ Q) :
    ∃ n : ℤ, P - Q = n • c := by
  have hA := cStep_pos hC.ne
  obtain ⟨hz1, hz2⟩ := hC.zero
  have hQpos : 0 < c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 := by
    have h3 : (0 : ℝ) < ((c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 : ℤ) : ℝ) := by
      rw [← sq_norm_latZ_eq]
      exact pow_pos (norm_latZ_pos hC.ne) 2
    exact_mod_cast h3
  obtain ⟨Qc, hQc⟩ : ∃ Qc, Qc = c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 := ⟨_, rfl⟩
  rw [← hQc] at hH hQpos
  have hP1 : cylIn c L₀ L₁ 1 P := cylIn_mono (by norm_num) hP
  have hQ1 : cylIn c L₀ L₁ 1 Q := cylIn_mono (by norm_num) hQ
  obtain ⟨k, hk⟩ := exists_star_rot₂ h hC.chart (mem_latInt_cylFaces hQ1)
    (mem_latInt_cylFaces hP1) (hC.deg_in hQ1) e
  obtain ⟨w₀, hw₀, hw₀d⟩ := hC.bot
  obtain ⟨w₁, hw₁, hw₁d⟩ := hC.top
  have hF := hC.flip
  have hPf := cylIn_flip hP
  have hQf := cylIn_flip hQ
  have hw₁f : cH (-c) w₁ = -L₁ := by rw [cH_neg_left, hw₁]
  have hP' := hP
  have hQ' := hQ
  obtain ⟨hPa, hPb⟩ := hP'
  obtain ⟨hQa, hQb⟩ := hQ'
  have cH0 : cH c 0 = 0 := by simp [cH]
  by_cases hk0 : k = 0
  · subst hk0
    rcases lt_trichotomy (cH c P) (cH c Q) with hlt | heq | hgt
    · -- a translation downwards: the top cone point is moved inside
      exfalso
      refine hF.cone_bot h e hk hPf hQf hw₁f hw₁d (Or.inl ⟨rfl, ?_, ?_⟩) <;>
        simp only [rotZ_zero_left, cH_add, cH_sub, hw₁f, cH_neg_left, cStep_neg] <;>
        linarith
    · -- a translation along the levels: a multiple of `c`
      have h0 : cylIn c L₀ L₁ 2 0 := by
        unfold cylIn
        rw [cH0]
        constructor <;> linarith
      have hτ : cylIn c L₀ L₁ 2 (P + rotZ 0 (0 - Q)) := by
        unfold cylIn
        rw [rotZ_zero_left, cH_add, cH_sub, cH0]
        constructor <;> linarith
      obtain ⟨d1, d2⟩ := hC.deck h e hk hQ hP h0 hτ
      have d3 := d2 0
      rw [add_zero, zero_add] at d3
      rw [rotZ_zero_left, zero_sub, ← sub_eq_add_neg] at d1 d3
      exact hC.prim (P - Q) (by rw [cH_sub]; omega) d1 d3
    · -- a translation upwards: the bottom cone point is moved inside
      exfalso
      refine hC.cone_bot h e hk hP hQ hw₀ hw₀d (Or.inl ⟨rfl, ?_, ?_⟩) <;>
        simp only [rotZ_zero_left, cH_add, cH_sub, hw₀] <;> linarith
  exfalso
  by_cases hk3 : k = 3
  · subst hk3
    have hy : ∀ w : ℤ × ℤ, cH c (P + rotZ 3 (w - Q)) = cH c P + cH c Q - cH c w := by
      intro w
      rw [rotZ_three, cH_add, cH_neg_right, cH_sub]
      ring
    have hyf : ∀ w : ℤ × ℤ, cH (-c) (P + rotZ 3 (w - Q)) = -(cH c P + cH c Q - cH c w) := by
      intro w
      rw [cH_neg_left, hy]
    by_cases ha : cH c P + cH c Q ≤ L₀ + L₁ - 4 * cStep c
    · -- the half-turn centre is low: the bottom cone point is moved inside
      refine hC.cone_bot h e hk hP hQ hw₀ hw₀d (Or.inr ⟨?_, ?_⟩) <;> rw [hy, hw₀] <;> linarith
    by_cases hb : L₀ + L₁ + 4 * cStep c ≤ cH c P + cH c Q
    · -- the half-turn centre is high: the top cone point is moved inside
      refine hF.cone_bot h e hk hPf hQf hw₁f hw₁d (Or.inr ⟨?_, ?_⟩) <;>
        rw [hyf, hw₁, cStep_neg] <;> linarith
    -- the half-turn centre is near mid-height: it fixes a lattice point or swaps two neighbours
    simp only [not_le] at ha hb
    obtain ⟨T, e', hS, he'⟩ := exists_half (P + Q)
    have hce : |cH c e'| ≤ cStep c := by
      rcases he' with rfl | rfl | rfl | rfl
      · rw [cH0, abs_zero]
        exact hA.le
      · exact abs_cH_ustep_le c 0
      · exact abs_cH_ustep_le c 1
      · exact abs_cH_ustep_le c 2
    obtain ⟨hce1, hce2⟩ := abs_le.1 hce
    have hS' : cH c P + cH c Q = 2 * cH c T + cH c e' := by
      rw [← cH_add, hS, cH_add, cH_zsmul]
    have hT : cylIn c L₀ L₁ 2 T := by
      unfold cylIn
      constructor <;> linarith
    have hgT_eq : P + rotZ 3 (T - Q) = T + e' := by
      rw [rotZ_three, show P + -(T - Q) = (P + Q) - T by abel, hS]
      abel
    have hgT : cylIn c L₀ L₁ 2 (P + rotZ 3 (T - Q)) := by
      unfold cylIn
      rw [hgT_eq, cH_add]
      constructor <;> linarith
    obtain ⟨d1, d2⟩ := hC.deck h e hk hQ hP hT hgT
    rw [hgT_eq] at d1 d2
    have hT1 : cylIn c L₀ L₁ 1 T := cylIn_mono (by norm_num) hT
    rcases he' with rfl | rfl | rfl | rfl
    · have d3 := d2 0
      rw [add_zero, zero_add] at d3
      exact hop_of_deg_six h hC.chart (mem_latInt_cylFaces hT1) (hC.deg_in hT1) d3
    · exact chart_ne_ustep h hC.chart (mem_latInt_cylFaces hT1) 0 d1
    · exact chart_ne_ustep h hC.chart (mem_latInt_cylFaces hT1) 1 d1
    · exact chart_ne_ustep h hC.chart (mem_latInt_cylFaces hT1) 2 d1
  · -- a turn by `60°` or `120°`: a translate of the bottom cone point is moved to mid-height
    have hs := cH_rotZ_self_of_ne (c := c) hk0 hk3
    rw [← hQc] at hs
    have hs0 : cH c (rotZ k c) ≠ 0 := by
      rcases hs with hs | hs <;> rw [hs] <;> omega
    have hsabs : |cH c (rotZ k c)| = Qc := by
      rcases hs with hs | hs <;> rw [hs]
      · exact abs_of_pos hQpos
      · rw [abs_neg]
        exact abs_of_pos hQpos
    have hw' : ∀ m : ℤ, cH c (P + rotZ k (w₀ + m • c - Q)) =
        cH c (P + rotZ k (w₀ - Q)) + m * cH c (rotZ k c) := by
      intro m
      rw [show w₀ + m • c - Q = (w₀ - Q) + m • c by abel, rotZ_add, rotZ_zsmul, ← add_assoc,
        cH_add, cH_zsmul]
    obtain ⟨m, hm1, hm2⟩ := exists_window (y := cH c (P + rotZ k (w₀ - Q)))
      (lo := L₀ + 4 * cStep c) (hi := L₁ - 4 * cStep c) hs0 (by rw [hsabs]; linarith)
    exact hC.cone_bot h e hk hP hQ (w₀ := w₀ + m • c)
      (by rw [cH_add, cH_zsmul, cH_self, mul_zero, add_zero, hw₀])
      (by rw [hC.per_zsmul]; exact hw₀d) (Or.inr ⟨by rw [hw']; exact hm1, by rw [hw']; exact hm2⟩)

/-! ## T1 with T3: a thin vertex lies on a cylinder -/

/-- T2's margin at a thin vertex: a closing vector shorter than `(2d - 4)/3` meets it at `R = d ≥ 8`. -/
theorem thin_margin_arith {l d : ℝ} (hl0 : 0 ≤ l) (hl : l < (2 * d - 4) / 3) (hd : 8 ≤ d) :
    (l / 2 + 1) ^ 2 + (l / (2 * √3) + 3) ^ 2 ≤ (d - 1) ^ 2 := by
  have hs3 : (1.732 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have e : l / (2 * √3) ≤ 0.2887 * l := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs3.le hl0]
  have e0 : 0 ≤ l / (2 * √3) := by positivity
  have h1 : (l / (2 * √3) + 3) ^ 2 ≤ (0.2887 * l + 3) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : ((3 * l + 2) / 2) * ((3 * l + 2) / 2) ≤ (d - 1) * (d - 1) :=
    mul_self_le_mul_self (by linarith) (by linarith)
  have h3 : (7 : ℝ) * 7 ≤ (d - 1) * (d - 1) := mul_self_le_mul_self (by norm_num) (by linarith)
  have h4 : (l / 2 + 1) ^ 2 + (0.2887 * l + 3) ^ 2 ≤ (d - 1) ^ 2 := by nlinarith
  linarith

/-- **T1 with T3** (Lemma T (i)). A vertex of degree 6 at flat distance at least `d ≥ 8` from every cone
point has a chart one-to-one on the disc of radius `(d - 5)/3`, or lies on a cylinder whose vector `c` is a
shortest closing vector at it, of length in `[s, (2d - 4)/3)`. -/
theorem injOn_or_cyl (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s) (hs : 4 ≤ s)
    {x₀ : Fin N.V} (h6 : N.deg x₀ = 6) {d : ℝ} (hd8 : 8 ≤ d)
    (hd : ∀ c : Fin N.V, N.deg c ≠ 6 →
      ENNReal.ofReal d ≤ edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 c)) (k₀ : ℕ) :
    Set.InjOn (latChart hP.1 (devLabel N x₀ k₀)) (Metric.ball 0 ((d - 5) / 3)) ∨
      ∃ (c : ℤ × ℤ) (σ : ℤ × ℤ → Fin N.V) (L₀ L₁ : ℤ), IsCyl N σ c L₀ L₁ ∧ σ 0 = x₀ ∧
        s ≤ ‖latZ c‖ ∧ ‖latZ c‖ < (2 * d - 4) / 3 ∧
        (devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) ∧
        ∀ t : ℤ × ℤ, t ≠ 0 → devLabel N x₀ k₀ t = x₀ →
          devLabel N x₀ k₀ (t + ustep 0) = N.lv x₀ k₀ → ‖latZ c‖ ≤ ‖latZ t‖ := by
  rcases thin_or_injOn hP hsep hs h6 hd8 hd k₀ with hinj | ⟨-, t, ht0, -, htd, htc⟩
  · exact Or.inl hinj
  right
  obtain ⟨c, hc0, hcc, hmin⟩ := exists_min_closing (p := fun t => devLabel N x₀ k₀ t = x₀ ∧
    devLabel N x₀ k₀ (t + ustep 0) = N.lv x₀ k₀) ⟨t, ht0, htc⟩
  have hcd : ‖latZ c‖ < (2 * d - 4) / 3 := lt_of_le_of_lt (hmin t ht0 htc) htd
  have hm := thin_margin_arith (norm_nonneg _) hcd hd8
  obtain ⟨σ, L₀, L₁, hC, hσ⟩ := exists_cyl hP h6 (hcone_of_le_dist hP hd (le_refl d)) hc0
    (by linarith) hm hcc (fun t' ht' h1 h2 => by
      by_contra hne
      exact absurd (hmin t' hne ⟨h1, h2⟩) (not_le.2 ht'))
  exact ⟨c, σ, L₀, L₁, hC, hσ, le_of_closing hP hsep h6 hd hc0 (by linarith) hm hcc, hcd, hcc,
    fun t' ht' h1 h2 => hmin t' ht' ⟨h1, h2⟩⟩

/-! ## T5: distance to the cone points, and the hub -/

/-- The height of `P + w` above the level `L₀` is the height of `P` plus the band height of `w`. -/
theorem ht_add (c P w : ℤ × ℤ) (L₀ : ℤ) :
    √3 * ((cH c (P + w) : ℝ) - L₀) / (2 * ‖latZ c‖) =
      √3 * ((cH c P : ℝ) - L₀) / (2 * ‖latZ c‖) + bandY c (latZ w) := by
  rw [bandY_latZ, cH_add]; push_cast; ring

theorem ht_add' (c P w : ℤ × ℤ) (L₁ : ℤ) :
    √3 * ((L₁ : ℝ) - cH c (P + w)) / (2 * ‖latZ c‖) =
      √3 * ((L₁ : ℝ) - cH c P) / (2 * ‖latZ c‖) - bandY c (latZ w) := by
  rw [bandY_latZ, cH_add]; push_cast; ring

/-- A band of half-width `Y` about `u` stays strictly between the end levels when `u` is at height at
least `Y` from both ends. -/
theorem lt_of_bandY_lt {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) {L₀ L₁ : ℤ} {u w : ℤ × ℤ} {Y : ℝ}
    (hw : |bandY c (latZ w)| < Y) (h0 : Y ≤ √3 * ((cH c u : ℝ) - L₀) / (2 * ‖latZ c‖))
    (h1 : Y ≤ √3 * ((L₁ : ℝ) - cH c u) / (2 * ‖latZ c‖)) :
    L₀ < cH c (w + u) ∧ cH c (w + u) < L₁ := by
  have hK : 0 < √3 / (2 * ‖latZ c‖) := div_pos (by positivity) (by linarith)
  rw [bandY_latZ] at hw
  have e : ∀ x : ℝ, √3 * x / (2 * ‖latZ c‖) = √3 / (2 * ‖latZ c‖) * x := fun x => by ring
  rw [e] at hw h0 h1
  rw [mul_sub] at h0 h1
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hw
  rw [cH_add]
  constructor
  · have : √3 / (2 * ‖latZ c‖) * (L₀ : ℝ) < √3 / (2 * ‖latZ c‖) * ((cH c w : ℝ) + cH c u) := by
      rw [mul_add]; linarith
    exact_mod_cast lt_of_mul_lt_mul_left this hK.le
  · have : √3 / (2 * ‖latZ c‖) * ((cH c w : ℝ) + cH c u) < √3 / (2 * ‖latZ c‖) * (L₁ : ℝ) := by
      rw [mul_add]; linarith
    exact_mod_cast lt_of_mul_lt_mul_left this hK.le

/-- Heights at least `r` from both ends put a lattice point `r` level steps inside. -/
theorem cylIn_of_ht {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) {L₀ L₁ r : ℤ} (hr : 0 ≤ r) {v : ℤ × ℤ}
    (h0 : (r : ℝ) ≤ √3 * ((cH c v : ℝ) - L₀) / (2 * ‖latZ c‖))
    (h1 : (r : ℝ) ≤ √3 * ((L₁ : ℝ) - cH c v) / (2 * ‖latZ c‖)) : cylIn c L₀ L₁ r v := by
  have hS := sqrt3_mul_cStep_le hc
  have hs3 : (0 : ℝ) < √3 := by positivity
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have h2 : (0 : ℝ) < 2 * ‖latZ c‖ := by linarith
  rw [le_div_iff₀ h2] at h0 h1
  have hm := mul_le_mul_of_nonneg_left hS hr'
  have k0 : √3 * ((r : ℝ) * cStep c) ≤ √3 * ((cH c v : ℝ) - L₀) := by nlinarith
  have k1 : √3 * ((r : ℝ) * cStep c) ≤ √3 * ((L₁ : ℝ) - cH c v) := by nlinarith
  have e0 := le_of_mul_le_mul_left k0 hs3
  have e1 := le_of_mul_le_mul_left k1 hs3
  constructor
  · have : ((L₀ + r * cStep c : ℤ) : ℝ) ≤ (cH c v : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : (cH c v : ℝ) ≤ ((L₁ - r * cStep c : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-- **T5.** A cylinder vertex at height at least `r + 1 + √3` from both ends has no cone point within
flat distance `r`. -/
theorem IsCyl.hcone (h : N.IsTriSurface) {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ}
    (hC : IsCyl N σ c L₀ L₁) (u : ℤ × ℤ) {r : ℝ}
    (h0 : r + 1 + √3 ≤ √3 * ((cH c u : ℝ) - L₀) / (2 * ‖latZ c‖))
    (h1 : r + 1 + √3 ≤ √3 * ((L₁ : ℝ) - cH c u) / (2 * ‖latZ c‖))
    (v : Fin N.V) (hv : edist (N.vtxPt h.1 (σ u)) (N.vtxPt h.1 v) < ENNReal.ofReal r) :
    N.deg v = 6 := by
  have hc : 0 < ‖latZ c‖ := norm_latZ_pos hC.ne
  have hin : ∀ w : ℤ × ℤ, |bandY c (latZ w)| < r + 1 + √3 →
      L₀ < cH c (w + u) ∧ cH c (w + u) < L₁ := fun w hw => lt_of_bandY_lt hc hw h0 h1
  have hφ : IsLatChart N (fun w => σ (w + u)) (bandFaces c (r + 1 + √3)) := by
    refine isLatChart_mono (isLatChart_comp_add hC.chart u) ?_
    intro F hF
    obtain ⟨hF1, hF2⟩ := hF
    show IsLatFace (transFace F u) ∧
      ∀ i, L₀ ≤ cH c (corner (transFace F u) i) ∧ cH c (corner (transFace F u) i) ≤ L₁
    refine ⟨isLatFace_transFace hF1 u, fun i => ?_⟩
    rw [corner_transFace]
    obtain ⟨a1, a2⟩ := hin _ (hF2 i)
    exact ⟨a1.le, a2.le⟩
  have hdeg : ∀ w : ℤ × ℤ, |bandY c (latZ w)| < r + 1 + √3 → N.deg (σ (w + u)) = 6 :=
    fun w hw => hC.deg _ (hin w hw).1 (hin w hw).2
  have hop : ∀ w ∈ latInt (bandFaces c (r + 1 + √3)), σ (w + ustep 3 + u) ≠ σ (w + ustep 0 + u) :=
    fun w hw => hop_of_deg_six h hφ hw (hdeg w (abs_bandY_lt_of_mem_latInt hw))
  have e0 : latChart h.1 (fun w => σ (w + u)) 0 = N.vtxPt h.1 (σ u) := by
    have := latChart_latZ_vtxPt h.1 (fun w => σ (w + u)) 0
    simpa only [latZ_zero, zero_add] using this
  by_contra hd
  have hb0 : bandY c 0 = 0 := by simp [bandY]
  obtain ⟨w, hw, hwv⟩ := exists_latChart_band_eq_of_edist_lt h hc hφ hop (w₀ := 0) (r := r)
    (by rw [hb0, abs_zero]; linarith) (p := N.vtxPt h.1 v) (by rw [e0]; exact hv)
  rw [sub_zero] at hw
  have hs3 : (0 : ℝ) < √3 := by positivity
  have hwr : w ∈ latReg (bandFaces c (r + 1 + √3)) := by
    apply mem_latReg_band hc
    linarith [abs_bandY_le hc w]
  exact latChart_ne_vtxPt h.1 hφ
    (fun a ha e => hd (by rw [← e]; exact hdeg a (abs_bandY_lt_of_mem_latVerts ha))) hwr hwv

/-- The hub `h₀` of `exists_hub` is not a cylinder label at height more than `s/4 + 1 + √3` from both
ends: `o₁` would be a cone point within `s/4` of it. -/
theorem IsCyl.ne_hub (h : N.IsTriSurface) {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ}
    (hC : IsCyl N σ c L₀ L₁) {s : ℝ} (hs : 0 ≤ s) {o₁ h₀ : Fin N.V} (ho₁ : N.deg o₁ ≠ 6)
    (hoh : edist (N.vtxPt h.1 o₁) (N.vtxPt h.1 h₀) ≤ ENNReal.ofReal (s / 4)) {u : ℤ × ℤ}
    (h0 : s / 4 + 1 + √3 < √3 * ((cH c u : ℝ) - L₀) / (2 * ‖latZ c‖))
    (h1 : s / 4 + 1 + √3 < √3 * ((L₁ : ℝ) - cH c u) / (2 * ‖latZ c‖)) : σ u ≠ h₀ := by
  intro e
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = √3 * ((cH c u : ℝ) - L₀) / (2 * ‖latZ c‖) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = √3 * ((L₁ : ℝ) - cH c u) / (2 * ‖latZ c‖) := ⟨_, rfl⟩
  rw [← hA] at h0
  rw [← hB] at h1
  have hm := lt_min h0 h1
  apply ho₁
  refine hC.hcone h u (r := min A B - 1 - √3) (by rw [← hA]; linarith [min_le_left A B])
    (by rw [← hB]; linarith [min_le_right A B]) o₁ ?_
  rw [e, edist_comm]
  exact lt_of_le_of_lt hoh ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))

theorem cylIn_of_flip {c : ℤ × ℤ} {L₀ L₁ r : ℤ} {v : ℤ × ℤ} (hv : cylIn (-c) (-L₁) (-L₀) r v) :
    cylIn c L₀ L₁ r v := by
  simpa only [neg_neg] using cylIn_flip hv

/-- **The sign of `c`.** One of the two orientations of a cylinder long enough for T4 puts every
deep label of the hub within height `s/4 + 1 + √3` of the bottom. -/
theorem IsCyl.exists_orient (h : N.IsTriSurface) {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ}
    (hC : IsCyl N σ c L₀ L₁) (hH : c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 + 12 * cStep c ≤ L₁ - L₀)
    {s : ℝ} (hs : 0 ≤ s) {o₁ h₀ : Fin N.V} (ho₁ : N.deg o₁ ≠ 6)
    (hoh : edist (N.vtxPt h.1 o₁) (N.vtxPt h.1 h₀) ≤ ENNReal.ofReal (s / 4)) :
    ∃ (c' : ℤ × ℤ) (L₀' L₁' : ℤ),
      ((c' = c ∧ L₀' = L₀ ∧ L₁' = L₁) ∨ (c' = -c ∧ L₀' = -L₁ ∧ L₁' = -L₀)) ∧
      IsCyl N σ c' L₀' L₁' ∧ ∀ u : ℤ × ℤ, cylIn c' L₀' L₁' 2 u → σ u = h₀ →
        √3 * ((cH c' u : ℝ) - L₀') / (2 * ‖latZ c'‖) ≤ s / 4 + 1 + √3 := by
  by_cases htop : ∃ u : ℤ × ℤ, cylIn c L₀ L₁ 2 u ∧ σ u = h₀ ∧
      √3 * ((L₁ : ℝ) - cH c u) / (2 * ‖latZ c‖) ≤ s / 4 + 1 + √3
  · obtain ⟨u, hu, hu0, hut⟩ := htop
    refine ⟨-c, -L₁, -L₀, Or.inr ⟨rfl, rfl, rfl⟩, hC.flip, fun u' hu' e' => ?_⟩
    obtain ⟨n, hn⟩ := cyl_embedded h hC hH (cylIn_of_flip hu') hu (e'.trans hu0.symm)
    have hl : cH c u' = cH c u := by
      rw [show u' = u + n • c by rw [← hn]; abel, cH_add, cH_zsmul, cH_self, mul_zero, add_zero]
    have e2 : √3 * ((cH (-c) u' : ℝ) - ((-L₁ : ℤ) : ℝ)) / (2 * ‖latZ (-c)‖) =
        √3 * ((L₁ : ℝ) - cH c u) / (2 * ‖latZ c‖) := by
      rw [cH_neg_left, latZ_neg, norm_neg, hl]; push_cast; ring
    rw [e2]; exact hut
  · simp only [not_exists, not_and, not_le] at htop
    refine ⟨c, L₀, L₁, Or.inl ⟨rfl, rfl, rfl⟩, hC, fun u hu e => ?_⟩
    by_contra hb
    simp only [not_le] at hb
    exact hC.ne_hub h hs ho₁ hoh hb (htop u hu e) e

/-! ## T6: the band chart on a long cylinder -/

/-- A cylinder has circumference at least `√3`: a closing vector of length 1 is a unit step. -/
theorem IsCyl.sqrt3_le (h : N.IsTriSurface) {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ}
    (hC : IsCyl N σ c L₀ L₁) : √3 ≤ ‖latZ c‖ := by
  by_contra hlt
  simp only [not_le] at hlt
  obtain ⟨i, hi⟩ := exists_ustep_of_norm_lt hC.ne hlt
  have hz : cH c 0 = 0 := by simp [cH]
  have h1 : cylIn c L₀ L₁ 1 0 := by
    have := cStep_nonneg c
    obtain ⟨z1, z2⟩ := hC.zero
    unfold cylIn
    rw [hz]
    constructor <;> linarith
  have hne := chart_ne_ustep h hC.chart (mem_latInt_cylFaces h1) i
  rw [← hi] at hne
  exact hne (hC.per 0)

/-- Height `H* ≥ 10ℓ`, `ℓ ≥ √3`, gives T4's height condition. -/
theorem hH_of_long {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (hl : √3 ≤ ‖latZ c‖) {L₀ L₁ : ℤ}
    (hlong : 10 * ‖latZ c‖ ≤ √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖)) :
    c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 + 12 * cStep c ≤ L₁ - L₀ := by
  have hS := sqrt3_mul_cStep_le hc
  have hQ := sq_norm_latZ_eq c
  have hs3 : (1.732 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3' : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [le_div_iff₀ (by linarith)] at hlong
  have h4 : 24 ≤ (20 - √3) * ‖latZ c‖ := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 20 - √3 by linarith) (sub_nonneg.2 hl)]
  have h5 : √3 * ‖latZ c‖ ^ 2 + 24 * ‖latZ c‖ ≤ 20 * ‖latZ c‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h4 hc.le]
  have key : √3 * (((c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 + 12 * cStep c : ℤ) : ℝ)) ≤
      √3 * (((L₁ - L₀ : ℤ) : ℝ)) := by
    have e1 : (((c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 + 12 * cStep c : ℤ) : ℝ)) =
        ‖latZ c‖ ^ 2 + 12 * (cStep c : ℝ) := by rw [hQ]; push_cast; ring
    rw [e1]; push_cast; nlinarith
  exact_mod_cast le_of_mul_le_mul_left key (by positivity)

/-- T2's margin at the mid-height vertex: `R - 1 ≥ 5ℓ - 2 - 4√3/3` with `ℓ ≥ √3`. -/
theorem margin_arith {l q : ℝ} (hl : √3 ≤ l) (hq : 5 * l - 2 - 4 * √3 / 3 ≤ q) :
    (l / 2 + 1) ^ 2 + (l / (2 * √3) + 3) ^ 2 ≤ q ^ 2 := by
  have hs3 : (1.732 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3' : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hl0 : 0 < l := by linarith
  have e : l / (2 * √3) ≤ 0.2887 * l := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs3.le hl0.le]
  have e0 : 0 ≤ l / (2 * √3) := by positivity
  have h1 : (l / (2 * √3) + 3) ^ 2 ≤ (0.2887 * l + 3) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hq0 : 0 ≤ 5 * l - 4.3095 := by linarith
  have h2 : (5 * l - 4.3095) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hq0 (by linarith) 2
  have h3 : (l / 2 + 1) ^ 2 + (0.2887 * l + 3) ^ 2 ≤ (5 * l - 4.3095) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ l - 1.732 by linarith) (show (0 : ℝ) ≤ l - 1.732 by linarith)]
  linarith

/-- The band condition (hband) at `R = m - 2 - √3`, `Y = M - 4l + 1 + √3/3`. -/
theorem band_arith {l m M : ℝ} (hl : 3 ≤ l) (hmM : M ≤ m + 2 * √3 / 3) (hm : 5 * l - √3 / 3 ≤ m)
    (hMm : m ≤ M) : (l / 2 + 1) ^ 2 + (M - 4 * l + 1 + √3 / 3) ^ 2 ≤ (m - 2 - √3 - 1) ^ 2 := by
  have hs3 : (1.732 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3' : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hY0 : 0 ≤ M - 4 * l + 1 + √3 / 3 := by linarith
  have hYa : M - 4 * l + 1 + √3 / 3 ≤ m - 4 * l + 1 + √3 := by linarith
  have hD : l / 2 + 1 ≤ 4 * l - 4 - 2 * √3 := by linarith
  have ha0 : 0 ≤ m - 4 * l + 1 + √3 := by linarith
  nlinarith [mul_self_le_mul_self hY0 hYa,
    mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ l / 2 + 1) hD,
    mul_nonneg ha0 (by linarith : (0 : ℝ) ≤ 4 * l - 4 - 2 * √3)]

/-- **Repair 2.** At a cylinder vertex `P₀` with the frame `k₀` of the cylinder chart, the development
from `σ P₀` is the cylinder chart on the disc of radius `R`, when `P₀` is at height at least `R + 1`
from both ends and `σ P₀` has no cone point within `R`. -/
theorem IsCyl.devLabel_eq (h : N.IsTriSurface) {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ}
    (hC : IsCyl N σ c L₀ L₁) {P₀ : ℤ × ℤ} {k₀ : ℕ}
    (hk₀ : ∀ i : Fin 6, σ (P₀ + ustep i) = N.lv (σ P₀) (k₀ + i)) {R : ℝ}
    (h0 : R + 1 ≤ √3 * ((cH c P₀ : ℝ) - L₀) / (2 * ‖latZ c‖))
    (h1 : R + 1 ≤ √3 * ((L₁ : ℝ) - cH c P₀) / (2 * ‖latZ c‖))
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 (σ P₀)) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    {w : ℤ × ℤ} (hw : ‖latZ w‖ + 1 ≤ R) : devLabel N (σ P₀) k₀ w = σ (P₀ + w) := by
  have hc : 0 < ‖latZ c‖ := norm_latZ_pos hC.ne
  have hR : 1 ≤ R := by linarith [norm_nonneg (latZ w)]
  have hdeep : ∀ v : ℤ × ℤ, ‖latZ v‖ < R → cylIn c L₀ L₁ 1 (P₀ + v) := by
    intro v hv
    obtain ⟨b1, b2⟩ := abs_le.1 (abs_bandY_le hc (latZ v))
    refine cylIn_of_ht hc (by norm_num : (0 : ℤ) ≤ 1) ?_ ?_
    · rw [ht_add]; push_cast; linarith
    · rw [ht_add']; push_cast; linarith
  have h6 : N.deg (σ P₀) = 6 := by
    have := hdeep 0 (by rw [latZ_zero, norm_zero]; linarith)
    rw [add_zero] at this
    exact hC.deg_in this
  have hφ := isLatChart_meetFaces h h6 hcone (k₀ := k₀)
  have hzz : ∀ (j : Fin 6) (a b : ℕ), w - 0 = secPt j a b → ∀ m ≤ a + b,
      (0 : ℤ × ℤ) + zz j a b m ∈ {v : ℤ × ℤ | ‖latZ v‖ < R} ∧
        P₀ + zz (j + 0) a b m ∈ {v : ℤ × ℤ | cylIn c L₀ L₁ 1 v} := by
    intro j a b hab m hm
    rw [sub_zero] at hab
    rw [zero_add, add_zero]
    have hz : ‖latZ (zz j a b m)‖ < R := by
      rcases Nat.eq_zero_or_pos (a + b) with hab0 | hpos
      · have hm0 : m = 0 := by omega
        rw [hm0, zz_zero, latZ_zero, norm_zero]; linarith
      · have := norm_zz_add_lt j hpos hm (c := 0) (R := R) (by rw [latZ_zero, norm_zero]; linarith)
          (by rw [add_zero, ← hab]; exact hw)
        rwa [add_zero] at this
    exact ⟨hz, hdeep _ hz⟩
  obtain ⟨key, -⟩ := deck_eq₂ h hφ hC.chart (G := {v : ℤ × ℤ | ‖latZ v‖ < R})
    (G' := {v : ℤ × ℤ | cylIn c L₀ L₁ 1 v})
    (fun v hv => ⟨mem_latInt_meetFaces hv, deg_devLabel h h6 hcone v hv⟩)
    (fun v hv => mem_latInt_cylFaces hv) (u := 0) (u' := P₀) (k := 0) devLabel_zero.symm
    (fun i => by rw [add_zero, zero_add, devLabel_ustep, hk₀]) hzz
  rw [sub_zero, rotZ_zero_left] at key
  exact key.symm

/-- **T6, the band chart on a long cylinder** (latband spec §7, fix 4). On a cylinder of height
`H* ≥ 10ℓ` (`ℓ = |c|`) of a net with separation `s ≥ 4644`, and for the hub `h₀` with its cone point
`o₁` within `s/4`: the circumference is at least `s`; and a vertex `σ P₀` within `√3/3` of
mid-height, at height `y₀`, with the frame `k₀` of the cylinder chart, the radius
`R = min(y₀, H* - y₀) - 2 - √3`, the half-width `Y = max(y₀, H* - y₀) - 4ℓ + 1 + √3/3` and `z₀` at
cylinder height `4ℓ` meet the hypotheses of `latChart_band` with strip height `H* - 8ℓ`; there the
development and the band labels are the cylinder chart. -/
theorem cyl_band (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s) (hs : 4644 ≤ s)
    {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ} (hC : IsCyl N σ c L₀ L₁)
    (hlong : 10 * ‖latZ c‖ ≤ √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖))
    {o₁ h₀ : Fin N.V} (ho₁ : N.deg o₁ ≠ 6)
    (hoh : edist (N.vtxPt hP.1 o₁) (N.vtxPt hP.1 h₀) ≤ ENNReal.ofReal (s / 4)) :
    s ≤ ‖latZ c‖ ∧ ∃ (P₀ : ℤ × ℤ) (k₀ : ℕ) (R Y : ℝ) (z₀ : ℂ),
      N.deg (σ P₀) = 6 ∧
      (∀ v : Fin N.V, edist (N.vtxPt hP.1 (σ P₀)) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
        N.deg v = 6) ∧
      ‖latZ c‖ + 1 ≤ R ∧
      (devLabel N (σ P₀) k₀ c = σ P₀ ∧ devLabel N (σ P₀) k₀ (c + ustep 0) = N.lv (σ P₀) k₀) ∧
      (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2 ∧
      (∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
        devLabel N (σ P₀) k₀ u₁ = devLabel N (σ P₀) k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c) ∧
      (∀ u : ℤ × ℤ, ‖latZ u‖ < R → |bandY c (latZ u)| < Y → devLabel N (σ P₀) k₀ u ≠ h₀) ∧
      -Y + 1 + √3 / 3 ≤ bandY c z₀ ∧
      bandY c z₀ + (√3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) - 8 * ‖latZ c‖) + 1 + √3 / 3 ≤ Y ∧
      √3 * ((cH c P₀ : ℝ) - L₀) / (2 * ‖latZ c‖) + bandY c z₀ = 4 * ‖latZ c‖ ∧
      (∀ w : ℤ × ℤ, ‖latZ w‖ < R → devLabel N (σ P₀) k₀ w = σ (P₀ + w)) ∧
      ∀ u : ℤ × ℤ, |bandY c (latZ u)| ≤ Y → bandLabel N (σ P₀) k₀ c u = σ (P₀ + u) := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hc : 0 < ‖latZ c‖ := norm_latZ_pos hC.ne
  have hs3 : (1.732 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3' : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hl3 : √3 ≤ ‖latZ c‖ := hC.sqrt3_le h
  have hH := hH_of_long hc hl3 hlong
  -- the vertex `P₀` near mid-height
  obtain ⟨t₁, ht₁⟩ : ∃ t : ℝ, t = √3 * ((L₀ : ℝ) + L₁) / (4 * ‖latZ c‖) := ⟨_, rfl⟩
  obtain ⟨P₀, hP₀⟩ := exists_latZ_near (latZ c / ‖latZ c‖ * ((t₁ : ℂ) * Complex.I))
  obtain ⟨y₀, hy₀⟩ : ∃ y : ℝ, y = √3 * ((cH c P₀ : ℝ) - L₀) / (2 * ‖latZ c‖) := ⟨_, rfl⟩
  obtain ⟨Hs, hHs⟩ : ∃ H : ℝ, H = √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) := ⟨_, rfl⟩
  have htop : √3 * ((L₁ : ℝ) - cH c P₀) / (2 * ‖latZ c‖) = Hs - y₀ := by rw [hHs, hy₀]; ring
  have hmid : |y₀ - Hs / 2| ≤ √3 / 3 := by
    have e1 : y₀ - Hs / 2 = bandY c (latZ P₀) -
        bandY c (latZ c / ‖latZ c‖ * ((t₁ : ℂ) * Complex.I)) := by
      rw [bandY_strip hc, Complex.mul_I_im, Complex.ofReal_re, bandY_latZ, hy₀, hHs, ht₁]; ring
    rw [e1, ← bandY_sub]
    calc |bandY c (latZ P₀ - latZ c / ‖latZ c‖ * ((t₁ : ℂ) * Complex.I))|
        ≤ ‖latZ P₀ - latZ c / ‖latZ c‖ * ((t₁ : ℂ) * Complex.I)‖ := abs_bandY_le hc _
      _ = ‖latZ c / ‖latZ c‖ * ((t₁ : ℂ) * Complex.I) - latZ P₀‖ := norm_sub_rev _ _
      _ ≤ √3 / 3 := hP₀
  rw [← hHs] at hlong
  obtain ⟨hmid1, hmid2⟩ := abs_le.1 hmid
  obtain ⟨m₀, hm₀⟩ : ∃ m : ℝ, m = min y₀ (Hs - y₀) := ⟨_, rfl⟩
  obtain ⟨M₀, hM₀⟩ : ∃ M : ℝ, M = max y₀ (Hs - y₀) := ⟨_, rfl⟩
  have hm1 : m₀ ≤ y₀ := by rw [hm₀]; exact min_le_left _ _
  have hm2 : m₀ ≤ Hs - y₀ := by rw [hm₀]; exact min_le_right _ _
  have hM1 : y₀ ≤ M₀ := by rw [hM₀]; exact le_max_left _ _
  have hM2 : Hs - y₀ ≤ M₀ := by rw [hM₀]; exact le_max_right _ _
  have hmlo : Hs / 2 - √3 / 3 ≤ m₀ := by rw [hm₀]; exact le_min (by linarith) (by linarith)
  have hMhi : M₀ ≤ Hs / 2 + √3 / 3 := by rw [hM₀]; exact max_le (by linarith) (by linarith)
  -- T5 at `P₀`; `P₀` is deep
  have hcone5 : ∀ v : Fin N.V, edist (N.vtxPt h.1 (σ P₀)) (N.vtxPt h.1 v) <
      ENNReal.ofReal (m₀ - 1 - √3) → N.deg v = 6 :=
    hC.hcone h P₀ (by rw [← hy₀]; linarith) (by rw [htop]; linarith)
  have hdeepP : ∀ v : ℤ × ℤ, ‖latZ v‖ ≤ m₀ - 2 → cylIn c L₀ L₁ 2 (P₀ + v) := by
    intro v hv
    obtain ⟨b1, b2⟩ := abs_le.1 (abs_bandY_le hc (latZ v))
    refine cylIn_of_ht hc (by norm_num : (0 : ℤ) ≤ 2) ?_ ?_
    · rw [ht_add, ← hy₀]; push_cast; linarith
    · rw [ht_add', htop]; push_cast; linarith
  have hP₀1 : cylIn c L₀ L₁ 1 P₀ := by
    have := hdeepP 0 (by rw [latZ_zero, norm_zero]; linarith)
    rw [add_zero] at this
    exact cylIn_mono (by norm_num) this
  have h6 : N.deg (σ P₀) = 6 := hC.deg_in hP₀1
  obtain ⟨k₀, -, hk⟩ := exists_lv_eq h.1 hC.chart (mem_latInt_cylFaces hP₀1) (h.2.1 _)
  have hk₀ : ∀ i : Fin 6, σ (P₀ + ustep i) = N.lv (σ P₀) (k₀ + i) := by
    intro i
    have b := hk i.val
    rw [Fin.cast_val_eq_self] at b
    exact b.symm
  -- repair 2: the development from `σ P₀` is the cylinder chart
  have hdev : ∀ w : ℤ × ℤ, ‖latZ w‖ + 1 ≤ m₀ - 1 - √3 → devLabel N (σ P₀) k₀ w = σ (P₀ + w) :=
    fun w hw => hC.devLabel_eq h hk₀ (R := m₀ - 1 - √3) (by rw [← hy₀]; linarith)
      (by rw [htop]; linarith) hcone5 hw
  -- the closing vector, and T2
  have hu0 : ‖latZ (ustep 0)‖ = 1 := by rw [latZ_ustep, norm_ω_pow]
  have hcU : ‖latZ (c + ustep 0)‖ ≤ ‖latZ c‖ + 1 := by
    rw [latZ_add, ← hu0]; exact norm_add_le _ _
  have hclose : devLabel N (σ P₀) k₀ c = σ P₀ ∧
      devLabel N (σ P₀) k₀ (c + ustep 0) = N.lv (σ P₀) k₀ := by
    constructor
    · rw [hdev c (by linarith), hC.per]
    · rw [hdev (c + ustep 0) (by linarith), ← add_assoc, add_right_comm, hC.per, hk₀ 0]
      simp
  have hsl : s ≤ ‖latZ c‖ :=
    le_of_closing hP hsep h6 (d := m₀ - 1 - √3)
      (fun v hv => not_lt.1 fun hlt => hv (hcone5 v hlt)) hC.ne (by linarith)
      (margin_arith hl3 (by linarith)) hclose
  have hl : 4644 ≤ ‖latZ c‖ := le_trans hs hsl
  -- the band at radius `m₀ - 2 - √3`
  have hconeR : ∀ v : Fin N.V, edist (N.vtxPt hP.1 (σ P₀)) (N.vtxPt hP.1 v) <
      ENNReal.ofReal (m₀ - 2 - √3) → N.deg v = 6 := fun v hv =>
    hcone5 v (lt_of_lt_of_le hv (ENNReal.ofReal_le_ofReal (by linarith)))
  have hband : (‖latZ c‖ / 2 + 1) ^ 2 + (M₀ - 4 * ‖latZ c‖ + 1 + √3 / 3) ^ 2 ≤
      (m₀ - 2 - √3 - 1) ^ 2 :=
    band_arith (by linarith) (by linarith) (by linarith) (by linarith)
  have hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < m₀ - 2 - √3 → ‖latZ u₂‖ < m₀ - 2 - √3 →
      devLabel N (σ P₀) k₀ u₁ = devLabel N (σ P₀) k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c := by
    intro u₁ u₂ h1 h2 e
    rw [hdev u₁ (by linarith), hdev u₂ (by linarith)] at e
    obtain ⟨n, hn⟩ := cyl_embedded h hC hH (hdeepP u₁ (by linarith)) (hdeepP u₂ (by linarith)) e
    exact ⟨n, by rw [← hn]; abel⟩
  have hpole : ∀ u : ℤ × ℤ, ‖latZ u‖ < m₀ - 2 - √3 →
      |bandY c (latZ u)| < M₀ - 4 * ‖latZ c‖ + 1 + √3 / 3 → devLabel N (σ P₀) k₀ u ≠ h₀ := by
    intro u hu hy
    rw [hdev u (by linarith)]
    obtain ⟨b1, b2⟩ := abs_lt.1 hy
    refine hC.ne_hub h (by linarith) ho₁ hoh ?_ ?_
    · rw [ht_add, ← hy₀]; linarith
    · rw [ht_add', htop]; linarith
  have hbl : ∀ u : ℤ × ℤ, |bandY c (latZ u)| ≤ M₀ - 4 * ‖latZ c‖ + 1 + √3 / 3 →
      bandLabel N (σ P₀) k₀ c u = σ (P₀ + u) := by
    intro u hu
    have hn := norm_shift_le hc (by linarith) hband (n := bandShift c u)
      (by linarith [abs_bandX_rep_le hc u]) hu
    rw [bandLabel_eq h h6 hconeR hc (by linarith) hclose hband hu hn,
      hdev (u - bandShift c u • c) (by linarith),
      show P₀ + u = P₀ + (u - bandShift c u • c) + bandShift c u • c by abel, hC.per_zsmul]
  -- the strip from cylinder height `4ℓ`
  obtain ⟨t₂, ht₂⟩ : ∃ t : ℝ, t = 4 * ‖latZ c‖ - y₀ := ⟨_, rfl⟩
  have hz₀ : bandY c (latZ c / ‖latZ c‖ * ((t₂ : ℂ) * Complex.I)) = t₂ := by
    rw [bandY_strip hc, Complex.mul_I_im, Complex.ofReal_re]
  refine ⟨hsl, P₀, k₀, m₀ - 2 - √3, M₀ - 4 * ‖latZ c‖ + 1 + √3 / 3,
    latZ c / ‖latZ c‖ * ((t₂ : ℂ) * Complex.I), h6, hconeR, by linarith, hclose, hband, hembc, hpole,
    by rw [hz₀]; linarith, by rw [hz₀, ← hHs]; linarith, by rw [hz₀, ← hy₀]; linarith,
    fun w hw => hdev w (by linarith), hbl⟩
end

end FixedSep.LongCyl
