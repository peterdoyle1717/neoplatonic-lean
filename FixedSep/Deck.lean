import FixedSep.LatBand

/-!
# The deck motion of the lattice development (B2, part 1)

Two lattice points with the same developed label are related, near them, by a lattice motion
`w ↦ u' + rotZ k (w - u)`. A nontrivial rotation has its centre within three times the radius, and
there it puts a vertex into its own link; so on a cone-free disc of radius `3r + 5` a chart that is
not injective on the disc of radius `r` closes up along a lattice vector shorter than `2r + 2`.
-/

set_option autoImplicit false

namespace FixedSep.Deck

noncomputable section

open FixedSep Net Complex Fin.NatCast Seam LatChart LatDev LatBand
open scoped Real

variable {N : Net} {x₀ : Fin N.V} {k₀ : ℕ}

/-! ## The lattice rotations -/

/-- The rotation of the lattice by `k · 60°`: `(p, r) ↦ p • ustep k + r • ustep (k + 1)`. -/
def rotZ (k : Fin 6) (v : ℤ × ℤ) : ℤ × ℤ := v.1 • ustep k + v.2 • ustep (k + 1)

theorem rotZ_add (k : Fin 6) (v w : ℤ × ℤ) : rotZ k (v + w) = rotZ k v + rotZ k w := by
  simp only [rotZ, Prod.fst_add, Prod.snd_add, add_smul]
  abel

theorem rotZ_zsmul (k : Fin 6) (n : ℤ) (v : ℤ × ℤ) : rotZ k (n • v) = n • rotZ k v := by
  simp only [rotZ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add]

theorem rotZ_zero_right (k : Fin 6) : rotZ k 0 = 0 := by
  simp [rotZ]

theorem rotZ_zero_left (v : ℤ × ℤ) : rotZ 0 v = v := by
  obtain ⟨p, r⟩ := v
  simp [rotZ, ustep]

theorem rotZ_ustep (k i : Fin 6) : rotZ k (ustep i) = ustep (i + k) := by
  fin_cases k <;> fin_cases i <;> simp [rotZ, ustep]

theorem latZ_rotZ (k : Fin 6) (v : ℤ × ℤ) : latZ (rotZ k v) = ω ^ (k : ℕ) * latZ v := by
  rw [rotZ, latZ_add, latZ_zsmul, latZ_zsmul, latZ_ustep, latZ_ustep_succ, latZ_eq]
  push_cast
  ring

theorem rotZ_secPt (k j : Fin 6) (a b : ℕ) : rotZ k (secPt j a b) = secPt (j + k) a b := by
  rw [secPt, secPt, rotZ_add, rotZ_zsmul, rotZ_zsmul, rotZ_ustep, rotZ_ustep, add_right_comm j 1 k]

theorem rotZ_zz (k j : Fin 6) (a b m : ℕ) : rotZ k (zz j a b m) = zz (j + k) a b m :=
  rotZ_secPt k j _ _

/-! ## The deck motion near a repeated label -/

/-- **The rotated star step.** If `φ v' = φ v` and the labels of one pair of neighbours
`v' + ustep (j + k)` and `v + ustep j` agree, they agree around the whole star. -/
theorem star_rot_eq (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {v v' : ℤ × ℤ} {k : Fin 6} (hv : ‖latZ v‖ < R) (hv' : ‖latZ v'‖ < R)
    (e0 : devLabel N x₀ k₀ v' = devLabel N x₀ k₀ v) {j : Fin 6}
    (ej : devLabel N x₀ k₀ (v' + ustep (j + k)) = devLabel N x₀ k₀ (v + ustep j)) (i : Fin 6) :
    devLabel N x₀ k₀ (v' + ustep (i + k)) = devLabel N x₀ k₀ (v + ustep i) := by
  have hφ := isLatChart_meetFaces h h6 hcone (k₀ := k₀)
  obtain ⟨k₁, -, hk₁⟩ := exists_lv_eq h.1 hφ (mem_latInt_meetFaces hv) (h.2.1 _)
  obtain ⟨k₂, -, hk₂⟩ := exists_lv_eq h.1 hφ (mem_latInt_meetFaces hv') (h.2.1 _)
  have hd := deg_devLabel h h6 hcone (k₀ := k₀) v hv
  rw [e0] at hk₂
  have hL := h.2.1 (devLabel N x₀ k₀ v)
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

/-- **The deck rotation at a repeated label**: if `φ u' = φ u`, the stars of `u` and `u'` match up
to a rotation by `k · 60°`. -/
theorem exists_star_rot (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {u u' : ℤ × ℤ} (hu : ‖latZ u‖ < R) (hu' : ‖latZ u'‖ < R)
    (e : devLabel N x₀ k₀ u' = devLabel N x₀ k₀ u) :
    ∃ k : Fin 6, ∀ i : Fin 6,
      devLabel N x₀ k₀ (u' + ustep (i + k)) = devLabel N x₀ k₀ (u + ustep i) := by
  have hφ := isLatChart_meetFaces h h6 hcone (k₀ := k₀)
  obtain ⟨k₁, -, hk₁⟩ := exists_lv_eq h.1 hφ (mem_latInt_meetFaces hu) (h.2.1 _)
  obtain ⟨k₂, -, hk₂⟩ := exists_lv_eq h.1 hφ (mem_latInt_meetFaces hu') (h.2.1 _)
  have hd := deg_devLabel h h6 hcone (k₀ := k₀) u hu
  rw [e] at hk₂
  have hL := h.2.1 (devLabel N x₀ k₀ u)
  refine ⟨((k₁ + 5 * k₂ : ℕ) : Fin 6), fun i => ?_⟩
  have b1 := hk₁ i.val
  have b2 := hk₂ (i + ((k₁ + 5 * k₂ : ℕ) : Fin 6)).val
  rw [Fin.cast_val_eq_self] at b1 b2
  rw [← b1, ← b2, lv_eq_lv_iff h.1 hL, hd, Fin.val_add, Fin.val_natCast]
  omega

/-- **Propagation of the deck motion.** If `φ u' = φ u` with the stars matching up to the rotation
`k`, then `w` and its image `u' + rotZ k (w - u)` have the same label and matching stars, whenever
`u`, `u'`, `w` and the image lie in the closed disc of radius `R - 1`. -/
theorem devLabel_deck_eq (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {u u' : ℤ × ℤ} {k : Fin 6} (hu : ‖latZ u‖ + 1 ≤ R) (hu' : ‖latZ u'‖ + 1 ≤ R)
    (e0 : devLabel N x₀ k₀ u' = devLabel N x₀ k₀ u)
    (hstar : ∀ i, devLabel N x₀ k₀ (u' + ustep (i + k)) = devLabel N x₀ k₀ (u + ustep i))
    {w : ℤ × ℤ} (hw : ‖latZ w‖ + 1 ≤ R) (hgw : ‖latZ (u' + rotZ k (w - u))‖ + 1 ≤ R) :
    devLabel N x₀ k₀ (u' + rotZ k (w - u)) = devLabel N x₀ k₀ w ∧
      ∀ i, devLabel N x₀ k₀ (u' + rotZ k (w - u) + ustep (i + k)) =
        devLabel N x₀ k₀ (w + ustep i) := by
  obtain ⟨j, a, b, hab⟩ := exists_secPt (w - u)
  have hw' : ‖latZ (secPt j a b + u)‖ + 1 ≤ R := by
    rwa [← hab, sub_add_cancel]
  have hgw' : ‖latZ (secPt (j + k) a b + u')‖ + 1 ≤ R := by
    rw [← rotZ_secPt, ← hab, add_comm (rotZ k (w - u)) u']
    exact hgw
  have key : ∀ m ≤ a + b,
      devLabel N x₀ k₀ (u' + rotZ k (zz j a b m)) = devLabel N x₀ k₀ (u + zz j a b m) ∧
        ∃ i, devLabel N x₀ k₀ (u' + rotZ k (zz j a b m) + ustep (i + k)) =
          devLabel N x₀ k₀ (u + zz j a b m + ustep i) := by
    intro m hm
    induction m with
    | zero =>
      rw [zz_zero, rotZ_zero_right, add_zero, add_zero]
      exact ⟨e0, 0, hstar 0⟩
    | succ m ih =>
      obtain ⟨e1, i, ei⟩ := ih (by omega)
      have hpos : 0 < a + b := by omega
      have hv : ‖latZ (u + zz j a b m)‖ < R := by
        have := norm_zz_add_lt j hpos (m := m) (by omega) hu hw'
        rwa [add_comm] at this
      have hv' : ‖latZ (u' + rotZ k (zz j a b m))‖ < R := by
        have := norm_zz_add_lt (j + k) hpos (m := m) (by omega) hu' hgw'
        rwa [← rotZ_zz, add_comm] at this
      have hs := star_rot_eq h h6 hcone hv hv' e1 ei
      have step : ∀ i₀ : Fin 6, zz j a b (m + 1) = zz j a b m + ustep i₀ →
          devLabel N x₀ k₀ (u' + rotZ k (zz j a b (m + 1))) =
              devLabel N x₀ k₀ (u + zz j a b (m + 1)) ∧
            ∃ i, devLabel N x₀ k₀ (u' + rotZ k (zz j a b (m + 1)) + ustep (i + k)) =
              devLabel N x₀ k₀ (u + zz j a b (m + 1) + ustep i) := by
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
  rw [zz_end, ← hab, add_sub_cancel] at e1 ei
  have hwR : ‖latZ w‖ < R := by linarith
  have hgwR : ‖latZ (u' + rotZ k (w - u))‖ < R := by linarith
  exact ⟨e1, star_rot_eq h h6 hcone hwR hgwR e1 ei⟩

/-! ## Short lattice vectors and the rotation centre -/

/-- A nonzero lattice vector shorter than `√3` is a unit step. -/
theorem exists_ustep_of_norm_lt {d : ℤ × ℤ} (hd : d ≠ 0) (h : ‖latZ d‖ < √3) :
    ∃ i : Fin 6, d = ustep i := by
  have h2 : ‖latZ d‖ ^ 2 < 3 := by
    have := pow_lt_pow_left₀ h (norm_nonneg _) (two_ne_zero)
    rwa [sqrt3_sq] at this
  have hR : ((d.1 : ℝ) ^ 2 + d.1 * d.2 + d.2 ^ 2) < 3 := by
    have e := norm_latPt_sq d.1 d.2
    rw [show latPt d.1 d.2 = latZ d from rfl] at e
    linarith
  have hQ : d.1 ^ 2 + d.1 * d.2 + d.2 ^ 2 < 3 := by exact_mod_cast hR
  obtain ⟨p, q⟩ := d
  simp only at hQ
  have hp1 : p ≤ 1 := by nlinarith [sq_nonneg (p + 2 * q)]
  have hp2 : -1 ≤ p := by nlinarith [sq_nonneg (p + 2 * q)]
  have hq1 : q ≤ 1 := by nlinarith [sq_nonneg (2 * p + q)]
  have hq2 : -1 ≤ q := by nlinarith [sq_nonneg (2 * p + q)]
  interval_cases p <;> interval_cases q <;>
    first
    | exact absurd rfl hd
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
    | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩
    | (exfalso; norm_num at hQ)

theorem one_le_norm_one_sub_ω_pow {k : Fin 6} (hk : k ≠ 0) : 1 ≤ ‖1 - ω ^ (k : ℕ)‖ := by
  have h3 := ω_pow_three
  have h2 := ω_sq
  fin_cases k
  · exact absurd rfl hk
  · show 1 ≤ ‖1 - ω ^ 1‖
    rw [pow_one, norm_sub_rev, norm_ω_sub_one]
  · show 1 ≤ ‖1 - ω ^ 2‖
    rw [h2, show (1 : ℂ) - (ω - 1) = 2 - ω by ring]
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    norm_num
  · show 1 ≤ ‖1 - ω ^ 3‖
    rw [h3, show (1 : ℂ) - -1 = 2 by ring]
    norm_num
  · show 1 ≤ ‖1 - ω ^ 4‖
    rw [show ω ^ 4 = ω ^ 3 * ω by ring, h3, show (1 : ℂ) - -1 * ω = 1 + ω by ring]
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    norm_num
  · show 1 ≤ ‖1 - ω ^ 5‖
    rw [show ω ^ 5 = ω ^ 3 * ω ^ 2 by ring, h3, h2, show (1 : ℂ) - -1 * (ω - 1) = ω by ring,
      norm_ω]

/-- The deck motion about its centre `c = (latZ u' - ω^k latZ u) / (1 - ω^k)`: a rotation by
`ω^k`. -/
theorem latZ_deck_sub_centre {u u' : ℤ × ℤ} {k : Fin 6} (hk : k ≠ 0) (w : ℤ × ℤ) :
    latZ (u' + rotZ k (w - u)) - (latZ u' - ω ^ (k : ℕ) * latZ u) / (1 - ω ^ (k : ℕ)) =
      ω ^ (k : ℕ) * (latZ w - (latZ u' - ω ^ (k : ℕ) * latZ u) / (1 - ω ^ (k : ℕ))) := by
  have hn := one_le_norm_one_sub_ω_pow hk
  have hne : (1 : ℂ) - ω ^ (k : ℕ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hn
    norm_num at hn
  rw [latZ_add, latZ_rotZ, latZ_sub]
  field_simp
  ring

/-- **The centre is near the points**: `|c - latZ u| ≤ |latZ u' - latZ u|`, as `|1 - ω^k| ≥ 1`. -/
theorem norm_centre_sub_le {u u' : ℤ × ℤ} {k : Fin 6} (hk : k ≠ 0) :
    ‖(latZ u' - ω ^ (k : ℕ) * latZ u) / (1 - ω ^ (k : ℕ)) - latZ u‖ ≤ ‖latZ u' - latZ u‖ := by
  have hn := one_le_norm_one_sub_ω_pow hk
  have hne : (1 : ℂ) - ω ^ (k : ℕ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hn
    norm_num at hn
  have e : (latZ u' - ω ^ (k : ℕ) * latZ u) / (1 - ω ^ (k : ℕ)) - latZ u =
      (latZ u' - latZ u) / (1 - ω ^ (k : ℕ)) := by
    field_simp
    ring
  rw [e, norm_div]
  exact div_le_self (norm_nonneg _) hn

/-! ## The deck motion is a translation -/

/-- **The deck motion is a translation.** Two lattice points of norm `< ρ` with the same
label, on a cone-free disc of radius `R ≥ 3ρ + √3/3 + 1`: the development closes up along their
difference. -/
theorem devLabel_close_of_eq (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {ρ : ℝ} (hρ : 3 * ρ + √3 / 3 + 1 ≤ R) {u u' : ℤ × ℤ}
    (hu : ‖latZ u‖ < ρ) (hu' : ‖latZ u'‖ < ρ)
    (e : devLabel N x₀ k₀ u' = devLabel N x₀ k₀ u) :
    devLabel N x₀ k₀ (u' - u) = x₀ ∧ devLabel N x₀ k₀ (u' - u + ustep 0) = N.lv x₀ k₀ := by
  have h3 : 0 < √3 := sqrt3_pos
  have hu1 : ‖latZ u‖ + 1 ≤ R := by linarith [norm_nonneg (latZ u')]
  have hu1' : ‖latZ u'‖ + 1 ≤ R := by linarith [norm_nonneg (latZ u)]
  obtain ⟨k, hk⟩ := exists_star_rot h h6 hcone (k₀ := k₀) (by linarith) (by linarith) e
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : ‖latZ (0 : ℤ × ℤ)‖ + 1 ≤ R := by
      rw [latZ_zero, norm_zero]
      linarith [norm_nonneg (latZ u)]
    have ht : ‖latZ (u' + rotZ 0 (0 - u))‖ + 1 ≤ R := by
      rw [rotZ_zero_left, zero_sub, ← sub_eq_add_neg, latZ_sub]
      linarith [norm_sub_le (latZ u') (latZ u)]
    obtain ⟨e1, e2⟩ := devLabel_deck_eq h h6 hcone hu1 hu1' e hk h0 ht
    rw [rotZ_zero_left, zero_sub, ← sub_eq_add_neg] at e1 e2
    refine ⟨by rw [e1, devLabel_zero], ?_⟩
    have := e2 0
    rwa [add_zero, zero_add, devLabel_ustep_zero] at this
  · exfalso
    have hkv : (k : ℕ) ≠ 0 := fun h0 => hk0 (Fin.ext h0)
    set c : ℂ := (latZ u' - ω ^ (k : ℕ) * latZ u) / (1 - ω ^ (k : ℕ)) with hc
    have hcu : ‖c - latZ u‖ ≤ ‖latZ u' - latZ u‖ := norm_centre_sub_le hk0
    have hcn : ‖c‖ < 3 * ρ := by
      have a1 := norm_add_le (c - latZ u) (latZ u)
      rw [sub_add_cancel] at a1
      have a2 := norm_sub_le (latZ u') (latZ u)
      linarith
    obtain ⟨T, hT⟩ := exists_latZ_near c
    have hTn : ‖latZ T‖ + 1 ≤ R := by
      have a1 := norm_sub_le c (c - latZ T)
      rw [sub_sub_cancel] at a1
      linarith
    have hgT : latZ (u' + rotZ k (T - u)) - c = ω ^ (k : ℕ) * (latZ T - c) :=
      latZ_deck_sub_centre hk0 T
    have hgTc : ‖latZ (u' + rotZ k (T - u)) - c‖ ≤ √3 / 3 := by
      rw [hgT, norm_mul, norm_ω_pow, one_mul, norm_sub_rev]
      exact hT
    have hgTn : ‖latZ (u' + rotZ k (T - u))‖ + 1 ≤ R := by
      have a1 := norm_add_le (latZ (u' + rotZ k (T - u)) - c) c
      rw [sub_add_cancel] at a1
      linarith
    obtain ⟨e1, e2⟩ := devLabel_deck_eq h h6 hcone hu1 hu1' e hk hTn hgTn
    have hφ := isLatChart_meetFaces h h6 hcone (k₀ := k₀)
    have hTR : ‖latZ T‖ < R := by linarith
    obtain ⟨kT, -, hkT⟩ := exists_lv_eq h.1 hφ (mem_latInt_meetFaces hTR) (h.2.1 _)
    have hL := h.2.1 (devLabel N x₀ k₀ T)
    by_cases hTT : u' + rotZ k (T - u) = T
    · -- the centre is the lattice point `T`: the star of `T` is rotated onto itself
      have a := e2 0
      rw [hTT, zero_add] at a
      have b1 := hkT k.val
      have b0 := hkT 0
      rw [Fin.cast_val_eq_self] at b1
      rw [Nat.cast_zero, add_zero] at b0
      rw [← b1, ← b0, lv_eq_lv_iff h.1 hL, deg_devLabel h h6 hcone T hTR] at a
      have := k.isLt
      omega
    · -- the image of `T` is a neighbour of `T` with the same label
      have hd : u' + rotZ k (T - u) - T ≠ 0 := sub_ne_zero.2 hTT
      have hdn : ‖latZ (u' + rotZ k (T - u) - T)‖ < √3 := by
        have e3 : latZ (u' + rotZ k (T - u) - T) = (ω ^ (k : ℕ) - 1) * (latZ T - c) := by
          rw [latZ_sub]
          linear_combination hgT
        rw [e3, norm_mul]
        have a1 : ‖ω ^ (k : ℕ) - 1‖ ≤ 2 := by
          have := norm_sub_le (ω ^ (k : ℕ)) 1
          rw [norm_ω_pow, norm_one] at this
          linarith
        have a2 : ‖latZ T - c‖ ≤ √3 / 3 := by rw [norm_sub_rev]; exact hT
        calc ‖ω ^ (k : ℕ) - 1‖ * ‖latZ T - c‖ ≤ 2 * (√3 / 3) :=
              mul_le_mul a1 a2 (norm_nonneg _) (by norm_num)
          _ < √3 := by linarith
      obtain ⟨i, hi⟩ := exists_ustep_of_norm_lt hd hdn
      have hTi : u' + rotZ k (T - u) = T + ustep i := by
        rw [← hi]
        abel
      rw [hTi] at e1
      have b := hkT i.val
      rw [Fin.cast_val_eq_self, e1] at b
      exact (lv_ne h.1 hL (kT + i.val)).1 b.symm

/-! ## The chart on the disc -/

theorem meetFaces_mono {r R : ℝ} (h : r ≤ R) : meetFaces r ⊆ meetFaces R :=
  fun _ ⟨hF, z, hz, hzr⟩ => ⟨hF, z, hz, hzr.trans_le h⟩

/-- The open disc of radius `r` lies in the closed region of the faces meeting it. -/
theorem ball_subset_latReg_meetFaces (r : ℝ) : Metric.ball (0 : ℂ) r ⊆ latReg (meetFaces r) := by
  intro w hw
  obtain ⟨ε, hε, F, hF, hFr⟩ := exists_face_ray w 1
  have hwF : InLatFace F w := by
    have := hFr 0 le_rfl hε.le
    rwa [Complex.ofReal_zero, zero_mul, add_zero] at this
  exact ⟨F, ⟨hF, w, hwF, mem_ball_zero_iff.1 hw⟩, hwF⟩

/-- The corners of the faces meeting the disc of radius `r` have norm `< r + 1`. -/
theorem norm_latZ_lt_of_mem_latVerts {r : ℝ} {a : ℤ × ℤ} (ha : a ∈ latVerts (meetFaces r)) :
    ‖latZ a‖ < r + 1 := by
  obtain ⟨F, ⟨hF, z, hz, hzr⟩, i, rfl⟩ := ha
  have a1 := norm_corner_sub_le_of_inLatFace hF hz i
  have a2 := norm_add_le (latZ (corner F i) - z) z
  rw [sub_add_cancel] at a2
  linarith

/-- **B2, part 1: a chart that is not injective closes up.** On a cone-free flat disc of radius
`R ≥ 3r + 5` about a degree-six vertex, if the chart is not injective on the disc of radius `r`,
the development closes up along a lattice vector `t ≠ 0` with `|t| < 2r + 2`. -/
theorem exists_close_of_not_injOn (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R r : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) (hr : 3 * r + 5 ≤ R)
    (hni : ¬ Set.InjOn (latChart h.1 (devLabel N x₀ k₀)) (Metric.ball 0 r)) :
    ∃ t : ℤ × ℤ, t ≠ 0 ∧ ‖latZ t‖ < 2 * r + 2 ∧
      devLabel N x₀ k₀ t = x₀ ∧ devLabel N x₀ k₀ (t + ustep 0) = N.lv x₀ k₀ := by
  by_contra hno
  apply hni
  rcases le_or_gt r 0 with hr0 | hr0
  · intro w hw
    rw [mem_ball_zero_iff] at hw
    exact absurd hw (not_lt.2 (hr0.trans (norm_nonneg w)))
  have h3 : √3 / 3 < 1 := by
    have : √3 < 3 := by
      rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hφ : IsLatChart N (devLabel N x₀ k₀) (meetFaces r) :=
    isLatChart_mono (isLatChart_meetFaces h h6 hcone) (meetFaces_mono (by linarith))
  refine (latChart_injOn h.1 hφ ?_).mono (ball_subset_latReg_meetFaces r)
  intro a ha b hb e
  by_contra hab
  have hna := norm_latZ_lt_of_mem_latVerts ha
  have hnb := norm_latZ_lt_of_mem_latVerts hb
  obtain ⟨c1, c2⟩ := devLabel_close_of_eq h h6 hcone (ρ := r + 1) (by linarith) hna hnb e.symm
  refine hno ⟨b - a, sub_ne_zero.2 (Ne.symm hab), ?_, c1, c2⟩
  rw [latZ_sub]
  linarith [norm_sub_le (latZ b) (latZ a)]

/-- **B2, part 1, the embedded disc**: no lattice vector `t ≠ 0` with `|t| < 2r + 2` along which the
development closes up, on a cone-free disc of radius `R ≥ 3r + 5`: the chart is injective on the
disc of radius `r`. -/
theorem injOn_latChart_of_noClose (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R r : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) (hr : 3 * r + 5 ≤ R)
    (hshort : ∀ t : ℤ × ℤ, t ≠ 0 → ‖latZ t‖ < 2 * r + 2 →
      ¬(devLabel N x₀ k₀ t = x₀ ∧ devLabel N x₀ k₀ (t + ustep 0) = N.lv x₀ k₀)) :
    Set.InjOn (latChart h.1 (devLabel N x₀ k₀)) (Metric.ball 0 r) := by
  by_contra hni
  obtain ⟨t, ht0, htr, hc⟩ := exists_close_of_not_injOn h h6 hcone hr hni
  exact hshort t ht0 htr hc


end

end FixedSep.Deck
