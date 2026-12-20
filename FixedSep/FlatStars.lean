import FixedSep.OuterFan

/-!
# E4 packet 7: flat stars

(Fs) of the E4-rest plan: at a vertex `x` whose disc of radius `ρ + 1 + √3/3`, `ρ ≥ 40`, is cone-free, embedded in
every frame and avoids the pole `h₀` of the uniformizer `f`, the chord triangles of `f` on the star of `x` are
positively oriented with angles within `1/4` of `π/3`, each sums to `π`, and the star is flat. In the lattice chart of
frame `k`, `f` is holomorphic and injective on the disc of radius `ρ` (`disc_latChart_of_disc`), and the star face `k`
is the image of the unit triangle `0, 1, ω`, so `face_angles` at `p = 1`, `t = 1/40` gives the angles;
`chordStar_flat` gives the flat star and `chordAngle_sum` the face sums. The disc at `ρ = 40` comes from the flat
distances to the cone points and to `h₀` (`bulk_hyps_of_flatSep`).

* `starFace_angles`: the corner ratios and chord angles of each star face of `x`;
* `face_angles_at`: the same on every face at `x`, at every corner;
* `face_sum_at`: the chord angles of each face at `x` sum to `π`;
* `star_flat_at`: the chord angles at `x` sum to `2π`;
* `disc_of_far`: the disc at `ρ = 40` about a vertex at flat distance at least `128 + √3` from every cone point and
  `41 + √3/3` from `h₀`, in a net whose cone points are `s ≥ 86` apart.
-/

set_option autoImplicit false

namespace FixedSep.FlatStars

noncomputable section

open FixedSep Net Complex Metric Set Fin.NatCast Seam LatChart LatDev ConeChart ConeNet OuterFan NetDiscs
open scoped Real

variable {N : Net}

/-- **The angles of a star face.** At a vertex `x` whose disc of radius `ρ + 1 + √3/3`, `ρ ≥ 40`, is cone-free,
embedded in every frame and avoids the pole `h₀`, every corner ratio of `f`'s chord triangle on the star face `k` of
`x` has positive imaginary part and its chord angle is within `1/4` of `π/3`. -/
theorem starFace_angles {hP : N.IsPrimeSixNet} {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ}
    (hU : IsUniformizer hP h₀ Z f) {x : Fin N.V} {ρ : ℝ} (hρ : 40 ≤ ρ)
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 v) < ENNReal.ofReal (ρ + 1 + √3 / 3) →
      N.deg v = 6)
    (hemb : ∀ k₀ : ℕ, Set.InjOn (latChart hP.1 (devLabel N x k₀)) (ball 0 (ρ + 1 + √3 / 3)))
    (hhub : ENNReal.ofReal (ρ + 1 + √3 / 3) ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 h₀)) (k : ℕ) (j : Fin 3) :
    0 < (cornerRatio (fun v => f (N.vtxPt hP.1 v)) (N.starFace x k) j).im ∧
      |chordAngle (fun v => f (N.vtxPt hP.1 v)) (N.starFace x k) j - π / 3| ≤ 1 / 4 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h6 : N.deg x = 6 := hcone x (by rw [edist_self]; exact ENNReal.ofReal_pos.2 (by linarith))
  obtain ⟨hZ, hinj⟩ := disc_latChart_of_disc hU h6 hcone (hemb k) hhub (ρ := ρ) le_rfl
  set X : Fin 3 → ℂ := fun i => f (N.vtxPt hP.1 (corner (N.starFace x k) i)) with hXd
  have hW : ∀ i, (![0, 1, ω] : Fin 3 → ℂ) i ∈ sec (π / 3) := by
    intro i
    fin_cases i
    · simpa [latPt] using latPt_mem_sec (x := 0) (y := 0) le_rfl le_rfl
    · simpa [latPt] using latPt_mem_sec (x := 1) (y := 0) zero_le_one le_rfl
    · simpa [latPt] using latPt_mem_sec (x := 0) (y := 1) le_rfl zero_le_one
  have hW1 : ∀ i, (![0, 1, ω] : Fin 3 → ℂ) i = 0 ∨ 1 ≤ ‖(![0, 1, ω] : Fin 3 → ℂ) i‖ := by
    intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (by simp)
    · exact Or.inr (by simp [norm_ω])
  have heq : (![0, 1, ω] : Fin 3 → ℂ) 2 - (![0, 1, ω] : Fin 3 → ℂ) 0 =
      ω * ((![0, 1, ω] : Fin 3 → ℂ) 1 - (![0, 1, ω] : Fin 3 → ℂ) 0) := by simp
  have hunit : ‖(![0, 1, ω] : Fin 3 → ℂ) 1 - (![0, 1, ω] : Fin 3 → ℂ) 0‖ = 1 := by simp
  have hu : ∀ i, ‖(1 : ℂ) * (![0, 1, ω] : Fin 3 → ℂ) i ^ ((1 : ℝ) : ℂ)‖ ≤ 1 / 40 * ρ := by
    intro i
    rw [ofReal_one, cpow_one, one_mul]
    have : ‖(![0, 1, ω] : Fin 3 → ℂ) i‖ ≤ 1 := by fin_cases i <;> simp [norm_ω]
    linarith
  have h0 : latChart hP.1 (devLabel N x k) 0 = N.vtxPt hP.1 x := latChart_devLabel_zero hP.1
  have h1 : latChart hP.1 (devLabel N x k) 1 = N.vtxPt hP.1 (N.lv x k) := by
    have e := latChart_latZ_vtxPt hP.1 (devLabel N x k) (ustep 0)
    rw [latZ_ustep, DiscBound.devLabel_ustep] at e
    simpa using e
  have h2 : latChart hP.1 (devLabel N x k) ω = N.vtxPt hP.1 (N.lv x (k + 1)) := by
    have e := latChart_latZ_vtxPt hP.1 (devLabel N x k) (ustep 1)
    rw [latZ_ustep, DiscBound.devLabel_ustep] at e
    simpa using e
  have hX : ∀ i, X i = (f ∘ latChart hP.1 (devLabel N x k)) ((1 : ℂ) * (![0, 1, ω] : Fin 3 → ℂ) i ^ ((1 : ℝ) : ℂ)) := by
    intro i
    rw [ofReal_one, cpow_one, one_mul]
    fin_cases i
    · simp [hXd, h0, corner, Net.starFace]
    · simp [hXd, h1, corner, Net.starFace]
    · simp [hXd, h2, corner, Net.starFace]
  have hfa := face_angles (r := ρ) (t := 1 / 40) (p := 1) (c := 1) (X := X) hZ hinj (by linarith) (by norm_num)
    le_rfl le_rfl (by norm_num) one_ne_zero hW hW1 heq hunit hu hX j
  have e : cornerRatio (fun v => f (N.vtxPt hP.1 v)) (N.starFace x k) j =
      (X (j + 2) - X j) / (X (j + 1) - X j) := rfl
  rw [chordAngle_eq_arg (by rw [e]; exact hfa.1), e]
  exact ⟨hfa.1, hfa.2.trans (le_of_eq (by ring))⟩

/-- **The angles at every face of the star**: under the hypotheses of `starFace_angles`, every corner ratio of `f`'s
chord triangle on a face of `N` at `x` has positive imaginary part and its chord angle is within `1/4` of `π/3`. -/
theorem face_angles_at {hP : N.IsPrimeSixNet} {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ}
    (hU : IsUniformizer hP h₀ Z f) {x : Fin N.V} {ρ : ℝ} (hρ : 40 ≤ ρ)
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 v) < ENNReal.ofReal (ρ + 1 + √3 / 3) →
      N.deg v = 6)
    (hemb : ∀ k₀ : ℕ, Set.InjOn (latChart hP.1 (devLabel N x k₀)) (ball 0 (ρ + 1 + √3 / 3)))
    (hhub : ENNReal.ofReal (ρ + 1 + √3 / 3) ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 h₀))
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) {a : Fin 3} (hga : N.faceVertex g a = x) (i : Fin 3) :
    0 < (cornerRatio (fun v => f (N.vtxPt hP.1 v)) g i).im ∧
      |chordAngle (fun v => f (N.vtxPt hP.1 v)) g i - π / 3| ≤ 1 / 4 := by
  obtain ⟨m, -, hm⟩ := exists_starFace_of_faceVertex (isTriSurface_of_isPrimeSixNet hP) hg hga
  have e1 := cornerRatio_rot (φ := id) (r := a) hm (fun v => f (N.vtxPt hP.1 v)) (i - a)
  have e2 := TubeNet.chordAngle_rot (φ := id) (r := a) hm (fun v => f (N.vtxPt hP.1 v)) (i - a)
  rw [sub_add_cancel] at e1 e2
  rw [e1, e2]
  exact starFace_angles hU hρ hcone hemb hhub m (i - a)

/-- **Each face of the star sums to `π`**: under the hypotheses of `starFace_angles`, the chord angles of `f` on a
face of `N` at `x` sum to `π` (the corner ratios at corners `0` and `1` have positive imaginary parts, so the three
chord sides are positive, and the chord angle at corner `0` lies in `(0, π)`, so the sides are strict). -/
theorem face_sum_at {hP : N.IsPrimeSixNet} {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ}
    (hU : IsUniformizer hP h₀ Z f) {x : Fin N.V} {ρ : ℝ} (hρ : 40 ≤ ρ)
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 v) < ENNReal.ofReal (ρ + 1 + √3 / 3) →
      N.deg v = 6)
    (hemb : ∀ k₀ : ℕ, Set.InjOn (latChart hP.1 (devLabel N x k₀)) (ball 0 (ρ + 1 + √3 / 3)))
    (hhub : ENNReal.ofReal (ρ + 1 + √3 / 3) ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 h₀))
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) {a : Fin 3} (hga : N.faceVertex g a = x) :
    ∑ j, chordAngle (fun v => f (N.vtxPt hP.1 v)) g j = π := by
  have h0 := (face_angles_at hU hρ hcone hemb hhub hg hga 0).1
  have h1 := (face_angles_at hU hρ hcone hemb hhub hg hga 1).1
  have hb := (face_angles_at hU hρ hcone hemb hhub hg hga 0).2
  set F : Fin N.V → ℂ := fun v => f (N.vtxPt hP.1 v) with hF
  have e0 : cornerRatio F g 0 = (F g.2.2 - F g.1) / (F g.2.1 - F g.1) := rfl
  have e1 : cornerRatio F g 1 = (F g.1 - F g.2.1) / (F g.2.2 - F g.2.1) := rfl
  rw [e0] at h0
  rw [e1] at h1
  obtain ⟨ha0, hb0⟩ := Seam.ne_zero_of_im_div_pos h0
  obtain ⟨ha1, -⟩ := Seam.ne_zero_of_im_div_pos h1
  have ec : chordAngle F g 0 = triAngle ‖F g.2.1 - F g.2.2‖ ‖F g.2.2 - F g.1‖ ‖F g.1 - F g.2.1‖ := rfl
  have hsin : 0 < Real.sin (chordAngle F g 0) := by
    obtain ⟨hlo, hhi⟩ := abs_le.1 hb
    have hπ3 := Real.pi_gt_three
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hT : TriStrict ‖F g.2.1 - F g.2.2‖ ‖F g.2.2 - F g.1‖ ‖F g.1 - F g.2.1‖ :=
    triStrict_of_sin_pos (norm_pos_iff.2 (sub_ne_zero.2 (sub_ne_zero.1 ha1).symm)) (norm_pos_iff.2 hb0)
      (norm_pos_iff.2 (sub_ne_zero.2 (sub_ne_zero.1 ha0).symm)) (by rw [← ec]; exact hsin)
  rw [Fin.sum_univ_three]
  exact chordAngle_sum F g hT

/-- **The star is flat**: under the hypotheses of `starFace_angles`, the chord angles of `f` at `x` sum to `2π`. -/
theorem star_flat_at {hP : N.IsPrimeSixNet} {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ}
    (hU : IsUniformizer hP h₀ Z f) {x : Fin N.V} {ρ : ℝ} (hρ : 40 ≤ ρ)
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 v) < ENNReal.ofReal (ρ + 1 + √3 / 3) →
      N.deg v = 6)
    (hemb : ∀ k₀ : ℕ, Set.InjOn (latChart hP.1 (devLabel N x k₀)) (ball 0 (ρ + 1 + √3 / 3)))
    (hhub : ENNReal.ofReal (ρ + 1 + √3 / 3) ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 h₀)) :
    (N.faces.map fun g => ∑ j, if N.faceVertex g j = x then chordAngle (fun v => f (N.vtxPt hP.1 v)) g j
      else 0).sum = 2 * π := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h6 : N.deg x = 6 := hcone x (by rw [edist_self]; exact ENNReal.ofReal_pos.2 (by linarith))
  refine chordStar_flat (isTriSurface_of_isPrimeSixNet hP) _ x h6.le
    (fun k _ => (starFace_angles hU hρ hcone hemb hhub k 0).1) (fun k _ => ?_)
  obtain ⟨-, hhi⟩ := abs_le.1 (starFace_angles hU hρ hcone hemb hhub k 0).2
  have hπ3 := Real.pi_gt_three
  linarith

/-- **The disc at `ρ = 40`**: in a net whose cone points are `s ≥ 86` apart, a vertex at flat distance at least
`128 + √3` from every cone point and at least `41 + √3/3` from `h₀` meets the disc hypotheses of `starFace_angles` at
`ρ = 40` (`bulk_hyps_of_flatSep`). -/
theorem disc_of_far (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {s : ℝ} (hsep : N.FlatConeSeparated s) (hs : 86 ≤ s)
    {x : Fin N.V}
    (hd : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (128 + √3) ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c))
    (hh : ENNReal.ofReal (41 + √3 / 3) ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 h₀)) :
    (∀ v : Fin N.V, edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 v) < ENNReal.ofReal (40 + 1 + √3 / 3) →
      N.deg v = 6) ∧
      (∀ k₀ : ℕ, Set.InjOn (latChart hP.1 (devLabel N x k₀)) (ball 0 (40 + 1 + √3 / 3))) ∧
      ENNReal.ofReal (40 + 1 + √3 / 3) ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 h₀) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h32 : √3 < 2 := DiscBound.sqrt_three_lt_two
  obtain ⟨-, hc, he⟩ := bulk_hyps_of_flatSep hP hsep hd (ρ := 40) (by norm_num)
    (le_min (by linarith) (by linarith))
  refine ⟨hc, he, ?_⟩
  rw [show (40 : ℝ) + 1 + √3 / 3 = 41 + √3 / 3 by ring]
  exact hh

end

end FixedSep.FlatStars
