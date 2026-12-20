import FixedSep.CylCount

/-!
# E4 packet 5: the tube's sides and the hub-side end

(Sd) and (Hs) of the E4-rest plan, on a long cylinder `(σ, c, L₀, L₁)`, `ℓ = ‖c‖ ≥ 4644`, under the conclusions of
`band_of_long` and `tube_placed`: the strip height `H = H* − 8ℓ`, the band data at `x₀ = σ P₀`, and thresholds `T`,
`Tf` whose two-sided deep faces are those with centroid height in `(seamHt ℓ, H − seamHt ℓ)`. The vertices split into
deep, near and far: deep are the labels of band points whose six sector faces are two-sided deep; near and far are the
other vertices of the cylinder at levels up to and beyond its middle level, each with the cap of Lemma J at its end
(`exists_cap`, `cls`). Every face is the image of a two-sided deep band face or has all its corners near or all far; a
lattice face with a corner on the near seam has deep or near corner labels, and likewise far; and the deep vertices,
the corners of the deep images and the corner labels of the seam faces lie at height at least `4ℓ` from both ends of
the cylinder, so more than `3ℓ` from `h₀` and from every cone point.

* `isCornerOf_faceVertex`: each face vertex is a corner;
* `abs_im_corner_sub_centroidHt`: a corner of a lattice face is within `2/3` of its centroid in strip height;
* `im_corner_of_deep2`, `im_of_deep`, `deep_of_im`: the strip heights of deep faces and of deep stars;
* `band_of_im`: a point of strip height in `[0, H]` is a band point;
* `two_lt_of_ht`: a height below (above) `H*/2` is a level below (above) the middle level;
* `abs_ht_sub_le`: levels at most `cStep c` apart have heights at most `1` apart;
* `remote_of_ht`: a cylinder label at height at least `4ℓ` from both ends is more than `3ℓ` from `h₀` and from every
  cone point;
* `tube_sides`: (Sd) and (Hs).
-/

set_option autoImplicit false

namespace FixedSep.TubeSides

noncomputable section

open FixedSep Net Complex Seam LatChart LatDev LatBand FixedSep.EdgeForm FixedSep.SeamBand ThinCyl LongCyl Sweep
  SeamLoad Tube TubeNet Topo
open scoped Real

variable {N : Net}

/-- Each face vertex is a corner. -/
theorem isCornerOf_faceVertex (g : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) : IsCornerOf (N.faceVertex g j) g := by
  unfold IsCornerOf Net.faceVertex
  fin_cases j <;> simp

/-- A corner of a lattice face has strip height within `2/3` of the face's centroid. -/
theorem abs_im_corner_sub_centroidHt {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (z₀ : ℂ) {F : LatFace} (hF : IsLatFace F)
    (i : Fin 3) : |(stripPt c z₀ (corner F i)).im - centroidHt c z₀ F| ≤ 2 / 3 := by
  have h0 := abs_le.1 (abs_im_corner_sub_le hc z₀ hF 0 1)
  have h1 := abs_le.1 (abs_im_corner_sub_le hc z₀ hF 1 2)
  have h2 := abs_le.1 (abs_im_corner_sub_le hc z₀ hF 0 2)
  simp only [corner_zero, corner_one, corner_two] at h0 h1 h2
  unfold centroidHt
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  all_goals
    simp only [corner_zero, corner_one, corner_two]
    rw [abs_le]
    constructor <;> linarith

/-- The corners of a two-sided deep lattice face have strip heights in `(seamHt ℓ − 2/3, H − seamHt ℓ + 2/3)`. -/
theorem im_corner_of_deep2 {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) {z₀ : ℂ} {T Tf : ℤ} {H : ℝ}
    (hD : ∀ F : LatFace, Deep2 c T Tf F ↔
      seamHt ‖latZ c‖ < centroidHt c z₀ F ∧ centroidHt c z₀ F < H - seamHt ‖latZ c‖)
    {F : LatFace} (hF : IsLatFace F) (hd : Deep2 c T Tf F) (i : Fin 3) :
    seamHt ‖latZ c‖ - 2 / 3 < (stripPt c z₀ (corner F i)).im ∧
      (stripPt c z₀ (corner F i)).im < H - seamHt ‖latZ c‖ + 2 / 3 := by
  obtain ⟨h1, h2⟩ := (hD F).1 hd
  have h := abs_le.1 (abs_im_corner_sub_centroidHt hc z₀ hF i)
  constructor <;> linarith [h.1, h.2]

/-- A point whose six sector faces are two-sided deep has strip height in `(seamHt ℓ − 2/3, H − seamHt ℓ + 2/3)`. -/
theorem im_of_deep {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) {z₀ : ℂ} {T Tf : ℤ} {H : ℝ}
    (hD : ∀ F : LatFace, Deep2 c T Tf F ↔
      seamHt ‖latZ c‖ < centroidHt c z₀ F ∧ centroidHt c z₀ F < H - seamHt ‖latZ c‖)
    {u : ℤ × ℤ} (hu : ∀ k, Deep2 c T Tf (sector u k).1) :
    seamHt ‖latZ c‖ - 2 / 3 < (stripPt c z₀ u).im ∧ (stripPt c z₀ u).im < H - seamHt ‖latZ c‖ + 2 / 3 := by
  have h := im_corner_of_deep2 hc hD (isLatFace_sector u 0) (hu 0) (sector u 0).2
  rwa [(corner_sector u 0).1] at h

/-- A point of strip height in `[seamHt ℓ + 1, H − seamHt ℓ − 1]` has its six sector faces two-sided deep. -/
theorem deep_of_im {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) {z₀ : ℂ} {T Tf : ℤ} {H : ℝ}
    (hD : ∀ F : LatFace, Deep2 c T Tf F ↔
      seamHt ‖latZ c‖ < centroidHt c z₀ F ∧ centroidHt c z₀ F < H - seamHt ‖latZ c‖)
    {u : ℤ × ℤ} (h1 : seamHt ‖latZ c‖ + 1 ≤ (stripPt c z₀ u).im)
    (h2 : (stripPt c z₀ u).im ≤ H - seamHt ‖latZ c‖ - 1) (k : Fin 6) : Deep2 c T Tf (sector u k).1 := by
  have h := abs_le.1 (abs_im_corner_sub_centroidHt hc z₀ (isLatFace_sector u k) (sector u k).2)
  rw [(corner_sector u k).1] at h
  exact (hD _).2 ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

/-- A point of strip height in `[0, H]` is a band point: `|bandY| + 1 < Y`. -/
theorem band_of_im {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) {z₀ : ℂ} {H Y : ℝ} (hz₀ : -Y + 1 + √3 / 3 ≤ bandY c z₀)
    (hz₀H : bandY c z₀ + H + 1 + √3 / 3 ≤ Y) {u : ℤ × ℤ} (h0 : 0 ≤ (stripPt c z₀ u).im)
    (h1 : (stripPt c z₀ u).im ≤ H) : |bandY c (latZ u)| + 1 < Y := by
  rw [bandY_latZ_eq hc z₀ u]
  have h3 : (0 : ℝ) < √3 := by positivity
  have := abs_lt.2 (⟨by linarith, by linarith⟩ :
    -(Y - 1) < bandY c z₀ + (stripPt c z₀ u).im ∧ bandY c z₀ + (stripPt c z₀ u).im < Y - 1)
  linarith

/-- A height below `H*/2 = H/2 + 4ℓ` is a level below the middle level, and a height above it a level above. -/
theorem two_lt_of_ht {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) {L₀ L₁ x : ℤ} {H : ℝ}
    (hHe : √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) - 8 * ‖latZ c‖ = H) :
    (√3 * ((x : ℝ) - L₀) / (2 * ‖latZ c‖) < H / 2 + 4 * ‖latZ c‖ → 2 * x < L₀ + L₁) ∧
      (H / 2 + 4 * ‖latZ c‖ < √3 * ((x : ℝ) - L₀) / (2 * ‖latZ c‖) → L₀ + L₁ < 2 * x) := by
  have hk : 0 < √3 / (2 * ‖latZ c‖) := by positivity
  have e1 : √3 * ((x : ℝ) - L₀) / (2 * ‖latZ c‖) = √3 / (2 * ‖latZ c‖) * ((x : ℝ) - L₀) := by ring
  have e2 : H / 2 + 4 * ‖latZ c‖ = √3 / (2 * ‖latZ c‖) * (((L₁ : ℝ) - L₀) / 2) := by
    rw [← hHe]
    ring
  rw [e1, e2]
  constructor
  · intro h
    have := lt_of_mul_lt_mul_left h hk.le
    have : (2 * x : ℝ) < L₀ + L₁ := by linarith
    exact_mod_cast this
  · intro h
    have := lt_of_mul_lt_mul_left h hk.le
    have : (L₀ + L₁ : ℝ) < 2 * x := by linarith
    exact_mod_cast this

/-- Levels at most `cStep c` apart have heights at most `1` apart. -/
theorem abs_ht_sub_le {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) {L₀ x y : ℤ} (hxy : |x - y| ≤ cStep c) :
    |√3 * ((x : ℝ) - L₀) / (2 * ‖latZ c‖) - √3 * ((y : ℝ) - L₀) / (2 * ‖latZ c‖)| ≤ 1 := by
  have hS := sqrt3_mul_cStep_le hc
  have h3 : (0 : ℝ) < √3 := by positivity
  have e : √3 * ((x : ℝ) - L₀) / (2 * ‖latZ c‖) - √3 * ((y : ℝ) - L₀) / (2 * ‖latZ c‖) =
      √3 * ((x : ℝ) - y) / (2 * ‖latZ c‖) := by ring
  have hxy' : |(x : ℝ) - y| ≤ cStep c := by exact_mod_cast hxy
  rw [e, abs_div, abs_mul, abs_of_pos h3, abs_of_pos (by positivity : (0 : ℝ) < 2 * ‖latZ c‖),
    div_le_one (by positivity)]
  calc √3 * |(x : ℝ) - y| ≤ √3 * cStep c := mul_le_mul_of_nonneg_left hxy' h3.le
    _ ≤ 2 * ‖latZ c‖ := hS

/-- **The window lemma.** A cylinder label at height at least `4ℓ` from both ends is more than `3ℓ` from the hub `h₀`
and from every cone point: a cone point within `3ℓ` of it, or `o₁` within `3ℓ + s/4`, would lie within `4ℓ − 1 − √3`
(`IsCyl.hcone`). -/
theorem remote_of_ht (hP : N.IsPrimeSixNet) {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ}
    (hC : IsCyl N σ c L₀ L₁) (hℓ : 4644 ≤ ‖latZ c‖) {s : ℝ} (hsℓ : s ≤ ‖latZ c‖) {o₁ h₀ : Fin N.V}
    (ho₁ : N.deg o₁ ≠ 6) (hoh : edist (N.vtxPt hP.1 o₁) (N.vtxPt hP.1 h₀) ≤ ENNReal.ofReal (s / 4)) {u : ℤ × ℤ}
    (h0 : 4 * ‖latZ c‖ ≤ √3 * ((cH c u : ℝ) - L₀) / (2 * ‖latZ c‖))
    (h1 : 4 * ‖latZ c‖ ≤ √3 * ((L₁ : ℝ) - cH c u) / (2 * ‖latZ c‖)) :
    ENNReal.ofReal (3 * ‖latZ c‖) < edist (N.vtxPt hP.1 (σ u)) (N.vtxPt hP.1 h₀) ∧
      ∀ o : Fin N.V, N.deg o ≠ 6 →
        ENNReal.ofReal (3 * ‖latZ c‖) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (σ u)) := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have h32 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hr : ∀ v : Fin N.V, edist (N.vtxPt hP.1 (σ u)) (N.vtxPt hP.1 v) <
      ENNReal.ofReal (4 * ‖latZ c‖ - 1 - √3) → N.deg v = 6 :=
    hC.hcone h u (r := 4 * ‖latZ c‖ - 1 - √3) (by linarith) (by linarith)
  have hlt : ENNReal.ofReal (3 * ‖latZ c‖) < ENNReal.ofReal (4 * ‖latZ c‖ - 1 - √3) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  refine ⟨?_, fun o ho => ?_⟩
  · by_contra hle
    rw [not_lt] at hle
    refine ho₁ (hr o₁ ?_)
    calc edist (N.vtxPt hP.1 (σ u)) (N.vtxPt hP.1 o₁)
        ≤ edist (N.vtxPt hP.1 (σ u)) (N.vtxPt hP.1 h₀) + edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 o₁) :=
          edist_triangle _ _ _
      _ ≤ ENNReal.ofReal (3 * ‖latZ c‖) + ENNReal.ofReal (‖latZ c‖ / 4) := by
          refine add_le_add hle ?_
          rw [edist_comm]
          exact hoh.trans (ENNReal.ofReal_le_ofReal (by linarith))
      _ = ENNReal.ofReal (3 * ‖latZ c‖ + ‖latZ c‖ / 4) := (ENNReal.ofReal_add (by linarith) (by linarith)).symm
      _ < ENNReal.ofReal (4 * ‖latZ c‖ - 1 - √3) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  · by_contra hle
    rw [not_lt] at hle
    refine ho (hr o ?_)
    rw [edist_comm]
    exact hle.trans_lt hlt

/-- **(Sd) and (Hs).** On a long cylinder, under the conclusions of `band_of_long` and `tube_placed`, with
`φ = bandLabel N (σ P₀) k₀ c`: the vertices split into `D` (deep: the labels of band points whose six sector faces are
two-sided deep), `near` and `far`, and

* every face is the image of a two-sided deep band face or has all its corners near or all far;
* a lattice face with a corner on the near seam has its corner labels deep or near, and with a corner on the far seam
  deep or far;
* the image of a two-sided deep band face with no vertex a seam label has all its vertices deep;
* the deep vertices, the vertices of the deep images and the corner labels of the seam faces are more than `3ℓ` from
  `h₀` and from every cone point;
* the neighbours of `h₀` are on its side. -/
theorem tube_sides (hP : N.IsPrimeSixNet) {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ}
    (hC : IsCyl N σ c L₀ L₁) (hℓ : 4644 ≤ ‖latZ c‖) {s : ℝ} (hsℓ : s ≤ ‖latZ c‖) {o₁ h₀ : Fin N.V}
    (ho₁ : N.deg o₁ ≠ 6) (hoh : edist (N.vtxPt hP.1 o₁) (N.vtxPt hP.1 h₀) ≤ ENNReal.ofReal (s / 4))
    {H : ℝ} (hHe : √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) - 8 * ‖latZ c‖ = H)
    (hH : 2 * seamHt ‖latZ c‖ + ‖latZ c‖ ≤ H)
    {P₀ : ℤ × ℤ} {k₀ : ℕ} {R Y : ℝ} {z₀ : ℂ} (h6 : N.deg (σ P₀) = 6)
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 (σ P₀)) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N (σ P₀) k₀ c = σ P₀ ∧ devLabel N (σ P₀) k₀ (c + ustep 0) = N.lv (σ P₀) k₀)
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N (σ P₀) k₀ u₁ = devLabel N (σ P₀) k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c)
    (hz₀ : -Y + 1 + √3 / 3 ≤ bandY c z₀) (hz₀H : bandY c z₀ + H + 1 + √3 / 3 ≤ Y)
    (hblab : ∀ u : ℤ × ℤ, |bandY c (latZ u)| ≤ Y → bandLabel N (σ P₀) k₀ c u = σ (P₀ + u))
    (hht : ∀ v : ℤ × ℤ, √3 * ((cH c (P₀ + v) : ℝ) - L₀) / (2 * ‖latZ c‖) =
      4 * ‖latZ c‖ + (stripPt c z₀ v).im)
    {T Tf : ℤ} (t2 : seamHt ‖latZ c‖ < thrHt c z₀ T) (t3 : thrHt c z₀ T < seamHt ‖latZ c‖ + 1)
    (t4 : H - seamHt ‖latZ c‖ - 1 ≤ thrHt c z₀ (Tf - 1)) (t5 : thrHt c z₀ (Tf - 1) < H - seamHt ‖latZ c‖)
    (hD : ∀ F : LatFace, Deep2 c T Tf F ↔
      seamHt ‖latZ c‖ < centroidHt c z₀ F ∧ centroidHt c z₀ F < H - seamHt ‖latZ c‖) :
    ∃ D near far : Finset (Fin N.V),
      (∀ v, v ∈ D ↔ ∃ u : ℤ × ℤ, |bandY c (latZ u)| + 1 < Y ∧ (∀ k, Deep2 c T Tf (sector u k).1) ∧
        bandLabel N (σ P₀) k₀ c u = v) ∧
      (∀ w : ℤ × ℤ, |bandY c (latZ w)| + 1 < Y →
        (bandLabel N (σ P₀) k₀ c w ∈ D ↔ ∀ k, Deep2 c T Tf (sector w k).1)) ∧
      Disjoint D near ∧ Disjoint D far ∧ Disjoint near far ∧ (∀ v, v ∈ D ∨ v ∈ near ∨ v ∈ far) ∧
      (∀ g ∈ N.faces, (∃ F ∈ bandFaces c Y, Deep2 c T Tf F ∧ ∃ r : Fin 3,
          ∀ i, N.faceVertex g (i + r) = bandLabel N (σ P₀) k₀ c (corner F i)) ∨
        (∀ j, N.faceVertex g j ∈ near) ∨ ∀ j, N.faceVertex g j ∈ far) ∧
      (∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam c T (corner F i₀) → ∀ i,
        bandLabel N (σ P₀) k₀ c (corner F i) ∈ D ∨ bandLabel N (σ P₀) k₀ c (corner F i) ∈ near) ∧
      (∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam (-c.1, -c.2) (1 - Tf) (corner F i₀) → ∀ i,
        bandLabel N (σ P₀) k₀ c (corner F i) ∈ D ∨ bandLabel N (σ P₀) k₀ c (corner F i) ∈ far) ∧
      (∀ g, (∀ j, N.faceVertex g j ∉ seamSet (bandLabel N (σ P₀) k₀ c) c T ∧
          N.faceVertex g j ∉ seamSet (bandLabel N (σ P₀) k₀ c) (-c.1, -c.2) (1 - Tf)) →
        ∀ F ∈ bandFaces c Y, Deep2 c T Tf F → ∀ r : Fin 3,
          (∀ i, N.faceVertex g (i + r) = bandLabel N (σ P₀) k₀ c (corner F i)) → ∀ j, N.faceVertex g j ∈ D) ∧
      (∀ v ∈ D, ENNReal.ofReal (3 * ‖latZ c‖) < edist (N.vtxPt hP.1 v) (N.vtxPt hP.1 h₀) ∧
        ∀ o : Fin N.V, N.deg o ≠ 6 → ENNReal.ofReal (3 * ‖latZ c‖) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v)) ∧
      (∀ g, (∃ F ∈ bandFaces c Y, Deep2 c T Tf F ∧ ∃ r : Fin 3,
          ∀ i, N.faceVertex g (i + r) = bandLabel N (σ P₀) k₀ c (corner F i)) → ∀ j,
        ENNReal.ofReal (3 * ‖latZ c‖) < edist (N.vtxPt hP.1 (N.faceVertex g j)) (N.vtxPt hP.1 h₀) ∧
          ∀ o : Fin N.V, N.deg o ≠ 6 →
            ENNReal.ofReal (3 * ‖latZ c‖) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g j))) ∧
      (∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3,
        (IsSeam c T (corner F i₀) ∨ IsSeam (-c.1, -c.2) (1 - Tf) (corner F i₀)) → ∀ i,
          ENNReal.ofReal (3 * ‖latZ c‖) <
              edist (N.vtxPt hP.1 (bandLabel N (σ P₀) k₀ c (corner F i))) (N.vtxPt hP.1 h₀) ∧
            ∀ o : Fin N.V, N.deg o ≠ 6 → ENNReal.ofReal (3 * ‖latZ c‖) <
              edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (bandLabel N (σ P₀) k₀ c (corner F i)))) ∧
      (h₀ ∈ near → ∀ p, N.graph.Adj h₀ p → p ∈ near) ∧ (h₀ ∈ far → ∀ p, N.graph.Adj h₀ p → p ∈ far) := by
  classical
  have h := isTriSurface_of_isPrimeSixNet hP
  have hN := h.1
  have hc : 0 < ‖latZ c‖ := norm_latZ_pos hC.ne
  have hlog : 0 ≤ Real.log ‖latZ c‖ := Real.log_nonneg (by linarith)
  have hseam : 2 * ‖latZ c‖ ≤ seamHt ‖latZ c‖ := by
    rw [seamHt]
    nlinarith
  have h32 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h30 : (0 : ℝ) < √3 := by positivity
  have hlong : 10 * ‖latZ c‖ ≤ √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) := by linarith
  have hHJ := hH_of_long hc (by linarith) hlong
  have hJ : CylJ N σ c L₀ L₁ := ⟨h, hC, hHJ, long_of_hH hC.ne (by linarith) hHJ⟩
  have hM := hJ.M_pos
  have hlg := hJ.long
  obtain ⟨-, hCn, -, hE, -, -⟩ := isPrimeSixNet_parts hP
  obtain ⟨S, hS⟩ := hJ.exists_cap hCn hE
  -- the far end's height, `H + 4ℓ` minus the strip height
  have hht' : ∀ v : ℤ × ℤ, √3 * ((L₁ : ℝ) - cH c (P₀ + v)) / (2 * ‖latZ c‖) =
      H + 4 * ‖latZ c‖ - (stripPt c z₀ v).im := by
    intro v
    have e : √3 * ((L₁ : ℝ) - cH c (P₀ + v)) / (2 * ‖latZ c‖) =
        √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) - √3 * ((cH c (P₀ + v) : ℝ) - L₀) / (2 * ‖latZ c‖) := by ring
    rw [e, hht v]
    linarith
  -- the window: a point of strip height in `[0, H]` is a band point, its label is `σ (P₀ + u)`, which is remote and
  -- at a level of `bandW`
  have win : ∀ u : ℤ × ℤ, 0 ≤ (stripPt c z₀ u).im → (stripPt c z₀ u).im ≤ H →
      |bandY c (latZ u)| + 1 < Y ∧ bandLabel N (σ P₀) k₀ c u = σ (P₀ + u) ∧
      (ENNReal.ofReal (3 * ‖latZ c‖) < edist (N.vtxPt hP.1 (σ (P₀ + u))) (N.vtxPt hP.1 h₀) ∧
        ∀ o : Fin N.V, N.deg o ≠ 6 →
          ENNReal.ofReal (3 * ‖latZ c‖) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (σ (P₀ + u)))) ∧
      L₀ + 6 * cStep c ≤ cH c (P₀ + u) ∧ cH c (P₀ + u) ≤ L₁ - 6 * cStep c := by
    intro u h0 h1
    have hb := band_of_im hc hz₀ hz₀H h0 h1
    have a0 : 4 * ‖latZ c‖ ≤ √3 * ((cH c (P₀ + u) : ℝ) - L₀) / (2 * ‖latZ c‖) := by rw [hht u]; linarith
    have a1 : 4 * ‖latZ c‖ ≤ √3 * ((L₁ : ℝ) - cH c (P₀ + u)) / (2 * ‖latZ c‖) := by rw [hht' u]; linarith
    have hcyl : cylIn c L₀ L₁ 6 (P₀ + u) :=
      cylIn_of_ht hc (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    exact ⟨hb, hblab u (by linarith [abs_nonneg (bandY c (latZ u))]),
      remote_of_ht hP hC hℓ hsℓ ho₁ hoh a0 a1, hcyl.1, hcyl.2⟩
  obtain ⟨D, hmemD⟩ : ∃ D : Finset (Fin N.V), ∀ v, v ∈ D ↔ ∃ u : ℤ × ℤ, |bandY c (latZ u)| + 1 < Y ∧
      (∀ k, Deep2 c T Tf (sector u k).1) ∧ bandLabel N (σ P₀) k₀ c u = v :=
    ⟨Finset.univ.filter fun v => ∃ u : ℤ × ℤ, |bandY c (latZ u)| + 1 < Y ∧
      (∀ k, Deep2 c T Tf (sector u k).1) ∧ bandLabel N (σ P₀) k₀ c u = v, fun v => by simp⟩
  obtain ⟨near, hmemN⟩ : ∃ near : Finset (Fin N.V), ∀ v, v ∈ near ↔ v ∉ D ∧
      (v ∈ cls N σ c L₀ L₁ S ∨ v ∈ levSet σ c (L₀ + 6 * cStep c) ((L₀ + L₁) / 2)) :=
    ⟨Finset.univ.filter fun v => v ∉ D ∧
      (v ∈ cls N σ c L₀ L₁ S ∨ v ∈ levSet σ c (L₀ + 6 * cStep c) ((L₀ + L₁) / 2)), fun v => by simp⟩
  obtain ⟨far, hmemF⟩ : ∃ far : Finset (Fin N.V), ∀ v, v ∈ far ↔ v ∉ D ∧
      (v ∈ cls N σ c L₀ L₁ (capT N σ c L₀ L₁ S) ∨ v ∈ levSet σ c ((L₀ + L₁) / 2 + 1) (L₁ - 6 * cStep c)) :=
    ⟨Finset.univ.filter fun v => v ∉ D ∧
      (v ∈ cls N σ c L₀ L₁ (capT N σ c L₀ L₁ S) ∨ v ∈ levSet σ c ((L₀ + L₁) / 2 + 1) (L₁ - 6 * cStep c)),
      fun v => by simp⟩
  -- (S2): a band label is deep iff its point's star is
  have hS2 : ∀ w : ℤ × ℤ, |bandY c (latZ w)| + 1 < Y →
      (bandLabel N (σ P₀) k₀ c w ∈ D ↔ ∀ k, Deep2 c T Tf (sector w k).1) := by
    intro w hw
    rw [hmemD]
    constructor
    · rintro ⟨u, hu, hdeep, he⟩ k
      obtain ⟨n, hn⟩ := hmod_band hc (by linarith) hband hembc w (mem_latVerts_band hc hw) u
        (mem_latVerts_band hc hu) he.symm
      rw [sub_eq_iff_eq_add'.1 hn, sector_add_fst, deep2_transFace_zsmul]
      exact hdeep k
    · intro hdeep
      exact ⟨w, hw, hdeep, rfl⟩
  -- the gap: a vertex of the cylinder that is not deep is within `seamHt ℓ + 1` of the band's ends
  have gap : ∀ Q : ℤ × ℤ, σ Q ∉ D →
      √3 * ((cH c Q : ℝ) - L₀) / (2 * ‖latZ c‖) < 4 * ‖latZ c‖ + seamHt ‖latZ c‖ + 1 ∨
        H + 4 * ‖latZ c‖ - seamHt ‖latZ c‖ - 1 < √3 * ((cH c Q : ℝ) - L₀) / (2 * ‖latZ c‖) := by
    intro Q hQ
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    obtain ⟨a1, a2⟩ := hn
    have e : P₀ + (Q - P₀) = Q := by abel
    have hq := hht (Q - P₀)
    rw [e] at hq
    have i1 : seamHt ‖latZ c‖ + 1 ≤ (stripPt c z₀ (Q - P₀)).im := by linarith
    have i2 : (stripPt c z₀ (Q - P₀)).im ≤ H - seamHt ‖latZ c‖ - 1 := by linarith
    obtain ⟨hb, hl, -⟩ := win (Q - P₀) (by linarith) (by linarith)
    exact hQ ((hmemD _).2 ⟨Q - P₀, hb, deep_of_im hc hD i1 i2, by rw [hl, e]⟩)
  -- (S3): the partition
  have dDN : Disjoint D near := Finset.disjoint_left.2 fun v hD hN => ((hmemN v).1 hN).1 hD
  have dDF : Disjoint D far := Finset.disjoint_left.2 fun v hD hF => ((hmemF v).1 hF).1 hD
  have dNF : Disjoint near far := by
    rw [Finset.disjoint_left]
    intro v hn hf
    obtain ⟨-, hn⟩ := (hmemN v).1 hn
    obtain ⟨-, hf⟩ := (hmemF v).1 hf
    rcases hn with hn | hn <;> rcases hf with hf | hf
    · exact Finset.disjoint_left.1 (hJ.cls_disj hS) hn hf
    · exact (mem_cls.1 hn).1 (lev_mono (by omega) le_rfl hf)
    · exact (mem_cls.1 hf).1 (lev_mono le_rfl (by omega) hn)
    · exact hJ.lev_disj (by omega) (by omega) (by omega) hn hf
  have hcov : ∀ v, v ∈ D ∨ v ∈ near ∨ v ∈ far := by
    intro v
    by_cases hv : v ∈ D
    · exact Or.inl hv
    rcases hJ.cover_cls hS v with hw | hw | hw
    · obtain ⟨Q, h1, h2, rfl⟩ := mem_lev.1 hw
      by_cases hm : cH c Q ≤ (L₀ + L₁) / 2
      · exact Or.inr (Or.inl ((hmemN _).2 ⟨hv, Or.inr (mem_lev_self h1 hm)⟩))
      · exact Or.inr (Or.inr ((hmemF _).2 ⟨hv, Or.inr (mem_lev_self (by omega) h2)⟩))
    · exact Or.inr (Or.inl ((hmemN _).2 ⟨hv, Or.inl hw⟩))
    · exact Or.inr (Or.inr ((hmemF _).2 ⟨hv, Or.inl hw⟩))
  -- (S4): the faces
  have hS4 : ∀ g ∈ N.faces, (∃ F ∈ bandFaces c Y, Deep2 c T Tf F ∧ ∃ r : Fin 3,
        ∀ i, N.faceVertex g (i + r) = bandLabel N (σ P₀) k₀ c (corner F i)) ∨
      (∀ j, N.faceVertex g j ∈ near) ∨ ∀ j, N.faceVertex g j ∈ far := by
    intro g hg
    by_cases hA : ∃ a, N.faceVertex g a ∈ D
    · left
      obtain ⟨a, ha⟩ := hA
      obtain ⟨u, hu, hdeep, hlab⟩ := (hmemD _).1 ha
      obtain ⟨k, r, hk, hr⟩ := exists_band_sector h h6 hcone hc hcR hclose hband hu hg hlab.symm
      exact ⟨(sector u k).1, hk, hdeep k, r, hr⟩
    replace hA : ∀ a, N.faceVertex g a ∉ D := fun a ha => hA ⟨a, ha⟩
    right
    by_cases h0 : ∃ a, N.faceVertex g a ∈ cls N σ c L₀ L₁ S
    · left
      obtain ⟨a, ha⟩ := h0
      have hgS : g ∈ S := hJ.cls0_all hS ha hg (isCornerOf_faceVertex g a)
      intro j
      refine (hmemN _).2 ⟨hA j, ?_⟩
      rcases hJ.sep0 hS ha hg (isCornerOf_faceVertex g a) (isCornerOf_faceVertex g j) with hj | hj
      · exact Or.inl hj
      · right
        rcases hJ.W_split hj with hB | hI | hT
        · exact lev_mono le_rfl (by omega) hB
        · exact absurd hgS (hS.disj g (mem_annulus.2 ⟨hg, _, hI, isCornerOf_faceVertex g j⟩))
        · exact absurd hgS (hJ.rowT_not_cap hS hT hg (isCornerOf_faceVertex g j))
    by_cases h1 : ∃ a, N.faceVertex g a ∈ cls N σ c L₀ L₁ (capT N σ c L₀ L₁ S)
    · right
      obtain ⟨a, ha⟩ := h1
      have hgS : g ∈ capT N σ c L₀ L₁ S := hJ.cls1_all hS ha hg (isCornerOf_faceVertex g a)
      intro j
      refine (hmemF _).2 ⟨hA j, ?_⟩
      rcases hJ.sep1 hS ha hg (isCornerOf_faceVertex g a) (isCornerOf_faceVertex g j) with hj | hj
      · exact Or.inl hj
      · right
        rcases hJ.W_split hj with hB | hI | hT
        · exact absurd hgS (hJ.rowB_not_capT hS hB hg (isCornerOf_faceVertex g j))
        · exact absurd (mem_annulus.2 ⟨hg, _, hI, isCornerOf_faceVertex g j⟩) (mem_capT.1 hgS).2.2
        · exact lev_mono (by omega) le_rfl hT
    -- all corners in `bandW`: one side of the gap, since the corners' levels are within `cStep c` of corner 0's
    have hW : ∀ j, N.faceVertex g j ∈ bandW σ c L₀ L₁ := fun j => by
      rcases hJ.cover_cls hS (N.faceVertex g j) with hw | hw | hw
      · exact hw
      · exact absurd ⟨j, hw⟩ h0
      · exact absurd ⟨j, hw⟩ h1
    obtain ⟨Q0, hQ1, hQ2, hQ0⟩ := mem_lev.1 (hW 0)
    obtain ⟨F, hF⟩ := hJ.exists_star (R := Q0) ⟨by linarith, by linarith⟩
    obtain ⟨j', rfl⟩ := hF.all g hg (by rw [hQ0]; exact isCornerOf_faceVertex g 0)
    have hlev : ∀ i, ∃ Q, σ Q = N.faceVertex (F j') i ∧ |cH c Q - cH c Q0| ≤ cStep c ∧
        L₀ + 6 * cStep c ≤ cH c Q ∧ cH c Q ≤ L₁ - 6 * cStep c := by
      intro i
      obtain ⟨Q, hQ, hd⟩ : ∃ Q, σ Q = N.faceVertex (F j') i ∧ |cH c Q - cH c Q0| ≤ cStep c := by
        rcases (hF.corner_iff hN j' _).1 (isCornerOf_faceVertex (F j') i) with e | e | e
        · exact ⟨Q0, e, by rw [sub_self, abs_zero]; exact cStep_nonneg c⟩
        · exact ⟨Q0 + ustep j', e, by rw [cH_add, add_sub_cancel_left]; exact abs_cH_ustep_le c j'⟩
        · exact ⟨Q0 + ustep (j' + 1), e, by rw [cH_add, add_sub_cancel_left]; exact abs_cH_ustep_le c _⟩
      have hd' := abs_le.1 hd
      have hm : σ Q ∈ bandW σ c L₀ L₁ := by rw [hQ]; exact hW i
      have hb := (hJ.mem_levSet_deep_iff (x := L₀ + 6 * cStep c) (y := L₁ - 6 * cStep c) (Q := Q)
        (by linarith) (by linarith) (by linarith) (by linarith)).1 hm
      exact ⟨Q, hQ, hd, hb⟩
    by_cases hlow : √3 * ((cH c Q0 : ℝ) - L₀) / (2 * ‖latZ c‖) ≤ H / 2 + 4 * ‖latZ c‖
    · left
      intro i
      obtain ⟨Q, hQ, hd, hb1, hb2⟩ := hlev i
      have hnD : σ Q ∉ D := by rw [hQ]; exact hA i
      have hh := abs_le.1 (abs_ht_sub_le hc (L₀ := L₀) hd)
      have hlt : √3 * ((cH c Q : ℝ) - L₀) / (2 * ‖latZ c‖) < H / 2 + 4 * ‖latZ c‖ := by
        rcases gap Q hnD with g1 | g1 <;> linarith
      have h2 := (two_lt_of_ht hc hHe).1 hlt
      rw [← hQ]
      exact (hmemN _).2 ⟨hnD, Or.inr (mem_lev_self hb1 (by omega))⟩
    · right
      rw [not_le] at hlow
      intro i
      obtain ⟨Q, hQ, hd, hb1, hb2⟩ := hlev i
      have hnD : σ Q ∉ D := by rw [hQ]; exact hA i
      have hh := abs_le.1 (abs_ht_sub_le hc (L₀ := L₀) hd)
      have hgt : H / 2 + 4 * ‖latZ c‖ < √3 * ((cH c Q : ℝ) - L₀) / (2 * ‖latZ c‖) := by
        rcases gap Q hnD with g1 | g1 <;> linarith
      have h2 := (two_lt_of_ht hc hHe).2 hgt
      rw [← hQ]
      exact (hmemF _).2 ⟨hnD, Or.inr (mem_lev_self (by omega) hb2)⟩
  -- (S5), (S6): the seams' sides
  have hS5 : ∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam c T (corner F i₀) → ∀ i,
      bandLabel N (σ P₀) k₀ c (corner F i) ∈ D ∨ bandLabel N (σ P₀) k₀ c (corner F i) ∈ near := by
    intro F hF i₀ hi₀ i
    have hb := abs_le.1 (abs_im_corner_sub_near hc z₀ t2 t3 hF hi₀ i)
    obtain ⟨-, hl, -, hc1, -⟩ := win (corner F i) (by linarith) (by linarith)
    by_cases hd : bandLabel N (σ P₀) k₀ c (corner F i) ∈ D
    · exact Or.inl hd
    · refine Or.inr ((hmemN _).2 ⟨hd, Or.inr ?_⟩)
      have h2 := (two_lt_of_ht hc hHe (x := cH c (P₀ + corner F i))).1 (by rw [hht]; linarith)
      rw [hl]
      exact mem_lev_self hc1 (by omega)
  have hS6 : ∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam (-c.1, -c.2) (1 - Tf) (corner F i₀) → ∀ i,
      bandLabel N (σ P₀) k₀ c (corner F i) ∈ D ∨ bandLabel N (σ P₀) k₀ c (corner F i) ∈ far := by
    intro F hF i₀ hi₀ i
    have hb := abs_le.1 (abs_im_corner_sub_far hc z₀ t4 t5 hF hi₀ i)
    obtain ⟨-, hl, -, -, hc2⟩ := win (corner F i) (by linarith) (by linarith)
    by_cases hd : bandLabel N (σ P₀) k₀ c (corner F i) ∈ D
    · exact Or.inl hd
    · refine Or.inr ((hmemF _).2 ⟨hd, Or.inr ?_⟩)
      have h2 := (two_lt_of_ht hc hHe (x := cH c (P₀ + corner F i))).2 (by rw [hht]; linarith)
      rw [hl]
      exact mem_lev_self (by omega) hc2
  -- (S7): a deep image off the seam labels has all its vertices deep
  have hS7 : ∀ g, (∀ j, N.faceVertex g j ∉ seamSet (bandLabel N (σ P₀) k₀ c) c T ∧
        N.faceVertex g j ∉ seamSet (bandLabel N (σ P₀) k₀ c) (-c.1, -c.2) (1 - Tf)) →
      ∀ F ∈ bandFaces c Y, Deep2 c T Tf F → ∀ r : Fin 3,
        (∀ i, N.faceVertex g (i + r) = bandLabel N (σ P₀) k₀ c (corner F i)) → ∀ j, N.faceVertex g j ∈ D := by
    intro g hav F hF hd r hr j
    rcases deep2_face_seam_or_deep hF.1 hd with ⟨i, hs | hs⟩ | hall
    · exact ((hav (i + r)).1 (mem_seamSet.2 ⟨corner F i, hs, (hr i).symm⟩)).elim
    · exact ((hav (i + r)).2 (mem_seamSet.2 ⟨corner F i, hs, (hr i).symm⟩)).elim
    · have e : N.faceVertex g j = bandLabel N (σ P₀) k₀ c (corner F (j - r)) := by
        rw [← hr, sub_add_cancel]
      have hi := im_corner_of_deep2 hc hD hF.1 hd (j - r)
      obtain ⟨hb, -⟩ := win (corner F (j - r)) (by linarith) (by linarith)
      rw [e]
      exact (hmemD _).2 ⟨_, hb, hall (j - r), rfl⟩
  -- (H1)–(H3): remote
  have hH1 : ∀ v ∈ D, ENNReal.ofReal (3 * ‖latZ c‖) < edist (N.vtxPt hP.1 v) (N.vtxPt hP.1 h₀) ∧
      ∀ o : Fin N.V, N.deg o ≠ 6 → ENNReal.ofReal (3 * ‖latZ c‖) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) := by
    intro v hv
    obtain ⟨u, -, hdeep, rfl⟩ := (hmemD v).1 hv
    have hi := im_of_deep hc hD hdeep
    obtain ⟨-, hl, hrem, -⟩ := win u (by linarith) (by linarith)
    rw [hl]
    exact hrem
  have hH2 : ∀ g, (∃ F ∈ bandFaces c Y, Deep2 c T Tf F ∧ ∃ r : Fin 3,
        ∀ i, N.faceVertex g (i + r) = bandLabel N (σ P₀) k₀ c (corner F i)) → ∀ j,
      ENNReal.ofReal (3 * ‖latZ c‖) < edist (N.vtxPt hP.1 (N.faceVertex g j)) (N.vtxPt hP.1 h₀) ∧
        ∀ o : Fin N.V, N.deg o ≠ 6 →
          ENNReal.ofReal (3 * ‖latZ c‖) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g j)) := by
    rintro g ⟨F, hF, hd, r, hr⟩ j
    have hi := im_corner_of_deep2 hc hD hF.1 hd (j - r)
    obtain ⟨-, hl, hrem, -⟩ := win (corner F (j - r)) (by linarith) (by linarith)
    have e : N.faceVertex g j = σ (P₀ + corner F (j - r)) := by rw [← hl, ← hr, sub_add_cancel]
    rw [e]
    exact hrem
  have hH3 : ∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3,
      (IsSeam c T (corner F i₀) ∨ IsSeam (-c.1, -c.2) (1 - Tf) (corner F i₀)) → ∀ i,
        ENNReal.ofReal (3 * ‖latZ c‖) <
            edist (N.vtxPt hP.1 (bandLabel N (σ P₀) k₀ c (corner F i))) (N.vtxPt hP.1 h₀) ∧
          ∀ o : Fin N.V, N.deg o ≠ 6 → ENNReal.ofReal (3 * ‖latZ c‖) <
            edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (bandLabel N (σ P₀) k₀ c (corner F i))) := by
    intro F hF i₀ hi₀ i
    have hb : 0 ≤ (stripPt c z₀ (corner F i)).im ∧ (stripPt c z₀ (corner F i)).im ≤ H := by
      rcases hi₀ with hs | hs
      · have := abs_le.1 (abs_im_corner_sub_near hc z₀ t2 t3 hF hs i)
        constructor <;> linarith [this.1, this.2]
      · have := abs_le.1 (abs_im_corner_sub_far hc z₀ t4 t5 hF hs i)
        constructor <;> linarith [this.1, this.2]
    obtain ⟨-, hl, hrem, -⟩ := win (corner F i) hb.1 hb.2
    rw [hl]
    exact hrem
  -- (H4): the neighbours of `h₀` are on its side
  have hnot : ∀ g, (∃ F ∈ bandFaces c Y, Deep2 c T Tf F ∧ ∃ r : Fin 3,
      ∀ i, N.faceVertex g (i + r) = bandLabel N (σ P₀) k₀ c (corner F i)) → ∀ j, N.faceVertex g j ≠ h₀ := by
    intro g hg j e
    have := (hH2 g hg j).1
    rw [e, edist_self] at this
    exact ENNReal.not_lt_zero this
  have hadj : ∀ p, N.graph.Adj h₀ p →
      ∃ g ∈ N.faces, ∃ j k : Fin 3, N.faceVertex g j = h₀ ∧ N.faceVertex g k = p :=
    fun p hp => exists_face_of_adjB ((graph_adj_iff_adjB N h₀ p).1 hp).2
  refine ⟨D, near, far, hmemD, hS2, dDN, dDF, dNF, hcov, hS4, hS5, hS6, hS7, hH1, hH2, hH3, ?_, ?_⟩
  · intro h0n p hp
    obtain ⟨g, hg, j, k, ej, ek⟩ := hadj p hp
    rcases hS4 g hg with hd | hn | hf
    · exact absurd ej (hnot g hd j)
    · rw [← ek]
      exact hn k
    · have := hf j
      rw [ej] at this
      exact absurd this (Finset.disjoint_left.1 dNF h0n)
  · intro h0f p hp
    obtain ⟨g, hg, j, k, ej, ek⟩ := hadj p hp
    rcases hS4 g hg with hd | hn | hf
    · exact absurd ej (hnot g hd j)
    · have := hn j
      rw [ej] at this
      exact absurd h0f (Finset.disjoint_left.1 dNF this)
    · rw [← ek]
      exact hf k

end

end FixedSep.TubeSides
