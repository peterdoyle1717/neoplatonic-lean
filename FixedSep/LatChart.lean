import FixedSep.Seam
import FixedSep.Sphere
import FixedSep.GermCylFix

/-!
# Lattice charts (C4c, part 1): the triangular lattice developed onto the flat surface

G1 spec `notes/g1-specs/2026-10-25-fixedsep-latchart.md`. A labelling `φ` of the lattice `ℤ × ℤ`
(the point `(m, n)` is `m + nω`) by vertices of a net is a lattice chart on a set `𝓡` of lattice
faces when each face of `𝓡` is labelled by a positively oriented face of the net (`IsLatChart`).
Its developing map `latChart` sends each lattice triangle affinely onto the face of its labels.
Near an interior lattice vertex it is B1c's vertex chart after a rotation (`latChart_near`), so a
uniformizer is holomorphic through it off the pole (`differentiableAt_latChart`); it is injective
on the closed region when `φ` is injective on the vertices (`latChart_injOn`); for a `c`-periodic
labelling it is `c`-periodic, and injective modulo `c` when `φ` identifies vertices only modulo `c`
(`latChart_add_latZ`, `exists_zsmul_of_latChart_eq`).
Interfaces: `disc_latChart` (the disc lemmas of C2–C3 and C4a), `hub_latChart` and
`hub_latChart_bounds` (the hub of C4a), `strip_latChart` and `strip_latChart_cylinder` (the long
cylinder of C4b).
-/

set_option autoImplicit false

namespace FixedSep.LatChart

noncomputable section

open FixedSep Net Complex Fin.NatCast Seam
open scoped Real

variable {N : Net}

/-! ## Lattice coordinates -/

/-- The first lattice coordinate: `z = crdA z + crdB z * ω`. -/
def crdA (z : ℂ) : ℝ := z.re - z.im / √3

/-- The second lattice coordinate. -/
def crdB (z : ℂ) : ℝ := 2 * z.im / √3

theorem crdA_mk (x y : ℝ) : crdA ((x : ℂ) + (y : ℂ) * ω) = x := by
  have h3 : √3 ≠ 0 := by positivity
  simp only [crdA, add_re, ofReal_re, mul_re, ofReal_im, ω_re, ω_im, zero_mul, sub_zero, add_im,
    mul_im, zero_add]
  field_simp
  ring

theorem crdB_mk (x y : ℝ) : crdB ((x : ℂ) + (y : ℂ) * ω) = y := by
  have h3 : √3 ≠ 0 := by positivity
  simp only [crdB, add_im, ofReal_im, mul_im, ofReal_re, ω_re, ω_im, zero_mul, add_zero, zero_add]
  field_simp

theorem eq_crd (z : ℂ) : z = (crdA z : ℂ) + (crdB z : ℂ) * ω := by
  have h3 : √3 ≠ 0 := by positivity
  apply Complex.ext
  · simp only [crdA, crdB, add_re, ofReal_re, mul_re, ofReal_im, ω_re, ω_im, zero_mul, sub_zero]
    field_simp
    ring
  · simp only [crdB, add_im, ofReal_im, mul_im, ofReal_re, ω_re, ω_im, zero_mul, add_zero,
      zero_add]
    field_simp

/-- The lattice point of `v`. -/
def latZ (v : ℤ × ℤ) : ℂ := latPt v.1 v.2

theorem latZ_eq (v : ℤ × ℤ) : latZ v = ((v.1 : ℝ) : ℂ) + ((v.2 : ℝ) : ℂ) * ω := by
  simp [latZ, latPt]

theorem latZ_add (v w : ℤ × ℤ) : latZ (v + w) = latZ v + latZ w := by
  simp only [latZ, latPt, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

/-! ## The developing map of a vertex labelling -/

/-- The point with floor coordinates `(p, r)` and fractional parts `(s, t)`: barycentric in the up
triangle `(p, r), (p + 1, r), (p, r + 1)` when `s + t ≤ 1`, in the down triangle
`(p + 1, r), (p + 1, r + 1), (p, r + 1)` otherwise. -/
def latDevAt (φ : ℤ × ℤ → Fin N.V) (p r : ℤ) (s t : ℝ) : N.Amb :=
  if s + t ≤ 1 then
    (1 - s - t) • N.vtx (φ (p, r)) + s • N.vtx (φ (p + 1, r)) + t • N.vtx (φ (p, r + 1))
  else
    (1 - t) • N.vtx (φ (p + 1, r)) + (s + t - 1) • N.vtx (φ (p + 1, r + 1)) +
      (1 - s) • N.vtx (φ (p, r + 1))

/-- **The developing map** of the vertex labelling `φ` of the lattice: lattice triangles go
affinely onto the triangles of their labels, lattice point `v` to vertex `φ v`. -/
def latDev (φ : ℤ × ℤ → Fin N.V) (z : ℂ) : N.Amb :=
  latDevAt φ ⌊crdA z⌋ ⌊crdB z⌋ (crdA z - ⌊crdA z⌋) (crdB z - ⌊crdB z⌋)

theorem latDev_of_floor (φ : ℤ × ℤ → Fin N.V) {z : ℂ} {p r : ℤ} {s t : ℝ}
    (hA : crdA z = p + s) (hB : crdB z = r + t) (hs0 : 0 ≤ s) (hs1 : s < 1) (ht0 : 0 ≤ t)
    (ht1 : t < 1) : latDev φ z = latDevAt φ p r s t := by
  have hp : ⌊crdA z⌋ = p := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  have hr : ⌊crdB z⌋ = r := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  unfold latDev
  rw [hp, hr, hA, hB]
  congr 1 <;> ring

/-- On the closed up triangle at `(p, r)`. -/
theorem latDev_up (φ : ℤ × ℤ → Fin N.V) {z : ℂ} {p r : ℤ} {s t : ℝ}
    (hA : crdA z = p + s) (hB : crdB z = r + t) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) :
    latDev φ z = (1 - s - t) • N.vtx (φ (p, r)) + s • N.vtx (φ (p + 1, r)) +
      t • N.vtx (φ (p, r + 1)) := by
  rcases (show s ≤ 1 by linarith).lt_or_eq with hs1 | rfl
  · rcases (show t ≤ 1 by linarith).lt_or_eq with ht1 | rfl
    · rw [latDev_of_floor φ hA hB hs hs1 ht ht1, latDevAt, if_pos hst]
    · obtain rfl : s = 0 := by linarith
      rw [latDev_of_floor φ (p := p) (r := r + 1) (s := 0) (t := 0) (by linarith [hA])
        (by push_cast; linarith [hB]) le_rfl one_pos le_rfl one_pos, latDevAt,
        if_pos (by norm_num)]
      module
  · obtain rfl : t = 0 := by linarith
    rw [latDev_of_floor φ (p := p + 1) (r := r) (s := 0) (t := 0) (by push_cast; linarith [hA])
      (by linarith [hB]) le_rfl one_pos le_rfl one_pos, latDevAt, if_pos (by norm_num)]
    module

/-- On the closed down triangle at `(p, r)`. -/
theorem latDev_down (φ : ℤ × ℤ → Fin N.V) {z : ℂ} {p r : ℤ} {s t : ℝ}
    (hA : crdA z = p + s) (hB : crdB z = r + t) (hs : s ≤ 1) (ht : t ≤ 1) (hst : 1 ≤ s + t) :
    latDev φ z = (1 - t) • N.vtx (φ (p + 1, r)) + (s + t - 1) • N.vtx (φ (p + 1, r + 1)) +
      (1 - s) • N.vtx (φ (p, r + 1)) := by
  rcases hs.lt_or_eq with hs1 | rfl
  · rcases ht.lt_or_eq with ht1 | rfl
    · rw [latDev_of_floor φ hA hB (by linarith) hs1 (by linarith) ht1, latDevAt]
      split_ifs with h
      · obtain rfl : t = 1 - s := by linarith
        module
      · rfl
    · rw [latDev_of_floor φ (p := p) (r := r + 1) (s := s) (t := 0) (by linarith [hA])
        (by push_cast; linarith [hB]) (by linarith) hs1 le_rfl one_pos, latDevAt,
        if_pos (by linarith)]
      module
  · rcases ht.lt_or_eq with ht1 | rfl
    · rw [latDev_of_floor φ (p := p + 1) (r := r) (s := 0) (t := t) (by push_cast; linarith [hA])
        (by linarith [hB]) le_rfl one_pos (by linarith) ht1, latDevAt,
        if_pos (by linarith)]
      module
    · rw [latDev_of_floor φ (p := p + 1) (r := r + 1) (s := 0) (t := 0)
        (by push_cast; linarith [hA]) (by push_cast; linarith [hB]) le_rfl one_pos le_rfl one_pos,
        latDevAt, if_pos (by norm_num)]
      module

/-! ## Sectors of a lattice vertex -/

theorem ω_pow_three : ω ^ 3 = -1 := by
  have h := ω_sq
  linear_combination (ω + 1) * h

/-- `ω^j (s + tω)` in lattice coordinates, for the six sectors. -/
def secA (j : Fin 6) (s t : ℝ) : ℝ := ![s, -t, -s - t, -s, t, s + t] j

/-- The second coordinate. -/
def secB (j : Fin 6) (s t : ℝ) : ℝ := ![t, s + t, s, -t, -s - t, -s] j

theorem ω_pow_mul (j : Fin 6) (s t : ℝ) :
    ω ^ (j : ℕ) * ((s : ℂ) + (t : ℂ) * ω) = (secA j s t : ℂ) + (secB j s t : ℂ) * ω := by
  have h := ω_sq
  fin_cases j <;> simp [secA, secB]
  · linear_combination (t : ℂ) * h
  · linear_combination ((s : ℂ) + t * (ω + 1)) * h
  · linear_combination ((s : ℂ) * (ω + 1) + t * ω * (ω + 1)) * h
  · linear_combination ((s : ℂ) * ω * (ω + 1) + t * (ω ^ 3 + ω ^ 2 - 1)) * h
  · linear_combination ((s : ℂ) * (ω ^ 3 + ω ^ 2 - 1) + t * (ω ^ 3 - 1) * (ω + 1)) * h

/-- The six neighbours of `(a, b)`. -/
theorem add_ustep (a b : ℤ) :
    (a, b) + ustep 0 = (a + 1, b) ∧ (a, b) + ustep 1 = (a, b + 1) ∧
      (a, b) + ustep 2 = (a - 1, b + 1) ∧ (a, b) + ustep 3 = (a - 1, b) ∧
      (a, b) + ustep 4 = (a, b - 1) ∧ (a, b) + ustep 5 = (a + 1, b - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [ustep] <;> omega

theorem crdA_add (z w : ℂ) : crdA (z + w) = crdA z + crdA w := by
  simp only [crdA, add_re, add_im]; ring

theorem crdB_add (z w : ℂ) : crdB (z + w) = crdB z + crdB w := by
  simp only [crdB, add_im]; ring

theorem crdA_latZ (v : ℤ × ℤ) : crdA (latZ v) = v.1 := by rw [latZ_eq, crdA_mk]

theorem crdB_latZ (v : ℤ × ℤ) : crdB (latZ v) = v.2 := by rw [latZ_eq, crdB_mk]

/-- **The sector form**: on the closed `j`-th sector at `v`, the developing map is barycentric in
`φ v`, `φ (v + ustep j)`, `φ (v + ustep (j + 1))`. -/
theorem latDev_sector (φ : ℤ × ℤ → Fin N.V) (v : ℤ × ℤ) (j : Fin 6) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : s + t ≤ 1) :
    latDev φ (latZ v + ω ^ (j : ℕ) * ((s : ℂ) + (t : ℂ) * ω)) =
      (1 - s - t) • N.vtx (φ v) + s • N.vtx (φ (v + ustep j)) +
        t • N.vtx (φ (v + ustep (j + 1))) := by
  obtain ⟨a, b⟩ := v
  have hA : crdA (latZ (a, b) + ω ^ (j : ℕ) * ((s : ℂ) + (t : ℂ) * ω)) = a + secA j s t := by
    rw [crdA_add, crdA_latZ, ω_pow_mul, crdA_mk]
  have hB : crdB (latZ (a, b) + ω ^ (j : ℕ) * ((s : ℂ) + (t : ℂ) * ω)) = b + secB j s t := by
    rw [crdB_add, crdB_latZ, ω_pow_mul, crdB_mk]
  generalize latZ (a, b) + ω ^ (j : ℕ) * ((s : ℂ) + (t : ℂ) * ω) = z at hA hB ⊢
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := add_ustep a b
  fin_cases j
  · simp [secA, secB] at hA hB
    show latDev φ z = (1 - s - t) • N.vtx (φ (a, b)) + s • N.vtx (φ ((a, b) + ustep 0)) +
      t • N.vtx (φ ((a, b) + ustep 1))
    rw [e0, e1, latDev_up φ hA hB hs ht hst]
  · simp [secA, secB] at hA hB
    show latDev φ z = (1 - s - t) • N.vtx (φ (a, b)) + s • N.vtx (φ ((a, b) + ustep 1)) +
      t • N.vtx (φ ((a, b) + ustep 2))
    rw [e1, e2, latDev_down φ (p := a - 1) (r := b) (s := 1 - t) (t := s + t)
      (by push_cast; linarith [hA]) (by linarith [hB]) (by linarith) hst
      (by linarith), sub_add_cancel]
    module
  · simp [secA, secB] at hA hB
    show latDev φ z = (1 - s - t) • N.vtx (φ (a, b)) + s • N.vtx (φ ((a, b) + ustep 2)) +
      t • N.vtx (φ ((a, b) + ustep 3))
    rw [e2, e3, latDev_up φ (p := a - 1) (r := b) (s := 1 - s - t) (t := s)
      (by push_cast; linarith [hA]) (by linarith [hB]) (by linarith) hs
      (by linarith), sub_add_cancel]
    module
  · simp [secA, secB] at hA hB
    show latDev φ z = (1 - s - t) • N.vtx (φ (a, b)) + s • N.vtx (φ ((a, b) + ustep 3)) +
      t • N.vtx (φ ((a, b) + ustep 4))
    rw [e3, e4, latDev_down φ (p := a - 1) (r := b - 1) (s := 1 - s) (t := 1 - t)
      (by push_cast; linarith [hA]) (by push_cast; linarith [hB]) (by linarith) (by linarith)
      (by linarith), sub_add_cancel, sub_add_cancel]
    module
  · simp [secA, secB] at hA hB
    show latDev φ z = (1 - s - t) • N.vtx (φ (a, b)) + s • N.vtx (φ ((a, b) + ustep 4)) +
      t • N.vtx (φ ((a, b) + ustep 5))
    rw [e4, e5, latDev_up φ (p := a) (r := b - 1) (s := t) (t := 1 - s - t)
      (by linarith [hA]) (by push_cast; linarith [hB]) ht (by linarith)
      (by linarith), sub_add_cancel]
    module
  · simp [secA, secB] at hA hB
    show latDev φ z = (1 - s - t) • N.vtx (φ (a, b)) + s • N.vtx (φ ((a, b) + ustep 5)) +
      t • N.vtx (φ ((a, b) + ustep 0))
    rw [e5, e0, latDev_down φ (p := a) (r := b - 1) (s := s + t) (t := 1 - s)
      (by linarith [hA]) (by push_cast; linarith [hB]) hst (by linarith)
      (by linarith), sub_add_cancel]
    module

/-- The face map in lattice coordinates. -/
theorem faceMap_eq_crd (f : Fin N.V × Fin N.V × Fin N.V) (u : ℂ) :
    N.faceMap f u = (1 - crdA u - crdB u) • N.vtx f.1 + crdA u • N.vtx f.2.1 +
      crdB u • N.vtx f.2.2 := by
  unfold Net.faceMap crdA crdB
  congr 2
  congr 1
  ring

theorem mem_stdTri_iff_crd {u : ℂ} :
    u ∈ stdTri ↔ 0 ≤ crdA u ∧ 0 ≤ crdB u ∧ crdA u + crdB u ≤ 1 := by
  have h3 : 0 < √3 := by positivity
  rw [mem_stdTri_iff]
  unfold crdA crdB
  constructor
  · rintro ⟨h1, h2, h4⟩
    refine ⟨?_, by positivity, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ h3]; linarith
    · have : u.re - u.im / √3 + 2 * u.im / √3 = u.re + u.im / √3 := by ring
      rw [this, ← le_sub_iff_add_le', div_le_iff₀ h3]; linarith
  · rintro ⟨h1, h2, h4⟩
    have h2' : 0 ≤ u.im := by
      by_contra h
      have : 2 * u.im / √3 < 0 := div_neg_of_neg_of_pos (by linarith [not_le.1 h]) h3
      linarith
    refine ⟨h2', ?_, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ h3] at h1; linarith
    · have : u.re - u.im / √3 + 2 * u.im / √3 = u.re + u.im / √3 := by ring
      rw [this, ← le_sub_iff_add_le', div_le_iff₀ h3] at h4; linarith

/-- On the closed `j`-th sector at `v`, the developing map is the face map of the labelled
sector. -/
theorem latDev_sector_faceMap (φ : ℤ × ℤ → Fin N.V) (v : ℤ × ℤ) (j : Fin 6) {u : ℂ}
    (hu : u ∈ stdTri) :
    latDev φ (latZ v + ω ^ (j : ℕ) * u) =
      N.faceMap (φ v, φ (v + ustep j), φ (v + ustep (j + 1))) u := by
  obtain ⟨h1, h2, h3⟩ := mem_stdTri_iff_crd.1 hu
  have e := latDev_sector φ v j h1 h2 h3
  rw [← eq_crd u] at e
  rw [e, faceMap_eq_crd]

/-! ## Every point lies in a sector of every lattice vertex -/

theorem norm_ω_pow (j : ℕ) : ‖ω ^ j‖ = 1 := by rw [norm_pow, norm_ω, one_pow]

/-- `w = v + ω^j u` with `u` in the closed first quadrant of lattice coordinates. -/
theorem exists_sector (v : ℤ × ℤ) (w : ℂ) :
    ∃ j : Fin 6, ∃ u : ℂ, 0 ≤ crdA u ∧ 0 ≤ crdB u ∧ w = latZ v + ω ^ (j : ℕ) * u := by
  set a := crdA (w - latZ v)
  set b := crdB (w - latZ v)
  have hw : w = latZ v + ((a : ℂ) + (b : ℂ) * ω) := by rw [← eq_crd]; ring
  have key : ∀ (j : Fin 6) (s t : ℝ), secA j s t = a → secB j s t = b → 0 ≤ s → 0 ≤ t →
      ∃ j : Fin 6, ∃ u : ℂ, 0 ≤ crdA u ∧ 0 ≤ crdB u ∧ w = latZ v + ω ^ (j : ℕ) * u := by
    intro j s t ha hb hs ht
    refine ⟨j, (s : ℂ) + (t : ℂ) * ω, by rwa [crdA_mk], by rwa [crdB_mk], ?_⟩
    rw [ω_pow_mul, ha, hb]
    exact hw
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · exact key 0 a b (by simp [secA]) (by simp [secB]) ha hb
  · rcases le_total 0 (a + b) with hab | hab
    · exact key 5 (-b) (a + b) (by simp [secA]) (by simp [secB]) (by linarith) hab
    · exact key 4 (-a - b) a (by simp [secA]) (by simp [secB]) (by linarith) ha
  · rcases le_total 0 (a + b) with hab | hab
    · exact key 1 (a + b) (-a) (by simp [secA]) (by simp [secB]) hab (by linarith)
    · exact key 2 b (-a - b) (by simp [secA]; ring) (by simp [secB]) hb (by linarith)
  · exact key 3 (-a) (-b) (by simp [secA]) (by simp [secB]) (by linarith) (by linarith)

theorem crd_sum_sq_le (u : ℂ) : (crdA u + crdB u) ^ 2 ≤ 4 / 3 * ‖u‖ ^ 2 := by
  have hc : ((√3)⁻¹) ^ 2 = 1 / 3 := by rw [inv_pow, sqrt3_sq]; norm_num
  have e : crdA u + crdB u = u.re + (√3)⁻¹ * u.im := by unfold crdA crdB; ring
  rw [e, Complex.sq_norm, Complex.normSq_apply]
  have key : 4 / 3 * (u.re * u.re + u.im * u.im) - (u.re + (√3)⁻¹ * u.im) ^ 2 =
      ((√3)⁻¹ * u.re - u.im) ^ 2 := by
    linear_combination (-(u.re * u.re + u.im * u.im)) * hc
  nlinarith [sq_nonneg ((√3)⁻¹ * u.re - u.im)]

/-- Inside the hexagon's inscribed disc, the sector coordinate lies in the standard triangle. -/
theorem mem_stdTri_of_norm_lt {u : ℂ} (h1 : 0 ≤ crdA u) (h2 : 0 ≤ crdB u) (hu : ‖u‖ < √3 / 2) :
    u ∈ stdTri := by
  refine mem_stdTri_iff_crd.2 ⟨h1, h2, ?_⟩
  have hs := crd_sum_sq_le u
  have hn : ‖u‖ ^ 2 < 3 / 4 := by
    have h0 := norm_nonneg u
    have : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, sqrt3_sq]; norm_num
    nlinarith
  nlinarith

/-! ## Lattice charts and their stars -/

/-- `φ` labels the lattice faces of `𝓡` by positively oriented faces of `N`: each `F ∈ 𝓡` is a
lattice face, and `(φ F.1, φ F.2.1, φ F.2.2)` is a rotation of a face of `N`. -/
def IsLatChart (N : Net) (φ : ℤ × ℤ → Fin N.V) (𝓡 : Set LatFace) : Prop :=
  ∀ F ∈ 𝓡, IsLatFace F ∧ (φ F.2.1, φ F.2.2) ∈ N.linkArcs (φ F.1)

/-- The lattice vertices whose six sectors lie in `𝓡`. -/
def latInt (𝓡 : Set LatFace) : Set (ℤ × ℤ) := {v | ∀ j : Fin 6, (sector v j).1 ∈ 𝓡}

theorem arc_corner (hN : N.ClosedOriented) (φ : ℤ × ℤ → Fin N.V) {F : LatFace}
    (h : (φ F.2.1, φ F.2.2) ∈ N.linkArcs (φ F.1)) (i : Fin 3) :
    (φ (corner F (i + 1)), φ (corner F (i + 2))) ∈ N.linkArcs (φ (corner F i)) := by
  have h1 := (mem_linkArcs_rotate hN).1 h
  have h2 := (mem_linkArcs_rotate hN).1 h1
  fin_cases i
  · exact h
  · exact h1
  · exact h2

/-- The six arcs of the star of an interior lattice vertex. -/
theorem star_arc (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {v : ℤ × ℤ} (hv : v ∈ latInt 𝓡) (j : Fin 6) :
    (φ (v + ustep j), φ (v + ustep (j + 1))) ∈ N.linkArcs (φ v) := by
  obtain ⟨h0, h1, h2⟩ := corner_sector v j
  have h := arc_corner hN φ (hφ _ (hv j)).2 (sector v j).2
  rw [h0, h1, h2] at h
  exact h

theorem lv_succ (v : Fin N.V) (k : ℕ) : N.lv v (k + 1) = N.linkNext v (N.lv v k) := rfl

/-- The link of `φ v` read off the lattice: `w_{k₀ + n} = φ (v + ustep n)`. -/
theorem exists_lv_eq (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {v : ℤ × ℤ} (hv : v ∈ latInt 𝓡) (hL : N.linkCycleB (φ v) = true) :
    ∃ k₀ < N.deg (φ v), ∀ n : ℕ, N.lv (φ v) (k₀ + n) = φ (v + ustep (n : Fin 6)) := by
  obtain ⟨k₀, hk₀, h1, -⟩ := exists_lv_of_mem hN hL (star_arc hN hφ hv 0)
  refine ⟨k₀, hk₀, fun n => ?_⟩
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [← add_assoc, lv_succ, ih, linkNext_eq_of_mem hN (star_arc hN hφ hv (n : Fin 6))]
    push_cast
    rfl

/-- **Interior lattice vertices have degree 6** (unless `φ` identifies the opposite neighbours
`v + ustep 3` and `v + ustep 0`). -/
theorem deg_eq_six (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {v : ℤ × ℤ} (hv : v ∈ latInt 𝓡)
    (h3 : φ (v + ustep 3) ≠ φ (v + ustep 0)) : N.deg (φ v) = 6 := by
  obtain ⟨k₀, -, hk⟩ := exists_lv_eq h.1 hφ hv (h.2.1 _)
  have e6 : N.lv (φ v) (k₀ + 6) = N.lv (φ v) (k₀ + 0) := by
    rw [hk, hk]
    rfl
  rw [lv_eq_lv_iff h.1 (h.2.1 _)] at e6
  have hd3 := h.2.2 (φ v)
  have hdvd : N.deg (φ v) ∣ 6 := by
    have h0 := Nat.sub_mod_eq_zero_of_mod_eq e6
    rw [show k₀ + 6 - (k₀ + 0) = 6 by omega] at h0
    exact Nat.dvd_of_mod_eq_zero h0
  have hd6 : N.deg (φ v) ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases hd : N.deg (φ v)
  · exfalso
    apply h3
    have e3 : N.lv (φ v) (k₀ + 3) = N.lv (φ v) (k₀ + 0) := by
      rw [lv_eq_lv_iff h.1 (h.2.1 _), hd]
      omega
    rw [hk, hk] at e3
    simpa using e3
  · norm_num at hdvd
  · norm_num at hdvd
  · rfl

/-! ## The chart identity at an interior vertex -/

theorem ω_pow_six : ω ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, ω_pow_three]
  norm_num

theorem ω_pow_mod (n : ℕ) : ω ^ (n % 6) = ω ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 6, pow_add, pow_mul, ω_pow_six, one_pow, mul_one]

theorem exp_sector_angle (k : ℕ) : cexp (↑(2 * π * (k : ℝ) / ((6 : ℕ) : ℝ)) * I) = ω ^ k := by
  have hω : ω = cexp (↑(π / 3) * I) := ω₆_eq
  rw [hω, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem starFace_mod_six (h : N.IsTriSurface) {x : Fin N.V} (h6 : N.deg x = 6) (n : ℕ) :
    N.starFace x (n % 6) = N.starFace x n := by
  have e1 : N.lv x (n % 6) = N.lv x n := by
    rw [lv_eq_lv_iff h.1 (h.2.1 x), h6]
    omega
  have e2 : N.lv x (n % 6 + 1) = N.lv x (n + 1) := by
    rw [lv_eq_lv_iff h.1 (h.2.1 x), h6]
    omega
  unfold Net.starFace
  rw [e1, e2]

/-- **The lattice chart in the vertex chart.** On the closed `j`-th sector at a vertex `v` with
`w_{k₀ + n} = φ (v + ustep n)` and `deg (φ v) = 6`, the developing map lies in the face
`(k₀ + j) mod 6` of `φ v`, develops to `u` there, and the vertex chart of `φ v` reads it as
`ω^{k₀} ω^j u`. -/
theorem starChartAmb_latDev (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V} {v : ℤ × ℤ}
    (h6 : N.deg (φ v) = 6) {k₀ : ℕ}
    (hk : ∀ n : ℕ, N.lv (φ v) (k₀ + n) = φ (v + ustep (n : Fin 6))) (j : Fin 6) {u : ℂ}
    (hu : u ∈ stdTri) :
    latDev φ (latZ v + ω ^ (j : ℕ) * u) ∈ N.faceSet (N.starFace (φ v) ((k₀ + j) % 6)) ∧
      N.devPt (φ v) ((k₀ + j) % 6) (latDev φ (latZ v + ω ^ (j : ℕ) * u)) = u ∧
      N.starChartAmb (φ v) (latDev φ (latZ v + ω ^ (j : ℕ) * u)) = ω ^ k₀ * (ω ^ (j : ℕ) * u) := by
  have hL := h.2.1 (φ v)
  have hsf : N.starFace (φ v) ((k₀ + j) % 6) = (φ v, φ (v + ustep j), φ (v + ustep (j + 1))) := by
    rw [starFace_mod_six h h6]
    unfold Net.starFace
    rw [hk, show k₀ + (j : ℕ) + 1 = k₀ + ((j : ℕ) + 1) by ring, hk]
    simp
  have hdev : latDev φ (latZ v + ω ^ (j : ℕ) * u) =
      N.faceMap (N.starFace (φ v) ((k₀ + j) % 6)) u := by
    rw [hsf, latDev_sector_faceMap φ v j hu]
  have hmem : latDev φ (latZ v + ω ^ (j : ℕ) * u) ∈ N.faceSet (N.starFace (φ v) ((k₀ + j) % 6)) := by
    rw [hdev]
    exact faceMap_mem_faceSet _ hu
  have hpt : N.devPt (φ v) ((k₀ + j) % 6) (latDev φ (latZ v + ω ^ (j : ℕ) * u)) = u := by
    rw [hdev]
    exact devPt_faceMap h.1 hL _ u
  refine ⟨hmem, hpt, ?_⟩
  have hkd : (k₀ + j) % 6 < N.deg (φ v) := by
    rw [h6]
    exact Nat.mod_lt _ (by norm_num)
  rw [starChartAmb_eq h.1 hL (h.2.2 _) hkd hmem]
  unfold Net.sectorVal
  have hc : ((N.coneExp (φ v) : ℝ) : ℂ) = 1 := by
    simp [Net.coneExp, h6]
  rw [hpt, hc, cpow_one, h6, exp_sector_angle, ω_pow_mod, pow_add, mul_assoc]

/-! ## The lattice chart -/

open Classical in
/-- **The lattice chart**: the developing map as a map to the flat surface (a vertex where it
leaves the surface). -/
def latChart (hN : N.ClosedOriented) (φ : ℤ × ℤ → Fin N.V) (z : ℂ) : N.FlatPt :=
  if h : latDev φ z ∈ N.surface then ⟨_, h⟩ else N.vtxPt hN (φ (0, 0))

theorem latChart_pt (hN : N.ClosedOriented) (φ : ℤ × ℤ → Fin N.V) {z : ℂ}
    (h : latDev φ z ∈ N.surface) : (latChart hN φ z).pt = latDev φ z := by
  unfold latChart
  rw [dif_pos h]

/-- **The lattice chart near an interior vertex**: on the disc of radius `√3/2` about `v` it is
the inverse vertex chart of `φ v` after the rotation `ω^{k₀}`, and the flat distance from `φ v`
is the distance from `v`. -/
theorem latChart_near (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {v : ℤ × ℤ} (hv : v ∈ latInt 𝓡)
    (h3 : φ (v + ustep 3) ≠ φ (v + ustep 0)) :
    N.deg (φ v) = 6 ∧ ∃ k₀ : ℕ, ∀ w : ℂ, ‖w - latZ v‖ < √3 / 2 →
      edist (N.vtxPt h.1 (φ v)) (latChart h.1 φ w) = ENNReal.ofReal ‖w - latZ v‖ ∧
      N.starChart (φ v) (latChart h.1 φ w) = ω ^ k₀ * (w - latZ v) ∧
      latChart h.1 φ w = N.chartInv h.1 (φ v) (ω ^ k₀ * (w - latZ v)) := by
  have h6 := deg_eq_six h hφ hv h3
  refine ⟨h6, ?_⟩
  obtain ⟨k₀, -, hk⟩ := exists_lv_eq h.1 hφ hv (h.2.1 _)
  refine ⟨k₀, fun w hw => ?_⟩
  obtain ⟨j, u, hu1, hu2, rfl⟩ := exists_sector v w
  have hnu : ‖latZ v + ω ^ (j : ℕ) * u - latZ v‖ = ‖u‖ := by
    rw [add_sub_cancel_left, norm_mul, norm_ω_pow, one_mul]
  have hu : u ∈ stdTri := mem_stdTri_of_norm_lt hu1 hu2 (by rw [← hnu]; exact hw)
  obtain ⟨hmem, hpt, hchart⟩ := starChartAmb_latDev h h6 hk j hu
  have hp := latChart_pt h.1 φ (starFace_mem_surface h.1 (h.2.1 _) hmem)
  have hmem' : (latChart h.1 φ (latZ v + ω ^ (j : ℕ) * u)).pt ∈
      N.faceSet (N.starFace (φ v) ((k₀ + j) % 6)) := by
    rw [hp]
    exact hmem
  have hed : edist (N.vtxPt h.1 (φ v)) (latChart h.1 φ (latZ v + ω ^ (j : ℕ) * u)) =
      ENNReal.ofReal ‖latZ v + ω ^ (j : ℕ) * u - latZ v‖ := by
    rw [edist_vtxPt_eq h.1 (h.2.1 _) hmem', hp, hpt, hnu]
  have hsc : N.starChart (φ v) (latChart h.1 φ (latZ v + ω ^ (j : ℕ) * u)) =
      ω ^ k₀ * (latZ v + ω ^ (j : ℕ) * u - latZ v) := by
    unfold Net.starChart
    rw [hp, hchart, add_sub_cancel_left]
  refine ⟨hed, hsc, ?_⟩
  rw [← hsc]
  refine (chartInv_starChart h.1 (h.2.1 _) (h.2.2 _) ?_).symm
  rw [hed]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hw

/-! ## Holomorphy through lattice charts -/

/-- The chart domain: the discs of radius `√3/2` about the interior vertices. -/
def latDom (𝓡 : Set LatFace) : Set ℂ := ⋃ v ∈ latInt 𝓡, Metric.ball (latZ v) (√3 / 2)

theorem isOpen_latDom (𝓡 : Set LatFace) : IsOpen (latDom 𝓡) :=
  isOpen_biUnion fun _ _ => Metric.isOpen_ball

/-- **A uniformizer is holomorphic through a lattice chart**, off the pole. -/
theorem differentiableAt_latChart {hP : N.IsPrimeSixNet} {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f)
    {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace} (hφ : IsLatChart N φ 𝓡)
    (hop : ∀ v ∈ latInt 𝓡, φ (v + ustep 3) ≠ φ (v + ustep 0)) {w : ℂ} (hw : w ∈ latDom 𝓡)
    (hne : latChart hP.1 φ w ≠ N.vtxPt hP.1 h₀) :
    DifferentiableAt ℂ (f ∘ latChart hP.1 φ) w := by
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨v, hv, hwv⟩ := Set.mem_iUnion₂.1 hw
  rw [Metric.mem_ball, dist_eq_norm] at hwv
  obtain ⟨h6, k₀, hk⟩ := latChart_near h hφ hv (hop v hv)
  set e := N.vertexChart h (φ v)
  have hS : IsOpen {ζ | ζ ∈ e.target ∧ N.chartInv hP.1 (φ v) ζ ≠ N.vtxPt hP.1 h₀} :=
    e.isOpen_inter_preimage_symm isOpen_compl_singleton
  have hζ : ω ^ k₀ * (w - latZ v) ∈ e.target := by
    rw [vertexChart_target, mem_ball_zero_iff, norm_mul, norm_ω_pow, one_mul]
    have hc : N.coneExp (φ v) = 1 := by simp [Net.coneExp, h6]
    rw [hc, Real.rpow_one]
    exact hwv
  have hg : DifferentiableAt ℂ (f ∘ N.chartInv hP.1 (φ v)) (ω ^ k₀ * (w - latZ v)) := by
    refine (hU.2.2.1 (φ v)).differentiableAt (hS.mem_nhds ⟨hζ, ?_⟩)
    rw [← (hk w hwv).2.2]
    exact hne
  have hcomp : DifferentiableAt ℂ (fun w' => (f ∘ N.chartInv hP.1 (φ v)) (ω ^ k₀ * (w' - latZ v)))
      w :=
    DifferentiableAt.comp (f := fun w' : ℂ => ω ^ k₀ * (w' - latZ v)) w hg
      ((differentiableAt_id.sub_const _).const_mul _)
  refine hcomp.congr_of_eventuallyEq ?_
  have hball : Metric.ball (latZ v) (√3 / 2) ∈ nhds w := Metric.isOpen_ball.mem_nhds (by
    rw [Metric.mem_ball, dist_eq_norm]; exact hwv)
  filter_upwards [hball] with w' hw'
  rw [Metric.mem_ball, dist_eq_norm] at hw'
  simp only [Function.comp_apply]
  rw [(hk w' hw').2.2]

theorem differentiableOn_latChart {hP : N.IsPrimeSixNet} {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f)
    {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace} (hφ : IsLatChart N φ 𝓡)
    (hop : ∀ v ∈ latInt 𝓡, φ (v + ustep 3) ≠ φ (v + ustep 0)) :
    DifferentiableOn ℂ (f ∘ latChart hP.1 φ)
      {w | w ∈ latDom 𝓡 ∧ latChart hP.1 φ w ≠ N.vtxPt hP.1 h₀} :=
  fun _ hw => (differentiableAt_latChart hU hφ hop hw.1 hw.2).differentiableWithinAt

/-- **The derivative is intrinsic**: at an interior lattice vertex `v`, the derivative of `g`
through the lattice chart has the modulus of its derivative in the vertex chart of `φ v`. -/
theorem norm_deriv_latChart (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {v : ℤ × ℤ} (hv : v ∈ latInt 𝓡)
    (h3 : φ (v + ustep 3) ≠ φ (v + ustep 0)) (g : N.FlatPt → ℂ) :
    ‖deriv (g ∘ latChart h.1 φ) (latZ v)‖ = ‖deriv (g ∘ N.chartInv h.1 (φ v)) 0‖ := by
  obtain ⟨-, k₀, hk⟩ := latChart_near h hφ hv h3
  have hball : Metric.ball (latZ v) (√3 / 2) ∈ nhds (latZ v) :=
    Metric.ball_mem_nhds _ (by positivity)
  have heq : (g ∘ latChart h.1 φ) =ᶠ[nhds (latZ v)]
      fun w => (g ∘ N.chartInv h.1 (φ v)) (ω ^ k₀ * (w - latZ v)) := by
    filter_upwards [hball] with w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    simp only [Function.comp_apply]
    rw [(hk w hw).2.2]
  rw [heq.deriv_eq]
  have hd : deriv (fun w => (g ∘ N.chartInv h.1 (φ v)) (ω ^ k₀ * (w - latZ v))) (latZ v) =
      ω ^ k₀ * deriv (g ∘ N.chartInv h.1 (φ v)) 0 := by
    rw [deriv_comp_sub_const (f := fun x => (g ∘ N.chartInv h.1 (φ v)) (ω ^ k₀ * x)),
      deriv_comp_mul_left, sub_self, mul_zero, smul_eq_mul]
  rw [hd, norm_mul, norm_ω_pow, one_mul]

/-! ## Faces, weights and the closed region -/

theorem latZ_sub (a b : ℤ × ℤ) : latZ (a - b) = latZ a - latZ b := by
  simp only [latZ, latPt, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

theorem latZ_zsmul (n : ℤ) (c : ℤ × ℤ) : latZ (n • c) = n * latZ c := by
  simp only [latZ_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  ring

theorem latZ_ustep_nat (n : ℕ) : latZ (ustep (n : Fin 6)) = ω ^ n := by
  induction n with
  | zero => simp [latZ, latPt, ustep]
  | succ n ih =>
    unfold latZ at ih ⊢
    rw [Nat.cast_succ, latPt_ustep_succ, ih, pow_succ, mul_comm]

theorem latZ_ustep (k : Fin 6) : latZ (ustep k) = ω ^ (k : ℕ) := by
  have h := latZ_ustep_nat (k : ℕ)
  rwa [Fin.cast_val_eq_self] at h

theorem latZ_ustep_succ (k : Fin 6) : latZ (ustep (k + 1)) = ω ^ ((k : ℕ) + 1) := by
  have h := latZ_ustep_nat ((k : ℕ) + 1)
  rwa [Nat.cast_succ, Fin.cast_val_eq_self] at h

/-- `w` lies in the closed lattice face `F`: a convex combination of its corners. -/
def InLatFace (F : LatFace) (w : ℂ) : Prop :=
  ∃ l : Fin 3 → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧ w = ∑ i, (l i : ℂ) * latZ (corner F i)

/-- The closed region of `𝓡`: the union of its closed faces. -/
def latReg (𝓡 : Set LatFace) : Set ℂ := {w | ∃ F ∈ 𝓡, InLatFace F w}

/-- The lattice vertices of `𝓡`: the corners of its faces. -/
def latVerts (𝓡 : Set LatFace) : Set (ℤ × ℤ) := {a | ∃ F ∈ 𝓡, ∃ i, corner F i = a}

/-- **The developing map is barycentric on a closed lattice face.** -/
theorem latDev_eq_weights (φ : ℤ × ℤ → Fin N.V) {F : LatFace} (hF : IsLatFace F)
    {l : Fin 3 → ℝ} (hl : ∀ i, 0 ≤ l i) (hs : ∑ i, l i = 1) :
    latDev φ (∑ i, (l i : ℂ) * latZ (corner F i)) = ∑ i, l i • N.vtx (φ (corner F i)) := by
  rw [Fin.sum_univ_three] at hs
  have hs' : (l 0 : ℂ) + l 1 + l 2 = 1 := by exact_mod_cast hs
  obtain ⟨p, r, rfl | rfl⟩ := hF
  · have hw : ∑ i, (l i : ℂ) * latZ (corner (upFace p r) i) =
        (((p : ℝ) + l 1 : ℝ) : ℂ) + (((r : ℝ) + l 2 : ℝ) : ℂ) * ω := by
      simp only [Fin.sum_univ_three, corner_zero, corner_one, corner_two, upFace, latZ_eq]
      push_cast
      linear_combination ((p : ℂ) + (r : ℂ) * ω) * hs'
    rw [hw, latDev_up φ (p := p) (r := r) (s := l 1) (t := l 2) (crdA_mk _ _) (crdB_mk _ _)
      (hl 1) (hl 2) (by linarith [hl 0])]
    simp only [Fin.sum_univ_three, corner_zero, corner_one, corner_two, upFace]
    rw [show 1 - l 1 - l 2 = l 0 by linarith]
  · have hw : ∑ i, (l i : ℂ) * latZ (corner (downFace p r) i) =
        (((p : ℝ) + (l 0 + l 1) : ℝ) : ℂ) + (((r : ℝ) + (l 1 + l 2) : ℝ) : ℂ) * ω := by
      simp only [Fin.sum_univ_three, corner_zero, corner_one, corner_two, downFace, latZ_eq]
      push_cast
      linear_combination ((p : ℂ) + (r : ℂ) * ω) * hs'
    rw [hw, latDev_down φ (p := p) (r := r) (s := l 0 + l 1) (t := l 1 + l 2) (crdA_mk _ _)
      (crdB_mk _ _) (by linarith [hl 2]) (by linarith [hl 0]) (by linarith [hl 1])]
    simp only [Fin.sum_univ_three, corner_zero, corner_one, corner_two, downFace]
    rw [show 1 - (l 1 + l 2) = l 0 by linarith, show l 0 + l 1 + (l 1 + l 2) - 1 = l 1 by linarith,
      show 1 - (l 0 + l 1) = l 2 by linarith]

/-- An arc of a link spans a face. -/
theorem exists_face_of_mem_linkArcs (hN : N.ClosedOriented) {v x y : Fin N.V}
    (h : (x, y) ∈ N.linkArcs v) : ∃ g ∈ N.faces, N.faceSet (v, x, y) = N.faceSet g := by
  rcases (mem_linkArcs_iff hN).1 h with h1 | h1 | h1
  · exact ⟨_, h1, rfl⟩
  · exact ⟨_, h1, (faceSet_rot v x y).trans (faceSet_rot x y v)⟩
  · exact ⟨_, h1, faceSet_rot v x y⟩

/-- The closed region develops into the surface. -/
theorem latDev_mem_surface (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {w : ℂ} (hw : w ∈ latReg 𝓡) : latDev φ w ∈ N.surface := by
  obtain ⟨F, hF, l, hl, hs, rfl⟩ := hw
  obtain ⟨hF1, hF2⟩ := hφ F hF
  obtain ⟨g, hg, he⟩ := exists_face_of_mem_linkArcs hN hF2
  refine Set.mem_iUnion₂.2 ⟨g, hg, ?_⟩
  rw [← he, latDev_eq_weights φ hF1 hl hs, Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hs
  simp only [corner_zero, corner_one, corner_two]
  exact mem_convexHull_three (hl 0) (hl 1) (hl 2) hs

/-- Weights `1 - s - t, s, t` at the corners `k, k + 1, k + 2`. -/
def rotW (k : Fin 3) (s t : ℝ) (i : Fin 3) : ℝ :=
  (if i = k then 1 - s - t else 0) + (if i = k + 1 then s else 0) + (if i = k + 2 then t else 0)

theorem sum_rotW_mul (k : Fin 3) (s t : ℝ) (X : Fin 3 → ℂ) :
    ∑ i, (rotW k s t i : ℂ) * X i =
      ((1 - s - t : ℝ) : ℂ) * X k + (s : ℂ) * X (k + 1) + (t : ℂ) * X (k + 2) := by
  fin_cases k <;> simp [rotW, Fin.sum_univ_three] <;> ring

/-- **The discs lie in the closed region.** -/
theorem latDom_subset_latReg (𝓡 : Set LatFace) : latDom 𝓡 ⊆ latReg 𝓡 := by
  intro w hw
  obtain ⟨v, hv, hwv⟩ := Set.mem_iUnion₂.1 hw
  rw [Metric.mem_ball, dist_eq_norm] at hwv
  obtain ⟨j, u, hu1, hu2, rfl⟩ := exists_sector v w
  have hnu : ‖latZ v + ω ^ (j : ℕ) * u - latZ v‖ = ‖u‖ := by
    rw [add_sub_cancel_left, norm_mul, norm_ω_pow, one_mul]
  have hu : u ∈ stdTri := mem_stdTri_of_norm_lt hu1 hu2 (by rw [← hnu]; exact hwv)
  obtain ⟨h1, h2, h3⟩ := mem_stdTri_iff_crd.1 hu
  refine ⟨(sector v j).1, hv j, rotW (sector v j).2 (crdA u) (crdB u), ?_, ?_, ?_⟩
  · intro i
    unfold rotW
    split_ifs <;> linarith
  · simp only [rotW, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · obtain ⟨c0, c1, c2⟩ := corner_sector v j
    simp only [sum_rotW_mul, c0, c1, c2, latZ_add, latZ_ustep_succ]
    rw [latZ_ustep]
    have hu' := eq_crd u
    push_cast
    linear_combination (ω ^ (j : ℕ)) * hu'

/-! ## Injectivity -/

theorem sum_vtx_apply (φ : ℤ × ℤ → Fin N.V) (c : Fin 3 → ℤ × ℤ) (l : Fin 3 → ℝ) (x : Fin N.V) :
    (∑ i, l i • N.vtx (φ (c i))) x = (√2)⁻¹ * ∑ i, if x = φ (c i) then l i else 0 := by
  simp only [Fin.sum_univ_three, vtx, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    smul_eq_mul]
  split_ifs <;> ring

theorem sum_mul_eq_sum_weight {C : Finset (ℤ × ℤ)} {c : Fin 3 → ℤ × ℤ} (hc : ∀ i, c i ∈ C)
    (l : Fin 3 → ℝ) (g : ℤ × ℤ → ℝ) :
    ∑ i, l i * g (c i) = ∑ a ∈ C, (∑ i, if c i = a then l i else 0) * g a := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq, if_pos (hc i)]

theorem sum_latZ_eq (c : Fin 3 → ℤ × ℤ) (l : Fin 3 → ℝ) :
    ∑ i, (l i : ℂ) * latZ (c i) =
      ((∑ i, l i * ((c i).1 : ℝ) : ℝ) : ℂ) + ((∑ i, l i * ((c i).2 : ℝ) : ℝ) : ℂ) * ω := by
  simp only [Fin.sum_univ_three, latZ_eq]
  push_cast
  ring

/-- **Weights determine the point**: if `φ` is injective on a finite set containing the `c i` and
the `d i`, equal combinations of their vertices come from equal combinations of the lattice
points. -/
theorem sum_latZ_eq_of_sum_vtx_eq {φ : ℤ × ℤ → Fin N.V} {C : Finset (ℤ × ℤ)}
    (hinj : Set.InjOn φ C) {c d : Fin 3 → ℤ × ℤ} (hc : ∀ i, c i ∈ C) (hd : ∀ i, d i ∈ C)
    {l m : Fin 3 → ℝ} (h : ∑ i, l i • N.vtx (φ (c i)) = ∑ i, m i • N.vtx (φ (d i))) :
    ∑ i, (l i : ℂ) * latZ (c i) = ∑ i, (m i : ℂ) * latZ (d i) := by
  have hW : ∀ a ∈ C, (∑ i, if c i = a then l i else 0) = ∑ i, if d i = a then m i else 0 := by
    intro a ha
    have h1 := congrArg (fun x : N.Amb => x (φ a)) h
    simp only [sum_vtx_apply] at h1
    have h2 := mul_left_cancel₀ (inv_ne_zero (by positivity : (√2 : ℝ) ≠ 0)) h1
    have ec : ∀ i, (φ a = φ (c i)) ↔ (c i = a) := fun i =>
      ⟨fun e => hinj (hc i) ha e.symm, fun e => by rw [e]⟩
    have ed : ∀ i, (φ a = φ (d i)) ↔ (d i = a) := fun i =>
      ⟨fun e => hinj (hd i) ha e.symm, fun e => by rw [e]⟩
    simpa only [ec, ed] using h2
  have e1 : ∑ i, l i * ((c i).1 : ℝ) = ∑ i, m i * ((d i).1 : ℝ) :=
    (sum_mul_eq_sum_weight hc l (fun a => (a.1 : ℝ))).trans
      ((Finset.sum_congr rfl fun a ha => by rw [hW a ha]).trans
        (sum_mul_eq_sum_weight hd m (fun a => (a.1 : ℝ))).symm)
  have e2 : ∑ i, l i * ((c i).2 : ℝ) = ∑ i, m i * ((d i).2 : ℝ) :=
    (sum_mul_eq_sum_weight hc l (fun a => (a.2 : ℝ))).trans
      ((Finset.sum_congr rfl fun a ha => by rw [hW a ha]).trans
        (sum_mul_eq_sum_weight hd m (fun a => (a.2 : ℝ))).symm)
  rw [sum_latZ_eq c l, sum_latZ_eq d m, e1, e2]

/-- **Injectivity**: a chart injective on the vertices of `𝓡` develops its closed region
injectively. -/
theorem eq_of_latDev_eq {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace} (hφ : IsLatChart N φ 𝓡)
    (hinj : Set.InjOn φ (latVerts 𝓡)) {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ latReg 𝓡) (hw₂ : w₂ ∈ latReg 𝓡)
    (h : latDev φ w₁ = latDev φ w₂) : w₁ = w₂ := by
  obtain ⟨F₁, hF₁, l, hl, hls, rfl⟩ := hw₁
  obtain ⟨F₂, hF₂, m, hm, hms, rfl⟩ := hw₂
  rw [latDev_eq_weights φ (hφ F₁ hF₁).1 hl hls, latDev_eq_weights φ (hφ F₂ hF₂).1 hm hms] at h
  refine sum_latZ_eq_of_sum_vtx_eq
    (C := Finset.image (corner F₁) Finset.univ ∪ Finset.image (corner F₂) Finset.univ)
    (hinj.mono ?_) (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) h
  intro a ha
  rw [Finset.coe_union, Finset.coe_image, Finset.coe_image] at ha
  rcases ha with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
  · exact ⟨F₁, hF₁, i, rfl⟩
  · exact ⟨F₂, hF₂, i, rfl⟩

theorem latChart_injOn (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) (hinj : Set.InjOn φ (latVerts 𝓡)) :
    Set.InjOn (latChart hN φ) (latReg 𝓡) := by
  intro w₁ hw₁ w₂ hw₂ he
  have e := congrArg (fun p : N.FlatPt => p.pt) he
  simp only [latChart_pt hN φ (latDev_mem_surface hN hφ hw₁),
    latChart_pt hN φ (latDev_mem_surface hN hφ hw₂)] at e
  exact eq_of_latDev_eq hφ hinj hw₁ hw₂ e

/-! ## Periodic charts -/

theorem latDevAt_add {φ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} (hper : ∀ a, φ (a + c) = φ a)
    (p r : ℤ) (s t : ℝ) : latDevAt φ (p + c.1) (r + c.2) s t = latDevAt φ p r s t := by
  have h : ∀ a b : ℤ, φ (a + c.1, b + c.2) = φ (a, b) := fun a b => hper (a, b)
  have e1 : p + c.1 + 1 = p + 1 + c.1 := by ring
  have e2 : r + c.2 + 1 = r + 1 + c.2 := by ring
  unfold latDevAt
  rw [e1, e2]
  simp only [h]

/-- **A periodic chart has a periodic developing map.** -/
theorem latDev_add_latZ {φ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} (hper : ∀ a, φ (a + c) = φ a)
    (w : ℂ) : latDev φ (w + latZ c) = latDev φ w := by
  have hA : crdA (w + latZ c) = crdA w + (c.1 : ℝ) := by rw [crdA_add, crdA_latZ]
  have hB : crdB (w + latZ c) = crdB w + (c.2 : ℝ) := by rw [crdB_add, crdB_latZ]
  unfold latDev
  rw [hA, hB, Int.floor_add_intCast, Int.floor_add_intCast, latDevAt_add hper]
  congr 1 <;> push_cast <;> ring

theorem latChart_congr (hN : N.ClosedOriented) (φ : ℤ × ℤ → Fin N.V) {z z' : ℂ}
    (h : latDev φ z = latDev φ z') : latChart hN φ z = latChart hN φ z' := by
  unfold latChart
  rw [h]

theorem latChart_add_latZ (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ}
    (hper : ∀ a, φ (a + c) = φ a) (w : ℂ) : latChart hN φ (w + latZ c) = latChart hN φ w :=
  latChart_congr hN φ (latDev_add_latZ hper w)

theorem isLatFace_transFace {F : LatFace} (hF : IsLatFace F) (t : ℤ × ℤ) :
    IsLatFace (transFace F t) := by
  obtain ⟨p, r, rfl | rfl⟩ := hF
  · refine ⟨p + t.1, r + t.2, Or.inl ?_⟩
    ext <;> simp [upFace, transFace] <;> omega
  · refine ⟨p + t.1, r + t.2, Or.inr ?_⟩
    ext <;> simp [downFace, transFace] <;> omega

theorem corner_sub_sq_le {F : LatFace} (hF : IsLatFace F) (i j : Fin 3) :
    ((corner F i).1 - (corner F j).1) ^ 2 +
        ((corner F i).1 - (corner F j).1) * ((corner F i).2 - (corner F j).2) +
      ((corner F i).2 - (corner F j).2) ^ 2 ≤ 1 := by
  obtain ⟨p, r, rfl | rfl⟩ := hF <;> fin_cases i <;> fin_cases j <;> simp [upFace, downFace]

theorem norm_latZ_corner_sub_le {F : LatFace} (hF : IsLatFace F) (i j : Fin 3) :
    ‖latZ (corner F i) - latZ (corner F j)‖ ≤ 1 := by
  have e : latZ (corner F i) - latZ (corner F j) =
      latPt ((corner F i).1 - (corner F j).1) ((corner F i).2 - (corner F j).2) := by
    simp only [latZ, latPt]
    push_cast
    ring
  have h2 : ‖latZ (corner F i) - latZ (corner F j)‖ ^ 2 ≤ 1 := by
    rw [e, norm_latPt_sq]
    exact_mod_cast corner_sub_sq_le hF i j
  nlinarith [norm_nonneg (latZ (corner F i) - latZ (corner F j))]

theorem exists_weight_ge {l : Fin 3 → ℝ} (hs : ∑ i, l i = 1) : ∃ i, 1 / 3 ≤ l i := by
  by_contra h
  simp only [not_exists, not_le] at h
  rw [Fin.sum_univ_three] at hs
  linarith [h 0, h 1, h 2]

/-- **Injectivity modulo a period**: for a `c`-periodic chart, with `‖c‖ > 2`, which identifies
vertices of `𝓡` only modulo `c`, points of the closed region with the same image differ by a
multiple of `c`. -/
theorem exists_zsmul_of_latDev_eq {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {c : ℤ × ℤ} (hper : ∀ a, φ (a + c) = φ a) (hc : 2 < ‖latZ c‖)
    (hmod : ∀ a ∈ latVerts 𝓡, ∀ b ∈ latVerts 𝓡, φ a = φ b → ∃ n : ℤ, a - b = n • c)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ latReg 𝓡) (hw₂ : w₂ ∈ latReg 𝓡) (h : latDev φ w₁ = latDev φ w₂) :
    ∃ n : ℤ, w₁ - w₂ = n * latZ c := by
  obtain ⟨F₁, hF₁, l, hl, hls, rfl⟩ := hw₁
  obtain ⟨F₂, hF₂, m, hm, hms, rfl⟩ := hw₂
  have hL₁ := (hφ F₁ hF₁).1
  have hL₂ := (hφ F₂ hF₂).1
  rw [latDev_eq_weights φ hL₁ hl hls, latDev_eq_weights φ hL₂ hm hms] at h
  obtain ⟨i₀, hi₀⟩ := exists_weight_ge hls
  have hco := congrArg (fun x : N.Amb => x (φ (corner F₁ i₀))) h
  simp only [sum_vtx_apply] at hco
  have hco' := mul_left_cancel₀ (inv_ne_zero (by positivity : (√2 : ℝ) ≠ 0)) hco
  have hpos : 0 < ∑ i, if φ (corner F₁ i₀) = φ (corner F₁ i) then l i else 0 := by
    have h1 := Finset.single_le_sum
      (f := fun i => if φ (corner F₁ i₀) = φ (corner F₁ i) then l i else 0)
      (fun i _ => by dsimp only; split_ifs; exacts [hl i, le_rfl]) (Finset.mem_univ i₀)
    simp only [↓reduceIte] at h1
    linarith
  obtain ⟨i₁, hi₁⟩ : ∃ i₁, φ (corner F₁ i₀) = φ (corner F₂ i₁) := by
    by_contra hne
    simp only [not_exists] at hne
    have h0 : (∑ i, if φ (corner F₁ i₀) = φ (corner F₂ i) then m i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => if_neg (hne i)
    linarith
  obtain ⟨n, hn⟩ := hmod _ ⟨F₁, hF₁, i₀, rfl⟩ _ ⟨F₂, hF₂, i₁, rfl⟩ hi₁
  set F₃ := transFace F₂ (n • c) with hF₃
  have hL₃ : IsLatFace F₃ := isLatFace_transFace hL₂ _
  have hper' : ∀ a, φ (a + n • c) = φ a := fun a => Function.Periodic.zsmul hper n a
  have h3 : ∑ i, m i • N.vtx (φ (corner F₃ i)) = ∑ i, m i • N.vtx (φ (corner F₂ i)) := by
    simp only [hF₃, corner_transFace, hper']
  have hshift : ∑ i, (m i : ℂ) * latZ (corner F₃ i) =
      ∑ i, (m i : ℂ) * latZ (corner F₂ i) + (n : ℂ) * latZ c := by
    rw [Fin.sum_univ_three] at hms
    have hms' : (m 0 : ℂ) + m 1 + m 2 = 1 := by exact_mod_cast hms
    simp only [hF₃, corner_transFace, latZ_add, latZ_zsmul, Fin.sum_univ_three]
    linear_combination ((n : ℂ) * latZ c) * hms'
  have ha₀ : corner F₃ i₁ = corner F₁ i₀ := by
    rw [hF₃, corner_transFace, ← hn]
    abel
  set C := Finset.image (corner F₁) Finset.univ ∪ Finset.image (corner F₃) Finset.univ with hC
  have hnear : ∀ a ∈ C, ‖latZ a - latZ (corner F₁ i₀)‖ ≤ 1 := by
    intro a ha
    rw [hC, Finset.mem_union, Finset.mem_image, Finset.mem_image] at ha
    rcases ha with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
    · exact norm_latZ_corner_sub_le hL₁ i i₀
    · rw [← ha₀]
      exact norm_latZ_corner_sub_le hL₃ i i₁
  have hlift : ∀ a ∈ C, ∃ a' ∈ latVerts 𝓡, ∃ k : ℤ, a = a' + k • c := by
    intro a ha
    rw [hC, Finset.mem_union, Finset.mem_image, Finset.mem_image] at ha
    rcases ha with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
    · exact ⟨_, ⟨F₁, hF₁, i, rfl⟩, 0, by simp⟩
    · exact ⟨_, ⟨F₂, hF₂, i, rfl⟩, n, corner_transFace F₂ (n • c) i⟩
  have hinj : Set.InjOn φ C := by
    intro a ha b hb hab
    obtain ⟨a', ha', ka, rfl⟩ := hlift a ha
    obtain ⟨b', hb', kb, rfl⟩ := hlift b hb
    have hab' : φ a' = φ b' := by
      rw [Function.Periodic.zsmul hper ka a', Function.Periodic.zsmul hper kb b'] at hab
      exact hab
    obtain ⟨k, hk⟩ := hmod a' ha' b' hb' hab'
    have hd : (a' + ka • c) - (b' + kb • c) = (k + ka - kb) • c := by
      rw [sub_smul, add_smul, ← hk]
      abel
    have hnorm : ‖latZ (a' + ka • c) - latZ (b' + kb • c)‖ ≤ 2 := by
      calc _ ≤ ‖latZ (a' + ka • c) - latZ (corner F₁ i₀)‖ +
            ‖latZ (corner F₁ i₀) - latZ (b' + kb • c)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 1 + 1 := add_le_add (hnear _ ha) (by rw [norm_sub_rev]; exact hnear _ hb)
        _ = 2 := by norm_num
    rw [← latZ_sub, hd, latZ_zsmul, norm_mul] at hnorm
    have hz : k + ka - kb = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ ‖((k + ka - kb : ℤ) : ℂ)‖ := by
        rw [Complex.norm_intCast]
        exact_mod_cast Int.one_le_abs hne
      have := mul_le_mul_of_nonneg_right h1 (norm_nonneg (latZ c))
      linarith
    rw [hz, zero_smul] at hd
    exact sub_eq_zero.1 hd
  have heq := sum_latZ_eq_of_sum_vtx_eq hinj
    (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (h.trans h3.symm)
  refine ⟨n, ?_⟩
  rw [heq, hshift]
  ring

theorem exists_zsmul_of_latChart_eq (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V}
    {𝓡 : Set LatFace} (hφ : IsLatChart N φ 𝓡) {c : ℤ × ℤ} (hper : ∀ a, φ (a + c) = φ a)
    (hc : 2 < ‖latZ c‖)
    (hmod : ∀ a ∈ latVerts 𝓡, ∀ b ∈ latVerts 𝓡, φ a = φ b → ∃ n : ℤ, a - b = n • c)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ latReg 𝓡) (hw₂ : w₂ ∈ latReg 𝓡)
    (he : latChart hN φ w₁ = latChart hN φ w₂) : ∃ n : ℤ, w₁ - w₂ = n * latZ c := by
  have e := congrArg (fun p : N.FlatPt => p.pt) he
  simp only [latChart_pt hN φ (latDev_mem_surface hN hφ hw₁),
    latChart_pt hN φ (latDev_mem_surface hN hφ hw₂)] at e
  exact exists_zsmul_of_latDev_eq hφ hper hc hmod hw₁ hw₂ e

/-! ## The hub and the strip -/

open Filter Topology

/-- The uniformizer is injective off its pole. -/
theorem eq_of_uniformizer_eq {hP : N.IsPrimeSixNet} {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f)
    {p q : N.FlatPt} (hp : p ≠ N.vtxPt hP.1 h₀) (hq : q ≠ N.vtxPt hP.1 h₀) (h : f p = f q) :
    p = q :=
  Z.injective (by rw [hU.2.1 p hp, hU.2.1 q hq, h])

/-- A point of the closed region with no corner labelled `x` is not the vertex `x`. -/
theorem latChart_ne_vtxPt (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {x : Fin N.V} (hx : ∀ a ∈ latVerts 𝓡, φ a ≠ x) {w : ℂ}
    (hw : w ∈ latReg 𝓡) : latChart hN φ w ≠ N.vtxPt hN x := by
  intro he
  have hpt := latChart_pt hN φ (latDev_mem_surface hN hφ hw)
  obtain ⟨F, hF, l, hl, hs, rfl⟩ := hw
  have e := congrArg (fun p : N.FlatPt => p.pt x) he
  have hv : (N.vtxPt hN x).pt x = (√2)⁻¹ := by
    change N.vtx x x = (√2)⁻¹
    simp [vtx]
  have h0 : (∑ i, if x = φ (corner F i) then l i else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => if_neg fun e' => hx _ ⟨F, hF, i, rfl⟩ e'.symm
  simp only [hpt, hv] at e
  rw [latDev_eq_weights φ (hφ F hF).1 hl hs, sum_vtx_apply φ (corner F) l x, h0, mul_zero] at e
  exact (inv_ne_zero (by positivity : (√2 : ℝ) ≠ 0)) e.symm

/-- An interior lattice vertex goes to its label. -/
theorem latChart_latZ (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {v : ℤ × ℤ} (hv : v ∈ latInt 𝓡)
    (h3 : φ (v + ustep 3) ≠ φ (v + ustep 0)) : latChart h.1 φ (latZ v) = N.vtxPt h.1 (φ v) := by
  obtain ⟨-, k₀, hk⟩ := latChart_near h hφ hv h3
  have e := (hk (latZ v) (by rw [sub_self, norm_zero]; positivity)).1
  rw [sub_self, norm_zero, ENNReal.ofReal_zero] at e
  exact (edist_eq_zero.1 e).symm

/-- **A disc through a lattice chart**: on a disc in the chart domain, with no vertex of the region
labelled by the pole, the uniformizer is holomorphic and injective. -/
theorem disc_latChart {hP : N.IsPrimeSixNet} {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f)
    {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace} (hφ : IsLatChart N φ 𝓡)
    (hop : ∀ v ∈ latInt 𝓡, φ (v + ustep 3) ≠ φ (v + ustep 0))
    (hinj : Set.InjOn φ (latVerts 𝓡)) (hpole : ∀ a ∈ latVerts 𝓡, φ a ≠ h₀) {w₀ : ℂ} {r : ℝ}
    (hball : Metric.ball w₀ r ⊆ latDom 𝓡) :
    DifferentiableOn ℂ (f ∘ latChart hP.1 φ) (Metric.ball w₀ r) ∧
      Set.InjOn (f ∘ latChart hP.1 φ) (Metric.ball w₀ r) := by
  have hne : ∀ w ∈ Metric.ball w₀ r, latChart hP.1 φ w ≠ N.vtxPt hP.1 h₀ := fun w hw =>
    latChart_ne_vtxPt hP.1 hφ hpole (latDom_subset_latReg 𝓡 (hball hw))
  refine ⟨fun w hw =>
    (differentiableAt_latChart hU hφ hop (hball hw) (hne w hw)).differentiableWithinAt,
    fun w₁ hw₁ w₂ hw₂ e => latChart_injOn hP.1 hφ hinj (latDom_subset_latReg 𝓡 (hball hw₁))
      (latDom_subset_latReg 𝓡 (hball hw₂)) (eq_of_uniformizer_eq hU (hne w₁ hw₁) (hne w₂ hw₂) e)⟩

/-- **The hub through a lattice chart.** Let the disc of radius `ρ` about an interior vertex `v₀`
labelled by the pole lie in the chart domain, with `φ` injective on the vertices. In the
coordinate `σ = ω^{k₀} (w - v₀)` the uniformizer is `σ⁻¹ + g σ` with `g` holomorphic on the whole
disc, and `σ⁻¹ + g σ` is injective off `0`. -/
theorem hub_latChart {hP : N.IsPrimeSixNet} {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f)
    {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace} (hφ : IsLatChart N φ 𝓡)
    (hop : ∀ v ∈ latInt 𝓡, φ (v + ustep 3) ≠ φ (v + ustep 0))
    (hinj : Set.InjOn φ (latVerts 𝓡)) {v₀ : ℤ × ℤ} (hv₀ : v₀ ∈ latInt 𝓡) (hφ₀ : φ v₀ = h₀)
    {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball (latZ v₀) ρ ⊆ latDom 𝓡) :
    ∃ (k₀ : ℕ) (g : ℂ → ℂ), DifferentiableOn ℂ g (Metric.ball 0 ρ) ∧
      Set.InjOn (fun σ => σ⁻¹ + g σ) (Metric.ball 0 ρ \ {0}) ∧
      ∀ σ ∈ Metric.ball (0 : ℂ) ρ, σ ≠ 0 →
        σ⁻¹ + g σ = f (latChart hP.1 φ (latZ v₀ + σ / ω ^ k₀)) := by
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨-, k₀, hk⟩ := latChart_near h hφ hv₀ (hop v₀ hv₀)
  have hω : ω ^ k₀ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_ω_pow]
    exact one_ne_zero
  set ch : ℂ → ℂ := fun σ => latZ v₀ + σ / ω ^ k₀ with hch
  have hcn : ∀ σ, ‖ch σ - latZ v₀‖ = ‖σ‖ := fun σ => by
    simp only [hch, add_sub_cancel_left, norm_div, norm_ω_pow, div_one]
  have hcball : ∀ σ ∈ Metric.ball (0 : ℂ) ρ, ch σ ∈ latDom 𝓡 := fun σ hσ => hball (by
    rw [Metric.mem_ball, dist_eq_norm, hcn]
    rwa [mem_ball_zero_iff] at hσ)
  have hcreg : ∀ σ ∈ Metric.ball (0 : ℂ) ρ, ch σ ∈ latReg 𝓡 := fun σ hσ =>
    latDom_subset_latReg 𝓡 (hcball σ hσ)
  have hcinj := latChart_injOn hP.1 hφ hinj
  have hpole : latChart hP.1 φ (latZ v₀) = N.vtxPt hP.1 h₀ := by
    rw [← hφ₀]
    exact latChart_latZ h hφ hv₀ (hop v₀ hv₀)
  have hv₀reg : latZ v₀ ∈ latReg 𝓡 := latDom_subset_latReg 𝓡 (hball (Metric.mem_ball_self hρ))
  have hne : ∀ σ ∈ Metric.ball (0 : ℂ) ρ, σ ≠ 0 → latChart hP.1 φ (ch σ) ≠ N.vtxPt hP.1 h₀ := by
    intro σ hσ hσ0 he
    have e : latZ v₀ + σ / ω ^ k₀ = latZ v₀ + 0 := by
      rw [add_zero]
      exact hcinj (hcreg σ hσ) hv₀reg (he.trans hpole.symm)
    exact hσ0 ((div_eq_zero_iff.1 (add_left_cancel e)).resolve_right hω)
  have hnear : ∀ σ : ℂ, ‖σ‖ < √3 / 2 → latChart hP.1 φ (ch σ) = N.chartInv hP.1 h₀ σ := by
    intro σ hσ
    have e := (hk (ch σ) (by rw [hcn]; exact hσ)).2.2
    rw [e, hφ₀]
    congr 1
    simp only [hch, add_sub_cancel_left]
    exact mul_div_cancel₀ σ hω
  set g : ℂ → ℂ := fun σ => f (latChart hP.1 φ (ch σ)) - σ⁻¹ with hg
  have hgd : DifferentiableOn ℂ g (Metric.ball 0 ρ \ {0}) := by
    rintro σ ⟨hσ, hσ0⟩
    have hσ0' : σ ≠ 0 := hσ0
    have h1 : DifferentiableAt ℂ (f ∘ latChart hP.1 φ) (ch σ) :=
      differentiableAt_latChart hU hφ hop (hcball σ hσ) (hne σ hσ hσ0')
    have h2 : DifferentiableAt ℂ ch σ :=
      (differentiableAt_id.div_const (ω ^ k₀)).const_add (latZ v₀)
    have h3 : DifferentiableAt ℂ (fun σ : ℂ => σ⁻¹) σ := differentiableAt_inv hσ0'
    exact ((DifferentiableAt.comp (f := ch) σ h1 h2).sub h3).differentiableWithinAt
  have hres : Tendsto (fun σ => σ * g σ) (𝓝[≠] 0) (𝓝 0) := by
    have h1 := hU.2.2.2.sub_const 1
    rw [sub_self] at h1
    refine h1.congr' (eventually_nhdsWithin_iff.2 ?_)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < √3 / 2)] with σ hσ hσ0
    rw [mem_ball_zero_iff] at hσ
    have hσ0' : σ ≠ 0 := hσ0
    simp only [hg, hnear σ hσ, mul_sub, mul_inv_cancel₀ hσ0']
  have hval : ∀ σ ∈ Metric.ball (0 : ℂ) ρ, σ ≠ 0 →
      σ⁻¹ + Function.update g 0 (limUnder (𝓝[≠] 0) g) σ = f (latChart hP.1 φ (ch σ)) := by
    intro σ _ hσ0
    rw [Function.update_of_ne hσ0]
    simp only [hg]
    ring
  refine ⟨k₀, Function.update g 0 (limUnder (𝓝[≠] 0) g), GermCylFix.hub_removable hρ hgd hres,
    fun σ₁ hσ₁ σ₂ hσ₂ e => ?_, hval⟩
  have hσ₁0 : σ₁ ≠ 0 := hσ₁.2
  have hσ₂0 : σ₂ ≠ 0 := hσ₂.2
  have e' : f (latChart hP.1 φ (ch σ₁)) = f (latChart hP.1 φ (ch σ₂)) := by
    rw [← hval σ₁ hσ₁.1 hσ₁0, ← hval σ₂ hσ₂.1 hσ₂0]
    exact e
  have e'' : latZ v₀ + σ₁ / ω ^ k₀ = latZ v₀ + σ₂ / ω ^ k₀ :=
    hcinj (hcreg σ₁ hσ₁.1) (hcreg σ₂ hσ₂.1) (eq_of_uniformizer_eq hU (hne σ₁ hσ₁.1 hσ₁0)
      (hne σ₂ hσ₂.1 hσ₂0) e')
  exact (div_left_inj' hω).1 (add_left_cancel e'')

/-- **The hub bounds through a lattice chart**: the hub lemmas apply to `g`. -/
theorem hub_latChart_bounds {hP : N.IsPrimeSixNet} {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f)
    {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace} (hφ : IsLatChart N φ 𝓡)
    (hop : ∀ v ∈ latInt 𝓡, φ (v + ustep 3) ≠ φ (v + ustep 0))
    (hinj : Set.InjOn φ (latVerts 𝓡)) {v₀ : ℤ × ℤ} (hv₀ : v₀ ∈ latInt 𝓡) (hφ₀ : φ v₀ = h₀)
    {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball (latZ v₀) ρ ⊆ latDom 𝓡) :
    ∃ (k₀ : ℕ) (g : ℂ → ℂ), (∀ σ ∈ Metric.ball (0 : ℂ) ρ, σ ≠ 0 →
        σ⁻¹ + g σ = f (latChart hP.1 φ (latZ v₀ + σ / ω ^ k₀))) ∧
      (∀ n : ℕ, 1 ≤ n → ‖iteratedDeriv n g 0 / n.factorial‖ ≤ 1 / (ρ ^ (n + 1) * Real.sqrt n)) ∧
      ∀ σ : ℂ, ‖σ‖ ≤ ρ / 2 →
        ‖g σ - g 0‖ ≤ 2 * ‖σ‖ / ρ ^ 2 ∧ ‖deriv g σ - deriv g 0‖ ≤ 8 * ‖σ‖ / ρ ^ 3 := by
  obtain ⟨k₀, g, hg, hinj', hval⟩ := hub_latChart hU hφ hop hinj hv₀ hφ₀ hρ hball
  exact ⟨k₀, g, hval, fun n hn => Germ.hub_coeff_le hρ hg hinj' hn,
    fun σ hσ => ⟨Germ.hub_sub_le hρ hg hinj' hσ, Germ.hub_deriv_sub_le hρ hg hinj' hσ⟩⟩

/-- **A strip through a periodic lattice chart.** With the period `c` rotated to the real axis,
the uniformizer is holomorphic on the strip, `‖c‖`-periodic, and injective modulo `‖c‖`. -/
theorem strip_latChart {hP : N.IsPrimeSixNet} {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f)
    {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace} (hφ : IsLatChart N φ 𝓡)
    (hop : ∀ v ∈ latInt 𝓡, φ (v + ustep 3) ≠ φ (v + ustep 0))
    {c : ℤ × ℤ} (hper : ∀ a, φ (a + c) = φ a) (hc : 2 < ‖latZ c‖)
    (hmod : ∀ a ∈ latVerts 𝓡, ∀ b ∈ latVerts 𝓡, φ a = φ b → ∃ n : ℤ, a - b = n • c)
    (hpole : ∀ a ∈ latVerts 𝓡, φ a ≠ h₀) {z₀ : ℂ} {H : ℝ}
    (hstrip : ∀ z ∈ Cyl.strip H, z₀ + latZ c / ‖latZ c‖ * z ∈ latDom 𝓡) :
    DifferentiableOn ℂ (fun z => f (latChart hP.1 φ (z₀ + latZ c / ‖latZ c‖ * z)))
        (Cyl.strip H) ∧
      (∀ z ∈ Cyl.strip H, f (latChart hP.1 φ (z₀ + latZ c / ‖latZ c‖ * (z + ‖latZ c‖))) =
        f (latChart hP.1 φ (z₀ + latZ c / ‖latZ c‖ * z))) ∧
      ∀ z₁ ∈ Cyl.strip H, ∀ z₂ ∈ Cyl.strip H,
        f (latChart hP.1 φ (z₀ + latZ c / ‖latZ c‖ * z₁)) =
          f (latChart hP.1 φ (z₀ + latZ c / ‖latZ c‖ * z₂)) →
        ∃ n : ℤ, z₁ - z₂ = n * ‖latZ c‖ := by
  have hℓ : (0 : ℝ) < ‖latZ c‖ := by linarith
  have hℓ' : ((‖latZ c‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hcz : latZ c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc
    linarith
  have hu : latZ c / ‖latZ c‖ ≠ 0 := div_ne_zero hcz hℓ'
  have hcu : latZ c / ‖latZ c‖ * ‖latZ c‖ = latZ c := div_mul_cancel₀ _ hℓ'
  have hne : ∀ z ∈ Cyl.strip H,
      latChart hP.1 φ (z₀ + latZ c / ‖latZ c‖ * z) ≠ N.vtxPt hP.1 h₀ :=
    fun z hz => latChart_ne_vtxPt hP.1 hφ hpole (latDom_subset_latReg 𝓡 (hstrip z hz))
  refine ⟨fun z hz => ?_, fun z _ => ?_, fun z₁ hz₁ z₂ hz₂ e => ?_⟩
  · have h1 := differentiableAt_latChart hU hφ hop (hstrip z hz) (hne z hz)
    have h2 : DifferentiableAt ℂ (fun z : ℂ => z₀ + latZ c / ‖latZ c‖ * z) z :=
      (differentiableAt_id.const_mul (latZ c / ‖latZ c‖)).const_add z₀
    exact (DifferentiableAt.comp (f := fun z : ℂ => z₀ + latZ c / ‖latZ c‖ * z) z h1
      h2).differentiableWithinAt
  · have e : z₀ + latZ c / ‖latZ c‖ * (z + ‖latZ c‖) = z₀ + latZ c / ‖latZ c‖ * z + latZ c := by
      linear_combination hcu
    rw [e, latChart_add_latZ hP.1 hper]
  · obtain ⟨n, hn⟩ := exists_zsmul_of_latChart_eq hP.1 hφ hper hc hmod
      (latDom_subset_latReg 𝓡 (hstrip z₁ hz₁)) (latDom_subset_latReg 𝓡 (hstrip z₂ hz₂))
      (eq_of_uniformizer_eq hU (hne z₁ hz₁) (hne z₂ hz₂) e)
    refine ⟨n, mul_left_cancel₀ hu ?_⟩
    linear_combination hn - (n : ℂ) * hcu

/-- **The long cylinder through a periodic lattice chart** (germcyl (U5) on the surface). -/
theorem strip_latChart_cylinder {hP : N.IsPrimeSixNet} {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f)
    {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace} (hφ : IsLatChart N φ 𝓡)
    (hop : ∀ v ∈ latInt 𝓡, φ (v + ustep 3) ≠ φ (v + ustep 0))
    {c : ℤ × ℤ} (hper : ∀ a, φ (a + c) = φ a) (hc : 2 < ‖latZ c‖)
    (hmod : ∀ a ∈ latVerts 𝓡, ∀ b ∈ latVerts 𝓡, φ a = φ b → ∃ n : ℤ, a - b = n • c)
    (hpole : ∀ a ∈ latVerts 𝓡, φ a ≠ h₀) {z₀ : ℂ} {H : ℝ}
    (hstrip : ∀ z ∈ Cyl.strip H, z₀ + latZ c / ‖latZ c‖ * z ∈ latDom 𝓡)
    (hH : 2 * ‖latZ c‖ ≤ H) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ lam₀ : ℂ, ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ (Cyl.strip H) ∧
      (∀ z ∈ Cyl.strip H, deriv (fun z => f (latChart hP.1 φ (z₀ + latZ c / ‖latZ c‖ * z))) z =
        cexp (lam₀ + 2 * π * I * ε * z / ‖latZ c‖ + Λ z)) ∧
      (∀ z : ℂ, ‖latZ c‖ ≤ z.im → z.im ≤ H - ‖latZ c‖ →
        ‖Λ z‖ + ‖latZ c‖ * ‖deriv Λ z‖ ≤ 269 * Cyl.cylEta ‖latZ c‖ H z.im) := by
  obtain ⟨h1, h2, h3⟩ := strip_latChart hU hφ hop hper hc hmod hpole hstrip
  exact Cyl.long_cylinder (by linarith) hH h1 h2 h3

end

end FixedSep.LatChart
