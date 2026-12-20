import FixedSep.Flat

/-!
# Path length and area on the flat surface

Blueprint node B1, part 2 (G1 spec `notes/g1-specs/2026-10-17-fixedsep-flat.md`, §6.8, audited in two
rounds).

* The length of a path is its variation (`pathLength`). The straight segment in a face (`segPath`) is
  at most as long as its chord, and a concatenation at most as long as its two pieces together, so the
  path of a face chain is no longer than the chain (`exists_path_le_length`). Hence the flat metric is
  the infimum of path lengths (`edist_eq_iInf_pathLength`), and a finite distance is the length of a
  shortest path (`exists_shortest_path`), the path of a shortest chain.
* Area is the two-dimensional Euclidean Hausdorff measure `μHE[2]` on `FlatPt` with its Borel
  σ-algebra. The standard triangle has area `√3/4` (`volume_stdTri`), and so does every face of a
  closed oriented net (`area_cell`).
-/

set_option autoImplicit false

open scoped ENNReal Real unitInterval

open MeasureTheory

namespace Net

variable {N : Net}

/-! ## Path length -/

/-- The length of a path: its variation. -/
noncomputable def pathLength {p q : N.FlatPt} (γ : Path p q) : ℝ≥0∞ := eVariationOn (⇑γ) Set.univ

theorem edist_le_pathLength {p q : N.FlatPt} (γ : Path p q) : edist p q ≤ pathLength γ := by
  have h := eVariationOn.edist_le (⇑γ) (Set.mem_univ (0 : I)) (Set.mem_univ 1)
  rwa [γ.source, γ.target] at h

theorem pathLength_refl (p : N.FlatPt) : pathLength (Path.refl p) = 0 :=
  eVariationOn.constant_on (by rintro _ ⟨s, -, rfl⟩ _ ⟨t, -, rfl⟩; rfl)

theorem univ_inter_Icc_unitInterval : Set.univ ∩ Set.Icc (0 : I) 1 = Set.univ := by
  ext t
  simp [unitInterval.le_one']

/-- A `K`-Lipschitz path has length at most `K`. -/
theorem pathLength_le_of_lipschitzWith {p q : N.FlatPt} (γ : Path p q) {K : NNReal}
    (h : LipschitzWith K γ) : pathLength γ ≤ K := by
  have e : (⇑γ : I → N.FlatPt) = (γ ∘ Set.projIcc (0 : ℝ) 1 zero_le_one) ∘ Subtype.val := by
    funext t
    simp [Set.projIcc_val]
  have hv : eVariationOn (Subtype.val : I → ℝ) Set.univ ≤ 1 := by
    have h1 := MonotoneOn.eVariationOn_le (f := (Subtype.val : I → ℝ)) (s := Set.univ)
      (fun _ _ _ _ hab => hab) (Set.mem_univ 0) (Set.mem_univ 1)
    rw [univ_inter_Icc_unitInterval] at h1
    simpa using h1
  unfold pathLength
  rw [e]
  calc eVariationOn ((γ ∘ Set.projIcc (0 : ℝ) 1 zero_le_one) ∘ Subtype.val) Set.univ
      ≤ ((K * 1 : NNReal) : ℝ≥0∞) * eVariationOn (Subtype.val : I → ℝ) Set.univ :=
        (h.comp (LipschitzWith.projIcc zero_le_one)).lipschitzOnWith.comp_eVariationOn_le
          (Set.mapsTo_univ _ _)
    _ ≤ ((K * 1 : NNReal) : ℝ≥0∞) * 1 := by gcongr
    _ = K := by simp

/-- The length of a concatenation is at most the sum of the lengths. -/
theorem pathLength_trans_le {p q r : N.FlatPt} (γ₁ : Path p q) (γ₂ : Path q r) :
    pathLength (γ₁.trans γ₂) ≤ pathLength γ₁ + pathLength γ₂ := by
  let h : I := ⟨1 / 2, by norm_num, by norm_num⟩
  unfold pathLength
  rw [← univ_inter_Icc_unitInterval, ← eVariationOn.Icc_add_Icc _ (b := h) unitInterval.nonneg'
    unitInterval.le_one' (Set.mem_univ h), univ_inter_Icc_unitInterval]
  refine add_le_add ?_ ?_
  · let φ : I → I := fun t => Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))
    have hφ : Monotone φ := fun s t hst =>
      Set.monotone_projIcc _ (by have : (s : ℝ) ≤ t := hst; linarith)
    calc eVariationOn (⇑(γ₁.trans γ₂)) (Set.univ ∩ Set.Icc 0 h)
        = eVariationOn (γ₁ ∘ φ) (Set.univ ∩ Set.Icc 0 h) := by
          apply eVariationOn.eq_of_eqOn
          intro t ht
          have ht' : (t : ℝ) ≤ 1 / 2 := ht.2.2
          simp only [Function.comp, Path.trans_apply, dif_pos ht', φ]
          rw [Set.projIcc_of_mem _ ⟨by linarith [t.2.1], by linarith⟩]
      _ ≤ eVariationOn (⇑γ₁) Set.univ :=
          eVariationOn.comp_le_of_monotoneOn _ _ (hφ.monotoneOn _) (Set.mapsTo_univ _ _)
  · let φ : I → I := fun t => Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
    have hφ : Monotone φ := fun s t hst =>
      Set.monotone_projIcc _ (by have : (s : ℝ) ≤ t := hst; linarith)
    calc eVariationOn (⇑(γ₁.trans γ₂)) (Set.univ ∩ Set.Icc h 1)
        = eVariationOn (γ₂ ∘ φ) (Set.univ ∩ Set.Icc h 1) := by
          apply eVariationOn.eq_of_eqOn
          intro t ht
          have ht1 : (1 / 2 : ℝ) ≤ t := ht.2.1
          simp only [Function.comp, Path.trans_apply, φ]
          split_ifs with h'
          · have e2 : (t : ℝ) = 1 / 2 := le_antisymm h' ht1
            have e3 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1) = 0 := by
              rw [e2]; norm_num
            rw [e3, γ₂.source]
            convert γ₁.target using 2
            apply Subtype.ext
            show 2 * (t : ℝ) = 1
            rw [e2]; norm_num
          · rw [Set.projIcc_of_mem _ ⟨by linarith [t.2.2], by linarith [t.2.2]⟩]
      _ ≤ eVariationOn (⇑γ₂) Set.univ :=
          eVariationOn.comp_le_of_monotoneOn _ _ (hφ.monotoneOn _) (Set.mapsTo_univ _ _)

/-- The straight segment from `x` to `y` in a face `f`, as a path in `FlatPt`. -/
noncomputable def segPath {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) {x y : N.Amb}
    (hx : x ∈ N.faceSet f) (hy : y ∈ N.faceSet f) :
    Path (⟨x, Set.mem_iUnion₂.2 ⟨f, hf, hx⟩⟩ : N.FlatPt) ⟨y, Set.mem_iUnion₂.2 ⟨f, hf, hy⟩⟩ where
  toFun t := ⟨AffineMap.lineMap x y (t : ℝ),
    Set.mem_iUnion₂.2 ⟨f, hf, (convex_convexHull ℝ _).lineMap_mem hx hy t.2⟩⟩
  continuous_toFun := by
    refine continuous_of_edist_le (G := fun t : I => AffineMap.lineMap x y (t : ℝ))
      (by fun_prop) fun s t => le_of_eq ?_
    exact flatEDist_eq_edist ⟨f, hf, (convex_convexHull ℝ _).lineMap_mem hx hy s.2,
      (convex_convexHull ℝ _).lineMap_mem hx hy t.2⟩
  source' := by ext; simp
  target' := by ext; simp

@[simp] theorem segPath_apply {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) {x y : N.Amb}
    (hx : x ∈ N.faceSet f) (hy : y ∈ N.faceSet f) (t : I) :
    (segPath hf hx hy t).pt = AffineMap.lineMap x y (t : ℝ) := rfl

theorem lipschitzWith_segPath {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) {x y : N.Amb}
    (hx : x ∈ N.faceSet f) (hy : y ∈ N.faceSet f) :
    LipschitzWith (nndist x y) (segPath hf hx hy) := fun s t => by
  have hG := ((lipschitzWith_lineMap (𝕜 := ℝ) x y).comp (LipschitzWith.subtype_val I)) s t
  refine le_trans (le_of_eq ?_) (hG.trans_eq (by simp))
  exact flatEDist_eq_edist ⟨f, hf, (convex_convexHull ℝ _).lineMap_mem hx hy s.2,
    (convex_convexHull ℝ _).lineMap_mem hx hy t.2⟩

theorem pathLength_segPath_le {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) {x y : N.Amb}
    (hx : x ∈ N.faceSet f) (hy : y ∈ N.faceSet f) : pathLength (segPath hf hx hy) ≤ edist x y := by
  rw [edist_nndist]
  exact pathLength_le_of_lipschitzWith _ (lipschitzWith_segPath hf hx hy)

theorem exists_path_le_length_aux {x y : N.Amb} (c : N.FaceChain x y) :
    ∀ (hx : x ∈ N.surface) (hy : y ∈ N.surface),
      ∃ γ : Path (⟨x, hx⟩ : N.FlatPt) ⟨y, hy⟩, pathLength γ ≤ c.length := by
  induction c with
  | refl x => intro hx _; exact ⟨Path.refl _, by rw [pathLength_refl]; exact zero_le _⟩
  | @step a b d f hf ha hb c ih =>
    intro _ hd
    have hbs : b ∈ N.surface := Set.mem_iUnion₂.2 ⟨f, hf, hb⟩
    obtain ⟨γ, hγ⟩ := ih hbs hd
    refine ⟨(segPath hf ha hb).trans γ, (pathLength_trans_le _ _).trans ?_⟩
    rw [FaceChain.length_step]
    exact add_le_add (pathLength_segPath_le hf ha hb) hγ

/-- The path of a chain: as long as the chain at most. -/
theorem exists_path_le_length {p q : N.FlatPt} (c : N.FaceChain p.pt q.pt) :
    ∃ γ : Path p q, pathLength γ ≤ c.length :=
  exists_path_le_length_aux c p.mem q.mem

/-- **The flat metric is a length metric**: the distance is the infimum of the lengths of paths. -/
theorem edist_eq_iInf_pathLength (p q : N.FlatPt) : edist p q = ⨅ γ : Path p q, pathLength γ :=
  le_antisymm (le_iInf edist_le_pathLength) <| by
    show ⨅ γ : Path p q, pathLength γ ≤ N.flatEDist p.pt q.pt
    exact le_iInf fun c => (exists_path_le_length c).elim fun γ hγ => (iInf_le _ γ).trans hγ

/-- Shortest paths: a finite distance is the length of a path. -/
theorem exists_shortest_path {p q : N.FlatPt} (h : edist p q ≠ ⊤) :
    ∃ γ : Path p q, pathLength γ = edist p q := by
  obtain ⟨c, hc, -⟩ := exists_faceChain_eq h
  obtain ⟨γ, hγ⟩ := exists_path_le_length c
  exact ⟨γ, le_antisymm (hγ.trans_eq hc) (edist_le_pathLength γ)⟩

/-! ## Area -/

noncomputable instance (N : Net) : MeasurableSpace N.FlatPt := borel N.FlatPt

instance (N : Net) : BorelSpace N.FlatPt := ⟨rfl⟩

/-- The standard triangle has area `√3/4`. -/
theorem volume_stdTri : volume stdTri = ENNReal.ofReal (√3 / 4) := by
  let T : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ √3 * p.1 ∧ p.2 ≤ √3 * (1 - p.1)}
  have hT : MeasurableSet T := by
    apply IsClosed.measurableSet
    exact (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd (continuous_const.mul continuous_fst)).inter
        (isClosed_le continuous_snd (continuous_const.mul (continuous_const.sub continuous_fst))))
  have hpre : stdTri = Complex.measurableEquivRealProd ⁻¹' T := by
    ext z
    simp [T, mem_stdTri_iff, Complex.measurableEquivRealProd_apply]
  let g : ℝ → ℝ := fun x => min (√3 * x) (√3 * (1 - x))
  have hc : Continuous g := by fun_prop
  have h3 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hslice : ∀ x, volume (Prod.mk x ⁻¹' T) = ENNReal.ofReal (g x) := by
    intro x
    have : Prod.mk x ⁻¹' T = Set.Icc 0 (g x) := by
      ext y
      simp [T, g]
    rw [this, Real.volume_Icc, sub_zero]
  have hsupp : (fun x => ENNReal.ofReal (g x)) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (g x)) := by
    funext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, ENNReal.ofReal_eq_zero]
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      rcases hx with hx | hx
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by nlinarith)
  have hint : ∫ x in Set.Icc (0 : ℝ) 1, g x = √3 / 4 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2) (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)]
    have h1 : ∫ x in (0 : ℝ)..1 / 2, g x = ∫ x in (0 : ℝ)..1 / 2, √3 * x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      exact min_eq_left (mul_le_mul_of_nonneg_left (by linarith [hx.2]) h3)
    have h2 : ∫ x in (1 / 2 : ℝ)..1, g x = ∫ x in (1 / 2 : ℝ)..1, √3 * (1 - x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      exact min_eq_right (mul_le_mul_of_nonneg_left (by linarith [hx.1]) h3)
    rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id, integral_one, integral_id]
    ring
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage hT.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hT]
  simp_rw [hslice]
  rw [hsupp, lintegral_indicator measurableSet_Icc, ← hint,
    ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc)]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  show (0 : ℝ) ≤ g x
  exact le_min (mul_nonneg h3 hx.1) (mul_nonneg h3 (by linarith [hx.2]))

end Net

namespace FixedSep

open Net

variable {N : Net}

/-- **A face has area `√3/4`** (two-dimensional Euclidean Hausdorff measure on `FlatPt`). -/
theorem area_cell (hN : N.ClosedOriented) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    μHE[2] (N.cell f) = ENNReal.ofReal (√3 / 4) := by
  have hC : (μHE[2] : Measure ℂ) = volume := by
    have := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℂ)
    rwa [Complex.finrank_real_complex] at this
  rw [← range_cellMap hf, ← Set.image_univ, (cellMap_isometry hN hf).euclideanHausdorffMeasure_image,
    ← isometry_subtype_coe.euclideanHausdorffMeasure_image, Set.image_univ, Subtype.range_coe, hC,
    volume_stdTri]

end FixedSep
