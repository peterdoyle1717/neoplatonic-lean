import FixedSep.NetTrial
import FixedSep.TubeSides

/-!
# E4 packet 8b: the trial and the references on the net; the long case

Part 8 of the E4-rest plan (`notes/e4-rest/PLAN.md` lines 75–88 and 157–169), its second half: when `C*` is long, the
tube enters. `exists_tube` chains `band_of_long`, `tube_placed`, `tube_net` and `tube_sides` and bundles what they give
(`TubeData`, `IsTube`). The trial (`tubeTrial`) is `rowX A B + a` at the deep vertices and packet 8a's `pieceTrial`
elsewhere, plus `b` at the far vertices (`h₀` and the pins included), less `b` everywhere when `h₀` is far; the
references are 8a's `netRef` with `θt` the references of `tube_net`.

* `TubeData`, `tubeTrial`, `IsTube`: the definitions;
* `rowX_zsmul`, `rowX_c`, `rowX_eq_of_label`, `three_R_lt`, `not_image_of_near`: the tube's row and distances;
* `tubeTrial_deep`, `tubeTrial_near`, `tubeTrial_far`, `pieceTrial_eq_qOut`, `netAngle_add_const`: the trial's values;
* `tubeTrial_pins`: (T0);
* `tubeRef_near_cone`, `chordAngle_sum_three`, `lemmaP_consts`, `devX_sum`, `tubeRef_sum`, `netRef_sum_long`: the
  references;
* `tubeTrial_seams`, `tubeTrial_seam_bounds`, `net_pieces_long`: (T1);
* `seam_load_eq`, `seam_loads_dual`, `netRef_defect_long`: the seams' loads and (T2);
* `exists_tube`: the tube.
-/

set_option autoImplicit false

namespace FixedSep.NetTrialLong

noncomputable section

open FixedSep Net Complex Set Fin.NatCast BlendLoad NetDiscs CornerRow ConeLab ConeAssembly HubNet FlatStars NetTrial
  Seam LatChart LatDev LatBand FixedSep.EdgeForm FixedSep.SeamBand SeamLoad SeamAssembly LongCyl
open scoped Real

variable {N : Net}

/-! ## The definitions -/

/-- The tube's data when `C*` is long: the band chart's base vertex `x₀` and direction `k₀`, the closing vector `c`,
the band's half-width `Y`, the thresholds `T` and `Tf` of the near and far seams, the winding `ε`, Lemma P's pair
`(A, B)`, the seams' constants `a` and `b`, the deep vertices `D` and the two sides `near` and `far`, and `tube_net`'s
references `θ`. -/
structure TubeData (N : Net) where
  x₀ : Fin N.V
  k₀ : ℕ
  c : ℤ × ℤ
  Y : ℝ
  T : ℤ
  Tf : ℤ
  ε : ℤ
  A : ℂ
  B : ℂ
  a : ℝ
  b : ℝ
  D : Finset (Fin N.V)
  near : Finset (Fin N.V)
  far : Finset (Fin N.V)
  θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ

open Classical in
/-- The trial when `C*` is long: at a deep vertex, the label of a band point `u`, `rowX A B u + a`; elsewhere
`pieceTrial`, plus `b` at the far vertices; less `b` everywhere when `h₀` is far. -/
def tubeTrial (N : Net) (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) (h₀ : Fin N.V) (qr : ℕ → ConeLabel → ℝ) (s : ℝ)
    (t : TubeData N) : Fin N.V → ℝ :=
  fun x => (if h : x ∈ t.D ∧ ∃ u : ℤ × ℤ, |bandY t.c (latZ u)| + 1 < t.Y ∧ bandLabel N t.x₀ t.k₀ t.c u = x
      then rowX t.A t.B h.2.choose + t.a else pieceTrial N hN f h₀ qr s x + if x ∈ t.far then t.b else 0) -
    if h₀ ∈ t.far then t.b else 0

open Classical in
/-- What the tube gives when `C*` is long (`exists_tube`), with `φ = bandLabel N x₀ k₀ c`, `ℓ = ‖c‖`, and the band
points the `u` with `|bandY c u| + 1 < Y`: `ℓ` is at least `4644` and `s`; Lemma P's pair; `tube_sides`' partition of
the vertices into `D`, `near` and `far` and its facts; `tube_net`'s references and its bound for trials at the seams;
`tube_placed`'s disjoint seams and dual bounds; `φ` injective modulo `c` on the band; and the corners of the faces at
the seams and of the two-sided deep faces are band points. -/
structure IsTube (hP : N.IsPrimeSixNet) (f : N.FlatPt → ℂ) (h₀ : Fin N.V) (s : ℝ) (t : TubeData N) : Prop where
  ell : 4644 ≤ ‖latZ t.c‖
  s_le : s ≤ ‖latZ t.c‖
  eps : t.ε = 1 ∨ t.ε = -1
  winding : (t.c.1 : ℂ) * t.A + t.c.2 * t.B = 2 * π * I * ((t.ε : ℝ) : ℂ)
  modulus : ModulusEq t.A t.B
  sinh_pos : 0 < sinhSq (t.A / 2)
  close : ‖t.A - expE t.c.1 t.c.2 t.ε‖ + ‖t.B - ω * expE t.c.1 t.c.2 t.ε‖ ≤ kappaOf t.c.1 t.c.2 ^ 3
  deep_iff : ∀ v, v ∈ t.D ↔ ∃ u : ℤ × ℤ, |bandY t.c (latZ u)| + 1 < t.Y ∧
    (∀ k, Deep2 t.c t.T t.Tf (sector u k).1) ∧ bandLabel N t.x₀ t.k₀ t.c u = v
  deep_band : ∀ u : ℤ × ℤ, |bandY t.c (latZ u)| + 1 < t.Y →
    (bandLabel N t.x₀ t.k₀ t.c u ∈ t.D ↔ ∀ k, Deep2 t.c t.T t.Tf (sector u k).1)
  disj_near : Disjoint t.D t.near
  disj_far : Disjoint t.D t.far
  disj_sides : Disjoint t.near t.far
  cover : ∀ v, v ∈ t.D ∨ v ∈ t.near ∨ v ∈ t.far
  faces : ∀ g ∈ N.faces, (∃ F ∈ bandFaces t.c t.Y, Deep2 t.c t.T t.Tf F ∧ ∃ r : Fin 3,
      ∀ i, N.faceVertex g (i + r) = bandLabel N t.x₀ t.k₀ t.c (corner F i)) ∨
    (∀ j, N.faceVertex g j ∈ t.near) ∨ ∀ j, N.faceVertex g j ∈ t.far
  seam_near : ∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam t.c t.T (corner F i₀) → ∀ i,
    bandLabel N t.x₀ t.k₀ t.c (corner F i) ∈ t.D ∨ bandLabel N t.x₀ t.k₀ t.c (corner F i) ∈ t.near
  seam_far : ∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam (-t.c.1, -t.c.2) (1 - t.Tf) (corner F i₀) → ∀ i,
    bandLabel N t.x₀ t.k₀ t.c (corner F i) ∈ t.D ∨ bandLabel N t.x₀ t.k₀ t.c (corner F i) ∈ t.far
  deep_off_seams : ∀ g, (∀ j, N.faceVertex g j ∉ seamSet (bandLabel N t.x₀ t.k₀ t.c) t.c t.T ∧
      N.faceVertex g j ∉ seamSet (bandLabel N t.x₀ t.k₀ t.c) (-t.c.1, -t.c.2) (1 - t.Tf)) →
    ∀ F ∈ bandFaces t.c t.Y, Deep2 t.c t.T t.Tf F → ∀ r : Fin 3,
      (∀ i, N.faceVertex g (i + r) = bandLabel N t.x₀ t.k₀ t.c (corner F i)) → ∀ j, N.faceVertex g j ∈ t.D
  far_D : ∀ v ∈ t.D, ENNReal.ofReal (3 * ‖latZ t.c‖) < edist (N.vtxPt hP.1 v) (N.vtxPt hP.1 h₀) ∧
    ∀ o : Fin N.V, N.deg o ≠ 6 → ENNReal.ofReal (3 * ‖latZ t.c‖) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v)
  far_images : ∀ g, (∃ F ∈ bandFaces t.c t.Y, Deep2 t.c t.T t.Tf F ∧ ∃ r : Fin 3,
      ∀ i, N.faceVertex g (i + r) = bandLabel N t.x₀ t.k₀ t.c (corner F i)) → ∀ j,
    ENNReal.ofReal (3 * ‖latZ t.c‖) < edist (N.vtxPt hP.1 (N.faceVertex g j)) (N.vtxPt hP.1 h₀) ∧
      ∀ o : Fin N.V, N.deg o ≠ 6 →
        ENNReal.ofReal (3 * ‖latZ t.c‖) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g j))
  far_seam : ∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3,
    (IsSeam t.c t.T (corner F i₀) ∨ IsSeam (-t.c.1, -t.c.2) (1 - t.Tf) (corner F i₀)) → ∀ i,
      ENNReal.ofReal (3 * ‖latZ t.c‖) <
          edist (N.vtxPt hP.1 (bandLabel N t.x₀ t.k₀ t.c (corner F i))) (N.vtxPt hP.1 h₀) ∧
        ∀ o : Fin N.V, N.deg o ≠ 6 → ENNReal.ofReal (3 * ‖latZ t.c‖) <
          edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (bandLabel N t.x₀ t.k₀ t.c (corner F i)))
  pins_near : h₀ ∈ t.near → ∀ p, N.graph.Adj h₀ p → p ∈ t.near
  pins_far : h₀ ∈ t.far → ∀ p, N.graph.Adj h₀ p → p ∈ t.far
  θ_deep : ∀ F ∈ bandFaces t.c t.Y, Deep2 t.c t.T t.Tf F → ∀ (g : Fin N.V × Fin N.V × Fin N.V) (r : Fin 3),
    (∀ i, N.faceVertex g (i + r) = bandLabel N t.x₀ t.k₀ t.c (corner F i)) →
    ∀ j, t.θ g (j + r) = chordAngle (devX t.A t.B) F j
  θ_rest : ∀ g : Fin N.V × Fin N.V × Fin N.V, (∀ F ∈ bandFaces t.c t.Y, Deep2 t.c t.T t.Tf F →
    ∀ r : Fin 3, ¬∀ i, N.faceVertex g (i + r) = bandLabel N t.x₀ t.k₀ t.c (corner F i)) →
    t.θ g = chordAngle (fun x => f (N.vtxPt hP.1 x)) g
  θ_defect : ∀ u : ℤ × ℤ, |bandY t.c (latZ u)| + 1 < t.Y →
    cornerStar N t.θ (bandLabel N t.x₀ t.k₀ t.c u) - 2 * π =
      refDefect2 (latModel hP.1 f t.x₀ t.k₀ t.c) (devX t.A t.B) t.c t.T t.Tf u
  trial : ∀ q : Fin N.V → ℝ,
    (∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam t.c t.T (corner F i₀) → ∀ i,
      q (bandLabel N t.x₀ t.k₀ t.c (corner F i)) = DiscBound.qOut hP.1 f (bandLabel N t.x₀ t.k₀ t.c (corner F i)) ∨
        q (bandLabel N t.x₀ t.k₀ t.c (corner F i)) = rowX t.A t.B (corner F i) + t.a) →
    (∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam (-t.c.1, -t.c.2) (1 - t.Tf) (corner F i₀) → ∀ i,
      q (bandLabel N t.x₀ t.k₀ t.c (corner F i)) =
          DiscBound.qOut hP.1 f (bandLabel N t.x₀ t.k₀ t.c (corner F i)) + t.b ∨
        q (bandLabel N t.x₀ t.k₀ t.c (corner F i)) = rowX t.A t.B (corner F i) + t.a) →
    (∀ g ∈ N.faces, (∃ j, N.faceVertex g j ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) t.c t.T ∨
        N.faceVertex g j ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) (-t.c.1, -t.c.2) (1 - t.Tf)) →
      ∀ j, 9 * √3 / 32 ≤ Real.sin (N.angle q g j)) ∧
    (N.faces.map fun g =>
      if (∃ j, N.faceVertex g j ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) t.c t.T ∨
          N.faceVertex g j ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) (-t.c.1, -t.c.2) (1 - t.Tf)) ∧
        ∃ F ∈ bandFaces t.c t.Y, Deep2 t.c t.T t.Tf F ∧ ∃ r : Fin 3,
          ∀ i, N.faceVertex g (i + r) = bandLabel N t.x₀ t.k₀ t.c (corner F i)
      then ∑ j, (N.angle q g j - t.θ g j) ^ 2 else 0).sum ≤ 10156800000 / ‖latZ t.c‖ ^ 5
  count_near : ((N.faces.filter fun g =>
      decide (∃ j, N.faceVertex g j ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) t.c t.T)).length : ℝ) <
    20 * ‖latZ t.c‖
  count_far : ((N.faces.filter fun g => decide (∃ j,
      N.faceVertex g j ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) (-t.c.1, -t.c.2) (1 - t.Tf))).length : ℝ) <
    20 * ‖latZ t.c‖
  seams_disj : Disjoint (seamSet (bandLabel N t.x₀ t.k₀ t.c) t.c t.T)
    (seamSet (bandLabel N t.x₀ t.k₀ t.c) (-t.c.1, -t.c.2) (1 - t.Tf))
  dual : ∀ (free : Finset (Fin N.V)) (q : Fin N.V → ℝ) (τ : ℝ), 0 < τ → N.SineMargin q τ →
    ∀ x : Fin N.V → ℝ,
    (∀ v, IsSeam t.c t.T v → x (bandLabel N t.x₀ t.k₀ t.c v) =
      refDefect2 (latModel hP.1 f t.x₀ t.k₀ t.c) (devX t.A t.B) t.c t.T t.Tf v) →
    (∀ v, IsSeam (-t.c.1, -t.c.2) (1 - t.Tf) v → x (bandLabel N t.x₀ t.k₀ t.c v) =
      refDefect2 (latModel hP.1 f t.x₀ t.k₀ t.c) (devX t.A t.B) t.c t.T t.Tf v) →
    N.DualLe free q (fun y => if y ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) t.c t.T then x y else 0)
      (84300 / √‖latZ t.c‖ / τ) ∧
    N.DualLe free q
      (fun y => if y ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) (-t.c.1, -t.c.2) (1 - t.Tf) then x y else 0)
      (84300 / √‖latZ t.c‖ / τ)
  band_mod : ∀ u₁ ∈ latVerts (bandFaces t.c t.Y), ∀ u₂ ∈ latVerts (bandFaces t.c t.Y),
    bandLabel N t.x₀ t.k₀ t.c u₁ = bandLabel N t.x₀ t.k₀ t.c u₂ → ∃ n : ℤ, u₁ - u₂ = n • t.c
  seam_band : ∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3,
    (IsSeam t.c t.T (corner F i₀) ∨ IsSeam (-t.c.1, -t.c.2) (1 - t.Tf) (corner F i₀)) → ∀ i,
      |bandY t.c (latZ (corner F i))| + 1 < t.Y
  deep_corners : ∀ F : LatFace, IsLatFace F → Deep2 t.c t.T t.Tf F → ∀ i,
    |bandY t.c (latZ (corner F i))| + 1 < t.Y

/-! ## The tube's row and distances -/

theorem rowX_zsmul (A B : ℂ) (n : ℤ) (v : ℤ × ℤ) : rowX A B (n • v) = n * rowX A B v := by
  simp only [rowX, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.cast_mul]
  ring

variable {hP : N.IsPrimeSixNet} {f : N.FlatPt → ℂ} {h₀ : Fin N.V} {s : ℝ} {t : TubeData N}

/-- The row `rowX A B` is constant along `c`: `c.1 A + c.2 B = 2πiε` is imaginary. -/
theorem rowX_c (ht : IsTube hP f h₀ s t) : rowX t.A t.B t.c = 0 := by
  rw [rowX_eq_re, ht.winding]
  simp

/-- Two band vertices with one label have one value of `rowX A B`: they differ by a multiple of `c`. -/
theorem rowX_eq_of_label (ht : IsTube hP f h₀ s t) {u₁ u₂ : ℤ × ℤ} (h₁ : u₁ ∈ latVerts (bandFaces t.c t.Y))
    (h₂ : u₂ ∈ latVerts (bandFaces t.c t.Y)) (he : bandLabel N t.x₀ t.k₀ t.c u₁ = bandLabel N t.x₀ t.k₀ t.c u₂) :
    rowX t.A t.B u₁ = rowX t.A t.B u₂ := by
  obtain ⟨n, hn⟩ := ht.band_mod u₁ h₁ u₂ h₂ he
  rw [show u₁ = u₂ + n • t.c by rw [← hn]; abel, rowX_add, rowX_zsmul, rowX_c ht, mul_zero, add_zero]

/-- `3R + 2 < 3ℓ`, `R = √(s/50)`, since `s ≤ ℓ` and `ℓ ≥ 4644`. -/
theorem three_R_lt (ht : IsTube hP f h₀ s t) : 3 * √(s / 50) + 2 < 3 * ‖latZ t.c‖ := by
  have hℓ := ht.ell
  have hsℓ := ht.s_le
  have h1 : √(s / 50) ≤ ‖latZ t.c‖ / 2 := by
    calc √(s / 50) ≤ √((‖latZ t.c‖ / 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = ‖latZ t.c‖ / 2 := Real.sqrt_sq (by linarith)
  linarith

/-- A face with a corner within `3ℓ` of `h₀` or of a cone point is no image of a two-sided deep band face. -/
theorem not_image_of_near (ht : IsTube hP f h₀ s t) {g : Fin N.V × Fin N.V × Fin N.V} {p : Fin N.V}
    (hp : p = h₀ ∨ N.deg p ≠ 6) {a : Fin 3}
    (hr : edist (N.vtxPt hP.1 p) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * ‖latZ t.c‖)) :
    ¬∃ F ∈ bandFaces t.c t.Y, Deep2 t.c t.T t.Tf F ∧ ∃ r : Fin 3,
      ∀ i, N.faceVertex g (i + r) = bandLabel N t.x₀ t.k₀ t.c (corner F i) := by
  intro him
  have h := ht.far_images g him a
  rcases hp with rfl | hp
  · rw [edist_comm] at hr
    exact absurd hr (not_le.2 h.1)
  · exact absurd hr (not_le.2 (h.2 p hp))

/-! ## The trial's values -/

theorem tubeTrial_deep (ht : IsTube hP f h₀ s t) (qr : ℕ → ConeLabel → ℝ) {u : ℤ × ℤ}
    (hu : u ∈ latVerts (bandFaces t.c t.Y)) (hD : bandLabel N t.x₀ t.k₀ t.c u ∈ t.D) :
    tubeTrial N hP.1 f h₀ qr s t (bandLabel N t.x₀ t.k₀ t.c u) =
      rowX t.A t.B u + t.a - if h₀ ∈ t.far then t.b else 0 := by
  obtain ⟨u', hu', -, he⟩ := (ht.deep_iff _).1 hD
  have hex : bandLabel N t.x₀ t.k₀ t.c u ∈ t.D ∧ ∃ w : ℤ × ℤ, |bandY t.c (latZ w)| + 1 < t.Y ∧
      bandLabel N t.x₀ t.k₀ t.c w = bandLabel N t.x₀ t.k₀ t.c u := ⟨hD, u', hu', he⟩
  simp only [tubeTrial]
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.2.choose_spec
  rw [rowX_eq_of_label ht (mem_latVerts_band (by linarith [ht.ell]) h1) hu h2]

theorem tubeTrial_near (ht : IsTube hP f h₀ s t) (qr : ℕ → ConeLabel → ℝ) {x : Fin N.V} (hx : x ∈ t.near) :
    tubeTrial N hP.1 f h₀ qr s t x = pieceTrial N hP.1 f h₀ qr s x - if h₀ ∈ t.far then t.b else 0 := by
  have hD : x ∉ t.D := fun h => Finset.disjoint_left.1 ht.disj_near h hx
  have hF : x ∉ t.far := fun h => Finset.disjoint_left.1 ht.disj_sides hx h
  simp only [tubeTrial]
  rw [dif_neg (fun h => hD h.1), if_neg hF, add_zero]

theorem tubeTrial_far (ht : IsTube hP f h₀ s t) (qr : ℕ → ConeLabel → ℝ) {x : Fin N.V} (hx : x ∈ t.far) :
    tubeTrial N hP.1 f h₀ qr s t x = pieceTrial N hP.1 f h₀ qr s x + t.b - if h₀ ∈ t.far then t.b else 0 := by
  have hD : x ∉ t.D := fun h => Finset.disjoint_left.1 ht.disj_far h hx
  simp only [tubeTrial]
  rw [dif_neg (fun h => hD h.1), if_pos hx]

/-- The trial before the tube is `qOut` farther than `1` from `h₀` and than `3R + 2` from every cone point. -/
theorem pieceTrial_eq_qOut (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {s : ℝ} (f : N.FlatPt → ℂ)
    (qr : ℕ → ConeLabel → ℝ) {x : Fin N.V} (hx0 : ENNReal.ofReal 1 < edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 x))
    (hxc : ∀ o, N.deg o ≠ 6 → ENNReal.ofReal (3 * √(s / 50) + 2) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x)) :
    pieceTrial N hP.1 f h₀ qr s x = DiscBound.qOut hP.1 f x := by
  rw [pieceTrial_hub hP f h₀ qr hxc, hubTrial_eq, if_neg]
  rintro (e | e)
  · rw [e, edist_self] at hx0
    exact ENNReal.not_lt_zero hx0
  · exact absurd (edist_pin_le hP e) (not_le.2 hx0)

/-- Adding a constant to a trial on the net moves no angle. -/
theorem netAngle_add_const (q : Fin N.V → ℝ) (K : ℝ) (g : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    N.angle (fun x => q x + K) g j = N.angle q g j :=
  Tube.rowAngle_add_const q K g j

/-- **(T0)**: the trial is `0` at `h₀` and at the pins. -/
theorem tubeTrial_pins (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {s : ℝ}
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {w : ℝ} (hs : s = 50 * w ^ 24) (hw : 2 ≤ w) {f : N.FlatPt → ℂ} (qr : ℕ → ConeLabel → ℝ) {t : TubeData N}
    (ht : IsTube hP f h₀ s t) :
    tubeTrial N hP.1 f h₀ qr s t h₀ = 0 ∧ ∀ p, N.adjB h₀ p = true → tubeTrial N hP.1 f h₀ qr s t p = 0 := by
  obtain ⟨-, -, -, hsc⟩ := net_scale hs hw
  obtain ⟨z0, zp⟩ := pieceTrial_pins hP hfar hsc f qr
  have hD : h₀ ∉ t.D := fun h => by
    have := (ht.far_D h₀ h).1
    rw [edist_self] at this
    exact ENNReal.not_lt_zero this
  have side : ∀ p, N.adjB h₀ p = true → (h₀ ∈ t.near → p ∈ t.near) ∧ (h₀ ∈ t.far → p ∈ t.far) := by
    intro p hp
    by_cases e : p = h₀
    · rw [e]
      exact ⟨id, id⟩
    · have hA : N.graph.Adj h₀ p := (graph_adj_iff_adjB N h₀ p).2 ⟨Ne.symm e, hp⟩
      exact ⟨fun h => ht.pins_near h p hA, fun h => ht.pins_far h p hA⟩
  rcases ht.cover h₀ with h | h | h
  · exact absurd h hD
  · have hF : h₀ ∉ t.far := fun h' => Finset.disjoint_left.1 ht.disj_sides h h'
    refine ⟨?_, fun p hp => ?_⟩
    · rw [tubeTrial_near ht qr h, z0, if_neg hF, sub_zero]
    · rw [tubeTrial_near ht qr ((side p hp).1 h), zp p hp, if_neg hF, sub_zero]
  · refine ⟨?_, fun p hp => ?_⟩
    · rw [tubeTrial_far ht qr h, z0, if_pos h]
      ring
    · rw [tubeTrial_far ht qr ((side p hp).2 h), zp p hp, if_pos h]
      ring

/-! ## The references -/

/-- **The desk's first remark**: `tube_net`'s references are `f`'s chord angles on every face with a corner within
`3R + 1` of a cone point, since the images of the two-sided deep band faces lie more than `3ℓ` from every cone point
and `3R + 1 < 3ℓ`; so `θ` meets `netRef_star_far`'s hypothesis on `θt`. -/
theorem tubeRef_near_cone (ht : IsTube hP f h₀ s t) :
    ∀ g ∈ N.faces, ∀ o, N.deg o ≠ 6 →
      (∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)) →
      (∀ a, ENNReal.ofReal (3 * √(s / 50)) ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a))) →
      ∀ j, t.θ g j = chordAngle (fun v => f (N.vtxPt hP.1 v)) g j := by
  intro g _ o ho ⟨a, ha⟩ _ j
  have hl := three_R_lt ht
  rw [ht.θ_rest g fun F hF hd r hr => not_image_of_near ht (Or.inr ho)
    (ha.trans (ENNReal.ofReal_le_ofReal (by linarith))) ⟨F, hF, hd, r, hr⟩]

/-- The three angles of a triangle with strict sides sum to `π`. -/
theorem chordAngle_sum_three {ι : Type*} (P : ι → ℂ) (F : ι × ι × ι)
    (h : TriStrict (chordSide P F 0) (chordSide P F 1) (chordSide P F 2)) : ∑ j, chordAngle P F j = π := by
  rw [Fin.sum_univ_three]
  exact chordAngle_sum P F (h.of_eq (by simp [chordSide]) (by simp [chordSide]) (by simp [chordSide]))

/-- Lemma P's constants for the tube's pair: `ε = ±1` and `32π ≤ ℓ`. -/
theorem lemmaP_consts (ht : IsTube hP f h₀ s t) :
    ((t.ε : ℝ) = 1 ∨ (t.ε : ℝ) = -1) ∧ 32 * π ≤ ellOf t.c.1 t.c.2 ∧
      ‖t.A - t.A‖ + ‖t.B - t.B‖ ≤ kappaOf t.c.1 t.c.2 ^ 3 := by
  refine ⟨by rcases ht.eps with h | h <;> simp [h], ?_, ?_⟩
  · have := ht.ell
    have := Real.pi_le_four
    change 32 * π ≤ ‖latZ t.c‖
    linarith
  · rw [sub_self, sub_self, norm_zero, add_zero]
    exact pow_nonneg (by unfold kappaOf ellOf; positivity) 3

/-- On a lattice face the chord angles of Lemma P's exponential sum to `π`. -/
theorem devX_sum (ht : IsTube hP f h₀ s t) {F : LatFace} (hF : IsLatFace F) :
    ∑ j, chordAngle (devX t.A t.B) F j = π := by
  obtain ⟨hε, hℓ, h'⟩ := lemmaP_consts ht
  have key : ∀ F₀ : LatFace, (F₀ = upFace 0 0 ∨ F₀ = downFace 0 0) →
      ∑ j, chordAngle (devX t.A t.B) F₀ j = π := by
    intro F₀ hF₀
    obtain ⟨hpos, hang⟩ := chord_bounds_origin hε hℓ ht.close ht.modulus h' hF₀
    have hsin := (hang 0).2
    rw [chordAngle_eq_side] at hsin
    exact chordAngle_sum_three _ _
      (triStrict_of_sin_pos (hpos 0) (hpos 1) (hpos 2) (lt_of_lt_of_le (by positivity) hsin))
  obtain ⟨p, r, rfl | rfl⟩ := hF
  · rw [upFace_eq_trans p r]
    simp only [chordAngle_devX_transFace]
    exact key _ (Or.inl rfl)
  · rw [downFace_eq_trans p r]
    simp only [chordAngle_devX_transFace]
    exact key _ (Or.inr rfl)

/-- `tube_net`'s references sum to `π` on every face with no corner `h₀` and every corner farther than `3R + 1` from
every cone point: Lemma P's triangles on the images of two-sided deep band faces, `f`'s on the rest. -/
theorem tubeRef_sum {Z : N.FlatPt ≃ₜ OnePoint ℂ} (hU : IsUniformizer hP h₀ Z f) (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {w : ℝ} (hs : s = 50 * w ^ 24) (hw : 2 ≤ w) (ht : IsTube hP f h₀ s t) :
    ∀ g ∈ N.faces, (¬∃ a, N.faceVertex g a = h₀) → (∀ o, N.deg o ≠ 6 → ∀ a,
      ENNReal.ofReal (3 * √(s / 50) + 1) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a))) →
      ∑ j, t.θ g j = π := by
  intro g hg h0 hc
  by_cases hd : ∃ F ∈ bandFaces t.c t.Y, Deep2 t.c t.T t.Tf F ∧ ∃ r : Fin 3,
      ∀ i, N.faceVertex g (i + r) = bandLabel N t.x₀ t.k₀ t.c (corner F i)
  · obtain ⟨F, hF, hd, r, hr⟩ := hd
    rw [← Equiv.sum_comp (Equiv.addRight r) (t.θ g)]
    simp only [Equiv.coe_addRight]
    rw [Finset.sum_congr rfl fun j _ => ht.θ_deep F hF hd g r hr j]
    exact devX_sum ht hF.1
  · rw [ht.θ_rest g fun F hF hd' r hr => hd ⟨F, hF, hd', r, hr⟩]
    exact chordAngle_sum_of_far hP hU hsep hfar hs hw hg h0 hc

/-- **(T1), the face sums, when `C*` is long**: the references sum to `π` on every face. -/
theorem netRef_sum_long (hV : 5 ≤ N.V) {Z : N.FlatPt ≃ₜ OnePoint ℂ} (hU : IsUniformizer hP h₀ Z f)
    (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) (ht : IsTube hP f h₀ s t) {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) :
    ∑ j, netRef N hP.1 f h₀ qr s t.θ g j = π :=
  netRef_sum hP hV hU hsep hfar hrows hs hw (tubeRef_sum hU hsep hfar hs hw ht) hg

/-! ## (T1): the seams and the pieces -/

/-- **(T1), the seams**: the trial plus `b` when `h₀` is far takes, at every corner of a lattice face with a corner on
the near seam, the value of `qOut` or of `rowX A B + a`, and on the far seam of `qOut + b` or of `rowX A B + a`, as
`tube_net` asks. -/
theorem tubeTrial_seams (ht : IsTube hP f h₀ s t) (qr : ℕ → ConeLabel → ℝ) :
    (∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam t.c t.T (corner F i₀) → ∀ i,
      tubeTrial N hP.1 f h₀ qr s t (bandLabel N t.x₀ t.k₀ t.c (corner F i)) + (if h₀ ∈ t.far then t.b else 0) =
          DiscBound.qOut hP.1 f (bandLabel N t.x₀ t.k₀ t.c (corner F i)) ∨
        tubeTrial N hP.1 f h₀ qr s t (bandLabel N t.x₀ t.k₀ t.c (corner F i)) + (if h₀ ∈ t.far then t.b else 0) =
          rowX t.A t.B (corner F i) + t.a) ∧
    ∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam (-t.c.1, -t.c.2) (1 - t.Tf) (corner F i₀) → ∀ i,
      tubeTrial N hP.1 f h₀ qr s t (bandLabel N t.x₀ t.k₀ t.c (corner F i)) + (if h₀ ∈ t.far then t.b else 0) =
          DiscBound.qOut hP.1 f (bandLabel N t.x₀ t.k₀ t.c (corner F i)) + t.b ∨
        tubeTrial N hP.1 f h₀ qr s t (bandLabel N t.x₀ t.k₀ t.c (corner F i)) + (if h₀ ∈ t.far then t.b else 0) =
          rowX t.A t.B (corner F i) + t.a := by
  have hl := three_R_lt ht
  have hℓ := ht.ell
  have hc : 0 < ‖latZ t.c‖ := by linarith
  have hq : ∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3,
      (IsSeam t.c t.T (corner F i₀) ∨ IsSeam (-t.c.1, -t.c.2) (1 - t.Tf) (corner F i₀)) → ∀ i,
      pieceTrial N hP.1 f h₀ qr s (bandLabel N t.x₀ t.k₀ t.c (corner F i)) =
        DiscBound.qOut hP.1 f (bandLabel N t.x₀ t.k₀ t.c (corner F i)) := by
    intro F hF i₀ hi₀ i
    obtain ⟨h1, h2⟩ := ht.far_seam F hF i₀ hi₀ i
    refine pieceTrial_eq_qOut hP f qr ?_ fun o ho =>
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) (h2 o ho)
    rw [edist_comm]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) h1
  refine ⟨fun F hF i₀ hi₀ i => ?_, fun F hF i₀ hi₀ i => ?_⟩
  · rcases ht.seam_near F hF i₀ hi₀ i with h | h
    · right
      rw [tubeTrial_deep ht qr (mem_latVerts_band hc (ht.seam_band F hF i₀ (Or.inl hi₀) i)) h]
      ring
    · left
      rw [tubeTrial_near ht qr h, sub_add_cancel, hq F hF i₀ (Or.inl hi₀) i]
  · rcases ht.seam_far F hF i₀ hi₀ i with h | h
    · right
      rw [tubeTrial_deep ht qr (mem_latVerts_band hc (ht.seam_band F hF i₀ (Or.inr hi₀) i)) h]
      ring
    · left
      rw [tubeTrial_far ht qr h, sub_add_cancel, hq F hF i₀ (Or.inr hi₀) i]

open Classical in
/-- **(T1) at the seams**: the trial's sines are at least `9√3/32` on every face at the seams' labels, and its squared
angle errors against `θ` on the images of two-sided deep band faces at the seams' labels sum to at most
`10156800000/ℓ⁵` (`tube_net`, for the trial plus a constant). -/
theorem tubeTrial_seam_bounds (ht : IsTube hP f h₀ s t) (qr : ℕ → ConeLabel → ℝ) :
    (∀ g ∈ N.faces, (∃ j, N.faceVertex g j ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) t.c t.T ∨
        N.faceVertex g j ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) (-t.c.1, -t.c.2) (1 - t.Tf)) →
      ∀ j, 9 * √3 / 32 ≤ Real.sin (N.angle (tubeTrial N hP.1 f h₀ qr s t) g j)) ∧
    (N.faces.map fun g =>
      if (∃ j, N.faceVertex g j ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) t.c t.T ∨
          N.faceVertex g j ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) (-t.c.1, -t.c.2) (1 - t.Tf)) ∧
        ∃ F ∈ bandFaces t.c t.Y, Deep2 t.c t.T t.Tf F ∧ ∃ r : Fin 3,
          ∀ i, N.faceVertex g (i + r) = bandLabel N t.x₀ t.k₀ t.c (corner F i)
      then ∑ j, (N.angle (tubeTrial N hP.1 f h₀ qr s t) g j - t.θ g j) ^ 2 else 0).sum ≤
      10156800000 / ‖latZ t.c‖ ^ 5 := by
  obtain ⟨hn, hf⟩ := tubeTrial_seams ht qr
  have h := ht.trial (fun x => tubeTrial N hP.1 f h₀ qr s t x + if h₀ ∈ t.far then t.b else 0) hn hf
  simp only [netAngle_add_const] at h
  exact h

/-- **(T1), the pieces, when `C*` is long**: on a face with a corner within `3R + 1` of a cone point `o`, the trial's
angles are `coneTrial`'s and the references `coneRef`; on a face with a corner within `199` of `h₀`, the hub trial's
and `hubRef`; on the image of a two-sided deep band face `F` with no corner a seam's label, both are the chord angles of
`devX A B` on `F`; on a face that is no such image, with no corner `h₀` or a pin and every corner farther than `3R + 1`
from every cone point, `qOut`'s and `f`'s chord angles. -/
theorem net_pieces_long (hV : 5 ≤ N.V) {Z : N.FlatPt ≃ₜ OnePoint ℂ} (hU : IsUniformizer hP h₀ Z f)
    (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) (ht : IsTube hP f h₀ s t) :
    (∀ o, N.deg o ≠ 6 → ∀ g ∈ N.faces,
      (∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)) →
      ∀ j, N.angle (tubeTrial N hP.1 f h₀ qr s t) g j = N.angle (coneTrial N hP.1 f o (qr (N.deg o)) s) g j ∧
        netRef N hP.1 f h₀ qr s t.θ g j = coneRef N hP.1 f o (qr (N.deg o)) s g j) ∧
    (∀ g ∈ N.faces, (∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal 199) →
      ∀ j, N.angle (tubeTrial N hP.1 f h₀ qr s t) g j = N.angle (hubTrial N hP.1 f h₀) g j ∧
        netRef N hP.1 f h₀ qr s t.θ g j = hubRef N hP.1 f h₀ g j) ∧
    (∀ g ∈ N.faces, (∀ j, N.faceVertex g j ∉ seamSet (bandLabel N t.x₀ t.k₀ t.c) t.c t.T ∧
        N.faceVertex g j ∉ seamSet (bandLabel N t.x₀ t.k₀ t.c) (-t.c.1, -t.c.2) (1 - t.Tf)) →
      ∀ F ∈ bandFaces t.c t.Y, Deep2 t.c t.T t.Tf F → ∀ r : Fin 3,
      (∀ i, N.faceVertex g (i + r) = bandLabel N t.x₀ t.k₀ t.c (corner F i)) →
      ∀ j, N.angle (tubeTrial N hP.1 f h₀ qr s t) g (j + r) = chordAngle (devX t.A t.B) F j ∧
        netRef N hP.1 f h₀ qr s t.θ g (j + r) = chordAngle (devX t.A t.B) F j) ∧
    ∀ g ∈ N.faces, (¬∃ F ∈ bandFaces t.c t.Y, Deep2 t.c t.T t.Tf F ∧ ∃ r : Fin 3,
        ∀ i, N.faceVertex g (i + r) = bandLabel N t.x₀ t.k₀ t.c (corner F i)) →
      (∀ a, N.faceVertex g a ≠ h₀ ∧ N.adjB h₀ (N.faceVertex g a) = false) →
      (∀ o, N.deg o ≠ 6 → ∀ a,
        ENNReal.ofReal (3 * √(s / 50) + 1) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a))) →
      ∀ j, N.angle (tubeTrial N hP.1 f h₀ qr s t) g j = N.angle (DiscBound.qOut hP.1 f) g j ∧
        netRef N hP.1 f h₀ qr s t.θ g j = chordAngle (fun v => f (N.vtxPt hP.1 v)) g j := by
  obtain ⟨hcone, hhub, hrest⟩ := net_pieces_short hP hV hU hsep hfar hrows hs hw
  have hl := three_R_lt ht
  have hℓ := ht.ell
  -- off the images, the trial is `pieceTrial` up to a constant and `θ` is `f`'s chord angles
  have side : ∀ g ∈ N.faces, (¬∃ F ∈ bandFaces t.c t.Y, Deep2 t.c t.T t.Tf F ∧ ∃ r : Fin 3,
      ∀ i, N.faceVertex g (i + r) = bandLabel N t.x₀ t.k₀ t.c (corner F i)) → ∀ j,
      N.angle (tubeTrial N hP.1 f h₀ qr s t) g j = N.angle (pieceTrial N hP.1 f h₀ qr s) g j ∧
      netRef N hP.1 f h₀ qr s t.θ g j = netRef N hP.1 f h₀ qr s (chordAngle fun v => f (N.vtxPt hP.1 v)) g j := by
    intro g hg him j
    refine ⟨?_, by simp only [netRef]; rw [ht.θ_rest g fun F hF hd r hr => him ⟨F, hF, hd, r, hr⟩]⟩
    rcases ht.faces g hg with h | h | h
    · exact absurd h him
    · rw [← netAngle_add_const (pieceTrial N hP.1 f h₀ qr s) (-(if h₀ ∈ t.far then t.b else 0))]
      exact angle_congr (fun a => by rw [tubeTrial_near ht qr (h a)]; ring) j
    · rw [← netAngle_add_const (pieceTrial N hP.1 f h₀ qr s) (t.b - if h₀ ∈ t.far then t.b else 0)]
      exact angle_congr (fun a => by rw [tubeTrial_far ht qr (h a)]; ring) j
  refine ⟨fun o ho g hg hgo j => ?_, fun g hg hh j => ?_, fun g hg hns F hF hd r hr j => ?_,
    fun g hg him hgp hgc j => ?_⟩
  · obtain ⟨a, ha⟩ := hgo
    obtain ⟨e1, e2⟩ := side g hg (not_image_of_near ht (Or.inr ho)
      (ha.trans (ENNReal.ofReal_le_ofReal (by linarith)))) j
    rw [e1, e2]
    exact hcone o ho g hg ⟨a, ha⟩ j
  · obtain ⟨a, ha⟩ := hh
    obtain ⟨e1, e2⟩ := side g hg (not_image_of_near ht (Or.inl rfl)
      (ha.trans (ENNReal.ofReal_le_ofReal (by linarith)))) j
    rw [e1, e2]
    exact hhub g hg ⟨a, ha⟩ j
  · have hD := ht.deep_off_seams g hns F hF hd r hr
    have hD' : ∀ i, bandLabel N t.x₀ t.k₀ t.c (corner F i) ∈ t.D := fun i => by
      rw [← hr i]
      exact hD (i + r)
    constructor
    · rw [TubeNet.angle_rot hr,
        ← Tube.rowAngle_rowX_add ht.modulus ht.sinh_pos (t.a - if h₀ ∈ t.far then t.b else 0) hF.1 j]
      simp only [rowAngle, Function.comp_apply, tubeTrial_deep ht qr ⟨F, hF, _, rfl⟩ (hD' _), add_sub_assoc]
    · have h0 : ¬∃ a, N.faceVertex g a = h₀ := fun ⟨a, ha⟩ => by
        have := (ht.far_D _ (hD a)).1
        rw [ha, edist_self] at this
        exact ENNReal.not_lt_zero this
      rw [netRef_tube h0 (fun o ho a => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith))
        ((ht.far_D _ (hD a)).2 o ho)), ht.θ_deep F hF hd g r hr j]
  · obtain ⟨e1, e2⟩ := side g hg him j
    rw [e1, e2]
    exact hrest g hg hgp hgc j

/-! ## The seams' loads and (T2) -/

/-- **The seams' loads**: at the labels of both seams the defect of `tube_net`'s references is the lattice model's
two-sided reference defect `refDefect2`, which `tube_placed`'s dual bounds ask of the seams' loads. -/
theorem seam_load_eq (ht : IsTube hP f h₀ s t) :
    (∀ u, IsSeam t.c t.T u → cornerStar N t.θ (bandLabel N t.x₀ t.k₀ t.c u) - 2 * π =
      refDefect2 (latModel hP.1 f t.x₀ t.k₀ t.c) (devX t.A t.B) t.c t.T t.Tf u) ∧
    ∀ u, IsSeam (-t.c.1, -t.c.2) (1 - t.Tf) u → cornerStar N t.θ (bandLabel N t.x₀ t.k₀ t.c u) - 2 * π =
      refDefect2 (latModel hP.1 f t.x₀ t.k₀ t.c) (devX t.A t.B) t.c t.T t.Tf u :=
  ⟨fun u hu => ht.θ_defect u (ht.seam_band (upFace u.1 u.2) ⟨u.1, u.2, Or.inl rfl⟩ 0 (Or.inl hu) 0),
    fun u hu => ht.θ_defect u (ht.seam_band (upFace u.1 u.2) ⟨u.1, u.2, Or.inl rfl⟩ 0 (Or.inr hu) 0)⟩

/-- The seams' loads meet `tube_placed`'s dual bound `84300/(√ℓ τ)` on each seam. -/
theorem seam_loads_dual (ht : IsTube hP f h₀ s t) (free : Finset (Fin N.V)) (q : Fin N.V → ℝ) {τ : ℝ}
    (hτ : 0 < τ) (hq : N.SineMargin q τ) :
    N.DualLe free q (fun y => if y ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) t.c t.T then
      cornerStar N t.θ y - 2 * π else 0) (84300 / √‖latZ t.c‖ / τ) ∧
    N.DualLe free q (fun y => if y ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) (-t.c.1, -t.c.2) (1 - t.Tf) then
      cornerStar N t.θ y - 2 * π else 0) (84300 / √‖latZ t.c‖ / τ) :=
  ht.dual free q τ hτ hq (fun y => cornerStar N t.θ y - 2 * π) (seam_load_eq ht).1 (seam_load_eq ht).2

/-- **(T2) when `C*` is long**: at every free vertex the defect of the references is the sum of the cones' loads and
the two seams' loads, the defect of `tube_net`'s references at the labels of each seam and `0` elsewhere. -/
theorem netRef_defect_long (hV : 5 ≤ N.V) {Z : N.FlatPt ≃ₜ OnePoint ℂ} (hU : IsUniformizer hP h₀ Z f)
    (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) (ht : IsTube hP f h₀ s t) {v : Fin N.V} (hv0 : v ≠ h₀) (hvp : N.adjB h₀ v = false) :
    cornerStar N (netRef N hP.1 f h₀ qr s t.θ) v - 2 * π =
      (∑ o ∈ Finset.univ.filter (fun o => N.deg o ≠ 6), coneLoad N hP.1 f o (qr (N.deg o)) s v) +
        ((if v ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) t.c t.T then cornerStar N t.θ v - 2 * π else 0) +
          if v ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) (-t.c.1, -t.c.2) (1 - t.Tf) then
            cornerStar N t.θ v - 2 * π else 0) := by
  have hl := three_R_lt ht
  have hℓ := ht.ell
  -- the seams' labels are farther than `3ℓ` from `h₀` and from every cone point
  have hseam : ∀ y, (y ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) t.c t.T ∨
      y ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) (-t.c.1, -t.c.2) (1 - t.Tf)) →
      ENNReal.ofReal (3 * ‖latZ t.c‖) < edist (N.vtxPt hP.1 y) (N.vtxPt hP.1 h₀) ∧
      ∀ o : Fin N.V, N.deg o ≠ 6 → ENNReal.ofReal (3 * ‖latZ t.c‖) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 y) := by
    intro y hy
    rcases hy with hy | hy
    · obtain ⟨u, hu, rfl⟩ := mem_seamSet.1 hy
      exact ht.far_seam (upFace u.1 u.2) ⟨u.1, u.2, Or.inl rfl⟩ 0 (Or.inl hu) 0
    · obtain ⟨u, hu, rfl⟩ := mem_seamSet.1 hy
      exact ht.far_seam (upFace u.1 u.2) ⟨u.1, u.2, Or.inl rfl⟩ 0 (Or.inr hu) 0
  -- the faces at a vertex farther than `1` from `h₀` have no corner `h₀`
  have noh : ∀ y, ENNReal.ofReal (3 * ‖latZ t.c‖) < edist (N.vtxPt hP.1 y) (N.vtxPt hP.1 h₀) →
      cornerStar N (fun g j => if ∃ a, N.faceVertex g a = h₀ then π / 3 else t.θ g j) y = cornerStar N t.θ y := by
    intro y hy
    refine cornerStar_congr fun g hg j hj => if_neg ?_
    rintro ⟨a, ha⟩
    have h1 := Collar.edist_faceVertex_le_one hP hg j a
    rw [hj, ha] at h1
    have h2 : ENNReal.ofReal 1 < edist (N.vtxPt hP.1 y) (N.vtxPt hP.1 h₀) :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hy
    rw [ENNReal.ofReal_one] at h2
    exact absurd h1 (not_le.2 h2)
  by_cases hA : ∃ o, N.deg o ≠ 6 ∧ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)
  · obtain ⟨o, ho, hov⟩ := hA
    have hno : ∀ y, (y ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) t.c t.T ∨
        y ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) (-t.c.1, -t.c.2) (1 - t.Tf)) → y ≠ v := by
      intro y hy hyv
      have h2 := (hseam y hy).2 o ho
      rw [hyv] at h2
      exact absurd hov (not_le.2 (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) h2))
    rw [if_neg fun h => hno v (Or.inl h) rfl, if_neg fun h => hno v (Or.inr h) rfl, add_zero, add_zero]
    exact netRef_defect_cone hP hV hU hsep hfar hrows hs hw _ ho hov
  replace hA : ∀ o, N.deg o ≠ 6 →
      ENNReal.ofReal (3 * √(s / 50) + 1) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) :=
    fun o ho => not_le.1 fun h => hA ⟨o, ho, h⟩
  obtain ⟨hz, hstar⟩ := netRef_star_far hP hV hU hsep hfar hrows hs hw (tubeRef_near_cone ht) hA
  rw [hz, zero_add, hstar]
  by_cases hn : v ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) t.c t.T
  · have hf : v ∉ seamSet (bandLabel N t.x₀ t.k₀ t.c) (-t.c.1, -t.c.2) (1 - t.Tf) :=
      fun h => Finset.disjoint_left.1 ht.seams_disj hn h
    rw [if_pos hn, if_neg hf, add_zero, noh v (hseam v (Or.inl hn)).1]
  by_cases hf : v ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) (-t.c.1, -t.c.2) (1 - t.Tf)
  · rw [if_neg hn, if_pos hf, zero_add, noh v (hseam v (Or.inr hf)).1]
  rw [if_neg hn, if_neg hf, add_zero]
  by_cases hD : v ∈ t.D
  · -- a deep vertex: `tube_net`'s defect is the lattice model's, which is Lemma P's chord excess, `0`
    have hfD := (ht.far_D v hD).1
    obtain ⟨u, hu, hdeep, rfl⟩ := (ht.deep_iff _).1 hD
    rw [noh _ hfD, ht.θ_defect u hu]
    obtain ⟨hε, hℓ', h'⟩ := lemmaP_consts ht
    have hP0 := lemmaP_chordExcess hε hℓ' ht.close ht.modulus h' u
    unfold chordExcess at hP0
    rw [starSum_eq_sum_sector] at hP0
    unfold refDefect2
    simp only [hdeep, ↓reduceIte]
    exact hP0
  · -- no face at `v` is the image of a two-sided deep band face, so `θ` is `f`'s chord angles there
    rw [sub_eq_zero]
    refine (cornerStar_congr fun g hg j hj => ?_).trans (hubRef_star_flat hP hU hsep hfar hs hw hv0 hvp hA)
    show (if ∃ a, N.faceVertex g a = h₀ then π / 3 else t.θ g j) = _
    rw [hubRef_eq]
    by_cases h0 : ∃ a, N.faceVertex g a = h₀
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, ht.θ_rest g fun F hF hd r hr => ?_]
      have hu : bandLabel N t.x₀ t.k₀ t.c (corner F (j - r)) = v := by
        rw [← hr (j - r), sub_add_cancel, hj]
      have hb := ht.deep_corners F hF.1 hd (j - r)
      have hns : ¬IsSeam t.c t.T (corner F (j - r)) := fun h => hn (mem_seamSet.2 ⟨_, h, hu⟩)
      have hnf : ¬IsSeam (-t.c.1, -t.c.2) (1 - t.Tf) (corner F (j - r)) := fun h =>
        hf (mem_seamSet.2 ⟨_, h, hu⟩)
      obtain ⟨k, hk⟩ := exists_sector_corner hF.1 (j - r)
      rcases Tube.deep2_all_or_none hns hnf with hall | hnone
      · have := (ht.deep_band _ hb).2 hall
        rw [hu] at this
        exact hD this
      · exact hnone k (by rw [hk]; exact hd)

/-! ## The tube -/

/-- **The tube** when `C*` is long: under `band_of_long`'s hypotheses its band, `tube_placed`'s pair, thresholds and
constants, `tube_sides`' sides and `tube_net`'s references form tube data with `IsTube`, closing vector `c`. -/
theorem exists_tube (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ}
    (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s) (hs : 4644 ≤ s)
    {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ} (hC : IsCyl N σ c L₀ L₁)
    (hH : 2 * seamHt ‖latZ c‖ + ‖latZ c‖ ≤ √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) - 8 * ‖latZ c‖)
    {o₁ : Fin N.V} (ho₁ : N.deg o₁ ≠ 6)
    (hoh : edist (N.vtxPt hP.1 o₁) (N.vtxPt hP.1 h₀) ≤ ENNReal.ofReal (s / 4)) :
    ∃ t : TubeData N, t.c = c ∧ IsTube hP f h₀ s t := by
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨hsℓ, hℓ, -, P₀, k₀, R, Y, z₀, h6, hcone, hcR, hclose, hband, hembc, hpole, hz₀, hz₀H, -, hblab, hht⟩ :=
    CylCount.band_of_long hP hsep hs hC hH ho₁ hoh
  obtain ⟨ε, hε, A, B, hwind, hM, hS, hcl, T, Tf, -, -, t2, t3, t4, t5, -, hD, hdisj, -, -, -, -, -, -, -, -,
    hdual, a, b, hnear, hfar⟩ := Tube.tube_placed hU h6 hcone hℓ hcR hclose hband hembc hpole hz₀ hz₀H hH
  obtain ⟨hcnt, hcntf, θ, hθD, hθZ, hθdef, htrial⟩ :=
    TubeNet.tube_net h h6 hcone (by linarith) hcR hclose hband hembc hz₀ hz₀H hH t2 t3 t4 t5 hnear hfar
  obtain ⟨D, near, far, hdi, hdb, hDn, hDf, hnf, hcov, hfaces, hsn, hsf, hoff, hfarD, hfarI, hfarS, hpn, hpf⟩ :=
    TubeSides.tube_sides hP hC hℓ hsℓ ho₁ hoh rfl hH h6 hcone hcR hclose hband hembc hz₀ hz₀H hblab hht t2 t3 t4 t5 hD
  have hc : 0 < ‖latZ c‖ := by linarith
  have hlog : 0 ≤ Real.log ‖latZ c‖ := Real.log_nonneg (by linarith)
  have hsh : 2 * ‖latZ c‖ ≤ seamHt ‖latZ c‖ := by
    rw [seamHt]
    nlinarith
  have h30 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have hmod := hmod_band hc (by linarith [norm_nonneg (latZ c)]) hband hembc
  refine ⟨⟨σ P₀, k₀, c, Y, T, Tf, ε, A, B, a, b, D, near, far, θ⟩, rfl, ?_⟩
  refine
    { ell := hℓ, s_le := hsℓ, eps := hε, winding := hwind, modulus := hM, sinh_pos := hS, close := hcl,
      deep_iff := hdi, deep_band := hdb, disj_near := hDn, disj_far := hDf, disj_sides := hnf, cover := hcov,
      faces := hfaces, seam_near := hsn, seam_far := hsf, deep_off_seams := hoff, far_D := hfarD,
      far_images := hfarI, far_seam := hfarS, pins_near := hpn, pins_far := hpf, θ_deep := hθD, θ_rest := hθZ,
      θ_defect := hθdef, trial := htrial, count_near := hcnt, count_far := hcntf, seams_disj := hdisj,
      dual := hdual, band_mod := hmod, seam_band := ?_, deep_corners := ?_ }
  · intro F hF i₀ hi₀ i
    rw [bandY_latZ_eq hc z₀ (corner F i)]
    rcases hi₀ with hi₀ | hi₀
    · have e := abs_le.1 (Tube.abs_im_corner_sub_near hc z₀ t2 t3 hF hi₀ i)
      have : |bandY c z₀ + (stripPt c z₀ (corner F i)).im| < Y - 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
    · have e := abs_le.1 (Tube.abs_im_corner_sub_far hc z₀ t4 t5 hF hi₀ i)
      have : |bandY c z₀ + (stripPt c z₀ (corner F i)).im| < Y - 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
  · intro F hF hd i
    rw [bandY_latZ_eq hc z₀ (corner F i)]
    obtain ⟨e1, e2⟩ := TubeSides.im_corner_of_deep2 hc hD hF hd i
    have : |bandY c z₀ + (stripPt c z₀ (corner F i)).im| < Y - 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith

end

end FixedSep.NetTrialLong
