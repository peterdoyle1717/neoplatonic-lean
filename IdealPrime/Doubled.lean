import IdealPrime.CuspPolygon

/-!
# The doubled-polygon exclusion (IdealPrime step 3)

G1 spec `notes/g1-specs/2026-11-05-idealprime-doubled.md` with its verdict (APPROVE WITH FIXES). The report's
argument (the sheet exchange of the doubled surface fixes every face) needs that isometry to act on the Farey cover,
which `RivinWitness` does not supply; it is replaced by the walk. In the plane `n⊥` of a doubled polygon every hinge is
flat or folds with `d` on `c`'s side (`fold_or_flat_plane`), and on `c`'s side the comparison holds without support
(`span_le`); so the arm and interior walks run (`hingeCmp_of_doubled`, `crossFlat_of_doubled`), every net edge has
`-⟨a, b⟩ = 1` (`doubled_unit`), and the link of a vertex develops to points `Y₀ + s_k X` with `|s_{k+1} - s_k| = 1`
and no two-step return, impossible at degree `≥ 3` (`doubled_deg`). With `three_le_deg`: `doubled_false`.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests Matrix

/-! ## The plane of the doubled polygon -/

/-- A nonzero `n` orthogonal to two vertices of a face is not null. -/
theorem mink_self_ne_of_face {a b c n : Fin 4 → ℝ} {A B C : Z2} (hF : FaceData a b c A B C) (hn : n ≠ 0)
    (ha : mink n a = 0) (hb : mink n b = 0) : mink n n ≠ 0 := by
  intro hnn
  have h3 : n 3 ≠ 0 := by
    intro h3; apply hn
    have hsum : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 0 := by
      have := hnn; simp only [mink, h3] at this; nlinarith
    have e0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
    have e1 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
    have e2 : n 2 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
    funext i; fin_cases i <;> simp [e0, e1, e2, h3]
  have hA := null_perp hnn h3 hF.na (by rw [mink_comm]; exact ha)
  have hB := null_perp hnn h3 hF.nb (by rw [mink_comm]; exact hb)
  have : mink a b = 0 := by
    rw [hA, hB]; simp only [mink, Pi.smul_apply, smul_eq_mul] at hnn ⊢; linear_combination
      (a 3 / n 3) * (b 3 / n 3) * hnn
  have hab : (det2 A B : ℝ) ≠ 0 := by exact_mod_cast hF.hAB
  have := hF.lab
  rw [‹mink a b = 0›] at this
  exact hab (by nlinarith [sq_nonneg (det2 A B : ℝ)])

/-- The squared volume of a face against a normal of the plane. -/
theorem det4_normal_sq {a b c n : Fin 4 → ℝ} {A B C : Z2} (hF : FaceData a b c A B C) (ha : mink n a = 0)
    (hb : mink n b = 0) (hc : mink n c = 0) :
    det4 a b c n * det4 a b c n =
      2 * (det2 A B : ℝ) ^ 2 * (det2 B C : ℝ) ^ 2 * (det2 C A : ℝ) ^ 2 * mink n n := by
  have hab : mink a b = -(det2 A B : ℝ) ^ 2 := by linarith [hF.lab]
  have hbc : mink b c = -(det2 B C : ℝ) ^ 2 := by linarith [hF.lbc]
  have hca : mink c a = -(det2 C A : ℝ) ^ 2 := by linarith [hF.lca]
  rw [gram_det, hF.na, hF.nb, hF.nc, hab, hbc, hca, mink_comm b a, hab, mink_comm c b, hbc, mink_comm a c,
    hca, mink_comm a n, ha, mink_comm b n, hb, mink_comm c n, hc]
  simp [det4_eq]; ring

theorem det4_normal_ne {a b c n : Fin 4 → ℝ} {A B C : Z2} (hF : FaceData a b c A B C) (hn : n ≠ 0)
    (ha : mink n a = 0) (hb : mink n b = 0) (hc : mink n c = 0) : det4 a b c n ≠ 0 := by
  intro h0
  have h := det4_normal_sq hF ha hb hc
  rw [h0, mul_zero] at h
  have nAB : (det2 A B : ℝ) ≠ 0 := by exact_mod_cast hF.hAB
  have nBC : (det2 B C : ℝ) ≠ 0 := by exact_mod_cast hF.hBC
  have nCA : (det2 C A : ℝ) ≠ 0 := by exact_mod_cast hF.hCA
  have : (2 * (det2 A B : ℝ) ^ 2 * (det2 B C : ℝ) ^ 2 * (det2 C A : ℝ) ^ 2) * mink n n ≠ 0 :=
    mul_ne_zero (by positivity) (mink_self_ne_of_face hF hn ha hb)
  exact this h.symm

/-- A vector of the plane is a combination of a face's vertices, with Cramer's third coefficient. -/
theorem span_of_perp {a b c n v : Fin 4 → ℝ} {A B C : Z2} (hF : FaceData a b c A B C) (hn : n ≠ 0)
    (ha : mink n a = 0) (hb : mink n b = 0) (hc : mink n c = 0) (hv : mink n v = 0) :
    ∃ α β : ℝ, v = α • a + β • b + (det4 a b v n / det4 a b c n) • c := by
  have hD := det4_normal_ne hF hn ha hb hc
  have hnn := mink_self_ne_of_face hF hn ha hb
  have h4 : det4 a b c v = 0 := det4_eq_zero_of_perp' hnn ha hb hc hv
  refine ⟨det4 v b c n / det4 a b c n, det4 a v c n / det4 a b c n, ?_⟩
  have : v - ((det4 v b c n / det4 a b c n) • a + (det4 a v c n / det4 a b c n) • b +
      (det4 a b v n / det4 a b c n) • c) = 0 := by
    apply eq_zero_of_mink
    intro p
    have hcr := cramer a b c n v p
    rw [h4, zero_mul, add_zero] at hcr
    simp only [mink, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcr ⊢
    field_simp
    linear_combination hcr
  exact sub_eq_zero.1 this

theorem det4_span3 (a b c n : Fin 4 → ℝ) (α β γ : ℝ) :
    det4 a b (α • a + β • b + γ • c) n = γ * det4 a b c n := by
  simp only [det4_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **The doubled hinge.** In the plane of the doubled polygon a hinge is flat or folds with `d` on `c`'s side. -/
theorem fold_or_flat_plane {a b c d n : Fin 4 → ℝ} {A B C D : Z2} (hF : FaceData a b c A B C)
    (hF' : FaceData b a d B A D) (hC : 0 < side A B C) (hD : side A B D < 0) (hn : n ≠ 0)
    (ha : mink n a = 0) (hb : mink n b = 0) (hc : mink n c = 0) (hd : mink n d = 0) :
    0 < det4 a b c n * det4 a b d n ∨ -mink c d = (det2 C D : ℝ) ^ 2 := by
  have hD0 := det4_normal_ne hF hn ha hb hc
  have hnn := mink_self_ne_of_face hF hn ha hb
  rcases lt_trichotomy 0 (det4 a b c n * det4 a b d n) with hpos | hzero | hneg
  · exact Or.inl hpos
  · exfalso
    have hd0 : det4 a b d n = 0 := (mul_eq_zero.1 hzero.symm).resolve_left hD0
    obtain ⟨α, β, hdab⟩ := span_of_perp hF hn ha hb hc hd
    rw [hd0, zero_div, zero_smul, add_zero] at hdab
    have hab : mink a b ≠ 0 := by
      have : (det2 A B : ℝ) ≠ 0 := by exact_mod_cast hF.hAB
      have := hF.lab; intro h; rw [h] at this; nlinarith [sq_pos_of_ne_zero ‹(det2 A B : ℝ) ≠ 0›]
    have hdd : 2 * α * β * mink a b = 0 := by
      have := hF'.nc
      rw [hdab] at this
      simp only [mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this hab ⊢
      have ha' := hF.na; have hb' := hF.nb
      simp only [mink] at ha' hb'
      linear_combination this - α ^ 2 * ha' - β ^ 2 * hb'
    have hAD : (det2 A D : ℝ) ≠ 0 := by exact_mod_cast hF'.hBC
    have hDB : (det2 D B : ℝ) ≠ 0 := by exact_mod_cast hF'.hCA
    rcases mul_eq_zero.1 hdd with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · norm_num at h
        · -- `d = β b`: `⟨d, b⟩ = 0`
          have := hF'.lca
          rw [hdab, h] at this
          simp only [mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
          have hb' := hF.nb; simp only [mink] at hb'
          have : (det2 D B : ℝ) ^ 2 = 0 := by linear_combination -this - β * hb'
          exact hDB (pow_eq_zero_iff two_ne_zero |>.1 this)
      · -- `d = α a`: `⟨a, d⟩ = 0`
        have := hF'.lbc
        rw [hdab, h] at this
        simp only [mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        have ha' := hF.na; simp only [mink] at ha'
        have : (det2 A D : ℝ) ^ 2 = 0 := by linear_combination -this - α * ha'
        exact hAD (pow_eq_zero_iff two_ne_zero |>.1 this)
    · exact hab h
  · rcases fold_or_flat hF hF' hC hD (det4_eq_zero_of_perp' hnn ha hb hc hd) with hflat | ⟨α, β, γ, hd', hγ⟩
    · exact Or.inr hflat
    · exfalso
      rw [hd', det4_span3] at hneg
      nlinarith [mul_self_pos.2 hD0]

/-- The span comparison, for a vertex `q` of the plane on `c`'s side of `ab`. -/
theorem span_le {a b c d q : Fin 4 → ℝ} {A B C D Y : Z2} (hF : FaceData a b c A B C)
    (hF' : FaceData b a d B A D) (hC : 0 < side A B C) (hD : side A B D < 0) (hY : side A B Y ≤ 0)
    {α β γ : ℝ} (hq : q = α • a + β • b + γ • c) (hγ : 0 ≤ γ) :
    -mink (dev b a d B A D Y) q ≤ -mink (dev a b c A B C Y) q := by
  set u := dev a b c A B C Y
  set u' := dev b a d B A D Y
  set X := -mink c d with hX
  have hpt : X ≤ (det2 C D : ℝ) ^ 2 := ptolemy_le hF hF' hC hD
  have hcD : 0 ≤ coef D B A Y := by
    rw [coef_third (by rw [side_swap]; exact neg_ne_zero.2 hD.ne), side_swap A B Y, side_swap A B D]
    push_cast
    rw [neg_div_neg_eq]
    exact div_nonneg_of_nonpos (by exact_mod_cast hY) (by exact_mod_cast hD.le)
  have ea : -mink u' a = -mink u a := by
    rw [show -mink u a = (det2 A Y : ℝ) ^ 2 from hF.mink_dev_a Y]
    rw [hF'.mink_dev_b Y]
  have eb : -mink u' b = -mink u b := by
    rw [show -mink u b = (det2 B Y : ℝ) ^ 2 from hF.mink_dev_b Y, hF'.mink_dev_a Y]
  have ec : -mink u' c ≤ -mink u c := by
    have e1 := neg_mink_dev b a d B A D Y c
    have e2 := plucker_sq hF'.hAB hF'.hBC hF'.hCA Y C
    have hcb : -mink b c = (det2 B C : ℝ) ^ 2 := hF.lbc
    have hca : -mink a c = (det2 A C : ℝ) ^ 2 := by rw [mink_comm, hF.lca, det2_sq_comm]
    have hcd : -mink d c = X := by rw [hX, mink_comm]
    have e3 := hF.mink_dev_c Y
    have : -mink u' c = (det2 Y C : ℝ) ^ 2 + coef D B A Y * (X - (det2 D C : ℝ) ^ 2) := by
      rw [e1, hcb, hca, hcd]; linarith
    rw [det2_sq_comm] at e3
    rw [det2_sq_comm D C] at this
    rw [this, e3]
    nlinarith [mul_nonneg hcD (by linarith : 0 ≤ (det2 C D : ℝ) ^ 2 - X)]
  have hlin : ∀ v : Fin 4 → ℝ, -mink v q = α * -mink v a + β * -mink v b + γ * -mink v c := by
    intro v; rw [hq]; simp only [mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hlin u', hlin u, ea, eb]
  nlinarith [mul_le_mul_of_nonneg_left ec hγ]

variable {N : Net} {R : RivinWitness N}

/-- The doubled clause at a hinge of placed faces. -/
theorem TFace.doubled_clause {n : Fin 4 → ℝ}
    (hfold : ∀ t₁ ∈ R.T, ∀ t₂ ∈ R.T, ∀ i j : ℕ,
      (rot3^[j] t₂).1 = (rot3^[i] t₁).2.1 → (rot3^[j] t₂).2.1 = (rot3^[i] t₁).1 →
      0 < det4 (R.vec (rot3^[i] t₁).1) (R.vec (rot3^[i] t₁).2.1) (R.vec (rot3^[i] t₁).2.2) n *
          det4 (R.vec (rot3^[i] t₁).1) (R.vec (rot3^[i] t₁).2.1) (R.vec (rot3^[j] t₂).2.2) n →
      ∀ x, 0 ≤ det4 (R.vec (rot3^[i] t₁).1) (R.vec (rot3^[i] t₁).2.1) (R.vec (rot3^[i] t₁).2.2) n *
          det4 (R.vec (rot3^[i] t₁).1) (R.vec (rot3^[i] t₁).2.1) (R.vec x) n)
    (F F' : TFace R) (h1 : F'.labs.1 = F.labs.2.1) (h2 : F'.labs.2.1 = F.labs.1)
    (h : 0 < det4 F.vecs.1 F.vecs.2.1 F.vecs.2.2 n * det4 F.vecs.1 F.vecs.2.1 F'.vecs.2.2 n) (x : Fin N.V) :
    0 ≤ det4 F.vecs.1 F.vecs.2.1 F.vecs.2.2 n * det4 F.vecs.1 F.vecs.2.1 (R.vec x) n :=
  hfold F.t F.mem F'.t F'.mem F.i F'.i h1 h2 h x

/-- The hinge data of neighbouring placed faces, in `hinge_le`'s form. -/
theorem TFace.hinge_data (F F' : TFace R) (h1 : F'.labs.1 = F.labs.2.1) (h2 : F'.labs.2.1 = F.labs.1)
    (hB : PEq F'.pts.1 F.pts.2.1) (hA : PEq F'.pts.2.1 F.pts.1) :
    FaceData F.vecs.2.1 F.vecs.1 F'.vecs.2.2 F.pts.2.1 F.pts.1 F'.pts.2.2 ∧
      side F.pts.1 F.pts.2.1 F'.pts.2.2 < 0 ∧
      ∀ Y, F'.dev Y = IdealPrime.dev F.vecs.2.1 F.vecs.1 F'.vecs.2.2 F.pts.2.1 F.pts.1 F'.pts.2.2 Y := by
  have hv : F'.vecs = (F.vecs.2.1, F.vecs.1, F'.vecs.2.2) := by simp only [TFace.vecs, h1, h2]
  refine ⟨?_, ?_, fun Y => ?_⟩
  · have := F'.faceData; rw [hv] at this; exact this.peq hB.symm hA.symm (PEq.refl _)
  · have := F'.side_pos
    rw [side_peq hB hA (PEq.refl _), side_swap] at this
    linarith
  · unfold TFace.dev; rw [hv]; exact dev_peq _ _ _ hB hA (PEq.refl _) (PEq.refl _)

theorem hingeCmp_of_doubled (hD : DoubledPolygonFaces R.T R.vec) : HingeCmp R := by
  obtain ⟨n, hn, hperp, hfold⟩ := hD
  intro F F' h1 h2 hB hA Y hY q
  obtain ⟨hF', hDs, hdev⟩ := F.hinge_data F' h1 h2 hB hA
  have hF := F.faceData
  rw [hdev]
  rcases fold_or_flat_plane hF hF' F.side_pos hDs hn (hperp _) (hperp _) (hperp _) (hperp _) with hpos | hflat
  · have hγ := F.doubled_clause hfold F' h1 h2 hpos q
    obtain ⟨α, β, hq⟩ := span_of_perp hF hn (hperp _) (hperp _) (hperp _) (hperp q)
    refine span_le hF hF' F.side_pos hDs hY hq ?_
    have hD0 := det4_normal_ne hF hn (hperp _) (hperp _) (hperp _)
    rw [div_eq_mul_inv]
    have : det4 F.vecs.1 F.vecs.2.1 (R.vec q) n * (det4 F.vecs.1 F.vecs.2.1 F.vecs.2.2 n)⁻¹ =
        (det4 F.vecs.1 F.vecs.2.1 F.vecs.2.2 n * det4 F.vecs.1 F.vecs.2.1 (R.vec q) n) /
          (det4 F.vecs.1 F.vecs.2.1 F.vecs.2.2 n) ^ 2 := by
      field_simp
    rw [this]; positivity
  · rw [← dev_flat hF hF' hflat Y]; rfl

/-! ## The walks in a doubled polygon -/

/-- In a doubled polygon every hinge the interior walk crosses is flat: beyond the crossed edge lies `y`, on the
side opposite `c`, which a fold on `c`'s side would forbid. -/
theorem crossFlat_of_doubled (hD : DoubledPolygonFaces R.T R.vec) (G₀ : TFace R) {y : Fin N.V} (w : Z2R)
    (hw : Dt G₀ w = R.vec y) : CrossFlat G₀ w := by
  obtain ⟨n, hn, hperp, hfold⟩ := hD
  intro G F' h1 h2 hB hA hG hs
  obtain ⟨hF', hDs, -⟩ := G.hinge_data F' h1 h2 hB hA
  have hF := G.faceData
  rcases fold_or_flat_plane hF hF' G.side_pos hDs hn (hperp _) (hperp _) (hperp _) (hperp _) with hpos | hflat
  · exfalso
    have hγ := G.doubled_clause hfold F' h1 h2 hpos y
    have hRG : devR G.vecs.1 G.vecs.2.1 G.vecs.2.2 G.pts.1 G.pts.2.1 G.pts.2.2 w = Dt G₀ w :=
      devR_eq_of_dev_eq (fun W => hG W) w
    rw [← hw, ← hRG, devR, det4_span3, coefR_third G.side_pos.ne'] at hγ
    have hC' : (0 : ℝ) < side G.pts.1 G.pts.2.1 G.pts.2.2 := by exact_mod_cast G.side_pos
    have ht : sideR G.pts.1 G.pts.2.1 w / side G.pts.1 G.pts.2.1 G.pts.2.2 < 0 := div_neg_of_neg_of_pos hs hC'
    have hΔ := det4_normal_ne hF hn (hperp _) (hperp _) (hperp _)
    nlinarith [mul_self_pos.2 hΔ]
  · exact hflat

/-! ## Every net edge is unit -/

/-- Upper bound: the arm at `x` along a net edge `x w`. -/
theorem doubled_upper (hD : DoubledPolygonFaces R.T R.vec) (hN : N.ClosedOriented) {x w : Fin N.V}
    (hL : N.linkCycleB x = true) (hxw : (x, w) ∈ N.dedges) (hx : N.deg x ≠ 0) :
    -mink (R.vec x) (R.vec w) ≤ 1 := by
  obtain ⟨G, hG⟩ := exists_face_at (R := R) x hx
  have hlX : R.lab G.pts.1 = x := G.lab_pts.1.trans hG
  obtain ⟨W, hW1, hlW⟩ := exists_Y0_lab hN G.primitive.1 (by rw [hlX]; exact hL) (by rw [hlX]; exact hxw)
  obtain ⟨F, hFX, -, hle⟩ := arm (hingeCmp_of_doubled hD) G (primitive_of_det2 hW1) (by rw [hW1]; norm_num)
  have h := hle x
  rw [hlW] at h
  have hFx : F.labs.1 = x := by rw [← F.lab_pts.1, hFX.lab R.farey.neg, hlX]
  have e : -mink (F.dev W) (R.vec x) = (det2 F.pts.1 W : ℝ) ^ 2 := by
    rw [← hFx]; exact F.faceData.mink_dev_a W
  have e1 : (det2 F.pts.1 W : ℝ) ^ 2 = 1 := by
    rcases hFX with h' | h'
    · rw [h', hW1]; norm_num
    · rw [h', det2_neg_left, hW1]; norm_num
  rw [mink_comm]; linarith

/-- Lower bound: a vertex `y ≠ x` lies in the plane of a face at `x`, so the interior walk applies. -/
theorem doubled_lower (hD : DoubledPolygonFaces R.T R.vec) {x y : Fin N.V} (hyx : y ≠ x) (hx : N.deg x ≠ 0) :
    1 ≤ -mink (R.vec x) (R.vec y) := by
  obtain ⟨n, hn, hperp, -⟩ := id hD
  obtain ⟨G, hG⟩ := exists_face_at (R := R) x hx
  have hF := G.faceData
  have hnn := mink_self_ne_of_face hF hn (hperp _) (hperp _)
  have h0 : det4 G.vecs.1 G.vecs.2.1 G.vecs.2.2 (R.vec y) = 0 :=
    det4_eq_zero_of_perp' hnn (hperp _) (hperp _) (hperp _) (hperp _)
  have hyx' : y ≠ G.labs.1 := by rw [hG]; exact hyx
  obtain ⟨w, hw⟩ := exists_real_dev G hyx' h0
  by_contra hq
  push Not at hq
  exact walk_contra G w hw hyx' (by rw [hG]; exact hq) (crossFlat_of_doubled hD G w hw)

theorem deg_ne_zero_of_dedge (hN : N.ClosedOriented) {a b : Fin N.V} (hab : (a, b) ∈ N.dedges) : N.deg a ≠ 0 := by
  obtain ⟨z, hz⟩ := exists_linkArcs_of_dedge hN hab
  rw [← length_linkArcs hN]; exact (List.length_pos_of_mem hz).ne'

/-- **Every net edge is unit** in a doubled polygon. -/
theorem doubled_unit (hD : DoubledPolygonFaces R.T R.vec) (hN : N.ClosedOriented)
    (hL : ∀ v, N.linkCycleB v = true) {a b : Fin N.V} (hab : (a, b) ∈ N.dedges) :
    -mink (R.vec a) (R.vec b) = 1 :=
  le_antisymm (doubled_upper hD hN (hL a) hab (deg_ne_zero_of_dedge hN hab))
    (doubled_lower hD (fst_ne_snd_of_mem_dedges hN hab).symm (deg_ne_zero_of_dedge hN hab))

/-! ## No vertex of degree three or more -/

/-- Two real points: `-⟨Dt u, Dt v⟩ = detR u v ²`. -/
theorem neg_mink_Dt (G : TFace R) (u v : Z2R) : -mink (Dt G u) (Dt G v) = detR u v ^ 2 := by
  have hF := G.faceData
  apply interpR hF.hAB hF.hBC hF.hCA u v
  · rw [mink_comm]; exact hF.mink_devR_a v
  · rw [mink_comm]; exact hF.mink_devR_b v
  · rw [mink_comm]; exact hF.mink_devR_c v

/-- Coordinates against a unimodular pair: `detR u v = a b' - b a'`. -/
theorem detR_coords {X Y : Z2} (hXY : det2 X Y = 1) (u v : Z2R) :
    detR u v = detR (castR X) u * detR (castR Y) v - detR (castR Y) u * detR (castR X) v := by
  have h : (X 0 : ℝ) * Y 1 - X 1 * Y 0 = 1 := by rw [← det2_cast]; exact_mod_cast hXY
  simp only [detR, castR]
  linear_combination (-(u 0 * v 1 - u 1 * v 0)) * h

/-- **The degree bound.** In a doubled polygon no vertex has degree `≥ 3`. -/
theorem doubled_deg (hD : DoubledPolygonFaces R.T R.vec) (hN : N.ClosedOriented)
    (hL : ∀ v, N.linkCycleB v = true) {x y : Fin N.V} (hxy : (x, y) ∈ N.dedges) (hd : 3 ≤ N.deg x) : False := by
  obtain ⟨n, hn, hperp, -⟩ := id hD
  obtain ⟨G, hG⟩ := exists_face_at (R := R) x (by omega)
  have hlX : R.lab G.pts.1 = x := G.lab_pts.1.trans hG
  subst hlX
  set X := G.pts.1 with hXdef
  obtain ⟨Y₀, hXY, hlY⟩ := exists_Y0_lab hN G.primitive.1 (hL _) hxy
  set wv : ℕ → Fin N.V := fun j => R.lab (Y₀ + (j : ℤ) • X) with hwv
  have harc : ∀ j, (wv j, wv (j + 1)) ∈ N.linkArcs (R.lab X) := fun j => arc_line hN hXY j
  have hne : ∀ j, wv j ≠ G.labs.1 := fun j => by rw [hG]; exact ((ne_of_mem_linkArcs hN (harc j)).1).symm
  have hF := G.faceData
  have hnn := mink_self_ne_of_face hF hn (hperp _) (hperp _)
  have hdet : ∀ j, det4 G.vecs.1 G.vecs.2.1 G.vecs.2.2 (R.vec (wv j)) = 0 := fun j =>
    det4_eq_zero_of_perp' hnn (hperp _) (hperp _) (hperp _) (hperp _)
  choose u hu using fun j => exists_real_dev G (hne j) (hdet j)
  obtain ⟨c1, -, c3⟩ := G.ccw
  have hxv : Dt G (castR X) = R.vec (R.lab X) := by
    rw [Dt, devR_cast, dev_at_A _ _ _ c1.ne' c3.ne', ← hG]; rfl
  have hunit : ∀ {a b : Fin N.V}, (a, b) ∈ N.dedges → -mink (R.vec a) (R.vec b) = 1 :=
    fun hab => doubled_unit hD hN hL hab
  -- the coordinates `a j = detR X u_j` (a unit) and `s j`
  set a : ℕ → ℝ := fun j => detR (castR X) (u j) with ha_def
  set b : ℕ → ℝ := fun j => detR (castR Y₀) (u j) with hb_def
  set s : ℕ → ℝ := fun j => -(a j * b j) with hs_def
  have ha : ∀ j, a j ^ 2 = 1 := fun j => by
    rw [← hunit (dedges_of_mem_linkArcs (harc j)).1, ← hxv, ← hu j, neg_mink_Dt]
  have hjk : ∀ j k, -mink (R.vec (wv j)) (R.vec (wv k)) = (s j - s k) ^ 2 := fun j k => by
    rw [← hu j, ← hu k, neg_mink_Dt, detR_coords hXY]
    simp only [hs_def]
    linear_combination (b k ^ 2 - b j ^ 2) * (ha j - ha k)
  have hstep : ∀ j, (s (j + 1) - s j) ^ 2 = 1 := fun j => by
    rw [← hunit (dedges_of_mem_linkArcs (harc j)).2.1, hjk]; ring
  have hlinkL := hL (R.lab X)
  have hdeg2 : 2 % N.deg (R.lab X) ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; norm_num
  have hno2 : ∀ j, s (j + 2) ≠ s j := fun j h => by
    have hXY' : det2 X (Y₀ + (j : ℤ) • X) = 1 := by rw [det2_line, hXY]
    have hne2 := lab_line_ne (R := R) hN hXY' hlinkL hdeg2
    have e : Y₀ + (j : ℤ) • X + ((2 : ℕ) : ℤ) • X = Y₀ + ((j + 2 : ℕ) : ℤ) • X := by
      push_cast; rw [add_smul, add_assoc]
    rw [e] at hne2
    have h0 := hjk (j + 2) j
    rw [h, sub_self] at h0
    have : wv (j + 2) = wv j := by
      by_contra hc; have := neg_mink_pos R hc; linarith [sq_nonneg (0 : ℝ)]
    exact hne2 this
  -- the period
  have hper : wv (N.deg (R.lab X)) = wv 0 := by
    have h0 := arc_line (R := R) hN hXY 0
    simp only [Nat.cast_zero, zero_smul, add_zero] at h0
    have hp := (linkIter_exact_period hN hlinkL h0).1
    rw [length_linkArcs hN] at hp
    simp only [hwv]
    rw [lab_line hN hXY, hp]; simp
  have hsd : s (N.deg (R.lab X)) = s 0 := by
    have h0 := hjk (N.deg (R.lab X)) 0
    rw [hper, R.null, neg_zero] at h0
    nlinarith [sq_nonneg (s (N.deg (R.lab X)) - s 0)]
  -- constant steps
  set δ := s 1 - s 0
  have hconst : ∀ j, s (j + 1) - s j = δ := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have h1 := hstep (j + 1)
      have h2 := hstep j
      rw [ih] at h2
      have : (s (j + 1 + 1) - s (j + 1) - δ) * (s (j + 1 + 1) - s (j + 1) + δ) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exfalso; apply hno2 j; linarith
  have hlin : ∀ j : ℕ, s j = s 0 + j * δ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => have := hconst j; push_cast; linarith
  have hδ : δ ^ 2 = 1 := hstep 0
  have := hlin (N.deg (R.lab X))
  rw [hsd] at this
  have hz : (N.deg (R.lab X) : ℝ) * δ = 0 := by linarith
  rcases mul_eq_zero.1 hz with h | h
  · have : (N.deg (R.lab X) : ℝ) ≥ 3 := by exact_mod_cast hd
    linarith
  · rw [h] at hδ; norm_num at hδ

/-- **Not a doubled polygon.** For a prime 6-net, Rivin's realization is a polyhedron. -/
theorem doubled_false (hPr : N.IsPrimeSixNet) (hD : DoubledPolygonFaces R.T R.vec) : False := by
  obtain ⟨hN, hC, hL, -⟩ := isPrimeSixNet_parts hPr
  have hV : 4 ≤ N.V := by
    have := hN
    unfold Net.ClosedOriented Net.closedOrientedB at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1
  set v : Fin N.V := ⟨0, by omega⟩
  obtain ⟨⟨p, q⟩, hpq, -⟩ := exists_of_linkCycleB (hL v)
  exact doubled_deg hD hN hL (dedges_of_mem_linkArcs hpq).1 (three_le_deg hN hC hL v)

end IdealPrime
