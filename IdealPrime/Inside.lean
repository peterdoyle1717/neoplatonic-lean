import IdealPrime.RealDev
import IdealPrime.Cusp
import IdealPrime.Walk

/-!
# The interior lemma (IdealPrime step 3c, part 2)

Lemma A, step 2: a vertex `y` with `-⟨x, y⟩ < 1` lies strictly inside every face plane of `T` at `x`. The hand proof
("a shared face would give a straight intrinsic arc of positive integer lambda") is repaired as a walk. If `y` lies
in the plane of the face `G₀` at `x`, then `vec y = D̃ w_y` for a real Farey point `w_y` (`exists_real_point`, by the
cusp chart at `x`), `D̃` the real development into `G₀`. Walk across the edge with `w_y` beyond it: a bent hinge
would put `y` strictly outside the next face (`det4_comb`, `coefR_third`), so every crossed hinge is flat and the
development is unchanged (`dev_flat`). The walk ends when `w_y` is on a Farey ray `Z`, where `y = lab Z` and
`-⟨x, y⟩ = det2 X Z ²`, an integer square: neither `0` nor `≥ 1`. It terminates because the vertices developed
beyond the current edge strictly decrease. G1 spec `notes/g1-specs/2026-11-05-idealprime-cuspgon.md`, §2.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Matrix

/-- `det4` of the far face against a combination of the near face's vertices. -/
theorem det4_comb (a b c d : Fin 4 → ℝ) (α β γ : ℝ) :
    det4 b a d (α • a + β • b + γ • c) = γ * det4 a b c d := by
  simp only [det4_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- A point on the chart line of `z_B z_C`. -/
theorem exists_on_line {a b z : ℂ} (hab : a ≠ b) (h : orient a b z = 0) : ∃ t : ℝ, z = a + (t : ℂ) * (b - a) := by
  have hd : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  rw [orient_eq_cross] at h
  refine ⟨dot (b - a) (z - a) / ‖b - a‖ ^ 2, ?_⟩
  have := eq_mul_of_cross_eq_zero hd h
  rw [← this]; ring

/-- **The real point of a vertex in a face plane.** In the cusp frame at the face's first vertex `ℓ`, a null `y`
of positive height in the plane of the face is the real development of a real Farey point. -/
theorem exists_real_point {ℓ m e₁ e₂ b c y : Fin 4 → ℝ} {A B C : Z2} (hF : CuspFrame ℓ m e₁ e₂)
    (hD : FaceData ℓ b c A B C) (hy0 : mink y y = 0) (hy : 0 < ht ℓ y) (hdet : det4 ℓ b c y = 0) :
    ∃ u, devR ℓ b c A B C u = y := by
  have nA : (det2 B C : ℝ) ≠ 0 := by exact_mod_cast hD.hBC
  have nB : (det2 C A : ℝ) ≠ 0 := by exact_mod_cast hD.hCA
  have nC : (det2 A B : ℝ) ≠ 0 := by exact_mod_cast hD.hAB
  have hb : ht ℓ b = (det2 A B : ℝ) ^ 2 := by simp only [ht]; rw [hD.vb, det2_sq_comm]
  have hc : ht ℓ c = (det2 C A : ℝ) ^ 2 := by simp only [ht]; rw [hD.vc]
  have hb0 : ht ℓ b ≠ 0 := by rw [hb]; positivity
  have hc0 : ht ℓ c ≠ 0 := by rw [hc]; positivity
  set zb := chart ℓ e₁ e₂ b; set zc := chart ℓ e₁ e₂ c; set zy := chart ℓ e₁ e₂ y
  have hor : orient zb zc zy = 0 := by
    have h := hF.det4_chart hb0 hc0 hy.ne'
    rw [hdet, zero_mul] at h
    rcases mul_eq_zero.1 h.symm with h' | h'
    · exfalso; exact mul_ne_zero (mul_ne_zero hb0 hc0) hy.ne' h'
    · exact h'
  have hbc : zb ≠ zc := by
    intro h0
    have e := hF.neg_mink_chart hD.nb hD.nc hb0 hc0
    rw [hD.lbc] at e
    change _ = _ * _ * ‖zb - zc‖ ^ 2 at e
    rw [h0, sub_self, norm_zero] at e
    have : (det2 B C : ℝ) ^ 2 = 0 := by rw [e]; ring
    exact nA (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
  obtain ⟨t, hzt⟩ := exists_on_line hbc hor
  set s := Real.sqrt (ht ℓ y)
  have hs2 : s ^ 2 = ht ℓ y := Real.sq_sqrt hy.le
  set β := -(t * s * det2 B C / det2 C A)
  set u : Z2R := fun i => (s * (castR B i) - β * castR A i) / det2 A B
  have key : ∀ X : Z2R, detR X u = (s * detR X (castR B) - β * detR X (castR A)) / det2 A B := by
    intro X; simp only [detR, u]; ring
  have uA : detR (castR A) u = s := by
    rw [key, detR_self, detR_cast]; field_simp; ring
  have uB : detR (castR B) u = β := by
    rw [key, detR_self, detR_cast, show (det2 B A : ℝ) = -det2 A B by simp only [det2_cast]; ring]
    field_simp; ring
  have uC : detR (castR C) u = -((1 - t) * s * det2 B C / det2 A B) := by
    have p := plucker_lin A B C u
    rw [uA, uB] at p
    field_simp
    simp only [β] at p
    field_simp at p
    linear_combination p
  -- the two weights
  have kB : coefR B C A u * ht ℓ b = (1 - t) * ht ℓ y := by
    rw [coefR, detR_comm (castR C) u, detR_comm (castR A) u, uC, uA, hb, ← hs2,
      show (det2 B A : ℝ) = -det2 A B by simp only [det2_cast]; ring]
    field_simp
  have kC : coefR C A B u * ht ℓ c = t * ht ℓ y := by
    rw [coefR, detR_comm (castR A) u, detR_comm (castR B) u, uA, uB, hc, ← hs2,
      show (det2 C B : ℝ) = -det2 B C by simp only [det2_cast]; ring]
    simp only [β]; field_simp
  set v := devR ℓ b c A B C u
  have hv0 : mink v v = 0 := hD.devR_null u
  have hvh : ht ℓ v = ht ℓ y := by
    simp only [ht]; rw [hD.mink_devR_a, uA, hs2]; rfl
  have hl1 := hF.l1; have hl2 := hF.l2
  have hve : ∀ e : Fin 4 → ℝ, mink ℓ e = 0 →
      mink v e = coefR B C A u * mink b e + coefR C A B u * mink c e := fun e he => by
    have : mink v e = coefR A B C u * mink ℓ e + coefR B C A u * mink b e + coefR C A B u * mink c e := by
      simp only [v, devR, mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, he]; ring
  have hchart : chart ℓ e₁ e₂ v = zy := by
    have hy0' : ht ℓ y ≠ 0 := hy.ne'
    apply Complex.ext
    · change mink v e₁ / ht ℓ v = zy.re
      rw [hve e₁ hl1, chart_re (e₂ := e₂) hb0, chart_re (e₂ := e₂) hc0, hvh]
      have : zy.re = zb.re + t * (zc.re - zb.re) := by
        rw [hzt]; simp [Complex.add_re, Complex.mul_re]
      rw [this, div_eq_iff hy0']
      linear_combination zb.re * kB + zc.re * kC
    · change mink v e₂ / ht ℓ v = zy.im
      rw [hve e₂ hl2, chart_im (e₁ := e₁) hb0, chart_im (e₁ := e₁) hc0, hvh]
      have : zy.im = zb.im + t * (zc.im - zb.im) := by
        rw [hzt]; simp [Complex.add_im, Complex.mul_im]
      rw [this, div_eq_iff hy0']
      linear_combination zb.im * kB + zc.im * kC
  refine ⟨u, ?_⟩
  calc v = _ := hF.null_decomp hv0 (by rw [hvh]; exact hy.ne')
    _ = _ := by rw [hvh, hchart]
    _ = y := (hF.null_decomp hy0 hy.ne').symm

variable {N : Net} {R : RivinWitness N}

/-- The vertex vectors' products are nonpositive, and negative off the diagonal. -/
theorem neg_mink_pos (R : RivinWitness N) {u v : Fin N.V} (h : u ≠ v) : 0 < -mink (R.vec u) (R.vec v) := by
  have h1 := mink_nonpos (R.null u) (R.null v) (R.future u) (R.future v)
  have h2 := R.distinct u v h
  have : mink (R.vec u) (R.vec v) < 0 := lt_of_le_of_ne h1 h2
  linarith

section Walk

variable (hP : PolyhedronFaces R.T R.vec) (G₀ : TFace R) {y : Fin N.V} (w : Z2R)
  (hw : devR G₀.vecs.1 G₀.vecs.2.1 G₀.vecs.2.2 G₀.pts.1 G₀.pts.2.1 G₀.pts.2.2 w = R.vec y)
  (hyx : y ≠ G₀.labs.1) (hq : -mink (R.vec G₀.labs.1) (R.vec y) < 1)

/-- The real development into `G₀`. -/
noncomputable def Dt (G₀ : TFace R) (u : Z2R) : Fin 4 → ℝ :=
  devR G₀.vecs.1 G₀.vecs.2.1 G₀.vecs.2.2 G₀.pts.1 G₀.pts.2.1 G₀.pts.2.2 u

/-- Every hinge the interior walk crosses is flat: the one input of the walk that depends on `R.shape`. -/
def CrossFlat (G₀ : TFace R) (w : Z2R) : Prop :=
  ∀ G F' : TFace R, F'.labs.1 = G.labs.2.1 → F'.labs.2.1 = G.labs.1 → PEq F'.pts.1 G.pts.2.1 →
    PEq F'.pts.2.1 G.pts.1 → (∀ W, G.dev W = G₀.dev W) → sideR G.pts.1 G.pts.2.1 w < 0 →
      -mink G.vecs.2.2 F'.vecs.2.2 = (det2 G.pts.2.2 F'.pts.2.2 : ℝ) ^ 2

variable (hX : CrossFlat G₀ w)

open Classical in
/-- The vertices developed (in `G₀`'s development) strictly beyond the first edge of `G`. -/
noncomputable def beyondSet (G₀ G : TFace R) : Finset (Fin N.V) :=
  Finset.univ.filter fun v => ∃ u, sideR G.pts.1 G.pts.2.1 u < 0 ∧ R.vec v = Dt G₀ u

include hw hyx hq in
/-- **The end of the walk.** `w_y` cannot lie on the ray of a Farey point developed to a vertex. -/
theorem walk_end (Z : Z2) (v : Fin N.V) (hv : R.vec v = G₀.dev Z) (hZ : detR (castR Z) w = 0) : False := by
  have hF := G₀.faceData
  have e1 : -mink (R.vec y) (R.vec v) = 0 := by
    rw [← hw, hv]; unfold TFace.dev
    rw [hF.neg_mink_devR_dev, detR_comm, hZ]; ring
  have hyv : y = v := by
    by_contra h; have := neg_mink_pos R h; linarith
  subst hyv
  have e2 : -mink (R.vec G₀.labs.1) (R.vec y) = (det2 G₀.pts.1 Z : ℝ) ^ 2 := by
    rw [mink_comm, hv]; unfold TFace.dev; exact hF.mink_dev_a Z
  have hpos := neg_mink_pos R hyx
  rw [mink_comm] at hpos
  rw [e2] at hq hpos
  rcases eq_or_ne (det2 G₀.pts.1 Z) 0 with h0 | h0
  · rw [h0] at hpos; simp at hpos
  · have : (1 : ℤ) ≤ det2 G₀.pts.1 Z ^ 2 := by
      have := abs_le_sq_int (det2 G₀.pts.1 Z)
      have := Int.one_le_abs h0
      linarith
    have : (1 : ℝ) ≤ (det2 G₀.pts.1 Z : ℝ) ^ 2 := by exact_mod_cast this
    linarith

include hP hw in
/-- On a convex polyhedron every hinge the walk crosses is flat (no folds, `hconv_of_support`, and `y` on the inner
side of the next face). -/
theorem crossFlat_of_poly : CrossFlat G₀ w := by
  intro G F' h1 h2 hB hA hG hs
  have hv : F'.vecs = (G.vecs.2.1, G.vecs.1, F'.vecs.2.2) := by simp only [TFace.vecs, h1, h2]
  have hF := G.faceData
  have hF' : FaceData G.vecs.2.1 G.vecs.1 F'.vecs.2.2 G.pts.2.1 G.pts.1 F'.pts.2.2 := by
    have := F'.faceData; rw [hv] at this; exact this.peq hB.symm hA.symm (PEq.refl _)
  have hC := G.side_pos
  have hD : side G.pts.1 G.pts.2.1 F'.pts.2.2 < 0 := by
    have := F'.side_pos
    rw [side_peq hB hA (PEq.refl _), side_swap] at this
    linarith
  have hsupF' : ∀ x, 0 ≤ det4 G.vecs.2.1 G.vecs.1 F'.vecs.2.2 (R.vec x) := fun x => by
    have := F'.support hP x; rwa [hv] at this
  have hconv := hconv_of_support hF hF' hC hD (Set.range R.vec) ⟨_, rfl⟩
    (fun v hv => by obtain ⟨x, rfl⟩ := hv; exact ⟨G.support hP x, hsupF' x⟩)
    (by
      obtain ⟨t, ht, x, hx⟩ := hP.2
      exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, hx.ne'⟩)
  have hRG : ∀ u, devR G.vecs.1 G.vecs.2.1 G.vecs.2.2 G.pts.1 G.pts.2.1 G.pts.2.2 u = Dt G₀ u :=
    devR_eq_of_dev_eq (fun W => hG W)
  rcases hconv with hbent | hfl
  · exfalso
    have hy := hsupF' y
    rw [← hw, show devR G₀.vecs.1 G₀.vecs.2.1 G₀.vecs.2.2 G₀.pts.1 G₀.pts.2.1 G₀.pts.2.2 w = Dt G₀ w from rfl,
      ← hRG, devR, det4_comb, coefR_third hC.ne'] at hy
    have hC' : (0 : ℝ) < side G.pts.1 G.pts.2.1 G.pts.2.2 := by exact_mod_cast hC
    have : sideR G.pts.1 G.pts.2.1 w / side G.pts.1 G.pts.2.1 G.pts.2.2 < 0 := div_neg_of_neg_of_pos hs hC'
    nlinarith
  · exact hfl

include hX hw hyx hq in
/-- **One step of the walk.** -/
theorem walk_step_in (G : TFace R) (hG : ∀ W, G.dev W = G₀.dev W) (hs : sideR G.pts.1 G.pts.2.1 w < 0) :
    ∃ G'' : TFace R, (∀ W, G''.dev W = G₀.dev W) ∧ sideR G''.pts.1 G''.pts.2.1 w < 0 ∧
      beyondSet G₀ G'' ⊂ beyondSet G₀ G := by
  obtain ⟨F', h1, h2, hB, hA⟩ := G.neighbor
  have hv : F'.vecs = (G.vecs.2.1, G.vecs.1, F'.vecs.2.2) := by simp only [TFace.vecs, h1, h2]
  have hF := G.faceData
  have hF' : FaceData G.vecs.2.1 G.vecs.1 F'.vecs.2.2 G.pts.2.1 G.pts.1 F'.pts.2.2 := by
    have := F'.faceData; rw [hv] at this; exact this.peq hB.symm hA.symm (PEq.refl _)
  have hC := G.side_pos
  have hD : side G.pts.1 G.pts.2.1 F'.pts.2.2 < 0 := by
    have := F'.side_pos
    rw [side_peq hB hA (PEq.refl _), side_swap] at this
    linarith
  have hdev : ∀ Y, F'.dev Y = IdealPrime.dev G.vecs.2.1 G.vecs.1 F'.vecs.2.2 G.pts.2.1 G.pts.1 F'.pts.2.2 Y := by
    intro Y; unfold TFace.dev; rw [hv]; exact dev_peq _ _ _ hB hA (PEq.refl _) (PEq.refl _)
  -- every crossed hinge is flat
  have hflat : ∀ W, F'.dev W = G₀.dev W := by
    intro W; rw [hdev, ← dev_flat hF hF' (hX G F' h1 h2 hB hA hG hs) W]; exact hG W
  have hs' : 0 < sideR F'.pts.1 F'.pts.2.1 w := by
    rw [sideR_peq hB hA, sideR_swap]; linarith
  obtain ⟨c1, c2, c3⟩ := F'.ccw
  obtain ⟨-, -, pE⟩ := F'.primitive
  set E := F'.pts.2.2
  set vE := F'.labs.2.2
  have hvE : R.vec vE = G₀.dev E := by
    rw [← hflat]; unfold TFace.dev
    exact (dev_at_C _ _ _ c2.ne' c3.ne').symm
  have hEin : vE ∈ beyondSet G₀ G := by
    simp only [beyondSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨castR E, ?_, ?_⟩
    · rw [sideR_cast]; exact_mod_cast hD
    · rw [hvE, Dt, devR_cast]; rfl
  have hEout : ∀ u, R.vec vE = Dt G₀ u → detR (castR E) u = 0 := by
    intro u hu
    have e := G₀.faceData.neg_mink_devR_dev u E
    change -mink (Dt G₀ u) (G₀.dev E) = _ at e
    rw [← hu, ← hvE, R.null] at e
    have : detR u (castR E) = 0 := by
      have h0 : detR u (castR E) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    rw [detR_comm, this, neg_zero]
  have hsub : ∀ G'' : TFace R, (∀ u, sideR G''.pts.1 G''.pts.2.1 u < 0 → sideR G.pts.1 G.pts.2.1 u < 0) →
      (∀ u, sideR G''.pts.1 G''.pts.2.1 u < 0 → detR (castR E) u ≠ 0) →
      beyondSet G₀ G'' ⊂ beyondSet G₀ G := by
    intro G'' hin hne
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨vE, hEin, ?_⟩
      simp only [beyondSet, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      intro u hu he; exact hne u hu (hEout u he)
    · intro v hv'
      simp only [beyondSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv' ⊢
      obtain ⟨u, hu, he⟩ := hv'
      exact ⟨u, hin u hu, he⟩
  have back : ∀ u, 0 < sideR F'.pts.1 F'.pts.2.1 u → sideR G.pts.1 G.pts.2.1 u < 0 := fun u h => by
    rw [sideR_peq hB hA, sideR_swap] at h; linarith
  rcases sideR_split c1 c2 c3 w hs' with h0 | hbc | hca
  · exact (walk_end G₀ w hw hyx hq E vE hvE h0).elim
  · refine ⟨F'.rot, fun W => by rw [TFace.dev_rot']; exact hflat W, ?_, ?_⟩
    · rw [TFace.pts_rot]; exact hbc
    · apply hsub
      · intro u hu; rw [TFace.pts_rot] at hu
        exact back u (sideR_one_beyond c1 c2 c3 u hu).1
      · intro u hu hE; rw [TFace.pts_rot] at hu
        change sideR F'.pts.2.1 E u < 0 at hu
        rw [sideR, detR_comm (castR E) u, hE] at hu; simp at hu
  · refine ⟨F'.rot.rot, fun W => by rw [TFace.dev_rot', TFace.dev_rot']; exact hflat W, ?_, ?_⟩
    · rw [TFace.pts_rot_rot]; exact hca
    · apply hsub
      · intro u hu; rw [TFace.pts_rot_rot] at hu
        exact back u (sideR_one_beyond c2 c3 c1 u hu).2
      · intro u hu hE; rw [TFace.pts_rot_rot] at hu
        change sideR E F'.pts.1 u < 0 at hu
        rw [sideR, hE] at hu; simp at hu

include hX hw hyx hq in
/-- **The walk.** -/
theorem walk_in (n : ℕ) : ∀ G : TFace R, (∀ W, G.dev W = G₀.dev W) → sideR G.pts.1 G.pts.2.1 w < 0 →
    (beyondSet G₀ G).card ≤ n → False := by
  induction n with
  | zero =>
    intro G hG hs hc
    obtain ⟨G'', -, -, hss⟩ := walk_step_in G₀ w hw hyx hq hX G hG hs
    have := Finset.card_lt_card hss; omega
  | succ n ih =>
    intro G hG hs hc
    obtain ⟨G'', h1, h2, hss⟩ := walk_step_in G₀ w hw hyx hq hX G hG hs
    have := Finset.card_lt_card hss
    exact ih G'' h1 h2 (by omega)

include hX hw hyx hq in
/-- **The walk's contradiction**: `w` lies beyond an edge of `G₀`, and the walk from there cannot end. -/
theorem walk_contra : False := by
  obtain ⟨c1, c2, c3⟩ := G₀.ccw
  have hG : ∀ W, G₀.dev W = G₀.dev W := fun _ => rfl
  have vA : R.vec G₀.labs.1 = G₀.dev G₀.pts.1 := by
    unfold TFace.dev; exact (dev_at_A _ _ _ c1.ne' c3.ne').symm
  have vB : R.vec G₀.labs.2.1 = G₀.dev G₀.pts.2.1 := by
    obtain ⟨-, d2, d3⟩ := G₀.rot.rot.ccw
    have e1 : G₀.rot.rot.dev G₀.rot.rot.pts.2.2 = G₀.rot.rot.vecs.2.2 :=
      dev_at_C G₀.rot.rot.vecs.1 G₀.rot.rot.vecs.2.1 G₀.rot.rot.vecs.2.2 d2.ne' d3.ne'
    rw [TFace.dev_rot', TFace.dev_rot', TFace.pts_rot_rot] at e1
    rw [e1]; simp [TFace.vecs, TFace.labs_rot, rot3]
  have vC : R.vec G₀.labs.2.2 = G₀.dev G₀.pts.2.2 := by
    unfold TFace.dev; exact (dev_at_C _ _ _ c2.ne' c3.ne').symm
  rcases sideR_trichotomy c1 c2 c3 w with h0 | h0 | h0 | hs | hs | hs
  · exact walk_end G₀ w hw hyx hq _ _ vA h0
  · exact walk_end G₀ w hw hyx hq _ _ vB h0
  · exact walk_end G₀ w hw hyx hq _ _ vC h0
  · exact walk_in G₀ w hw hyx hq hX _ G₀ hG hs le_rfl
  · exact walk_in G₀ w hw hyx hq hX _ G₀.rot (fun W => TFace.dev_rot' _ _) (by rw [TFace.pts_rot]; exact hs) le_rfl
  · exact walk_in G₀ w hw hyx hq hX _ G₀.rot.rot (fun W => by rw [TFace.dev_rot', TFace.dev_rot'])
      (by rw [TFace.pts_rot_rot]; exact hs) le_rfl

end Walk

/-- A vertex `y ≠ x` in the plane of a face `G₀` at `x` is the real development of a real point. -/
theorem exists_real_dev (G₀ : TFace R) {y : Fin N.V} (hyx : y ≠ G₀.labs.1)
    (h : det4 G₀.vecs.1 G₀.vecs.2.1 G₀.vecs.2.2 (R.vec y) = 0) : ∃ w, Dt G₀ w = R.vec y := by
  set ℓ := G₀.vecs.1
  have hqpos : 0 < -mink (R.vec G₀.labs.1) (R.vec y) := neg_mink_pos R hyx.symm
  set q := -mink (R.vec G₀.labs.1) (R.vec y)
  have hl : mink ℓ ℓ = 0 := R.null _
  have hmm : mink (q⁻¹ • R.vec y) (q⁻¹ • R.vec y) = 0 := by
    simp only [mink, Pi.smul_apply, smul_eq_mul] at ⊢
    have := R.null y; simp only [mink] at this; linear_combination q⁻¹ ^ 2 * this
  have hlm : mink ℓ (q⁻¹ • R.vec y) = -1 := by
    have e : mink ℓ (q⁻¹ • R.vec y) = q⁻¹ * mink ℓ (R.vec y) := by
      simp only [mink, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; change q⁻¹ * mink (R.vec G₀.labs.1) (R.vec y) = -1
    have : mink (R.vec G₀.labs.1) (R.vec y) = -q := by simp [q]
    rw [this]; field_simp
  obtain ⟨e₁, e₂, hF⟩ := exists_frame hl hmm hlm
  have hy : 0 < ht ℓ (R.vec y) := by simp only [ht]; rw [mink_comm]; exact hqpos
  exact exists_real_point hF G₀.faceData (R.null y) hy h

/-- **The interior lemma.** A vertex `y` with `-⟨x, y⟩ < 1` lies strictly inside every face plane of `T` at `x`. -/
theorem inside (hP : PolyhedronFaces R.T R.vec) (G₀ : TFace R) {y : Fin N.V} (hyx : y ≠ G₀.labs.1)
    (hq : -mink (R.vec G₀.labs.1) (R.vec y) < 1) :
    0 < det4 G₀.vecs.1 G₀.vecs.2.1 G₀.vecs.2.2 (R.vec y) := by
  rcases (G₀.support hP y).lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨w, hw⟩ := exists_real_dev G₀ hyx h.symm
  exact walk_contra G₀ w hw hyx hq (crossFlat_of_poly hP G₀ w hw)

end IdealPrime
