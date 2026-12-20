import FixedSep.CornerRow
import FixedSep.VertexCount
import FixedSep.TubeNet

/-!
# E1c, packet 2: the cone on the net

About a vertex `o` of degree `d`, the labels `coneLab N o P` of the points `P = (k, a, b)` of the lattice cone `C_d`
(`ConeLab`, `CornerRow`) carry `C_d` to the net as far as the cone hypotheses at `M` reach: `hcone`, no other cone
point within flat distance `M` of `o`; `hret`, no label `a ≥ 1` of norm below `M` returns to `o`. A point is the apex
(`P.2 = (0, 0)`) or has `a ≥ 1`; its level is `a + b`.

* `exists_faceVertex_lv`, `exists_face_starFace`, `exists_starFace_of_faceVertex`, `vertex_star_sum`,
  `angleExcess_eq_star`, `angleExcess_six`: the faces of `N` at any vertex `v` are its `deg v` star faces, so the angle
  excess at `v` is the angle sum of the star faces at `v` minus `2π`;
* `rowAngle_map`, `rowAngle_congr`: the angles of a relabelled face, and of two rows agreeing on its corners;
* `exists_coneLab_of_edist`, `edist_coneLab`, `level_le_coneR`: every vertex within flat distance `r` of `o`,
  `r + 1 + √3/3 ≤ M`, is a label, at flat distance `coneR P = ‖a + b ω‖`; the level is at most `2 coneR P/√3`;
* `starFace_eq_coneFace`, `angleExcess_coneLab`, `angleExcess_apex`, `exists_coneFace_of_faceVertex`: the star at a
  label is `C_d`'s six faces at `P`, the star at `o` its `d` apex faces;
* `exists_path_apex`: from `P` to `o`, distinct labels of decreasing level, consecutive ones corners of a common face
  (the hypotheses of `dualLe_path`);
* `eq_mod_deg`, `eq_of_coneLab_eq`, `coneRow`, `coneRow_coneLab`: a corner row carried to the net;
* `coneNbr_valid`, `coneFace_corner`, `angleExcess_core`, `angleExcess_core_of_edist`, `sin_angle_core`,
  `sin_angle_core_of_edist`, `gap_core`: a row agreeing with a corner row on the labels of level below `L` is flat at
  every label of level below `L − 1`, the apex included, and keeps the corner row's sine margin and opposite-angle gap
  on the faces there;
* `angleExcess_core_of_flatSep`, `sin_angle_core_of_flatSep`: the same by distance at a cone point of a prime 6-net
  whose cone points are `s` apart, the cone hypotheses at `M = L` from `cone_hyps_of_flatSep` (NetDiscs) and
  `devQuad_ne_of_injOn` (ConeChart).
-/

set_option autoImplicit false

namespace FixedSep.ConeNet

noncomputable section

open FixedSep Net Complex Fin.NatCast Seam LatChart LatDev ConeChart ConeLab CornerRow VertexCount TubeNet NetDiscs
open scoped Real

variable {N : Net}

/-! ## The star of a vertex -/

/-- `v` and its link vertex `lv v k` are corners of a common face. -/
theorem exists_faceVertex_lv (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true) (k : ℕ) :
    ∃ f ∈ N.faces, ∃ a b : Fin 3, N.faceVertex f a = v ∧ N.faceVertex f b = N.lv v k := by
  rcases (mem_linkArcs_iff hN).1 (lv_arc hN hL k) with h | h | h
  · exact ⟨_, h, 0, 1, rfl, rfl⟩
  · exact ⟨_, h, 1, 2, rfl, rfl⟩
  · exact ⟨_, h, 2, 0, rfl, rfl⟩

/-- The star face `starFace v k` is a face of `N` up to rotation. -/
theorem exists_face_starFace (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true) (k : ℕ) :
    ∃ g ∈ N.faces, ∃ r : Fin 3, ∀ i, N.faceVertex g (i + r) = corner (N.starFace v k) i := by
  rcases (mem_linkArcs_iff hN).1 (lv_arc hN hL k) with h | h | h
  · exact ⟨_, h, 0, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨_, h, 1, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨_, h, 2, fun i => by fin_cases i <;> rfl⟩

/-- Every face of `N` at `v`, rotated to put `v` first, is a star face of `v`. -/
theorem exists_starFace_of_faceVertex (h : N.IsTriSurface) {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces)
    {a : Fin 3} {v : Fin N.V} (ha : N.faceVertex g a = v) :
    ∃ m < N.deg v, ∀ i, N.faceVertex g (i + a) = corner (N.starFace v m) i := by
  have harc := arc_of_faceVertex h.1 hg a
  rw [ha] at harc
  obtain ⟨m, hm, hm1, hm2⟩ := exists_lv_of_mem h.1 (h.2.1 v) harc
  refine ⟨m, hm, fun i => ?_⟩
  fin_cases i
  · show N.faceVertex g (0 + a) = v
    rw [zero_add, ha]
  · show N.faceVertex g (1 + a) = N.lv v m
    rw [add_comm, hm1]
  · show N.faceVertex g (2 + a) = N.lv v (m + 1)
    rw [add_comm, hm2]

/-- **The star of a vertex**: a sum over the faces of `N` at `v` is a sum over the `deg v` star faces of `v`. -/
theorem vertex_star_sum (h : N.IsTriSurface) (v : Fin N.V) (G : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ)
    (G' : ℕ → ℝ)
    (hG : ∀ k < N.deg v, ∀ g ∈ N.faces, ∀ r : Fin 3,
      (∀ i, N.faceVertex g (i + r) = corner (N.starFace v k) i) → G g r = G' k) :
    (N.faces.map fun g => ∑ j, if N.faceVertex g j = v then G g j else 0).sum =
      ∑ k ∈ Finset.range (N.deg v), G' k := by
  classical
  have hN := h.1
  have hL := h.2.1 v
  choose gk hgk rk hrk using fun k : ℕ => exists_face_starFace hN hL k
  have hpos : ∀ k, N.faceVertex (gk k) (rk k) = v := fun k => by
    have e := hrk k 0
    rw [zero_add] at e
    exact e
  have hnext : ∀ k, N.faceVertex (gk k) (1 + rk k) = N.lv v k := fun k => hrk k 1
  have hinj : Set.InjOn gk (Finset.range (N.deg v)) := by
    intro k hk k' hk' e
    have hp : rk k = rk k' := faceVertex_inj hN (hgk k') (by rw [← e, hpos k, ← hpos k', e])
    have h1 : N.lv v k = N.lv v k' := by rw [← hnext k, ← hnext k', e, hp]
    exact lv_inj hN hL (Finset.mem_range.1 (Finset.mem_coe.1 hk)) (Finset.mem_range.1 (Finset.mem_coe.1 hk')) h1
  have hcover : ∀ g ∈ N.faces, ∀ a : Fin 3, N.faceVertex g a = v → ∃ k < N.deg v, g = gk k := by
    intro g hg a ha
    obtain ⟨m, hm, hfm⟩ := exists_starFace_of_faceVertex h hg ha
    refine ⟨m, hm, eq_of_faceVertex hN hg (hgk m) (i := 1 + a) (i' := 1 + rk m) ?_ ?_⟩
    · rw [hfm 1, hrk m 1]
    · have h2 : ∀ x : Fin 3, 1 + x + 1 = 2 + x := by decide
      rw [h2 a, h2 (rk m), hfm 2, hrk m 2]
  rw [← List.sum_toFinset _ (faces_nodup hN)]
  rw [← Finset.sum_subset (s₁ := (Finset.range (N.deg v)).image gk) (fun g hg => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hg
      exact List.mem_toFinset.2 (hgk k)) (fun g hg hng => by
      refine Finset.sum_eq_zero fun j _ => if_neg fun e => hng ?_
      obtain ⟨k, hk, rfl⟩ := hcover g (List.mem_toFinset.1 hg) j e
      exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hk))]
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [sum_ite_faceVertex hN (hgk k) (hpos k)]
  exact hG k (Finset.mem_range.1 hk) (gk k) (hgk k) (rk k) (hrk k)

/-- The angle excess at `v` is the angle sum of its `deg v` star faces at `v`, minus `2π`. -/
theorem angleExcess_eq_star (h : N.IsTriSurface) (q : Fin N.V → ℝ) (v : Fin N.V) :
    N.angleExcess q v = ∑ k ∈ Finset.range (N.deg v), rowAngle q (N.starFace v k) 0 - 2 * π := by
  have hs := vertex_star_sum h v (N.angle q) (fun k => rowAngle q (N.starFace v k) 0) fun k _ g _ r hr => by
    have e := rowAngle_rot (g := g) (F := N.starFace v k) (φ := id) (r := r) hr q 0
    rw [zero_add] at e
    exact e
  rw [Net.angleExcess, hs]

/-- At a vertex of degree six the star may be read from any `k₀`. -/
theorem angleExcess_six (h : N.IsTriSurface) (q : Fin N.V → ℝ) {x : Fin N.V} (h6 : N.deg x = 6) (k₀ : ℕ) :
    N.angleExcess q x = ∑ n : Fin 6, rowAngle q (N.starFace x (k₀ + n)) 0 - 2 * π := by
  have hp : ∀ m, N.starFace x m = N.starFace x (m % 6) := fun m => by
    rw [← h6]
    exact starFace_mod h.1 (h.2.1 x) m
  have e1 : ∑ k ∈ Finset.range 6, rowAngle q (N.starFace x k) 0 = ∑ m : Fin 6, rowAngle q (N.starFace x m) 0 :=
    (Fin.sum_univ_eq_sum_range (fun k => rowAngle q (N.starFace x k) 0) 6).symm
  have e2 : ∑ m : Fin 6, rowAngle q (N.starFace x m) 0 = ∑ n : Fin 6, rowAngle q (N.starFace x (k₀ + n)) 0 := by
    refine (Fintype.sum_equiv (Equiv.addLeft (k₀ : Fin 6)) _ _ fun n => ?_).symm
    have e : (k₀ + n) % 6 = (((k₀ : Fin 6) + n : Fin 6) : ℕ) % 6 := by
      rw [Fin.val_add, Fin.val_natCast]
      omega
    show rowAngle q (N.starFace x (k₀ + n)) 0 = rowAngle q (N.starFace x ((k₀ : Fin 6) + n : Fin 6)) 0
    rw [hp (k₀ + n), hp (((k₀ : Fin 6) + n : Fin 6) : ℕ), e]
  rw [angleExcess_eq_star h, h6, e1, e2]

/-! ## Angles of relabelled faces -/

theorem rowAngle_map {ι κ : Type*} (q : κ → ℝ) (φ : ι → κ) (F : ι × ι × ι) (j : Fin 3) :
    rowAngle q (φ F.1, φ F.2.1, φ F.2.2) j = rowAngle (q ∘ φ) F j := by
  have e := rowAngle_rot (g := (φ F.1, φ F.2.1, φ F.2.2)) (F := F) (φ := φ) (r := 0)
    (fun i => by fin_cases i <;> rfl) q j
  rwa [add_zero] at e

theorem rowAngle_congr {ι : Type*} {q q' : ι → ℝ} {F : ι × ι × ι} (h : ∀ i, q (corner F i) = q' (corner F i))
    (j : Fin 3) : rowAngle q F j = rowAngle q' F j := by
  unfold rowAngle
  rw [h, h, h]

/-- **The star at the apex**: the angle excess of `Q` at `o` is the angle sum of `C_d`'s `d` apex faces for the row
`Q ∘ coneLab`, minus `2π`. -/
theorem angleExcess_apex (h : N.IsTriSurface) (o : Fin N.V) (Q : Fin N.V → ℝ) :
    N.angleExcess Q o =
      ∑ k ∈ Finset.range (N.deg o), rowAngle (Q ∘ coneLab N o) (coneApexFace k) 0 - 2 * π := by
  rw [angleExcess_eq_star h]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : N.starFace o k = (coneLab N o (coneApexFace k).1, coneLab N o (coneApexFace k).2.1,
      coneLab N o (coneApexFace k).2.2) := by
    simp only [Net.starFace, coneApexFace, coneApex, coneLab_apex, coneLab_one_zero]
  rw [hs, rowAngle_map]

/-- The level `a + b` is at most `2/√3` times the flat distance `‖a + b ω‖`. -/
theorem level_le_coneR (P : ConeLabel) : ((P.2.1 + P.2.2 : ℕ) : ℝ) * √3 ≤ 2 * coneR P := by
  have h1 := norm_latPt_sq (P.2.1 : ℤ) (P.2.2 : ℤ)
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hc : 0 ≤ coneR P := norm_nonneg _
  unfold coneR at hc ⊢
  push_cast at h1 ⊢
  by_contra hcon
  have hlt := mul_self_lt_mul_self (by linarith) (not_le.1 hcon)
  have e : ((P.2.1 + P.2.2 : ℝ) * √3) * ((P.2.1 + P.2.2 : ℝ) * √3) = 3 * ((P.2.1 : ℝ) + P.2.2) ^ 2 := by
    rw [show ((P.2.1 + P.2.2 : ℝ) * √3) * ((P.2.1 + P.2.2 : ℝ) * √3) =
      ((P.2.1 : ℝ) + P.2.2) ^ 2 * (√3 * √3) by ring, h3]
    ring
  nlinarith [sq_nonneg ((P.2.1 : ℝ) - P.2.2)]

/-! ## The cone on the net -/

section Cone

variable {o : Fin N.V} {M : ℝ}

/-- **Labels cover the cone disc**: a vertex `x` at flat distance below `r` from `o`, `r + 1 + √3/3 ≤ M`, is the
label of the apex or of some `P = (k, a, b)`, `k < d`, `a ≥ 1`, at flat distance `coneR P = ‖a + b ω‖` from `o`. -/
theorem exists_coneLab_of_edist (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o) {r : ℝ} (hr : r + 1 + √3 / 3 ≤ M)
    {x : Fin N.V} (hx : edist (N.vtxPt h.1 o) (N.vtxPt h.1 x) < ENNReal.ofReal r) :
    ∃ P : ConeLabel, P.1 < N.deg o ∧ (P.2 = (0, 0) ∨ 1 ≤ P.2.1) ∧ coneLab N o P = x ∧
      edist (N.vtxPt h.1 o) (N.vtxPt h.1 x) = ENNReal.ofReal (coneR P) := by
  have hd := deg_pos h.1 (h.2.1 o)
  obtain ⟨ζ, hζx, hζd⟩ := exists_coneChart_eq h hcone hret hr hx
  have hfin : edist (N.vtxPt h.1 o) (N.vtxPt h.1 x) ≠ ⊤ := ne_top_of_lt hx
  have hxr : (edist (N.vtxPt h.1 o) (N.vtxPt h.1 x)).toReal < r := ENNReal.toReal_lt_of_lt_ofReal hx
  obtain ⟨k, hk, hζ⟩ := exists_chartSector (h.2.2 o) ζ
  obtain ⟨hA, hB, hn⟩ := conePos_sec0 (h.2.2 o) hζ
  obtain ⟨F, hF, hin, hc⟩ := exists_face_nonneg hA hB
  have hreg : conePos N o k ζ ∈ latReg (upFaces M) :=
    ⟨F, ⟨hF, fun i => (hc i).2.1, _, hin, by rw [hn, hζd]; linarith [Real.sqrt_nonneg 3]⟩, hin⟩
  rw [coneChart_eq_sector' h hζ] at hζx
  obtain ⟨c, -, hcx, hcz⟩ :=
    exists_corner_of_latChart_eq_vtxPt h.1 (isLatChart_up h hcone hret k) hreg hζx
  have hc1 : 0 ≤ c.1 := by
    have e := crdA_latZ c
    rw [hcz] at e
    rw [e] at hA
    exact_mod_cast hA
  have hc2 : 0 ≤ c.2 := by
    have e := crdB_latZ c
    rw [hcz] at e
    rw [e] at hB
    exact_mod_cast hB
  have hed : edist (N.vtxPt h.1 o) (N.vtxPt h.1 x) = ENNReal.ofReal ‖latZ c‖ := by
    rw [hcz, hn, hζd, ENNReal.ofReal_toReal hfin]
  obtain ⟨m, n, rfl⟩ : ∃ m n : ℕ, c = secPt 0 m n := ⟨_, _, eq_secPt_zero hc1 hc2⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn0
    · have e0 : secPt 0 0 0 = 0 := by
        rw [(secPt_vals 0 0).1]
        simp
      refine ⟨coneApex, hd, Or.inl rfl, ?_, ?_⟩
      · rw [← hcx, e0, devLabel_zero]
        exact coneLab_apex 0
      · rw [hed]
        congr 1
    · have e : secPt 0 0 n = secPt 1 n 0 := by
        rw [(secPt_vals 0 n).1, (secPt_vals n 0).2.1]
        simp
      have e2 : devLabel N o k (secPt 1 n 0) = devQuad N o (k + 1) n 0 := devLabel_secPt_pos 1 hn0 0
      refine ⟨((k + 1) % N.deg o, n, 0), Nat.mod_lt _ hd, Or.inr hn0, ?_, ?_⟩
      · show devQuad N o ((k + 1) % N.deg o) n 0 = x
        rw [devQuad_mod h.1 (h.2.1 o), ← hcx, e, e2]
      · rw [hed, e]
        congr 1
        exact norm_latZ_secPt 1 n 0
  · have e2 : devLabel N o k (secPt 0 m n) = devQuad N o k m n := devLabel_secPt_pos 0 hm n
    refine ⟨(k, m, n), hk, Or.inr hm, ?_, ?_⟩
    · show devQuad N o k m n = x
      rw [← hcx, e2]
    · rw [hed]
      congr 1
      exact norm_latZ_secPt 0 m n

/-- **The distance of a label**: `coneLab P`, `a ≥ 1`, lies at flat distance `coneR P = ‖a + b ω‖` from `o`, once
`coneR P + 1 + √3/3 < M`. -/
theorem edist_coneLab (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hemb : Set.InjOn (coneChart N h.1 o) (Metric.ball 0 (M ^ N.coneExp o))) {P : ConeLabel} (ha : 1 ≤ P.2.1)
    (hP : coneR P + 1 + √3 / 3 < M) :
    edist (N.vtxPt h.1 o) (N.vtxPt h.1 (coneLab N o P)) = ENNReal.ofReal (coneR P) := by
  obtain ⟨ζ, hζn, hζ⟩ := coneChart_vtx (o := o) h P.1 P.2.1 P.2.2 ha
  have e : ‖ζ‖ ^ ((N.deg o : ℝ) / 6) = coneR P := by
    unfold coneR
    rw [hζn, ← Real.rpow_mul (norm_nonneg _), coneExp_mul_deg h o, Real.rpow_one]
  have he := edist_vtxPt_coneChart h hcone hemb (ζ := ζ) (by rw [e]; exact hP)
  rw [hζ, e] at he
  exact he

/-- The star faces of a degree-six label whose link, read from `k₀`, is the labels of `P`'s neighbours. -/
theorem starFace_eq_coneFace (h : N.IsTriSurface) {P : ConeLabel} (h6 : N.deg (coneLab N o P) = 6) {k₀ : ℕ}
    (hk : ∀ n : Fin 6, N.lv (coneLab N o P) (k₀ + n) = coneLab N o (coneNbr (N.deg o) n P)) (n : Fin 6) :
    N.starFace (coneLab N o P) (k₀ + n) = (coneLab N o (coneFace (N.deg o) P n).1,
      coneLab N o (coneFace (N.deg o) P n).2.1, coneLab N o (coneFace (N.deg o) P n).2.2) := by
  have hn : ((n + 1 : Fin 6) : ℕ) = ((n : ℕ) + 1) % 6 := by fin_cases n <;> rfl
  have e1 : N.lv (coneLab N o P) (k₀ + n + 1) = N.lv (coneLab N o P) (k₀ + ((n + 1 : Fin 6) : ℕ)) := by
    rw [lv_eq_lv_iff h.1 (h.2.1 _), h6, hn]
    omega
  simp only [Net.starFace, coneFace, e1, hk]

/-- **The star at a label**: at `coneLab P`, `P` off the apex with `a + b + 1 < M`, the angle excess of `Q` is the
angle sum of `C_d`'s six faces at `P` for the row `Q ∘ coneLab`, minus `2π`. -/
theorem angleExcess_coneLab (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o) {P : ConeLabel} (ha : 1 ≤ P.2.1)
    (hM : ((P.2.1 + P.2.2 : ℕ) : ℝ) + 1 < M) (Q : Fin N.V → ℝ) :
    N.angleExcess Q (coneLab N o P) =
      ∑ j : Fin 6, rowAngle (Q ∘ coneLab N o) (coneFace (N.deg o) P j) 0 - 2 * π := by
  obtain ⟨h6, k₀, hk⟩ := exists_lv_coneNbr h hcone hret ha hM
  rw [angleExcess_six h Q h6 k₀]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [starFace_eq_coneFace h h6 hk n, rowAngle_map]

/-- Every face of `N` at `coneLab P`, `P` off the apex, rotated to put `coneLab P` first, is the image of one of
`C_d`'s six faces at `P`. -/
theorem exists_coneFace_of_faceVertex (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o) {P : ConeLabel} (ha : 1 ≤ P.2.1)
    (hM : ((P.2.1 + P.2.2 : ℕ) : ℝ) + 1 < M) {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) {a : Fin 3}
    (hga : N.faceVertex g a = coneLab N o P) :
    ∃ j : Fin 6, ∀ i, N.faceVertex g (i + a) = coneLab N o (corner (coneFace (N.deg o) P j) i) := by
  obtain ⟨h6, k₀, hk⟩ := exists_lv_coneNbr h hcone hret ha hM
  obtain ⟨m, -, hm⟩ := exists_starFace_of_faceVertex h hg hga
  obtain ⟨n, hn⟩ : ∃ n : Fin 6, (n : ℕ) = (m + 6 - k₀ % 6) % 6 := ⟨_, Fin.val_natCast _ _⟩
  have e : N.starFace (coneLab N o P) m = N.starFace (coneLab N o P) (k₀ + n) := by
    rw [starFace_mod h.1 (h.2.1 _) m, starFace_mod h.1 (h.2.1 _) (k₀ + n), h6]
    congr 1
    omega
  refine ⟨n, fun i => ?_⟩
  rw [hm i, e, starFace_eq_coneFace h h6 hk n]
  fin_cases i <;> rfl

/-! ## Paths to the apex -/

/-- **A path to the apex**: from `P = (k, a, b)`, `a ≥ 1`, of level `n = a + b`, `2n < M`, the labels of
`(k, a, b − i)`, `i ≤ b`, then of `(k, a + b − i, 0)` reach `o` at `i = n`; the `i`-th has level `n − i`, the `n + 1`
of them are distinct, and consecutive ones are corners of a common face of `N`. -/
theorem exists_path_apex (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o) {P : ConeLabel} (ha : 1 ≤ P.2.1)
    (hM : 2 * ((P.2.1 + P.2.2 : ℕ) : ℝ) < M) :
    ∃ w : ℕ → Fin N.V, w 0 = coneLab N o P ∧ w (P.2.1 + P.2.2) = o ∧
      (∀ i ≤ P.2.1 + P.2.2, ∃ P' : ConeLabel, (P'.2 = (0, 0) ∨ 1 ≤ P'.2.1) ∧
        P'.2.1 + P'.2.2 + i = P.2.1 + P.2.2 ∧ coneLab N o P' = w i) ∧
      (∀ i < P.2.1 + P.2.2 + 1, ∀ j < P.2.1 + P.2.2 + 1, w i = w j → i = j) ∧
      ∀ i, i + 1 < P.2.1 + P.2.2 + 1 → ∃ f ∈ N.faces, ∃ a b : Fin 3,
        N.faceVertex f a = w i ∧ N.faceVertex f b = w (i + 1) := by
  obtain ⟨k, a, b⟩ := P
  dsimp only at ha hM ⊢
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ → ConeLabel, ∀ i, γ i = if i ≤ b then (k, a, b - i) else (k, a + b - i, 0) :=
    ⟨_, fun _ => rfl⟩
  have hM2 : ((2 * (a + b) : ℕ) : ℝ) < M := by push_cast; push_cast at hM; linarith
  have hlt : ∀ n : ℕ, n ≤ 2 * (a + b) → (n : ℝ) < M := fun n hn =>
    lt_of_le_of_lt (Nat.cast_le.2 hn) hM2
  have hγ1 : ∀ i < a + b, 1 ≤ (γ i).2.1 := fun i hi => by
    rw [hγ i]
    split_ifs <;> simp <;> omega
  have hγl : ∀ i ≤ a + b, (γ i).2.1 + (γ i).2.2 + i = a + b := fun i hi => by
    rw [hγ i]
    split_ifs <;> simp <;> omega
  have hγ0 : γ 0 = (k, a, b) := by rw [hγ 0, if_pos (Nat.zero_le b), Nat.sub_zero]
  have hγn : γ (a + b) = (k, 0, 0) := by rw [hγ (a + b), if_neg (by omega), Nat.sub_self]
  have h5 : ∀ c : ℕ, 1 ≤ c → coneNbr (N.deg o) 5 (k, a, c) = (k, a, c - 1) := fun c hc => by
    simp [coneNbr, hc]
  have h4 : ∀ c : ℕ, 2 ≤ c → coneNbr (N.deg o) 4 (k, c, 0) = (k, c - 1, 0) := fun c hc => by
    simp [coneNbr, hc]
  have h41 : coneNbr (N.deg o) 4 (k, 1, 0) = (k + 1, 0, 0) := by simp [coneNbr]
  have hstep : ∀ i < a + b, ∃ j : Fin 6,
      coneLab N o (γ (i + 1)) = coneLab N o (coneNbr (N.deg o) j (γ i)) := by
    intro i hi
    by_cases hib : i < b
    · refine ⟨5, ?_⟩
      rw [hγ i, if_pos (by omega), hγ (i + 1), if_pos (by omega), h5 _ (by omega), Nat.sub_sub]
    · refine ⟨4, ?_⟩
      have e1 : γ i = (k, a + b - i, 0) := by
        rw [hγ i]
        split_ifs with h'
        · have : i = b := by omega
          subst this
          simp
        · rfl
      rw [e1, hγ (i + 1), if_neg (by omega)]
      rcases Nat.lt_or_ge 1 (a + b - i) with hc | hc
      · rw [h4 _ (by omega), Nat.sub_sub]
      · rw [show a + b - i = 1 by omega, show a + b - (i + 1) = 0 by omega, h41, coneLab_apex, coneLab_apex]
  have hadj : ∀ i < a + b, ∃ f ∈ N.faces, ∃ a' b' : Fin 3,
      N.faceVertex f a' = coneLab N o (γ i) ∧ N.faceVertex f b' = coneLab N o (γ (i + 1)) := by
    intro i hi
    obtain ⟨j, hj⟩ := hstep i hi
    have hl := hγl i hi.le
    have hMi : (((γ i).2.1 + (γ i).2.2 : ℕ) : ℝ) + 1 < M := by
      have := hlt ((γ i).2.1 + (γ i).2.2 + 1) (by omega)
      push_cast at this ⊢
      linarith
    obtain ⟨-, k₀, hk⟩ := exists_lv_coneNbr h hcone hret (hγ1 i hi) hMi
    obtain ⟨f, hf, a', b', h1, h2⟩ := exists_faceVertex_lv h.1 (h.2.1 (coneLab N o (γ i))) (k₀ + j)
    exact ⟨f, hf, a', b', h1, by rw [h2, hk j, hj]⟩
  have hne : ∀ i < a + b, coneLab N o (γ i) ≠ o := fun i hi => by
    have hl := hγl i hi.le
    have hn := norm_latPt_le_add (γ i).2.1 (γ i).2.2
    have := hlt ((γ i).2.1 + (γ i).2.2) (by omega)
    push_cast at this
    exact hret (γ i).1 _ _ (hγ1 i hi) (by linarith)
  have hinj : ∀ i < a + b + 1, ∀ j < a + b + 1, coneLab N o (γ i) = coneLab N o (γ j) → i = j := by
    intro i hi j hj e
    rcases Nat.lt_or_ge i (a + b) with hi' | hi' <;> rcases Nat.lt_or_ge j (a + b) with hj' | hj'
    · have hli := hγl i hi'.le
      have hlj := hγl j hj'.le
      obtain ⟨-, h2⟩ := coneLab_inj h hcone hret (hγ1 i hi') (hγ1 j hj') (hlt _ (by omega)) e
      have : (γ i).2.1 + (γ i).2.2 = (γ j).2.1 + (γ j).2.2 := by rw [h2]
      omega
    · exfalso
      rw [show j = a + b by omega, hγn, coneLab_apex] at e
      exact hne i hi' e
    · exfalso
      rw [show i = a + b by omega, hγn, coneLab_apex] at e
      exact hne j hj' e.symm
    · omega
  refine ⟨fun i => coneLab N o (γ i), by show coneLab N o (γ 0) = _; rw [hγ0],
    by show coneLab N o (γ (a + b)) = o; rw [hγn, coneLab_apex], fun i hi => ?_, hinj,
    fun i hi => hadj i (by omega)⟩
  refine ⟨γ i, ?_, hγl i hi, rfl⟩
  rcases Nat.lt_or_ge i (a + b) with hi' | hi'
  · exact Or.inr (hγ1 i hi')
  · rw [show i = a + b by omega, hγn]
    exact Or.inl rfl

/-! ## A corner row on the net -/

/-- A corner row is periodic in the sheet. -/
theorem eq_mod_deg {d : ℕ} {q : ConeLabel → ℝ} (hq : IsCornerRow d q) (P : ConeLabel) :
    q P = q (P.1 % d, P.2) := by
  obtain ⟨k, a, b⟩ := P
  have e : ∀ n r : ℕ, q (r + d * n, a, b) = q (r, a, b) := by
    intro n r
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, ← add_assoc, hq.periodic, ih]
  show q (k, a, b) = q (k % d, a, b)
  conv_lhs => rw [← Nat.mod_add_div k d]
  exact e _ _

/-- A corner row takes one value at two points of the cone with one label, their levels summing below `M`. -/
theorem eq_of_coneLab_eq (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o) {q : ConeLabel → ℝ}
    (hq : IsCornerRow (N.deg o) q) {P P' : ConeLabel} (hP : P.2 = (0, 0) ∨ 1 ≤ P.2.1)
    (hP' : P'.2 = (0, 0) ∨ 1 ≤ P'.2.1) (hM : ((P.2.1 + P.2.2 + (P'.2.1 + P'.2.2) : ℕ) : ℝ) < M)
    (he : coneLab N o P = coneLab N o P') : q P = q P' := by
  have hapex : ∀ Q : ConeLabel, Q.2 = (0, 0) → coneLab N o Q = o ∧ q Q = q coneApex := by
    rintro ⟨k, a, b⟩ hQ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hQ
    exact ⟨coneLab_apex k, hq.apex_eq k⟩
  have hoff : ∀ Q : ConeLabel, 1 ≤ Q.2.1 → ((Q.2.1 + Q.2.2 : ℕ) : ℝ) < M → coneLab N o Q ≠ o := by
    intro Q hQ hQM
    have hn := norm_latPt_le_add Q.2.1 Q.2.2
    push_cast at hQM
    exact hret Q.1 Q.2.1 Q.2.2 hQ (by linarith)
  rcases hP with hP | hP <;> rcases hP' with hP' | hP'
  · rw [(hapex P hP).2, (hapex P' hP').2]
  · exfalso
    exact hoff P' hP' (lt_of_le_of_lt (Nat.cast_le.2 (by omega)) hM) (he.symm.trans (hapex P hP).1)
  · exfalso
    exact hoff P hP (lt_of_le_of_lt (Nat.cast_le.2 (by omega)) hM) (he.trans (hapex P' hP').1)
  · obtain ⟨h1, h2⟩ := coneLab_inj h hcone hret hP hP' hM he
    rw [eq_mod_deg hq P, eq_mod_deg hq P', h1, h2]

open Classical in
/-- The row `q` carried to the net: at `x`, `q` of a point of the cone of level below `L` (the apex, or `a ≥ 1`) whose
label is `x`, chosen; `0` at a vertex that is no such label. -/
def coneRow (N : Net) (o : Fin N.V) (q : ConeLabel → ℝ) (L : ℕ) (x : Fin N.V) : ℝ :=
  if hx : ∃ P : ConeLabel, (P.2 = (0, 0) ∨ 1 ≤ P.2.1) ∧ P.2.1 + P.2.2 < L ∧ coneLab N o P = x then
    q hx.choose else 0

/-- **The corner row on the net**: `coneRow` is `q` at the label of every point of level below `L`, `2L ≤ M`. -/
theorem coneRow_coneLab (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o) {q : ConeLabel → ℝ}
    (hq : IsCornerRow (N.deg o) q) {L : ℕ} (hLM : 2 * (L : ℝ) ≤ M) {P : ConeLabel}
    (hP : P.2 = (0, 0) ∨ 1 ≤ P.2.1) (hPL : P.2.1 + P.2.2 < L) :
    coneRow N o q L (coneLab N o P) = q P := by
  have hx : ∃ P' : ConeLabel, (P'.2 = (0, 0) ∨ 1 ≤ P'.2.1) ∧ P'.2.1 + P'.2.2 < L ∧
      coneLab N o P' = coneLab N o P := ⟨P, hP, hPL, rfl⟩
  rw [coneRow, dif_pos hx]
  obtain ⟨h1, h2, h3⟩ := hx.choose_spec
  refine eq_of_coneLab_eq h hcone hret hq h1 hP ?_ h3
  have : hx.choose.2.1 + hx.choose.2.2 + (P.2.1 + P.2.2) < 2 * L := by omega
  calc ((hx.choose.2.1 + hx.choose.2.2 + (P.2.1 + P.2.2) : ℕ) : ℝ) < ((2 * L : ℕ) : ℝ) := by
        exact_mod_cast this
    _ = 2 * (L : ℝ) := by push_cast; ring
    _ ≤ M := hLM

/-! ## The core -/

/-- A neighbour of a point off the apex is the apex or off it. -/
theorem coneNbr_valid (d : ℕ) (j : Fin 6) {P : ConeLabel} (ha : 1 ≤ P.2.1) :
    (coneNbr d j P).2 = (0, 0) ∨ 1 ≤ (coneNbr d j P).2.1 := by
  rcases Nat.eq_zero_or_pos (coneNbr d j P).2.1 with h0 | h0
  · exact Or.inl (Prod.ext h0 (coneNbr_apex ha h0).2.2)
  · exact Or.inr h0

/-- The corners of a face at a point off the apex are points of the cone, of level at most one more. -/
theorem coneFace_corner {d : ℕ} {P : ConeLabel} (ha : 1 ≤ P.2.1) (j : Fin 6) (i : Fin 3) :
    ((corner (coneFace d P j) i).2 = (0, 0) ∨ 1 ≤ (corner (coneFace d P j) i).2.1) ∧
      (corner (coneFace d P j) i).2.1 + (corner (coneFace d P j) i).2.2 ≤ P.2.1 + P.2.2 + 1 := by
  fin_cases i
  · exact ⟨Or.inr ha, by show P.2.1 + P.2.2 ≤ P.2.1 + P.2.2 + 1; omega⟩
  · exact ⟨coneNbr_valid d j ha, coneNbr_level_le d j P⟩
  · exact ⟨coneNbr_valid d (j + 1) ha, coneNbr_level_le d (j + 1) P⟩

/-- **The core is flat**: if `Q` agrees with a corner row `q` of `C_d` at the labels of the points of level below `L`,
`L ≤ M`, the angle excess of `Q` vanishes at the label of every point of level below `L − 1`, the apex included. -/
theorem angleExcess_core (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o) {q : ConeLabel → ℝ}
    (hq : IsCornerRow (N.deg o) q) {Q : Fin N.V → ℝ} {L : ℕ}
    (hQ : ∀ P : ConeLabel, (P.2 = (0, 0) ∨ 1 ≤ P.2.1) → P.2.1 + P.2.2 < L → Q (coneLab N o P) = q P)
    (hLM : (L : ℝ) ≤ M) {P : ConeLabel} (hP : P.2 = (0, 0) ∨ 1 ≤ P.2.1) (hPL : P.2.1 + P.2.2 + 1 < L) :
    N.angleExcess Q (coneLab N o P) = 0 := by
  rcases hP with hP | hP
  · have e : coneLab N o P = o := by
      obtain ⟨k, a, b⟩ := P
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hP
      exact coneLab_apex k
    have hL1 : 1 < L := by omega
    rw [e, angleExcess_apex h, sub_eq_zero, ← hq.flat_apex]
    refine Finset.sum_congr rfl fun k _ => rowAngle_congr (fun i => ?_) 0
    fin_cases i
    · exact hQ coneApex (Or.inl rfl) (by show 0 + 0 < L; omega)
    · exact hQ (k, 1, 0) (Or.inr le_rfl) (by show 1 + 0 < L; omega)
    · exact hQ (k + 1, 1, 0) (Or.inr le_rfl) (by show 1 + 0 < L; omega)
  · have hM : ((P.2.1 + P.2.2 : ℕ) : ℝ) + 1 < M := by
      have : ((P.2.1 + P.2.2 + 1 : ℕ) : ℝ) < L := by exact_mod_cast hPL
      push_cast at this ⊢
      linarith
    rw [angleExcess_coneLab h hcone hret hP hM, sub_eq_zero, ← hq.flat P hP]
    refine Finset.sum_congr rfl fun j _ => rowAngle_congr (fun i => ?_) 0
    obtain ⟨hv, hl⟩ := coneFace_corner (d := N.deg o) hP j i
    exact hQ _ hv (by omega)

/-- **The core is flat**, by distance: `Q` as in `angleExcess_core` is flat at every vertex within flat distance `r` of
`o`, once `r + 1 + √3/3 ≤ M` and `2r + √3 ≤ L √3`. -/
theorem angleExcess_core_of_edist (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o) {q : ConeLabel → ℝ}
    (hq : IsCornerRow (N.deg o) q) {Q : Fin N.V → ℝ} {L : ℕ}
    (hQ : ∀ P : ConeLabel, (P.2 = (0, 0) ∨ 1 ≤ P.2.1) → P.2.1 + P.2.2 < L → Q (coneLab N o P) = q P)
    (hLM : (L : ℝ) ≤ M) {r : ℝ} (hr : r + 1 + √3 / 3 ≤ M) (hrL : 2 * r + √3 ≤ L * √3) {x : Fin N.V}
    (hx : edist (N.vtxPt h.1 o) (N.vtxPt h.1 x) < ENNReal.ofReal r) :
    N.angleExcess Q x = 0 := by
  obtain ⟨P, -, hP, rfl, hd⟩ := exists_coneLab_of_edist h hcone hret hr hx
  refine angleExcess_core h hcone hret hq hQ hLM hP ?_
  have h1 := level_le_coneR P
  rw [hd] at hx
  have h2 : coneR P < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).1 hx
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h4 : ((P.2.1 + P.2.2 + 1 : ℕ) : ℝ) * √3 < (L : ℝ) * √3 := by
    push_cast at h1 ⊢
    linarith
  exact_mod_cast lt_of_mul_lt_mul_right h4 h3.le

/-- A face of `N` at the label of a point of level `ℓ`, `ℓ + 2 < L`, has a corner at a point off the apex of level
below `L − 1`. -/
theorem exists_corner_off_apex (h : N.IsTriSurface) {L : ℕ} {P : ConeLabel} (hP : P.2 = (0, 0) ∨ 1 ≤ P.2.1)
    (hPL : P.2.1 + P.2.2 + 2 < L) {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) {a : Fin 3}
    (hga : N.faceVertex g a = coneLab N o P) :
    ∃ P' : ConeLabel, ∃ a' : Fin 3, 1 ≤ P'.2.1 ∧ P'.2.1 + P'.2.2 + 1 < L ∧ N.faceVertex g a' = coneLab N o P' := by
  rcases hP with hP | hP
  · have e : coneLab N o P = o := by
      obtain ⟨k, a, b⟩ := P
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hP
      exact coneLab_apex k
    rw [e] at hga
    obtain ⟨m, -, hm⟩ := exists_starFace_of_faceVertex h hg hga
    refine ⟨(m, 1, 0), 1 + a, le_rfl, by show 1 + 0 + 1 < L; omega, ?_⟩
    rw [hm 1]
    exact (coneLab_one_zero m).symm
  · exact ⟨P, a, hP, by omega, hga⟩

/-- **The core keeps the corner's sine margin**: if every angle of the corner row has sine at least `τ`, so does
every angle of every face of `N` at the label of a point of level `ℓ`, `ℓ + 2 < L`, the apex included. -/
theorem sin_angle_core (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o) {q : ConeLabel → ℝ} {τ : ℝ}
    (hτ : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, τ ≤ Real.sin (labAngle q (coneFace (N.deg o) P j) i))
    {Q : Fin N.V → ℝ} {L : ℕ}
    (hQ : ∀ P : ConeLabel, (P.2 = (0, 0) ∨ 1 ≤ P.2.1) → P.2.1 + P.2.2 < L → Q (coneLab N o P) = q P)
    (hLM : (L : ℝ) ≤ M) {P : ConeLabel} (hP : P.2 = (0, 0) ∨ 1 ≤ P.2.1) (hPL : P.2.1 + P.2.2 + 2 < L)
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) {a : Fin 3} (hga : N.faceVertex g a = coneLab N o P)
    (i : Fin 3) : τ ≤ Real.sin (N.angle Q g i) := by
  obtain ⟨P', a', hP', hP'L, hga'⟩ := exists_corner_off_apex h hP hPL hg hga
  have hM : ((P'.2.1 + P'.2.2 : ℕ) : ℝ) + 1 < M := by
    have : ((P'.2.1 + P'.2.2 + 1 : ℕ) : ℝ) < L := by exact_mod_cast hP'L
    push_cast at this ⊢
    linarith
  obtain ⟨j, hj⟩ := exists_coneFace_of_faceVertex h hcone hret hP' hM hg hga'
  have e := rowAngle_rot (g := g) (F := coneFace (N.deg o) P' j) (φ := coneLab N o) (r := a') hj Q (i - a')
  rw [sub_add_cancel] at e
  have hc : rowAngle (Q ∘ coneLab N o) (coneFace (N.deg o) P' j) (i - a') =
      labAngle q (coneFace (N.deg o) P' j) (i - a') :=
    rowAngle_congr (fun i' => by
      obtain ⟨hv, hl⟩ := coneFace_corner (d := N.deg o) hP' j i'
      exact hQ _ hv (by omega)) _
  rw [Net.angle_eq_rowAngle, e, hc]
  exact hτ P' hP' j (i - a')

/-- **The core keeps the corner's sine margin**, by distance: every angle of every face of `N` at a vertex within flat
distance `r` of `o` has sine at least `τ`, once `r + 1 + √3/3 ≤ M` and `2r + 2√3 ≤ L √3`. -/
theorem sin_angle_core_of_edist (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o) {q : ConeLabel → ℝ} {τ : ℝ}
    (hτ : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, τ ≤ Real.sin (labAngle q (coneFace (N.deg o) P j) i))
    {Q : Fin N.V → ℝ} {L : ℕ}
    (hQ : ∀ P : ConeLabel, (P.2 = (0, 0) ∨ 1 ≤ P.2.1) → P.2.1 + P.2.2 < L → Q (coneLab N o P) = q P)
    (hLM : (L : ℝ) ≤ M) {r : ℝ} (hr : r + 1 + √3 / 3 ≤ M) (hrL : 2 * r + 2 * √3 ≤ L * √3) {x : Fin N.V}
    (hx : edist (N.vtxPt h.1 o) (N.vtxPt h.1 x) < ENNReal.ofReal r) {g : Fin N.V × Fin N.V × Fin N.V}
    (hg : g ∈ N.faces) {a : Fin 3} (hga : N.faceVertex g a = x) (i : Fin 3) :
    τ ≤ Real.sin (N.angle Q g i) := by
  obtain ⟨P, -, hP, rfl, hd⟩ := exists_coneLab_of_edist h hcone hret hr hx
  refine sin_angle_core h hcone hret hτ hQ hLM hP ?_ hg hga i
  have h1 := level_le_coneR P
  rw [hd] at hx
  have h2 : coneR P < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).1 hx
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h4 : ((P.2.1 + P.2.2 + 2 : ℕ) : ℝ) * √3 < (L : ℝ) * √3 := by
    push_cast at h1 ⊢
    linarith
  exact_mod_cast lt_of_mul_lt_mul_right h4 h3.le

/-- **The core keeps the corner's gap**: at the label `x` of a point `P` off the apex of level below `L − 1`, the two
angles opposite the edge from `x` to `lv x m`, in the star faces `m` and `m + 5`, sum to at most `π − g`. (An edge
at `o` is seen from its other end, a point of level one.) -/
theorem gap_core (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o) {q : ConeLabel → ℝ} {g : ℝ}
    (hg : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j : Fin 6,
      labAngle q (coneFace (N.deg o) P j) 2 + labAngle q (coneFace (N.deg o) P (j + 5)) 1 ≤ π - g)
    {Q : Fin N.V → ℝ} {L : ℕ}
    (hQ : ∀ P : ConeLabel, (P.2 = (0, 0) ∨ 1 ≤ P.2.1) → P.2.1 + P.2.2 < L → Q (coneLab N o P) = q P)
    (hLM : (L : ℝ) ≤ M) {P : ConeLabel} (hP : 1 ≤ P.2.1) (hPL : P.2.1 + P.2.2 + 1 < L) (m : ℕ) :
    rowAngle Q (N.starFace (coneLab N o P) m) 2 + rowAngle Q (N.starFace (coneLab N o P) (m + 5)) 1 ≤
      π - g := by
  have hM : ((P.2.1 + P.2.2 : ℕ) : ℝ) + 1 < M := by
    have : ((P.2.1 + P.2.2 + 1 : ℕ) : ℝ) < L := by exact_mod_cast hPL
    push_cast at this ⊢
    linarith
  obtain ⟨h6, k₀, hk⟩ := exists_lv_coneNbr h hcone hret hP hM
  obtain ⟨n, hn⟩ : ∃ n : Fin 6, (n : ℕ) = (m + 6 - k₀ % 6) % 6 := ⟨_, Fin.val_natCast _ _⟩
  have h5 : ((n + 5 : Fin 6) : ℕ) = ((n : ℕ) + 5) % 6 := by fin_cases n <;> rfl
  have hp : ∀ t, N.starFace (coneLab N o P) t = N.starFace (coneLab N o P) (t % 6) := fun t => by
    rw [← h6]
    exact starFace_mod h.1 (h.2.1 _) t
  have e1 : N.starFace (coneLab N o P) m = N.starFace (coneLab N o P) (k₀ + n) := by
    rw [hp m, hp (k₀ + n)]
    congr 1
    omega
  have e2 : N.starFace (coneLab N o P) (m + 5) = N.starFace (coneLab N o P) (k₀ + ((n + 5 : Fin 6) : ℕ)) := by
    rw [hp (m + 5), hp (k₀ + ((n + 5 : Fin 6) : ℕ)), h5]
    congr 1
    omega
  have hc : ∀ (j : Fin 6) (t : Fin 3), rowAngle (Q ∘ coneLab N o) (coneFace (N.deg o) P j) t =
      labAngle q (coneFace (N.deg o) P j) t := fun j t =>
    rowAngle_congr (fun i' => by
      obtain ⟨hv, hl⟩ := coneFace_corner (d := N.deg o) hP j i'
      exact hQ _ hv (by omega)) t
  rw [e1, e2, starFace_eq_coneFace h h6 hk n, starFace_eq_coneFace h h6 hk (n + 5), rowAngle_map, rowAngle_map,
    hc, hc]
  exact hg P hP n

end Cone

/-! ## Under flat separation -/

/-- **The core is flat**, under flat separation: at a cone point `o` of a prime 6-net whose cone points are `s` apart,
`Q` agreeing with a corner row `q` at the labels of level below `L` is flat at every vertex within flat distance `r` of
`o`, once `r + 1 + √3/3 ≤ L`, `2r + √3 ≤ L √3` and `2(2L/√3 + 2) ≤ s`. -/
theorem angleExcess_core_of_flatSep (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s) {o : Fin N.V}
    (ho : N.deg o ≠ 6) {q : ConeLabel → ℝ} (hq : IsCornerRow (N.deg o) q) {Q : Fin N.V → ℝ} {L : ℕ}
    (hQ : ∀ P : ConeLabel, (P.2 = (0, 0) ∨ 1 ≤ P.2.1) → P.2.1 + P.2.2 < L → Q (coneLab N o P) = q P)
    (hLs : 2 * (2 * (L : ℝ) / √3 + 2) ≤ s) {r : ℝ} (hr : r + 1 + √3 / 3 ≤ L) (hrL : 2 * r + √3 ≤ L * √3)
    {x : Fin N.V} (hx : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) < ENNReal.ofReal r) :
    N.angleExcess Q x = 0 := by
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨hcone, hemb⟩ := cone_hyps_of_flatSep hP hsep ho (Nat.cast_nonneg L) hLs
  exact angleExcess_core_of_edist h hcone (devQuad_ne_of_injOn h hemb) hq hQ le_rfl hr hrL hx

/-- **The core keeps the corner's sine margin**, under flat separation: as `angleExcess_core_of_flatSep`, every angle
of every face of `N` at a vertex within flat distance `r` of `o` has sine at least `τ`, once `r + 1 + √3/3 ≤ L`,
`2r + 2√3 ≤ L √3` and `2(2L/√3 + 2) ≤ s`. -/
theorem sin_angle_core_of_flatSep (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s) {o : Fin N.V}
    (ho : N.deg o ≠ 6) {q : ConeLabel → ℝ} {τ : ℝ}
    (hτ : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, τ ≤ Real.sin (labAngle q (coneFace (N.deg o) P j) i))
    {Q : Fin N.V → ℝ} {L : ℕ}
    (hQ : ∀ P : ConeLabel, (P.2 = (0, 0) ∨ 1 ≤ P.2.1) → P.2.1 + P.2.2 < L → Q (coneLab N o P) = q P)
    (hLs : 2 * (2 * (L : ℝ) / √3 + 2) ≤ s) {r : ℝ} (hr : r + 1 + √3 / 3 ≤ L) (hrL : 2 * r + 2 * √3 ≤ L * √3)
    {x : Fin N.V} (hx : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) < ENNReal.ofReal r)
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) {a : Fin 3} (hga : N.faceVertex g a = x) (i : Fin 3) :
    τ ≤ Real.sin (N.angle Q g i) := by
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨hcone, hemb⟩ := cone_hyps_of_flatSep hP hsep ho (Nat.cast_nonneg L) hLs
  exact sin_angle_core_of_edist h hcone (devQuad_ne_of_injOn h hemb) hτ hQ le_rfl hr hrL hx hg hga i

end

end FixedSep.ConeNet
