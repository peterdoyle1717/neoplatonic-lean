import IdealPrime.Informal.PartnerFan
import IdealPrime.Informal.Background
import IdealPrime.Informal.Polyhedron

/-!
# §6. Where the partner can sit

The fan at `x` of a closest pair `x y` (§3's polygon `∂Q_x` in the chart at `x` centred at `z = 0`, the foot of `y`)
read as the numbers of `PartnerFan` and the walk of `PartnerWalk`, and the conclusion of §6: the own mark is the
midpoint of a 2-side `[l, k]` at both ends, the kite `T`-faces `(x, l, k)`, `(y, k, l)`, `q ≥ 3/4`, and marks 2, 3, 4
retained at both ends (G1 spec `notes/g1-specs/2026-11-06-informal-partner.md`).

The general lemmas below marked `_i` are copies of lemmas of modules outside the allowlist (`SmallFaces`, `OwnFace`,
`Spokes`, `LongSide`) that are not steps of the library's §6 route; `closest_polygon_i` calls `cusp_from_H` with
`lemma_3_1` and keeps the containment of every vertex.
-/

namespace IdealPrime.Informal

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset ComplexConjugate
open scoped Real

noncomputable section

variable {N : Net}

/-! ## Copies: link positions, small faces, Farey coordinates -/

theorem iter_arc_i (hN : N.ClosedOriented) {v a c : Fin N.V} (h : (a, c) ∈ N.linkArcs v) (j : ℕ) :
    (N.linkIter v a j, N.linkIter v a (j + 1)) ∈ N.linkArcs v := by
  have hi := iterate_mem_starts hN (List.mem_map.2 ⟨(a, c), h, rfl⟩) j
  rw [← linkIter_eq_iterate] at hi
  obtain ⟨⟨s, t⟩, hst, hs⟩ := List.mem_map.1 hi
  simp only at hs
  rw [hs] at hst
  show (N.linkIter v a j, N.linkNext v (N.linkIter v a j)) ∈ N.linkArcs v
  rw [linkNext_eq_of_mem hN hst]; exact hst

theorem iter_six_i (hN : N.ClosedOriented) {v a c : Fin N.V} (hL : N.linkCycleB v = true)
    (h : (a, c) ∈ N.linkArcs v) (hd : N.deg v = 6) : N.linkIter v a 6 = a := by
  have := (linkIter_exact_period hN hL h).1
  rwa [length_linkArcs hN, hd] at this

theorem iter_ne_i (hN : N.ClosedOriented) {v a c : Fin N.V} (hL : N.linkCycleB v = true)
    (h : (a, c) ∈ N.linkArcs v) (hd : N.deg v = 6) {i j : ℕ} (hij : i < j) (hji : (j - i) % 6 ≠ 0) :
    N.linkIter v a j ≠ N.linkIter v a i := by
  rw [show j = i + (j - i) by omega, linkIter_add]
  exact linkIter_ne hN hL (iter_arc_i hN h i) (by rw [hd]; exact hji)

/-- At degree 6 the link positions are read mod 6. -/
theorem iter_mod_i (hN : N.ClosedOriented) {v a c : Fin N.V} (hL : N.linkCycleB v = true)
    (h : (a, c) ∈ N.linkArcs v) (hd : N.deg v = 6) (j : ℕ) : N.linkIter v a j = N.linkIter v a (j % 6) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases lt_or_ge j 6 with hj | hj
    · rw [Nat.mod_eq_of_lt hj]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 6 := ⟨j - 6, by omega⟩
      rw [show k + 6 = 6 + k by ring, linkIter_add, iter_six_i hN hL h hd, ih k (by omega),
        show (6 + k) % 6 = k % 6 by omega]

/-- Distinct positions mod 6 are distinct link vertices. -/
theorem iter_ne_mod_i (hN : N.ClosedOriented) {v a c : Fin N.V} (hL : N.linkCycleB v = true)
    (h : (a, c) ∈ N.linkArcs v) (hd : N.deg v = 6) {i j : ℕ} (hij : i % 6 ≠ j % 6) :
    N.linkIter v a i ≠ N.linkIter v a j := by
  rw [iter_mod_i hN hL h hd i, iter_mod_i hN hL h hd j]
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact (iter_ne_i hN hL h hd h' (by omega)).symm
  · exact iter_ne_i hN hL h hd h' (by omega)

variable {R : RivinWitness N}

theorem small_five_i {μ ν : ℤ} (hs : Small 5 μ ν) : (μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1) := by
  rw [small_iff] at hs
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
  omega

theorem plucker_i (X Y₀ B C : Z2) : det2 X Y₀ * det2 B C = det2 X B * det2 Y₀ C - det2 X C * det2 Y₀ B := by
  simp only [det2]; ring

/-- A Farey point from its two coordinates against `X` and `Y₀`. -/
theorem eq_of_coords_i {X Y₀ V : Z2} (hXY : det2 X Y₀ = 1) {a b : ℤ} (ha : det2 X V = a) (hb : det2 Y₀ V = b) :
    V = a • Y₀ - b • X := by
  funext k
  rw [coord_split hXY V k, ha, hb]; simp

theorem tlam_mod_i (t : Fin N.V × Fin N.V × Fin N.V) (j : ℕ) : tlam R t j = tlam R t (j % 3) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases lt_or_ge j 3 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
      rw [tlam_add_three, ih k (by omega), Nat.add_mod_right]

/-- A placed face of a triangulation in 111/112/125 is small in its own reading. -/
theorem face_small_i (hsmall : ∀ t ∈ R.T, SmallT R t) (F : TFace R) :
    Small (det2 F.pts.1 F.pts.2.1) (det2 F.pts.2.1 F.pts.2.2) (det2 F.pts.2.2 F.pts.1) := by
  rw [Informal.TFace.det_A F, Informal.TFace.det_C F, Informal.TFace.det_B F, tlam_mod_i F.t F.i, tlam_mod_i F.t (F.i + 1), tlam_mod_i F.t (F.i + 2)]
  have h := hsmall F.t F.mem
  unfold SmallT at h
  rcases (by omega : F.i % 3 = 0 ∨ F.i % 3 = 1 ∨ F.i % 3 = 2) with e | e | e
  · rw [e, show (F.i + 1) % 3 = 1 by omega, show (F.i + 2) % 3 = 2 by omega]; exact h
  · rw [e, show (F.i + 1) % 3 = 2 by omega, show (F.i + 2) % 3 = 0 by omega]; exact small_rot.2 h
  · rw [e, show (F.i + 1) % 3 = 0 by omega, show (F.i + 2) % 3 = 1 by omega]; exact small_rot.2 (small_rot.2 h)

/-- **The face across `B C`**: its third point `J`, read so that `det2 B J = μ > 0` and `det2 C J = ν > 0`, with
`(det2 B C, μ, ν)` small and the lambda lengths from `B` and `C` to `J`. -/
theorem across_face_i (hsmall : ∀ t ∈ R.T, SmallT R t) (G : TFace R) :
    ∃ (J : Z2) (μ ν : ℤ), 0 < μ ∧ 0 < ν ∧ Small (det2 G.pts.2.1 G.pts.2.2) μ ν ∧
      det2 G.pts.2.1 J = μ ∧ det2 G.pts.2.2 J = ν ∧
      -mink (R.vec G.labs.2.1) (R.vec (R.lab J)) = (μ : ℝ) ^ 2 ∧
      -mink (R.vec G.labs.2.2) (R.vec (R.lab J)) = (ν : ℝ) ^ 2 := by
  obtain ⟨F', h1, h2, h3, h4⟩ := G.rot.neighbor
  rw [G.labs_rot] at h1 h2
  rw [G.pts_rot] at h3 h4
  simp only [rot3] at h1 h2 h3 h4
  obtain ⟨-, gBC, -⟩ := G.ccw
  obtain ⟨c1, c2, c3⟩ := F'.ccw
  have hs := face_small_i hsmall F'
  have hd := F'.faceData
  have lbc : -mink (R.vec G.labs.2.1) (R.vec F'.labs.2.2) = (det2 F'.pts.2.1 F'.pts.2.2 : ℝ) ^ 2 := by
    have := hd.lbc; simp only [TFace.vecs, h2] at this; exact this
  have lca : -mink (R.vec G.labs.2.2) (R.vec F'.labs.2.2) = (det2 F'.pts.2.2 F'.pts.1 : ℝ) ^ 2 := by
    have := hd.lca; simp only [TFace.vecs, h1] at this; rw [mink_comm]; exact this
  have nB : F'.labs.2.2 = R.lab F'.pts.2.2 := F'.lab_pts.2.2.symm
  rcases h3 with e3 | e3 <;> rcases h4 with e4 | e4
  · have : det2 F'.pts.1 F'.pts.2.1 = -det2 G.pts.2.1 G.pts.2.2 := by
      rw [e3, e4]; exact det2_comm _ _
    linarith
  · refine ⟨-F'.pts.2.2, det2 F'.pts.2.1 F'.pts.2.2, det2 F'.pts.2.2 F'.pts.1, c2, c3, ?_, ?_, ?_, ?_, ?_⟩
    · have : det2 F'.pts.1 F'.pts.2.1 = det2 G.pts.2.1 G.pts.2.2 := by
        rw [e3, e4]; simp only [det2, Pi.neg_apply]; ring
      rwa [this] at hs
    · rw [e4]; simp only [det2, Pi.neg_apply]; ring
    · rw [e3]; simp only [det2, Pi.neg_apply]; ring
    · rw [R.farey.neg, ← nB]; exact lbc
    · rw [R.farey.neg, ← nB]; exact lca
  · refine ⟨F'.pts.2.2, det2 F'.pts.2.1 F'.pts.2.2, det2 F'.pts.2.2 F'.pts.1, c2, c3, ?_, ?_, ?_, ?_, ?_⟩
    · have : det2 F'.pts.1 F'.pts.2.1 = det2 G.pts.2.1 G.pts.2.2 := by
        rw [e3, e4]; simp only [det2, Pi.neg_apply]; ring
      rwa [this] at hs
    · rw [e4]
    · rw [e3]; simp only [det2, Pi.neg_apply]; ring
    · rw [← nB]; exact lbc
    · rw [← nB]; exact lca
  · have : det2 F'.pts.1 F'.pts.2.1 = -det2 G.pts.2.1 G.pts.2.2 := by
      rw [e3, e4]; simp only [det2, Pi.neg_apply]; ring
    linarith

/-! ## The polygon at a closest pair (copy of `closest_polygon`, keeping containment) -/

theorem sample_sub_i (c : ℕ → ℂ) (κ : ℕ → ℤ) (g : ℂ) (k : ℕ) :
    sample (fun j => c j - g) κ k = sample c κ k - g := by
  simp only [sample, onSide]; ring

theorem untranslate_i {c : ℕ → ℂ} {κ : ℕ → ℤ} {n M : ℕ} {g : ℂ}
    (hd : SampleData (fun j => c j - g) κ n M) (hin : ∀ j, 0 < orient (c j) (c (j + 1)) 0) :
    SampleData c κ n M where
  pos := hd.pos
  mono := hd.mono
  start := hd.start
  kper := hd.kper
  cper := fun j => sub_left_inj.1 (hd.cper j)
  cv := fun j i => by have := hd.cv j i; simp only [orient_translate] at this; exact this
  inside := hin
  inj := fun j j' hj hj' h => hd.inj j j' hj hj' (by simp only [h])

variable {e₁ e₂ : Fin 4 → ℝ}

/-- **The polygon `∂Q_x` around `z = 0`** (§3 at a closest pair): in a cusp frame at `x` with `chart y = 0`, the
sampled polygon of the corners from a start face, its steps `1/ρ`, the arm bound at every mark against every
`v ≠ x`, and every `v ≠ x` in `Q_x`. -/
theorem closest_polygon_i (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) {x y : Fin N.V} (hyx : y ≠ x)
    (hxy : (x, y) ∈ N.dedges) (hL : N.linkCycleB x = true) (hq : -mink (R.vec x) (R.vec y) < 1)
    (hF : CuspFrame (R.vec x) ((-mink (R.vec x) (R.vec y))⁻¹ • R.vec y) e₁ e₂) :
    ∃ (F₀ : TFace R) (Y₀ : Z2), F₀.labs.1 = x ∧ det2 F₀.pts.1 Y₀ = 1 ∧ R.lab Y₀ = y ∧
      fanB F₀ Y₀ 1 < 0 ∧ 0 ≤ fanB F₀ Y₀ 0 ∧
      SampleData (cpt F₀ e₁ e₂) (kposD F₀ Y₀) (nper R x) (N.deg x * rhoF F₀) ∧
      (∀ k, ‖sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) (k + 1) - sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) k‖ =
        1 / rhoF F₀) ∧
      (∀ v, v ≠ x → Contains (sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀)) (N.deg x * rhoF F₀)
        (chart (R.vec x) e₁ e₂ (R.vec v))) ∧
      ∀ j v, v ≠ x → -mink (R.vec (N.linkIter x y j)) (R.vec v) ≤
        ht (R.vec x) (R.vec v) * ‖sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) (rhoF F₀ * j) -
          chart (R.vec x) e₁ e₂ (R.vec v)‖ ^ 2 := by
  have hy0 : chart (R.vec x) e₁ e₂ (R.vec y) = 0 := by
    have hq0 : 0 < -mink (R.vec x) (R.vec y) := neg_mink_pos R hyx.symm
    have := chart_smul_m hF (-mink (R.vec x) (R.vec y))
    rwa [smul_inv_smul₀ hq0.ne'] at this
  have hdeg : N.deg x ≠ 0 := by
    obtain ⟨z, hz⟩ := exists_linkArcs_of_dedge hN hxy
    rw [← length_linkArcs hN]; exact (List.length_pos_of_mem hz).ne'
  obtain ⟨F₀, Y₀, hx, hXY, hlY, hb1, hb0⟩ := exists_start (R := R) hN hL hxy hdeg
  obtain ⟨g, hd, -, hstep, -, hcont, harm⟩ := cusp_from_H hN hP (lemma_3_1 hP) hF F₀ Y₀ hx hXY hb0
  subst hx
  have hin : ∀ j, 0 < orient (cpt F₀ e₁ e₂ j) (cpt F₀ e₁ e₂ (j + 1)) 0 := fun j => by
    rw [← hy0]
    have := face_orient_y hF hP (fseq F₀ j) (fseq_x F₀ j) hyx hq
    rwa [fseq_far] at this
  have hs : sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) =
      fun k => sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) k - g := funext (sample_sub_i _ _ g)
  rw [hs] at hstep hcont harm
  refine ⟨F₀, Y₀, rfl, hXY, hlY, hb1, hb0, untranslate_i hd hin, fun k => ?_, fun v hv j => ?_, fun j v hv => ?_⟩
  · have := hstep k; simp only [sub_sub_sub_cancel_right] at this; exact this
  · have := hcont v hv j; simp only [orient_translate] at this; exact this
  · have := harm j v hv; simp only [sub_sub_sub_cancel_right] at this; rw [← hlY]; exact this

/-! ## The fan at `x` as numbers -/

section Fan

variable (F₀ : TFace R) (Y₀ : Z2)

/-- The position of the `s`-th fan vertex. -/
def fP (s : ℕ) : ℝ := -fanB F₀ Y₀ s

/-- Its Farey denominator, `λ` from `x`. -/
def fd (s : ℕ) : ℤ := tlam R (fseq F₀ s).t (fseq F₀ s).i

/-- The lambda length of side `s`. -/
def fl (s : ℕ) : ℤ := tlam R (fseq F₀ s).t ((fseq F₀ s).i + 1)

variable {F₀ Y₀}

theorem fd_pos (s : ℕ) : 0 < fd F₀ s := tlam_pos R (fseq F₀ s).mem _

theorem det_V (s : ℕ) :
    det2 F₀.pts.1 (fseq F₀ s).pts.2.1 = fd F₀ s ∨ det2 F₀.pts.1 (fseq F₀ s).pts.2.1 = -fd F₀ s := by
  rcases fseq_X F₀ s with h | h
  · left; rw [← h]; exact Informal.TFace.det_A (fseq F₀ s)
  · right
    have e : F₀.pts.1 = -(fseq F₀ s).pts.1 := by rw [h, neg_neg]
    rw [e, det2_neg_left, Informal.TFace.det_A]; rfl

theorem det_C (s : ℕ) : det2 F₀.pts.1 (fseq F₀ s).pts.2.2 = -tlam R (fseq F₀ s).t ((fseq F₀ s).i + 2) ∨
    det2 F₀.pts.1 (fseq F₀ s).pts.2.2 = tlam R (fseq F₀ s).t ((fseq F₀ s).i + 2) := by
  have hB := Informal.TFace.det_B (fseq F₀ s)
  rw [det2_comm] at hB
  rcases fseq_X F₀ s with h | h
  · left; rw [← h]; linarith
  · right
    have e : F₀.pts.1 = -(fseq F₀ s).pts.1 := by rw [h, neg_neg]
    rw [e, det2_neg_left]; linarith

theorem sq_eq_of_pos {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (h : a ^ 2 = b ^ 2) : a = b := by
  have : (a - b) * (a + b) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 this with h | h <;> omega

theorem fd_succ (s : ℕ) : fd F₀ (s + 1) = tlam R (fseq F₀ s).t ((fseq F₀ s).i + 2) := by
  have hV : PEq (fseq F₀ (s + 1)).pts.2.1 (fseq F₀ s).pts.2.2 := by rw [fseq_succ]; exact (fseq F₀ s).turn_spec.2
  have e : (det2 F₀.pts.1 (fseq F₀ (s + 1)).pts.2.1) ^ 2 = (det2 F₀.pts.1 (fseq F₀ s).pts.2.2) ^ 2 := by
    rcases hV with h | h <;> rw [h]; rw [det2_neg_right]; ring
  apply sq_eq_of_pos (fd_pos _) (tlam_pos R (fseq F₀ s).mem _)
  rcases det_V (F₀ := F₀) (s + 1) with h1 | h1 <;> rcases det_C (F₀ := F₀) s with h2 | h2 <;>
    rw [h1, h2] at e <;> linarith [e, show (-fd F₀ (s + 1)) ^ 2 = fd F₀ (s + 1) ^ 2 by ring,
      show (-tlam R (fseq F₀ s).t ((fseq F₀ s).i + 2)) ^ 2 = tlam R (fseq F₀ s).t ((fseq F₀ s).i + 2) ^ 2 by ring]

theorem det2_smul_left_i (ε : ℤ) (A B : Z2) : det2 (ε • A) B = ε * det2 A B := by
  simp only [det2, Pi.smul_apply, smul_eq_mul]; ring

/-- The face's first point is `±X`. -/
theorem exists_sign (s : ℕ) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ F₀.pts.1 = ε • (fseq F₀ s).pts.1 := by
  rcases fseq_X F₀ s with h | h
  · exact ⟨1, Or.inl rfl, by rw [h, one_smul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [h, neg_smul, one_smul, neg_neg]⟩

variable (hXY : det2 F₀.pts.1 Y₀ = 1)
include hXY

theorem fP_eq (s : ℕ) : fP F₀ Y₀ s = -(det2 Y₀ (fseq F₀ s).pts.2.1 : ℝ) / det2 F₀.pts.1 (fseq F₀ s).pts.2.1 := by
  simp only [fP, fanB, fanCoord]; ring

/-- **§6, paragraph 1.** The fan at `x` as positions, denominators and sides. -/
theorem fanSeq (hsmall : ∀ t ∈ R.T, SmallT R t) (hdeg : N.deg F₀.labs.1 = 6) (hb0 : 0 ≤ fanB F₀ Y₀ 0) :
    FanSeq (fP F₀ Y₀) (fd F₀) (fl F₀) (nper R F₀.labs.1) (rhoF F₀) where
  mono s := by simp only [fP]; linarith [fanB_lt F₀ hXY s]
  start := by simp only [fP]; linarith
  npos := nper_pos F₀
  per s := by simp only [fP]; rw [fanB_period F₀ hXY, hdeg]; push_cast; ring
  den s := by
    have h0 := fd_pos (F₀ := F₀) s
    have h0' : (fd F₀ s : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    rw [fP_eq hXY]
    rcases det_V (F₀ := F₀) s with h | h <;> rw [h]
    · exact ⟨-det2 Y₀ (fseq F₀ s).pts.2.1, by push_cast; field_simp⟩
    · exact ⟨det2 Y₀ (fseq F₀ s).pts.2.1, by push_cast; field_simp⟩
  int_den s m h := by
    have hB := (fan_face hXY (fseq F₀ s) (fseq_X F₀ s)).1
    have hB' : (det2 F₀.pts.1 (fseq F₀ s).pts.2.1 : ℝ) ≠ 0 := by exact_mod_cast hB
    rw [fP_eq hXY, neg_div, neg_eq_iff_eq_neg, div_eq_iff hB'] at h
    have h' : det2 Y₀ (fseq F₀ s).pts.2.1 = -m * det2 F₀.pts.1 (fseq F₀ s).pts.2.1 := by exact_mod_cast h
    have h1 := natAbs_eq_one_of_dvd hXY (fseq F₀ s).primitive.2.1 ⟨-m, by rw [h']; ring⟩
    have h0 := fd_pos (F₀ := F₀) s
    rcases det_V (F₀ := F₀) s with e | e <;> rw [e] at h1 <;> omega
  small s := by
    have := face_small_i hsmall (fseq F₀ s)
    rw [Informal.TFace.det_A (fseq F₀ s), Informal.TFace.det_C (fseq F₀ s), Informal.TFace.det_B (fseq F₀ s)] at this
    rw [fd_succ]; exact this
  len s := by
    obtain ⟨hB, hC, -⟩ := fan_face hXY (fseq F₀ s) (fseq_X F₀ s)
    have e := det2_fan hXY hB hC
    rw [Informal.TFace.det_C (fseq F₀ s)] at e
    obtain ⟨ε, hε, hXe⟩ := exists_sign (F₀ := F₀) s
    have hXB : det2 F₀.pts.1 (fseq F₀ s).pts.2.1 = ε * fd F₀ s := by
      rw [hXe, det2_smul_left_i, Informal.TFace.det_A]; rfl
    have hXC : det2 F₀.pts.1 (fseq F₀ s).pts.2.2 = -(ε * fd F₀ (s + 1)) := by
      have := Informal.TFace.det_B (fseq F₀ s)
      rw [det2_comm, ← fd_succ] at this
      rw [hXe, det2_smul_left_i, show det2 (fseq F₀ s).pts.1 (fseq F₀ s).pts.2.2 = -fd F₀ (s + 1) by linarith]; ring
    rw [hXB, hXC] at e
    have hε2 : (ε : ℝ) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hfC : fanB F₀ Y₀ (s + 1) = fanCoord F₀.pts.1 Y₀ (fseq F₀ s).pts.2.2 := fanB_succ F₀ s
    have hfB : fanB F₀ Y₀ s = fanCoord F₀.pts.1 Y₀ (fseq F₀ s).pts.2.1 := rfl
    have h0 : (fd F₀ s : ℝ) * fd F₀ (s + 1) ≠ 0 := by
      have := fd_pos (F₀ := F₀) s; have := fd_pos (F₀ := F₀) (s + 1); positivity
    simp only [fP, fl]
    rw [hfC, hfB, eq_div_iff h0]
    push_cast at e
    linear_combination (-1 : ℝ) * e + (fd F₀ s : ℝ) * fd F₀ (s + 1) *
      (fanCoord F₀.pts.1 Y₀ (fseq F₀ s).pts.2.2 - fanCoord F₀.pts.1 Y₀ (fseq F₀ s).pts.2.1) * hε2
  kint s := ⟨kposD F₀ Y₀ s, by rw [kposD_eq F₀ hXY]; simp only [fP]; ring⟩

end Fan

/-! ## The dictionary: fan vertices, labels, heights, chart points -/

section Dict

variable {F₀ : TFace R} {Y₀ : Z2}

/-- **Retained** (copy of `kept_corner`, with the label): a fan vertex at the integer position `j` is the spoke
`n_j`, at height `1`. -/
theorem retained_i (hN : N.ClosedOriented) (hXY : det2 F₀.pts.1 Y₀ = 1) (s j : ℕ) (h : fP F₀ Y₀ s = j) :
    (fseq F₀ s).labs.2.1 = N.linkIter F₀.labs.1 (R.lab Y₀) j ∧
      -mink (R.vec F₀.labs.1) (R.vec (fseq F₀ s).labs.2.1) = 1 := by
  have h' : fanB F₀ Y₀ s = -(j : ℝ) := by simp only [fP] at h; linarith
  obtain ⟨hB, -, -⟩ := fan_face hXY (fseq F₀ s) (fseq_X F₀ s)
  have hV := (fseq F₀ s).primitive.2.1
  have hB' : (det2 F₀.pts.1 (fseq F₀ s).pts.2.1 : ℝ) ≠ 0 := by exact_mod_cast hB
  have hfc : det2 Y₀ (fseq F₀ s).pts.2.1 = -(j : ℤ) * det2 F₀.pts.1 (fseq F₀ s).pts.2.1 := by
    have h'' : fanCoord F₀.pts.1 Y₀ (fseq F₀ s).pts.2.1 = -(j : ℝ) := h'
    simp only [fanCoord] at h''
    rw [div_eq_iff hB'] at h''
    exact_mod_cast h''
  have h1 := natAbs_eq_one_of_dvd hXY hV ⟨-(j : ℤ), by rw [hfc]; ring⟩
  have hVeq := eq_of_coords_i hXY (V := (fseq F₀ s).pts.2.1) rfl rfl
  have hlab : R.lab (fseq F₀ s).pts.2.1 = N.linkIter (R.lab F₀.pts.1) (R.lab Y₀) j := by
    rw [← lab_line hN hXY j, hVeq, hfc]
    rcases Int.natAbs_eq (det2 F₀.pts.1 (fseq F₀ s).pts.2.1) with e | e <;> rw [h1] at e <;> rw [e]
    · congr 1; simp only [Nat.cast_one, one_smul, mul_one, neg_smul, sub_neg_eq_add]
    · rw [← R.farey.neg]; congr 1; simp only [Nat.cast_one, neg_smul, one_smul, mul_neg, mul_one, neg_neg]; abel
  refine ⟨by rw [← (fseq F₀ s).lab_pts.2.1, hlab, F₀.lab_pts.1], ?_⟩
  have hsq : (det2 F₀.pts.1 (fseq F₀ s).pts.2.1 : ℝ) ^ 2 = 1 := by
    have : (det2 F₀.pts.1 (fseq F₀ s).pts.2.1) ^ 2 = 1 := by
      rcases Int.natAbs_eq (det2 F₀.pts.1 (fseq F₀ s).pts.2.1) with e | e <;> rw [e, h1] <;> norm_num
    exact_mod_cast this
  have hht := ((fseq F₀ s).heights (fseq_X F₀ s)).1
  rw [hsq] at hht
  simp only [TFace.vecs, ht, fseq_x] at hht
  rw [mink_comm]; exact hht

/-- The height of a fan vertex from `x` is its denominator squared. -/
theorem height_V (s : ℕ) : -mink (R.vec F₀.labs.1) (R.vec (fseq F₀ s).labs.2.1) = (fd F₀ s : ℝ) ^ 2 := by
  have hht := ((fseq F₀ s).heights (fseq_X F₀ s)).1
  simp only [TFace.vecs, ht, fseq_x] at hht
  rw [mink_comm, hht]
  rcases det_V (F₀ := F₀) s with e | e <;> rw [e] <;> push_cast <;> ring

/-- The sample at a fan vertex is the chart point of its label. -/
theorem b_corner (hXY : det2 F₀.pts.1 Y₀ = 1) {n M : ℕ} (hd : SampleData (cpt F₀ e₁ e₂) (kposD F₀ Y₀) n M)
    (s k : ℕ) (hk : (k : ℝ) = rhoF F₀ * fP F₀ Y₀ s) :
    sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) k = chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (fseq F₀ s).labs.2.1) := by
  have e : kposD F₀ Y₀ s = k := by
    have h := kposD_eq F₀ hXY s
    have : ((kposD F₀ Y₀ s : ℤ) : ℝ) = ((k : ℤ) : ℝ) := by rw [h]; push_cast; rw [hk]; simp only [fP]; ring
    exact_mod_cast this
  have := hd.sample_corner s (by rw [e]; positivity)
  rw [e, Int.toNat_natCast] at this
  rw [this]; rfl

/-- The Plücker relations at the face across a side. -/
theorem apex_int {X Y B C J : Z2} {ε a c pB pC L μ ν : ℤ} (hB : det2 X B = ε * a) (hC : det2 X C = -(ε * c))
    (hYB : det2 Y B = ε * pB) (hYC : det2 Y C = ε * pC) (hL : det2 B C = L) (hμ : det2 B J = μ)
    (hν : det2 C J = ν) : L * det2 X J = -(ε * (a * ν + c * μ)) ∧ L * det2 Y J = ε * (pC * μ - pB * ν) := by
  have p1 := plucker_i X J B C
  have p2 := plucker_i Y J B C
  rw [det2_comm C J, det2_comm B J, hB, hC, hμ, hν, hL] at p1
  rw [det2_comm C J, det2_comm B J, hYB, hYC, hμ, hν, hL] at p2
  exact ⟨by linear_combination p1, by linear_combination p2⟩

/-- A Farey point with coordinates `(−ε, ε m)` against `X, Y₀` is labelled `n_m`. -/
theorem apex_label (hN : N.ClosedOriented) (hXY : det2 F₀.pts.1 Y₀ = 1) {J : Z2} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {m : ℕ} (h1 : det2 F₀.pts.1 J = -ε) (h2 : det2 Y₀ J = ε * m) :
    R.lab J = N.linkIter F₀.labs.1 (R.lab Y₀) m := by
  rw [eq_of_coords_i hXY h1 h2, ← F₀.lab_pts.1, ← lab_line hN hXY m]
  rcases hε with rfl | rfl
  · rw [← R.farey.neg]; congr 1; simp only [neg_smul, one_smul, one_mul, neg_sub, sub_neg_eq_add]; abel
  · congr 1; simp only [neg_neg, one_smul, neg_mul, one_mul, neg_smul, sub_neg_eq_add]

theorem coord_B (hXY : det2 F₀.pts.1 Y₀ = 1) (s : ℕ) :
    (det2 Y₀ (fseq F₀ s).pts.2.1 : ℝ) = -fP F₀ Y₀ s * det2 F₀.pts.1 (fseq F₀ s).pts.2.1 := by
  have hB' : (det2 F₀.pts.1 (fseq F₀ s).pts.2.1 : ℝ) ≠ 0 := by exact_mod_cast (fan_face hXY _ (fseq_X F₀ s)).1
  rw [fP_eq hXY]; field_simp

theorem coord_C (hXY : det2 F₀.pts.1 Y₀ = 1) (s : ℕ) :
    (det2 Y₀ (fseq F₀ s).pts.2.2 : ℝ) = -fP F₀ Y₀ (s + 1) * det2 F₀.pts.1 (fseq F₀ s).pts.2.2 := by
  have hC' : (det2 F₀.pts.1 (fseq F₀ s).pts.2.2 : ℝ) ≠ 0 := by exact_mod_cast (fan_face hXY _ (fseq_X F₀ s)).2.1
  simp only [fP]; rw [fanB_succ, fanCoord]; field_simp

/-- **(6.1)**, forward: across a long side from the retained mark `k` at `j` to the half vertex `l` at `j + 5/2`,
the face `(k, l, J)` has `J = n_{j+2}`, `λ(k, J) = 2`, `λ(l, J) = 1` (the other reading, `λ(k, J) = 1`, puts `J` at
`det2 X J = −4/5`). -/
theorem apex_fwd (hN : N.ClosedOriented) (hsmall : ∀ t ∈ R.T, SmallT R t) (hXY : det2 F₀.pts.1 Y₀ = 1)
    {s j : ℕ} (h1 : fP F₀ Y₀ s = j) (h2 : fP F₀ Y₀ (s + 1) = j + 5 / 2) (hd1 : fd F₀ s = 1)
    (hd2 : fd F₀ (s + 1) = 2) (hl5 : fl F₀ s = 5) :
    -mink (R.vec (fseq F₀ s).labs.2.1) (R.vec (N.linkIter F₀.labs.1 (R.lab Y₀) (j + 2))) = 4 ∧
      -mink (R.vec (fseq F₀ (s + 1)).labs.2.1) (R.vec (N.linkIter F₀.labs.1 (R.lab Y₀) (j + 2))) = 1 := by
  obtain ⟨J, μ, ν, hμ0, hν0, hs, hBJ, hCJ, hlB, hlC⟩ := across_face_i hsmall (fseq F₀ s)
  have hL : det2 (fseq F₀ s).pts.2.1 (fseq F₀ s).pts.2.2 = 5 := by rw [Informal.TFace.det_C (fseq F₀ s)]; exact hl5
  rw [hL] at hs
  obtain ⟨ε, hε, hXe⟩ := exists_sign (F₀ := F₀) s
  have hB : det2 F₀.pts.1 (fseq F₀ s).pts.2.1 = ε * 1 := by
    rw [hXe, det2_smul_left_i, Informal.TFace.det_A (fseq F₀ s)]; rw [← hd1]; rfl
  have hC : det2 F₀.pts.1 (fseq F₀ s).pts.2.2 = -(ε * 2) := by
    have := Informal.TFace.det_B (fseq F₀ s)
    rw [det2_comm, ← fd_succ, hd2] at this
    rw [hXe, det2_smul_left_i, show det2 (fseq F₀ s).pts.1 (fseq F₀ s).pts.2.2 = -2 by linarith]; ring
  have hYB : det2 Y₀ (fseq F₀ s).pts.2.1 = ε * (-(j : ℤ)) := by
    have := coord_B hXY s; rw [h1, hB] at this; push_cast at this
    have e : ((det2 Y₀ (fseq F₀ s).pts.2.1 : ℤ) : ℝ) = ((ε * (-(j : ℤ)) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast e
  have hYC : det2 Y₀ (fseq F₀ s).pts.2.2 = ε * (2 * j + 5) := by
    have := coord_C hXY s; rw [h2, hC] at this; push_cast at this
    have e : ((det2 Y₀ (fseq F₀ s).pts.2.2 : ℤ) : ℝ) = ((ε * (2 * j + 5) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast e
  obtain ⟨e1, e2⟩ := apex_int hB hC hYB hYC hL hBJ hCJ
  rcases small_five_i hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exfalso; rcases hε with rfl | rfl <;> omega
  · have hX1 : det2 F₀.pts.1 J = -ε := by rcases hε with rfl | rfl <;> omega
    have hY1 : det2 Y₀ J = ε * ((j + 2 : ℕ) : ℤ) := by push_cast; rcases hε with rfl | rfl <;> linarith
    have hlab := apex_label hN hXY hε hX1 hY1
    rw [← hlab]
    refine ⟨by rw [hlB]; norm_num, ?_⟩
    show -mink (R.vec (ell F₀ (s + 1))) _ = _
    rw [← fseq_far, hlC]; norm_num

/-- **(6.1)**, backward: across a long side from the half vertex `l` at `j + ½` to the retained mark `k` at
`j + 3`, the face `(l, k, J)` has `J = n_{j+1}`, `λ(l, J) = 1`, `λ(k, J) = 2`. -/
theorem apex_rev (hN : N.ClosedOriented) (hsmall : ∀ t ∈ R.T, SmallT R t) (hXY : det2 F₀.pts.1 Y₀ = 1)
    {s j : ℕ} (h1 : fP F₀ Y₀ s = j + 1 / 2) (h2 : fP F₀ Y₀ (s + 1) = j + 3) (hd1 : fd F₀ s = 2)
    (hd2 : fd F₀ (s + 1) = 1) (hl5 : fl F₀ s = 5) :
    -mink (R.vec (fseq F₀ s).labs.2.1) (R.vec (N.linkIter F₀.labs.1 (R.lab Y₀) (j + 1))) = 1 ∧
      -mink (R.vec (fseq F₀ (s + 1)).labs.2.1) (R.vec (N.linkIter F₀.labs.1 (R.lab Y₀) (j + 1))) = 4 := by
  obtain ⟨J, μ, ν, hμ0, hν0, hs, hBJ, hCJ, hlB, hlC⟩ := across_face_i hsmall (fseq F₀ s)
  have hL : det2 (fseq F₀ s).pts.2.1 (fseq F₀ s).pts.2.2 = 5 := by rw [Informal.TFace.det_C (fseq F₀ s)]; exact hl5
  rw [hL] at hs
  obtain ⟨ε, hε, hXe⟩ := exists_sign (F₀ := F₀) s
  have hB : det2 F₀.pts.1 (fseq F₀ s).pts.2.1 = ε * 2 := by
    rw [hXe, det2_smul_left_i, Informal.TFace.det_A (fseq F₀ s)]; rw [← hd1]; rfl
  have hC : det2 F₀.pts.1 (fseq F₀ s).pts.2.2 = -(ε * 1) := by
    have := Informal.TFace.det_B (fseq F₀ s)
    rw [det2_comm, ← fd_succ, hd2] at this
    rw [hXe, det2_smul_left_i, show det2 (fseq F₀ s).pts.1 (fseq F₀ s).pts.2.2 = -1 by linarith]; ring
  have hYB : det2 Y₀ (fseq F₀ s).pts.2.1 = ε * (-(2 * j + 1 : ℤ)) := by
    have := coord_B hXY s; rw [h1, hB] at this; push_cast at this
    have e : ((det2 Y₀ (fseq F₀ s).pts.2.1 : ℤ) : ℝ) = ((ε * (-(2 * j + 1 : ℤ)) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast e
  have hYC : det2 Y₀ (fseq F₀ s).pts.2.2 = ε * (j + 3) := by
    have := coord_C hXY s; rw [h2, hC] at this; push_cast at this
    have e : ((det2 Y₀ (fseq F₀ s).pts.2.2 : ℤ) : ℝ) = ((ε * (j + 3) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast e
  obtain ⟨e1, e2⟩ := apex_int hB hC hYB hYC hL hBJ hCJ
  rcases small_five_i hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hX1 : det2 F₀.pts.1 J = -ε := by rcases hε with rfl | rfl <;> omega
    have hY1 : det2 Y₀ J = ε * ((j + 1 : ℕ) : ℤ) := by push_cast; rcases hε with rfl | rfl <;> linarith
    have hlab := apex_label hN hXY hε hX1 hY1
    rw [← hlab]
    refine ⟨by rw [hlB]; norm_num, ?_⟩
    show -mink (R.vec (ell F₀ (s + 1))) _ = _
    rw [← fseq_far, hlC]; norm_num
  · exfalso; rcases hε with rfl | rfl <;> omega

end Dict

/-! ## The walk at a closest pair -/

section Glue

theorem eq_of_sq_eq_i {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ^ 2 = c ^ 2) : a = c := by
  rw [← Real.sqrt_sq ha, ← Real.sqrt_sq hc, h]

/-- **(6.1) in the chart.** The apex `J = n_i` of a long side with integer end `K` (sample `ke`, height 1,
`λ(K, J) = 2`) and half end `L` (sample `kh`, height 4, `λ(L, J) = 1`): `z_J` at `2s` from `K` and `s/2` from `L`,
`s = w_J = (−⟨x,J⟩)^{−1/2} ≥ 1` (`eq_2_1`), `q s² ≤ 1` (closest pair), `z_J ∈ Q_x`, `z_J = z` at the own position, and
`L(·, J)² ≥ q` against `y` and the retained marks, read through (1.1). -/
theorem apex_of (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) {x y c : Fin N.V}
    (hL : N.linkCycleB x = true) (hdx : N.deg x = 6) (hc : (y, c) ∈ N.linkArcs x) {q : ℝ}
    (hqd : q = -mink (R.vec x) (R.vec y)) (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) {m : Fin 4 → ℝ}
    (hF : CuspFrame (R.vec x) m e₁ e₂) (hy0 : chart (R.vec x) e₁ e₂ (R.vec y) = 0) {b : ℕ → ℂ} {M ρ : ℕ}
    {I : ℕ → Prop} (hcont : ∀ v, v ≠ x → Contains b M (chart (R.vec x) e₁ e₂ (R.vec v)))
    (hI : ∀ i', I i' → -mink (R.vec x) (R.vec (N.linkIter x y i')) = 1 ∧
      b (ρ * i') = chart (R.vec x) e₁ e₂ (R.vec (N.linkIter x y i')))
    {i ke kh : ℕ} {K L : Fin N.V} (hbk : b ke = chart (R.vec x) e₁ e₂ (R.vec K))
    (hbl : b kh = chart (R.vec x) e₁ e₂ (R.vec L)) (hK : -mink (R.vec x) (R.vec K) = 1)
    (hLh : -mink (R.vec x) (R.vec L) = 4) (hKJ : -mink (R.vec K) (R.vec (N.linkIter x y i)) = 4)
    (hLJ : -mink (R.vec L) (R.vec (N.linkIter x y i)) = 1) :
    ∃ w s, Apex b M ρ q I i ke kh w s := by
  set J := N.linkIter x y i with hJdef
  have hyx : y ≠ x := (ne_of_mem_linkArcs hN hc).1.symm
  have hJx : J ≠ x := (ne_of_mem_linkArcs hN (iter_arc_i hN hc i)).1.symm
  have hJe : (x, J) ∈ N.dedges := (dedges_of_mem_linkArcs (iter_arc_i hN hc i)).1
  have hne : ∀ V : Fin N.V, -mink (R.vec x) (R.vec V) ≠ 0 → V ≠ x := fun V h e => by
    rw [e, R.null] at h; exact h (by simp)
  have hKx : K ≠ x := hne K (by rw [hK]; norm_num)
  have hLx : L ≠ x := hne L (by rw [hLh]; norm_num)
  set hJ := -mink (R.vec x) (R.vec J) with hJd
  have hJpos : 0 < hJ := neg_mink_pos R hJx.symm
  have hJ1 : hJ ≤ 1 := eq_2_1 hP hN hL hJe (by rw [hdx]; norm_num)
  have hqJ : q ≤ hJ := hmin x J hJx.symm
  have hht : ∀ V : Fin N.V, ht (R.vec x) (R.vec V) = -mink (R.vec x) (R.vec V) := fun V => by
    simp only [ht]; rw [mink_comm]
  have E : ∀ V : Fin N.V, V ≠ x → -mink (R.vec J) (R.vec V) =
      hJ * -mink (R.vec x) (R.vec V) * ‖chart (R.vec x) e₁ e₂ (R.vec J) - chart (R.vec x) e₁ e₂ (R.vec V)‖ ^ 2 :=
    fun V hV => by
      rw [eq_1_1 hF (R.null J) (R.null V) (by rw [hht]; exact hJpos.ne') (by rw [hht]; exact (neg_mink_pos R hV.symm).ne'),
        hht, hht]
  set s := Real.sqrt hJ⁻¹ with hsd
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = hJ⁻¹ := Real.sq_sqrt (inv_nonneg.2 hJpos.le)
  have hsJ : s ^ 2 * hJ = 1 := by rw [hs2]; field_simp
  have hq0 : q = -mink (R.vec x) (R.vec y) := hqd
  have hyJ : N.linkIter x y 0 = y := rfl
  refine ⟨chart (R.vec x) e₁ e₂ (R.vec J), s, ⟨?_, ?_, ?_, ?_, hcont J hJx, ?_, ?_, ?_⟩⟩
  · nlinarith
  · nlinarith
  · have e := E K hKx
    rw [mink_comm, hKJ, hK] at e
    rw [hbk]
    exact eq_of_sq_eq_i (norm_nonneg _) (by positivity) (by nlinarith)
  · have e := E L hLx
    rw [mink_comm, hLJ, hLh] at e
    rw [hbl]
    exact eq_of_sq_eq_i (norm_nonneg _) (by positivity) (by nlinarith)
  · intro h0
    have hJy : J = y := by rw [hJdef, iter_mod_i hN hL hc hdx, h0]; exact hyJ
    refine ⟨by rw [hJy, hy0], ?_⟩
    have : hJ = q := by rw [hJd, hJy, hq0]
    rw [← this, mul_comm]; exact hsJ
  · intro h0
    have hJy : J ≠ y := fun h =>
      iter_ne_mod_i hN hL hc hdx (i := i) (j := 0) (by simpa using h0) (h.trans hyJ.symm)
    have e := E y hyx
    rw [hy0, sub_zero, ← hq0] at e
    have := hmin J y hJy
    have hq0' : 0 < q := by rw [hq0]; exact neg_mink_pos R hyx.symm
    set D := ‖chart (R.vec x) e₁ e₂ (R.vec J)‖ with hD
    have h1 : 1 ≤ hJ * D ^ 2 := by
      by_contra hc; push Not at hc
      have : hJ * q * D ^ 2 < q := by nlinarith
      linarith
    have h4 : hJ * D ^ 2 * s ^ 2 = D ^ 2 := by linear_combination D ^ 2 * hsJ
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg s)]
  · intro i' hi' hmod
    obtain ⟨h1, h2⟩ := hI i' hi'
    have hne' : N.linkIter x y i' ≠ J := iter_ne_mod_i hN hL hc hdx hmod
    have hx' : N.linkIter x y i' ≠ x := (ne_of_mem_linkArcs hN (iter_arc_i hN hc i')).1.symm
    have e := E _ hx'
    rw [h1] at e
    rw [h2]
    have := hmin J _ hne'.symm
    set D := ‖chart (R.vec x) e₁ e₂ (R.vec J) - chart (R.vec x) e₁ e₂ (R.vec (N.linkIter x y i'))‖ with hD
    have h3 : q ≤ hJ * D ^ 2 := by linarith
    have h4 : hJ * D ^ 2 * s ^ 2 = D ^ 2 := by linear_combination D ^ 2 * hsJ
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg s)]


/-- A sample index at a fan vertex is its `κ`. -/
theorem kpos_of {F₀ : TFace R} {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) {s k : ℕ}
    (hk : (k : ℝ) = rhoF F₀ * fP F₀ Y₀ s) : kposD F₀ Y₀ s = k := by
  have h := kposD_eq F₀ hXY s
  have : ((kposD F₀ Y₀ s : ℤ) : ℝ) = ((k : ℤ) : ℝ) := by rw [h]; push_cast; rw [hk]; simp only [fP]; ring
  exact_mod_cast this

/-- A side of `∂Q_x` is straight, with `z = 0` strictly on its left. -/
theorem straight_i {F₀ : TFace R} {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) {n M : ℕ}
    (hd : SampleData (cpt F₀ e₁ e₂) (kposD F₀ Y₀) n M) {k k' : ℕ} (h : fS (fP F₀ Y₀) (rhoF F₀) k k') :
    Straight (sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀)) k k' := by
  obtain ⟨s, hk, hk'⟩ := h
  have e := kpos_of hXY hk
  have e' := kpos_of hXY hk'
  have hlt : k < k' := by have := hd.mono s; rw [e, e'] at this; exact_mod_cast this
  have c0 := hd.sample_corner s (by rw [e]; positivity)
  rw [e, Int.toNat_natCast] at c0
  have c1 := hd.sample_corner (s + 1) (by rw [e']; positivity)
  rw [e', Int.toNat_natCast] at c1
  refine ⟨hlt, ?_, fun i hi hi' => ?_⟩
  · rw [c0, c1]
    have h0 := hd.inside s
    have : orient (cpt F₀ e₁ e₂ s) (cpt F₀ e₁ e₂ (s + 1)) 0 = cross (cpt F₀ e₁ e₂ s) (cpt F₀ e₁ e₂ (s + 1)) := by
      simp only [orient, cross, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im]; ring
    linarith
  · rw [hd.sample_eq s i (by rw [e]; exact_mod_cast hi) (by rw [e']; exact_mod_cast hi'), onSide, tpar, c0, c1, e, e',
      Nat.cast_sub hi, Nat.cast_sub hlt.le]
    push_cast; ring

/-- **§6 at one end of a closest pair** (`deg u = 6`): the walk along `∂Q_u`; the own mark is the midpoint of the
2-side `[n_5, n_1]` (positions 2 and 1 lost), whose face `(u, n_5, n_1)` supports, and once `n_1, n_5` are also at
height 1 from `v` (the kite), `q ≥ 3/4` (four unit chunks) and marks 2, 3, 4 are retained (extra pieces removed). -/
theorem own_two_side (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hsmall : ∀ t ∈ R.T, SmallT R t) {u v : Fin N.V} (hvu : v ≠ u) (huv : (u, v) ∈ N.dedges) (hdu : N.deg u = 6)
    (hq : 5 / 8 < -mink (R.vec u) (R.vec v)) (hq1 : -mink (R.vec u) (R.vec v) < 1)
    (hmin : ∀ a c, a ≠ c → -mink (R.vec u) (R.vec v) ≤ -mink (R.vec a) (R.vec c)) :
    -mink (R.vec u) (R.vec (N.linkIter u v 1)) = 1 ∧ -mink (R.vec u) (R.vec (N.linkIter u v 5)) = 1 ∧
      -mink (R.vec (N.linkIter u v 5)) (R.vec (N.linkIter u v 1)) = 4 ∧
      (∀ p, 0 ≤ det4 (R.vec u) (R.vec (N.linkIter u v 5)) (R.vec (N.linkIter u v 1)) (R.vec p)) ∧
      (-mink (R.vec v) (R.vec (N.linkIter u v 1)) = 1 → -mink (R.vec v) (R.vec (N.linkIter u v 5)) = 1 →
        3 / 4 ≤ -mink (R.vec u) (R.vec v) ∧ ∀ j, 2 ≤ j → j ≤ 4 → -mink (R.vec u) (R.vec (N.linkIter u v j)) = 1) := by
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R hvu
  obtain ⟨F₀, Y₀, hx, hXY, hlY, hb1, hb0, hd, hstep, hcont, harm⟩ := closest_polygon_i hN hP hvu huv (hL u) hq1 hF
  subst hx hlY
  set q := -mink (R.vec F₀.labs.1) (R.vec (R.lab Y₀)) with hqd
  have hy0 : chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (R.lab Y₀)) = 0 := by
    have hq0 : 0 < q := neg_mink_pos R hvu.symm
    have := chart_smul_m hF q
    rwa [smul_inv_smul₀ hq0.ne'] at this
  obtain ⟨c, hc⟩ := exists_linkArcs_of_dedge hN huv
  have FS := fanSeq hXY hsmall hdu hb0
  have hρ : 0 < rhoF F₀ := rhoF_pos F₀ hXY
  have hρ' : (0 : ℝ) < rhoF F₀ := by exact_mod_cast hρ
  have hLx := hL F₀.labs.1
  have hcont' : ∀ w, w ≠ F₀.labs.1 → Contains (sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀)) (6 * rhoF F₀)
      (chart (R.vec F₀.labs.1) e₁ e₂ (R.vec w)) := fun w hw => by rw [← hdu]; exact hcont w hw
  have hI : ∀ i', fI (fP F₀ Y₀) i' → -mink (R.vec F₀.labs.1) (R.vec (N.linkIter F₀.labs.1 (R.lab Y₀) i')) = 1 ∧
      sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) (rhoF F₀ * i') =
        chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (N.linkIter F₀.labs.1 (R.lab Y₀) i')) := by
    rintro i' ⟨s, hs⟩
    obtain ⟨hl, hh⟩ := retained_i hN hXY s i' hs
    refine ⟨by rw [← hl]; exact hh, ?_⟩
    rw [b_corner hXY hd s (rhoF F₀ * i') (by push_cast; rw [hs]), hl]
  -- positions from sample indices
  have pos : ∀ (s a : ℕ) (r : ℝ), ((a : ℕ) : ℝ) = rhoF F₀ * r → (a : ℝ) = rhoF F₀ * fP F₀ Y₀ s →
      fP F₀ Y₀ s = r := fun s a r h1 h2 => by
    rw [h1] at h2; exact (mul_left_cancel₀ hρ'.ne' h2).symm
  have W : Walk (sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀)) (rhoF F₀) q (fI (fP F₀ Y₀)) (fH (fP F₀ Y₀) (fd F₀) (rhoF F₀))
      (fS (fP F₀ Y₀) (rhoF F₀)) := by
    refine FS.walk hρ (by have := hd.convexAround; rwa [hdu] at this) hstep ?_ hq hq1 ?_
      (fun k k' h => straight_i hXY hd h) ?_ ?_
    · intro j hj
      have h1 := harm j (R.lab Y₀) hvu
      rw [hy0, sub_zero] at h1
      have hht : ht (R.vec F₀.labs.1) (R.vec (R.lab Y₀)) = q := by simp only [ht]; rw [mink_comm]
      rw [hht] at h1
      have hne : N.linkIter F₀.labs.1 (R.lab Y₀) j ≠ R.lab Y₀ :=
        iter_ne_mod_i hN hLx hc hdu (i := j) (j := 0) (by simpa using hj)
      have h2 := hmin _ _ hne
      have hq0 : 0 < q := by linarith
      have h3 : 1 ≤ ‖sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) (rhoF F₀ * j)‖ ^ 2 := by
        by_contra h; push Not at h; nlinarith
      nlinarith [norm_nonneg (sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) (rhoF F₀ * j))]
    · rintro j hj ⟨s, hs⟩
      obtain ⟨hl, hh⟩ := retained_i hN hXY s j hs
      rw [hl, iter_mod_i hN hLx hc hdu, hj] at hh
      exact absurd (show q = 1 from hh) (by linarith)
    · intro j k hj hk hkk hS
      obtain ⟨s₀, e0, e1⟩ := hS
      have hP0 : fP F₀ Y₀ s₀ = j := pos s₀ _ j (by push_cast; ring) e0
      have hkr : (k : ℝ) = rhoF F₀ * (j + 5 / 2) := by
        have : ((2 * k : ℕ) : ℝ) = ((rhoF F₀ * (2 * j + 5) : ℕ) : ℝ) := by rw [hkk]
        push_cast at this; linarith
      have hP1 : fP F₀ Y₀ (s₀ + 1) = j + 5 / 2 := pos (s₀ + 1) k _ hkr e1
      have hd1 : fd F₀ s₀ = 1 := FS.int_den s₀ j (by rw [hP0]; norm_cast)
      obtain ⟨s', hk', hd'⟩ := hk
      have hs' : s' = s₀ + 1 := FS.strictMono.injective (by rw [pos s' k _ hkr hk', hP1])
      rw [hs'] at hd'
      have hl5 : fl F₀ s₀ = 5 := by
        have := FS.len s₀; rw [hP0, hP1, hd1, hd'] at this
        have : (fl F₀ s₀ : ℝ) = 5 := by push_cast at this; linarith
        exact_mod_cast this
      obtain ⟨a1, a2⟩ := apex_fwd hN hsmall hXY hP0 hP1 hd1 hd' hl5
      have hK := height_V (F₀ := F₀) s₀; rw [hd1] at hK
      have hLh := height_V (F₀ := F₀) (s₀ + 1); rw [hd'] at hLh
      exact apex_of hN hP hLx hdu hc hqd hmin hF hy0 hcont' hI
        (b_corner hXY hd s₀ (rhoF F₀ * j) (by push_cast; rw [hP0])) (b_corner hXY hd (s₀ + 1) k (by rw [hP1, hkr]))
        (by rw [hK]; norm_num) (by rw [hLh]; norm_num) a1 a2
    · intro j k hk hj hkk hS
      obtain ⟨s₀, e0, e1⟩ := hS
      have hkr : (k : ℝ) = rhoF F₀ * (j + 1 / 2) := by
        have : ((2 * k : ℕ) : ℝ) = ((rhoF F₀ * (2 * j + 1) : ℕ) : ℝ) := by rw [hkk]
        push_cast at this; linarith
      have hP0 : fP F₀ Y₀ s₀ = j + 1 / 2 := pos s₀ k _ hkr e0
      have hP1 : fP F₀ Y₀ (s₀ + 1) = j + 3 := pos (s₀ + 1) _ _ (by push_cast; ring) e1
      have hd2 : fd F₀ (s₀ + 1) = 1 := FS.int_den (s₀ + 1) (j + 3) (by rw [hP1]; push_cast; ring)
      obtain ⟨s', hk', hd'⟩ := hk
      have hs' : s' = s₀ := FS.strictMono.injective (by rw [pos s' k _ hkr hk', hP0])
      rw [hs'] at hd'
      have hl5 : fl F₀ s₀ = 5 := by
        have := FS.len s₀; rw [hP0, hP1, hd2, hd'] at this
        have : (fl F₀ s₀ : ℝ) = 5 := by push_cast at this; linarith
        exact_mod_cast this
      obtain ⟨a1, a2⟩ := apex_rev hN hsmall hXY hP0 hP1 hd' hd2 hl5
      have hK := height_V (F₀ := F₀) (s₀ + 1); rw [hd2] at hK
      have hLh := height_V (F₀ := F₀) s₀; rw [hd'] at hLh
      exact apex_of hN hP hLx hdu hc hqd hmin hF hy0 hcont' hI
        (b_corner hXY hd (s₀ + 1) (rhoF F₀ * (j + 3)) (by push_cast; rw [hP1]))
        (b_corner hXY hd s₀ k (by rw [hP0, hkr])) (by rw [hK]; norm_num) (by rw [hLh]; norm_num) a2 a1
  obtain ⟨h11, h13, ⟨s, e0, e1⟩⟩ := FS.own_side W
  have hP0 : fP F₀ Y₀ s = (11 : ℕ) := pos s _ _ (by push_cast; ring) e0
  have hP1 : fP F₀ Y₀ (s + 1) = (13 : ℕ) := pos (s + 1) _ _ (by push_cast; ring) e1
  obtain ⟨hl5, hx5⟩ := retained_i hN hXY s 11 hP0
  obtain ⟨hl1, hx1⟩ := retained_i hN hXY (s + 1) 13 hP1
  rw [iter_mod_i hN hLx hc hdu] at hl5 hl1
  norm_num at hl5 hl1
  have hd0 : fd F₀ s = 1 := FS.int_den s 11 (by rw [hP0]; norm_cast)
  have hd1 : fd F₀ (s + 1) = 1 := FS.int_den (s + 1) 13 (by rw [hP1]; norm_cast)
  have hl2 : fl F₀ s = 2 := by
    have := FS.len s; rw [hP0, hP1, hd0, hd1] at this
    have : (fl F₀ s : ℝ) = 2 := by push_cast at this; linarith
    exact_mod_cast this
  have hfar : (fseq F₀ s).labs.2.2 = N.linkIter F₀.labs.1 (R.lab Y₀) 1 := by rw [fseq_far]; exact hl1
  have hvx : (fseq F₀ s).labs.1 = F₀.labs.1 := fseq_x F₀ s
  refine ⟨by rw [← hl1]; exact hx1, by rw [← hl5]; exact hx5, ?_, fun p => ?_, fun hyk hyl => ?_⟩
  · have := (fseq F₀ s).faceData.lbc
    simp only [TFace.vecs] at this
    rw [hl5, hfar, Informal.TFace.det_C (fseq F₀ s)] at this
    rw [this]; show ((fl F₀ s : ℤ) : ℝ) ^ 2 = 4; rw [hl2]; norm_num
  · have := (fseq F₀ s).support hP p
    simp only [TFace.vecs] at this
    rw [hvx, hl5, hfar] at this; exact this
  · have hht : ∀ w : Fin N.V, ht (R.vec F₀.labs.1) (R.vec w) = -mink (R.vec F₀.labs.1) (R.vec w) := fun w => by
      simp only [ht]; rw [mink_comm]
    have kite : ∀ (t i : ℕ), fP F₀ Y₀ t = i → (fseq F₀ t).labs.2.1 = N.linkIter F₀.labs.1 (R.lab Y₀) i →
        -mink (R.vec (R.lab Y₀)) (R.vec (N.linkIter F₀.labs.1 (R.lab Y₀) i)) = 1 →
        q * ‖sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) (rhoF F₀ * i)‖ ^ 2 = 1 := by
      intro t i ht hl hy
      obtain ⟨-, hx⟩ := retained_i hN hXY t i ht
      rw [hl] at hx
      have hnx : N.linkIter F₀.labs.1 (R.lab Y₀) i ≠ F₀.labs.1 := fun h => by
        rw [h, R.null] at hx; norm_num at hx
      have e := eq_1_1 hF (R.null (R.lab Y₀)) (R.null (N.linkIter F₀.labs.1 (R.lab Y₀) i))
        (by rw [hht]; exact (neg_mink_pos R hvu.symm).ne') (by rw [hht]; exact (neg_mink_pos R hnx.symm).ne')
      rw [hht, hht, hx, hy, hy0, zero_sub, norm_neg] at e
      rw [b_corner hXY hd t _ (by push_cast; rw [ht]), hl]
      linarith
    have hk : q * ‖sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) (rhoF F₀ * (11 + 2))‖ ^ 2 = 1 := by
      have e := kite (s + 1) 13 hP1 (by rw [hl1, iter_mod_i hN hLx hc hdu 13])
        (by rw [iter_mod_i hN hLx hc hdu 13]; exact hyk)
      exact e
    have hl : q * ‖sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) (rhoF F₀ * 11)‖ ^ 2 = 1 :=
      kite s 11 hP0 (by rw [hl5, iter_mod_i hN hLx hc hdu 11]) (by rw [iter_mod_i hN hLx hc hdu 11]; exact hyl)
    have hS : fS (fP F₀ Y₀) (rhoF F₀) (rhoF F₀ * 11) (rhoF F₀ * (11 + 2)) := ⟨s, e0, e1⟩
    refine ⟨W.four_chunks h11 h13 hS (by norm_num) hk hl, fun j hj2 hj4 => ?_⟩
    obtain ⟨i14, i15, i16⟩ := W.kite_marks h11 h13 hS (by norm_num) hk hl
    have key : ∀ i, fI (fP F₀ Y₀) i → -mink (R.vec F₀.labs.1) (R.vec (N.linkIter F₀.labs.1 (R.lab Y₀) (i % 6))) = 1 :=
      fun i hi => by rw [← iter_mod_i hN hLx hc hdu]; exact (hI i hi).1
    interval_cases j
    · exact key _ i14
    · exact key _ i15
    · exact key _ i16


/-- **§6, conclusion: where the partner can sit.** At a closest net edge `x y` of degree-6 vertices with
`5/8 < q < 1` and every face of `T` small: `q ≥ 3/4`, and the kite: `k = n_1 = r_5`, `l = n_5 = r_1` at height 1 from
both, `λ(k, l) = 2`, the faces `(x, l, k)`, `(y, k, l)` supporting, and the marks `a, n, a' = n_2, n_3, n_4` and
`e, n', e' = r_4, r_3, r_2` retained, with the net edges of the two link paths from `k` to `l`. -/
theorem partner (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hsmall : ∀ t ∈ R.T, SmallT R t) {x y : Fin N.V} (hyx : y ≠ x) (hxy : (x, y) ∈ N.dedges) (hdx : N.deg x = 6)
    (hdy : N.deg y = 6) (hq : 5 / 8 < -mink (R.vec x) (R.vec y)) (hq1 : -mink (R.vec x) (R.vec y) < 1)
    (hmin : ∀ u v, u ≠ v → -mink (R.vec x) (R.vec y) ≤ -mink (R.vec u) (R.vec v)) :
    3 / 4 ≤ -mink (R.vec x) (R.vec y) ∧ ∃ k l a n a' e n' e' : Fin N.V,
      k = N.linkIter x y 1 ∧ l = N.linkIter x y 5 ∧ k = N.linkIter y x 5 ∧ l = N.linkIter y x 1 ∧
      a = N.linkIter x y 2 ∧ n = N.linkIter x y 3 ∧ a' = N.linkIter x y 4 ∧
      e = N.linkIter y x 4 ∧ n' = N.linkIter y x 3 ∧ e' = N.linkIter y x 2 ∧
      -mink (R.vec x) (R.vec k) = 1 ∧ -mink (R.vec x) (R.vec l) = 1 ∧ -mink (R.vec y) (R.vec k) = 1 ∧
      -mink (R.vec y) (R.vec l) = 1 ∧ -mink (R.vec x) (R.vec a) = 1 ∧ -mink (R.vec x) (R.vec n) = 1 ∧
      -mink (R.vec x) (R.vec a') = 1 ∧ -mink (R.vec y) (R.vec e) = 1 ∧ -mink (R.vec y) (R.vec n') = 1 ∧
      -mink (R.vec y) (R.vec e') = 1 ∧ -mink (R.vec k) (R.vec l) = 4 ∧
      (k, a) ∈ N.dedges ∧ (a, n) ∈ N.dedges ∧ (n, a') ∈ N.dedges ∧ (a', l) ∈ N.dedges ∧
      (k, e) ∈ N.dedges ∧ (e, n') ∈ N.dedges ∧ (n', e') ∈ N.dedges ∧ (e', l) ∈ N.dedges ∧
      k ≠ a ∧ l ≠ a' ∧ k ≠ e ∧ l ≠ e' ∧
      (∀ p, 0 ≤ det4 (R.vec x) (R.vec l) (R.vec k) (R.vec p)) ∧
      (∀ p, 0 ≤ det4 (R.vec y) (R.vec k) (R.vec l) (R.vec p)) := by
  have hyx' : -mink (R.vec y) (R.vec x) = -mink (R.vec x) (R.vec y) := by rw [mink_comm]
  obtain ⟨hxk, hxl, hlk, hsx, hspx⟩ := own_two_side hN hP hL hsmall hyx hxy hdx hq hq1 hmin
  obtain ⟨hyl', hyk', -, hsy, hspy⟩ := own_two_side hN hP hL hsmall hyx.symm (dedge_symm hN hxy) hdy
    (by rw [hyx']; exact hq) (by rw [hyx']; exact hq1) (by rw [hyx']; exact hmin)
  set nn : ℕ → Fin N.V := fun j => N.linkIter x y j with hndef
  set rr : ℕ → Fin N.V := fun j => N.linkIter y x j with hrdef
  obtain ⟨z, hz⟩ := exists_linkArcs_of_dedge hN hxy
  obtain ⟨w, hw⟩ := exists_linkArcs_of_dedge hN (dedge_symm hN hxy)
  have an : ∀ j, (nn j, nn (j + 1)) ∈ N.linkArcs x := iter_arc_i hN hz
  have ar : ∀ j, (rr j, rr (j + 1)) ∈ N.linkArcs y := iter_arc_i hN hw
  have hn6 : nn 6 = y := iter_six_i hN (hL x) hz hdx
  have hr6 : rr 6 = x := iter_six_i hN (hL y) hw hdy
  have hn0 : nn 0 = y := rfl
  -- the two common neighbours: `k = n₁ = r₅`, `l = n₅ = r₁`
  have hr1 : rr 1 = nn 5 := by
    have h5 := an 5
    rw [hn6] at h5
    have : (x, nn 5) ∈ N.linkArcs y := (mem_linkArcs_rotate hN).2 h5
    exact linkNext_eq_of_mem hN this
  have hr5 : rr 5 = nn 1 := by
    have h0 := an 0
    rw [hn0] at h0
    have h1 : (nn 1, x) ∈ N.linkArcs y := (mem_linkArcs_rotate hN).1 h0
    have h2 := ar 5
    rw [hr6] at h2
    exact linkArcs_end_unique hN h2 h1
  have hr1' : N.linkIter y x 1 = N.linkIter x y 5 := hr1
  have hr5' : N.linkIter y x 5 = N.linkIter x y 1 := hr5
  simp only [hr1', hr5'] at hyk' hyl' hsy hspy
  obtain ⟨hq34, hspx'⟩ := hspx hyk' hyl'
  obtain ⟨-, hspy'⟩ := hspy hxl hxk
  have hdist : ∀ i j, i < j → (j - i) % 6 ≠ 0 → nn j ≠ nn i := fun i j h1 h2 => iter_ne_i hN (hL x) hz hdx h1 h2
  have rdist : ∀ i j, i < j → (j - i) % 6 ≠ 0 → rr j ≠ rr i := fun i j h1 h2 => iter_ne_i hN (hL y) hw hdy h1 h2
  have en : ∀ j, (nn j, nn (j + 1)) ∈ N.dedges := fun j => (dedges_of_mem_linkArcs (an j)).2.1
  have er : ∀ j, (rr (j + 1), rr j) ∈ N.dedges := fun j => dedge_symm hN (dedges_of_mem_linkArcs (ar j)).2.1
  refine ⟨hq34, nn 1, nn 5, nn 2, nn 3, nn 4, rr 4, rr 3, rr 2, rfl, rfl, hr5.symm, hr1.symm, rfl, rfl, rfl, rfl,
    rfl, rfl, hxk, hxl, hyk', hyl', hspx' 2 le_rfl (by norm_num), hspx' 3 (by norm_num) (by norm_num),
    hspx' 4 (by norm_num) le_rfl, hspy' 4 (by norm_num) le_rfl, hspy' 3 (by norm_num) (by norm_num),
    hspy' 2 le_rfl (by norm_num), by rw [mink_comm]; exact hlk, en 1, en 2, en 3, en 4,
    by rw [← hr5]; exact er 4, er 3, er 2, by rw [← hr1]; exact er 1,
    (hdist 1 2 (by norm_num) (by norm_num)).symm, hdist 4 5 (by norm_num) (by norm_num),
    by rw [← hr5]; exact rdist 4 5 (by norm_num) (by norm_num),
    by rw [← hr1]; exact (rdist 1 2 (by norm_num) (by norm_num)).symm, hsx, hsy⟩

end Glue

/-! ## (6.2): the bend of `P` along `kl` -/

section Bend

/-- `⟨n(a,b,c), n(d,e,f)⟩` is minus the determinant of the cross Gram matrix `(⟨·,·⟩)` of `(a,b,c)` against
`(d,e,f)`. -/
theorem mink_normal_normal (a b c d e f : Fin 4 → ℝ) : mink (normal a b c) (normal d e f) =
    -(mink a d * (mink b e * mink c f - mink b f * mink c e) - mink a e * (mink b d * mink c f - mink b f * mink c d)
      + mink a f * (mink b d * mink c e - mink b e * mink c d)) := by
  simp [normal, mink, det4_eq]; ring

/-- The bend of `P` along the edge `kl` of the kite: the angle between the normals of the faces `(x, l, k)` and
`(y, k, l)` (each inward: `⟨n, p⟩ = det4 ≥ 0` by the supports). -/
noncomputable def kiteBendN (x y k l : Fin 4 → ℝ) : ℝ :=
  Real.arccos (mink (normal x l k) (normal y k l) /
    Real.sqrt (mink (normal x l k) (normal x l k) * mink (normal y k l) (normal y k l)))

/-- **(6.2)** At the kite (`k, l` at height 1 from `x` and `y`, `λ(k, l) = 2`, `L(x, y)² = q`): the normals have
`⟨ν,ν⟩ = ⟨ν',ν'⟩ = 8`, `⟨ν,ν'⟩ = 16q − 8`, so the bend `β` has `cos β = 2q − 1`, i.e. `q = cos²(β/2)`. With
`Walk.kite_cos` (the own side seen from `z` at `π − β`: `cos = 1 − 2q = −cos β`) this is the text's (6.2). -/
theorem eq_6_2 {x y k l : Fin 4 → ℝ} {q : ℝ} (nx : mink x x = 0) (ny : mink y y = 0) (nk : mink k k = 0)
    (nl : mink l l = 0) (hxy : -mink x y = q) (hxk : -mink x k = 1) (hxl : -mink x l = 1) (hyk : -mink y k = 1)
    (hyl : -mink y l = 1) (hkl : -mink k l = 4) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    mink (normal x l k) (normal x l k) = 8 ∧ mink (normal y k l) (normal y k l) = 8 ∧
      mink (normal x l k) (normal y k l) = 16 * q - 8 ∧ Real.cos (kiteBendN x y k l) = 2 * q - 1 ∧
      q = Real.cos (kiteBendN x y k l / 2) ^ 2 := by
  have xl : mink x l = -1 := by linarith
  have xk : mink x k = -1 := by linarith
  have yk : mink y k = -1 := by linarith
  have yl : mink y l = -1 := by linarith
  have kl : mink k l = -4 := by linarith
  have xy : mink x y = -q := by linarith
  have lx : mink l x = -1 := by rw [mink_comm]; exact xl
  have kx : mink k x = -1 := by rw [mink_comm]; exact xk
  have lk : mink l k = -4 := by rw [mink_comm]; exact kl
  have ly : mink l y = -1 := by rw [mink_comm]; exact yl
  have ky : mink k y = -1 := by rw [mink_comm]; exact yk
  have e1 : mink (normal x l k) (normal x l k) = 8 := by
    rw [mink_normal_self]; simp only [nx, nl, nk, xl, xk, lk, kl, lx, kx]; ring
  have e2 : mink (normal y k l) (normal y k l) = 8 := by
    rw [mink_normal_self]; simp only [ny, nl, nk, yk, yl, kl, lk]; ring
  have e3 : mink (normal x l k) (normal y k l) = 16 * q - 8 := by
    rw [mink_normal_normal]; simp only [nl, nk, xy, xk, xl, ly, lk, ky, kl]; ring
  have hc : Real.cos (kiteBendN x y k l) = 2 * q - 1 := by
    rw [kiteBendN, e1, e2, e3, show (8 : ℝ) * 8 = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (16 * q - 8) / 8 = 2 * q - 1 by ring]
    exact Real.cos_arccos (by linarith) (by linarith)
  refine ⟨e1, e2, e3, hc, ?_⟩
  rw [Real.cos_sq, show 2 * (kiteBendN x y k l / 2) = kiteBendN x y k l by ring, hc]; ring

end Bend

end

end IdealPrime.Informal
