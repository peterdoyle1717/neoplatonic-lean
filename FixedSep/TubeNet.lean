import FixedSep.Tube
import FixedSep.Cocycle

/-!
# The tube on the net (E4, part 3): the faces at the seams and the reference defect

Part 2 (`tube_placed`) bounds the trial's angles on the lattice faces at the two seams of the band. Here the band is
carried to the net through its labelling `bandLabel` (the band's lattice chart modulo the period `c`): the faces of
`N` at the seam labels are counted, reference angles `θ` are defined on all faces of `N` (proof §4: the chord angles
of `devX A B` on the images of two-sided deep band faces, of the uniformizer elsewhere), their defect at a band label
is the lattice model's `refDefect2`, and the trial's squared angle errors against `θ` on the seam faces sum to
`O(ℓ⁻⁵)` (proof §5, "Seams").

* `exists_face_rot`, `rowAngle_rot`, `chordAngle_rot`, `angle_rot`: a face in a lattice chart's domain is a face of
  `N` up to rotation, and angles move with the rotation;
* `faceVertex_inj`, `sum_ite_faceVertex`, `dedge_mem`, `eq_of_faceVertex`, `arc_of_faceVertex`: a face of a closed
  oriented net has distinct corners and is determined by one directed edge;
* `star_chart_faces`, `star_sum_chart`, `exists_sector_of_face`: at an interior chart vertex `v` whose label has
  degree six, the six sectors of `v` label the six faces of `N` at that label, so sums over those faces are sums
  over the sectors;
* `countP_le_sum`, `rotAt_isSome_iff`, `countP_faces_at`, `length_filter_touch_le`: the faces of `N` touching a set
  of labels number at most the sum of their degrees;
* `rot_eq_zero_of_corner`, `band_face_unique`: a face of `N` that is the image of a band face comes from one lattice
  face modulo `c`, with one rotation;
* `fH_transFace`, `deep2_transFace_zsmul`: depth under translation; two-sided depth is invariant under the period;
* `exists_band_sector`, `length_faces_seam_lt`: a face at the label of a band point at height `< Y − 1` is the image
  of a sector face of that point; fewer than `20ℓ` faces of `N` touch the labels of a seam inside the band;
* `exists_band_ref`, `tube_ref_defect`: the reference angles, and their defect at a band label equal to
  `refDefect2`;
* `seam_face_cover`, `sum_fin3_add_right`, `seam_face_angle`, `seam_face_sin`, `seam_face_sq_le`: the trial on a face
  at the seam labels, through its band preimage and `tube_placed`'s face bound;
* `sum_map_ite_const`, `ite_le_two`: two facts on sums of lists;
* `tube_net`: the statement of record.
-/

set_option autoImplicit false

namespace FixedSep.TubeNet

noncomputable section

open FixedSep Net Complex Fin.NatCast Seam LatChart LatDev LatBand FixedSep.EdgeForm FixedSep.SeamBand
  FixedSep.SeamAssembly FixedSep.SeamLoad DiscBound FixedSep.Tube
open scoped Real

variable {N : Net}

theorem exists_face_rot (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {F : LatFace} (hF : F ∈ 𝓡) :
    ∃ g ∈ N.faces, ∃ r : Fin 3, ∀ i, N.faceVertex g (i + r) = φ (corner F i) := by
  rcases (mem_linkArcs_iff hN).1 (hφ F hF).2 with h | h | h
  · exact ⟨_, h, 0, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨_, h, 1, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨_, h, 2, fun i => by fin_cases i <;> rfl⟩

theorem rowAngle_rot {ι κ : Type*} {g : κ × κ × κ} {F : ι × ι × ι} {φ : ι → κ} {r : Fin 3}
    (h : ∀ i, corner g (i + r) = φ (corner F i)) (q : κ → ℝ) (j : Fin 3) :
    rowAngle q g (j + r) = rowAngle (q ∘ φ) F j := by
  unfold rowAngle
  rw [show j + r + 1 = (j + 1) + r by abel, show j + r + 2 = (j + 2) + r by abel, h, h, h]
  rfl

theorem chordAngle_rot {ι κ : Type*} {g : κ × κ × κ} {F : ι × ι × ι} {φ : ι → κ} {r : Fin 3}
    (h : ∀ i, corner g (i + r) = φ (corner F i)) (P : κ → ℂ) (j : Fin 3) :
    chordAngle P g (j + r) = chordAngle (P ∘ φ) F j := by
  unfold chordAngle
  rw [show j + r + 1 = (j + 1) + r by abel, show j + r + 2 = (j + 2) + r by abel, h, h, h]
  rfl

theorem angle_rot {g : Fin N.V × Fin N.V × Fin N.V} {F : LatFace} {φ : ℤ × ℤ → Fin N.V}
    {r : Fin 3} (h : ∀ i, N.faceVertex g (i + r) = φ (corner F i)) (q : Fin N.V → ℝ) (j : Fin 3) :
    N.angle q g (j + r) = rowAngle (q ∘ φ) F j :=
  rowAngle_rot h q j

theorem faceVertex_inj (hN : N.ClosedOriented) {g : Fin N.V × Fin N.V × Fin N.V}
    (hg : g ∈ N.faces) {i j : Fin 3} (h : N.faceVertex g i = N.faceVertex g j) : i = j := by
  obtain ⟨h1, h2, h3⟩ := (closedOriented_parts hN).2.2 g hg
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›

theorem sum_ite_faceVertex (hN : N.ClosedOriented) {g : Fin N.V × Fin N.V × Fin N.V}
    (hg : g ∈ N.faces) {y : Fin N.V} {p : Fin 3} (hp : N.faceVertex g p = y) (G : Fin 3 → ℝ) :
    (∑ j, if N.faceVertex g j = y then G j else 0) = G p := by
  rw [Fintype.sum_eq_single p fun j hj => if_neg fun e => hj (faceVertex_inj hN hg (e.trans hp.symm)),
    if_pos hp]

theorem dedge_mem (g : Fin N.V × Fin N.V × Fin N.V) (i : Fin 3) :
    (N.faceVertex g i, N.faceVertex g (i + 1)) ∈ [(g.1, g.2.1), (g.2.1, g.2.2), (g.2.2, g.1)] := by
  fin_cases i <;> simp [Net.faceVertex]

theorem eq_of_faceVertex (hN : N.ClosedOriented) {g g' : Fin N.V × Fin N.V × Fin N.V}
    (hg : g ∈ N.faces) (hg' : g' ∈ N.faces) {i i' : Fin 3}
    (h0 : N.faceVertex g i = N.faceVertex g' i')
    (h1 : N.faceVertex g (i + 1) = N.faceVertex g' (i' + 1)) : g = g' := by
  refine face_eq_of_dedge hN hg hg' (dedge_mem g i) ?_
  rw [h0, h1]
  exact dedge_mem g' i'

theorem arc_of_faceVertex (hN : N.ClosedOriented) {g : Fin N.V × Fin N.V × Fin N.V}
    (hg : g ∈ N.faces) (a : Fin 3) :
    (N.faceVertex g (a + 1), N.faceVertex g (a + 2)) ∈ N.linkArcs (N.faceVertex g a) := by
  have h0 : (g.2.1, g.2.2) ∈ N.linkArcs g.1 := (mem_linkArcs_iff hN).2 (Or.inl hg)
  have h1 := (mem_linkArcs_rotate hN).1 h0
  have h2 := (mem_linkArcs_rotate hN).1 h1
  fin_cases a
  · exact h0
  · exact h1
  · exact h2

/-- **The faces at an interior chart vertex**: at an interior vertex `v` of a lattice chart whose
label has degree six, the six sectors of `v` label six distinct faces of `N`, and every face of `N`
at `φ v` is one of them. -/
theorem star_chart_faces (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {v : ℤ × ℤ} (hv : v ∈ latInt 𝓡) (h6 : N.deg (φ v) = 6) :
    ∃ gk : Fin 6 → Fin N.V × Fin N.V × Fin N.V, ∃ rk : Fin 6 → Fin 3,
      (∀ k, gk k ∈ N.faces) ∧
      (∀ k i, N.faceVertex (gk k) (i + rk k) = φ (corner (sector v k).1 i)) ∧
      Function.Injective gk ∧
      ∀ g ∈ N.faces, ∀ a : Fin 3, N.faceVertex g a = φ v → ∃ k, g = gk k := by
  have hN := h.1
  choose gk hgk rk hrk using fun k : Fin 6 => exists_face_rot hN hφ (hv k)
  have hpos : ∀ k, N.faceVertex (gk k) ((sector v k).2 + rk k) = φ v := fun k => by
    rw [hrk, (corner_sector v k).1]
  have hnext : ∀ k, N.faceVertex (gk k) ((sector v k).2 + rk k + 1) = φ (v + ustep k) :=
    fun k => by rw [show (sector v k).2 + rk k + 1 = ((sector v k).2 + 1) + rk k by abel, hrk,
      (corner_sector v k).2.1]
  have hnext2 : ∀ k, N.faceVertex (gk k) ((sector v k).2 + rk k + 2) = φ (v + ustep (k + 1)) :=
    fun k => by rw [show (sector v k).2 + rk k + 2 = ((sector v k).2 + 2) + rk k by abel, hrk,
      (corner_sector v k).2.2]
  obtain ⟨k₀, hk₀6, hk₀⟩ := exists_lv_eq hN hφ hv (h.2.1 _)
  rw [h6] at hk₀6
  have hlv6 : ∀ n : ℕ, N.lv (φ v) (n + 6) = N.lv (φ v) n := fun n => by
    rw [lv_eq_lv_iff hN (h.2.1 _), h6]
    omega
  have hval : ∀ k : Fin 6, N.lv (φ v) (k₀ + k.val) = φ (v + ustep k) := fun k => by
    rw [hk₀, Fin.cast_val_eq_self]
  refine ⟨gk, rk, hgk, hrk, ?_, ?_⟩
  · intro k k' e
    have hp : (sector v k).2 + rk k = (sector v k').2 + rk k' := by
      refine faceVertex_inj hN (hgk k') ?_
      rw [← e, hpos k, ← hpos k', e]
    have h1 : φ (v + ustep k) = φ (v + ustep k') := by
      rw [← hnext k, ← hnext k', hp, e]
    rw [← hval, ← hval, lv_eq_lv_iff hN (h.2.1 _), h6] at h1
    exact Fin.ext (by omega)
  · intro g hg a ha
    have harc := arc_of_faceVertex hN hg a
    rw [ha] at harc
    obtain ⟨m, hm, hm1, hm2⟩ := exists_lv_of_mem hN (h.2.1 _) harc
    rw [h6] at hm
    have e1 : N.lv (φ v) (k₀ + (m + 6 - k₀)) = N.lv (φ v) m := by
      rw [show k₀ + (m + 6 - k₀) = m + 6 by omega, hlv6]
    have e2 : N.lv (φ v) (k₀ + (m + 6 - k₀ + 1)) = N.lv (φ v) (m + 1) := by
      rw [show k₀ + (m + 6 - k₀ + 1) = (m + 1) + 6 by omega, hlv6]
    rw [hk₀] at e1 e2
    set K : Fin 6 := ((m + 6 - k₀ : ℕ) : Fin 6) with hK
    have hK1 : (((m + 6 - k₀ + 1 : ℕ)) : Fin 6) = K + 1 := by rw [hK]; push_cast; rfl
    rw [hK1] at e2
    refine ⟨K, eq_of_faceVertex hN hg (hgk K) (i := a + 1) (i' := (sector v K).2 + rk K + 1) ?_ ?_⟩
    · rw [hnext K, e1, hm1]
    · rw [show a + 1 + 1 = a + 2 by abel, show (sector v K).2 + rk K + 1 + 1 =
        (sector v K).2 + rk K + 2 by abel, hnext2 K, e2, hm2]

/-- **The star of an interior chart vertex on the net**: a sum over the faces of `N` at `φ v` is a
sum over the six sectors of `v`. -/
theorem star_sum_chart (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {v : ℤ × ℤ} (hv : v ∈ latInt 𝓡) (h6 : N.deg (φ v) = 6)
    (G : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ) (G' : LatFace → Fin 3 → ℝ)
    (hG : ∀ k : Fin 6, ∀ g ∈ N.faces, ∀ r : Fin 3,
      (∀ i, N.faceVertex g (i + r) = φ (corner (sector v k).1 i)) →
      G g ((sector v k).2 + r) = G' (sector v k).1 (sector v k).2) :
    (N.faces.map fun g => ∑ j, if N.faceVertex g j = φ v then G g j else 0).sum =
      ∑ k : Fin 6, G' (sector v k).1 (sector v k).2 := by
  classical
  have hN := h.1
  obtain ⟨gk, rk, hgk, hrk, hinj, hcover⟩ := star_chart_faces h hφ hv h6
  have hpos : ∀ k, N.faceVertex (gk k) ((sector v k).2 + rk k) = φ v := fun k => by
    rw [hrk, (corner_sector v k).1]
  rw [← List.sum_toFinset _ (faces_nodup hN)]
  rw [← Finset.sum_subset (s₁ := Finset.univ.image gk) (fun g hg => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hg
      exact List.mem_toFinset.2 (hgk k)) (fun g hg hng => by
      refine Finset.sum_eq_zero fun j _ => if_neg fun e => hng ?_
      obtain ⟨k, rfl⟩ := hcover g (List.mem_toFinset.1 hg) j e
      exact Finset.mem_image_of_mem _ (Finset.mem_univ k))]
  rw [Finset.sum_image fun k _ k' _ e => hinj e]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_ite_faceVertex hN (hgk k) (hpos k)]
  exact hG k (gk k) (hgk k) (rk k) (hrk k)

/-- Every face of `N` at the label of an interior chart vertex `v` of degree six is the face of a
sector of `v`, up to rotation. -/
theorem exists_sector_of_face (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {v : ℤ × ℤ} (hv : v ∈ latInt 𝓡) (h6 : N.deg (φ v) = 6)
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) {a : Fin 3}
    (ha : N.faceVertex g a = φ v) :
    ∃ k : Fin 6, ∃ r : Fin 3, ∀ i, N.faceVertex g (i + r) = φ (corner (sector v k).1 i) := by
  obtain ⟨gk, rk, -, hrk, -, hcover⟩ := star_chart_faces h hφ hv h6
  obtain ⟨k, rfl⟩ := hcover g hg a ha
  exact ⟨k, rk k, hrk k⟩

/-! ## The faces at a set of labels -/

theorem countP_le_sum {α β : Type*} (l : List α) (S : Finset β) (P : α → Bool) (Q : β → α → Bool)
    (h : ∀ x ∈ l, P x = true → ∃ y ∈ S, Q y x = true) :
    l.countP P ≤ ∑ y ∈ S, l.countP (Q y) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih' := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [List.countP_cons, Finset.sum_add_distrib]
    refine add_le_add ih' ?_
    split_ifs with hx
    · obtain ⟨y, hy, hQ⟩ := h x List.mem_cons_self hx
      calc 1 = (if Q y x = true then 1 else 0) := by rw [if_pos hQ]
        _ ≤ ∑ y ∈ S, if Q y x = true then 1 else 0 :=
          Finset.single_le_sum (f := fun y => if Q y x = true then 1 else 0)
            (fun _ _ => Nat.zero_le _) hy
    · exact Nat.zero_le _

theorem rotAt_isSome_iff (y : Fin N.V) (g : Fin N.V × Fin N.V × Fin N.V) :
    (N.rotAt y g).isSome = true ↔ ∃ j, N.faceVertex g j = y := by
  obtain ⟨a, b, c⟩ := g
  unfold Net.rotAt
  constructor
  · intro hs
    split_ifs at hs with h1 h2 h3
    · exact ⟨0, h1⟩
    · exact ⟨1, h2⟩
    · exact ⟨2, h3⟩
    · simp at hs
  · rintro ⟨j, hj⟩
    fin_cases j <;> simp only [Net.faceVertex] at hj <;> split_ifs <;> simp_all

/-- The faces of `N` at a vertex are as many as its degree. -/
theorem countP_faces_at (hN : N.ClosedOriented) (y : Fin N.V) :
    N.faces.countP (fun g => decide (∃ j, N.faceVertex g j = y)) = N.deg y := by
  rw [← length_linkArcs hN, Net.linkArcs, List.length_filterMap_eq_countP]
  refine List.countP_congr fun g _ => ?_
  rw [rotAt_isSome_iff, decide_eq_true_iff]

/-- **The faces at a set of labels**: at most the sum of the degrees. -/
theorem length_filter_touch_le (hN : N.ClosedOriented) (S : Finset (Fin N.V)) :
    (N.faces.filter fun g => decide (∃ j, N.faceVertex g j ∈ S)).length ≤ ∑ y ∈ S, N.deg y := by
  rw [← List.countP_eq_length_filter]
  refine (countP_le_sum N.faces S _ (fun y g => decide (∃ j, N.faceVertex g j = y))
    fun g _ hg => ?_).trans (Finset.sum_le_sum fun y _ => (countP_faces_at hN y).le)
  obtain ⟨j, hj⟩ := of_decide_eq_true hg
  exact ⟨_, hj, decide_eq_true ⟨j, rfl⟩⟩

/-! ## A face of the band determines its lattice face modulo the period -/

theorem rot_eq_zero_of_corner {G G' : LatFace} (hG : IsLatFace G) (hG' : IsLatFace G') {s : Fin 3}
    (h : ∀ i, corner G' i = corner G (i + s)) : s = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  obtain ⟨p, r, rfl | rfl⟩ := hG <;> obtain ⟨p', r', rfl | rfl⟩ := hG' <;> fin_cases s <;>
    simp_all [upFace, downFace, Prod.ext_iff] <;> omega

/-- **A face of `N` on the band comes from one lattice face modulo `c`**, with one rotation. -/
theorem band_face_unique {x₀ : Fin N.V} {k₀ : ℕ} {R : ℝ} {c : ℤ × ℤ} (hc2 : 2 < ‖latZ c‖)
    (hR : 1 ≤ R) {Y : ℝ} (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c)
    {F F' : LatFace} (hF : F ∈ bandFaces c Y) (hF' : F' ∈ bandFaces c Y)
    {g : Fin N.V × Fin N.V × Fin N.V} {r r' : Fin 3}
    (hr : ∀ i, N.faceVertex g (i + r) = bandLabel N x₀ k₀ c (corner F i))
    (hr' : ∀ i, N.faceVertex g (i + r') = bandLabel N x₀ k₀ c (corner F' i)) :
    r' = r ∧ ∃ n : ℤ, F' = transFace F (n • c) := by
  have hc : 0 < ‖latZ c‖ := by linarith
  have hmod := hmod_band (x₀ := x₀) (k₀ := k₀) hc hR hband hembc
  have hlab : ∀ i, bandLabel N x₀ k₀ c (corner F' i) =
      bandLabel N x₀ k₀ c (corner F (i + (r' - r))) := fun i => by
    rw [← hr', ← hr, show i + (r' - r) + r = i + r' by abel]
  have hn : ∀ i, ∃ n : ℤ, corner F' i - corner F (i + (r' - r)) = n • c := fun i =>
    hmod _ ⟨F', hF', i, rfl⟩ _ ⟨F, hF, _, rfl⟩ (hlab i)
  choose n hn using hn
  have hz : ∀ i, latZ (corner F' i) = latZ (corner F (i + (r' - r))) + (n i : ℂ) * latZ c := fun i => by
    rw [← latZ_zsmul, ← hn i, latZ_sub]
    ring
  have hneq : ∀ i i', n i = n i' := by
    intro i i'
    by_contra hne
    have h1 : (1 : ℝ) ≤ |((n i - n i' : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
    have e : ((n i - n i' : ℤ) : ℂ) * latZ c = (latZ (corner F' i) - latZ (corner F' i')) -
        (latZ (corner F (i + (r' - r))) - latZ (corner F (i' + (r' - r)))) := by
      rw [hz, hz]
      push_cast
      ring
    have hb := norm_sub_le (latZ (corner F' i) - latZ (corner F' i'))
      (latZ (corner F (i + (r' - r))) - latZ (corner F (i' + (r' - r))))
    rw [← e, norm_mul, Complex.norm_intCast] at hb
    have := norm_latZ_corner_sub_le hF'.1 i i'
    have := norm_latZ_corner_sub_le hF.1 (i + (r' - r)) (i' + (r' - r))
    nlinarith [norm_nonneg (latZ c)]
  have hcorner : ∀ i, corner F' i = corner (transFace F (n 0 • c)) (i + (r' - r)) := fun i => by
    rw [corner_transFace, ← hneq i 0, ← hn i]
    abel
  have hs := rot_eq_zero_of_corner (isLatFace_transFace hF.1 _) hF'.1 hcorner
  refine ⟨by rw [← sub_eq_zero]; exact hs, n 0, ?_⟩
  rw [hs] at hcorner
  have e0 := hcorner 0
  have e1 := hcorner 1
  have e2 := hcorner 2
  simp only [add_zero, corner_zero, corner_one, corner_two] at e0 e1 e2
  exact Prod.ext e0 (Prod.ext e1 e2)

/-! ## The band: depth under the period, the faces at band points, the count at a seam -/

theorem fH_transFace (c : ℤ × ℤ) (F : LatFace) (t : ℤ × ℤ) :
    fH c (transFace F t) = fH c F + 3 * cH c t := by
  simp only [fH, transFace, cH_add]
  ring

/-- Two-sided depth is invariant under the period. -/
theorem deep2_transFace_zsmul (c : ℤ × ℤ) (T Tf : ℤ) (F : LatFace) (n : ℤ) :
    Deep2 c T Tf (transFace F (n • c)) ↔ Deep2 c T Tf F := by
  unfold Deep2
  rw [fH_transFace, cH_zsmul, cH_self, mul_zero, mul_zero, add_zero]

/-- A face of `N` at the label of a point `v` of the band at height `< Y − 1` is the image of a
sector face of `v`, a face of the band, up to rotation. -/
theorem exists_band_sector (h : N.IsTriSurface) {x₀ : Fin N.V} {k₀ : ℕ} (h6 : N.deg x₀ = 6)
    {R : ℝ} (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2) {v : ℤ × ℤ}
    (hv : |bandY c (latZ v)| + 1 < Y) {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces)
    {a : Fin 3} (ha : N.faceVertex g a = bandLabel N x₀ k₀ c v) :
    ∃ k : Fin 6, ∃ r : Fin 3, (sector v k).1 ∈ bandFaces c Y ∧
      ∀ i, N.faceVertex g (i + r) = bandLabel N x₀ k₀ c (corner (sector v k).1 i) := by
  have hvI := mem_latInt_band hc hv
  obtain ⟨k, r, hr⟩ := exists_sector_of_face h (isLatChart_band h h6 hcone hc hcR hclose hband)
    hvI (deg_bandLabel h h6 hcone hc hcR hband (by linarith)) hg ha
  exact ⟨k, r, hvI k, hr⟩

/-- Fewer than `20ℓ` faces of `N` touch the labels of a seam of the band: six faces at each of
fewer than `10ℓ/3` labels. -/
theorem length_faces_seam_lt (h : N.IsTriSurface) {x₀ : Fin N.V} {k₀ : ℕ} (h6 : N.deg x₀ = 6)
    {R : ℝ} (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2) {c' : ℤ × ℤ} (hc' : c' ≠ 0)
    (hℓ' : ellOf c'.1 c'.2 = ‖latZ c‖)
    (hper : ∀ v, bandLabel N x₀ k₀ c (v + c') = bandLabel N x₀ k₀ c v) {T : ℤ}
    (hY : ∀ v, IsSeam c' T v → |bandY c (latZ v)| ≤ Y) :
    ((N.faces.filter fun g =>
      decide (∃ j, N.faceVertex g j ∈ seamSet (bandLabel N x₀ k₀ c) c' T)).length : ℝ) <
      20 * ‖latZ c‖ := by
  have h1 := length_filter_touch_le h.1 (seamSet (bandLabel N x₀ k₀ c) c' T)
  have h2 : ∑ y ∈ seamSet (bandLabel N x₀ k₀ c) c' T, N.deg y =
      ∑ _y ∈ seamSet (bandLabel N x₀ k₀ c) c' T, 6 := Finset.sum_congr rfl fun y hy => by
    obtain ⟨v, hv, rfl⟩ := mem_seamSet.1 hy
    exact deg_bandLabel h h6 hcone hc hcR hband (hY v hv)
  rw [h2, Finset.sum_const, smul_eq_mul] at h1
  have h3 := card_seamSet_lt (T := T) hc' hper
  rw [hℓ'] at h3
  have h4 : ((N.faces.filter fun g =>
      decide (∃ j, N.faceVertex g j ∈ seamSet (bandLabel N x₀ k₀ c) c' T)).length : ℝ) ≤
      ((seamSet (bandLabel N x₀ k₀ c) c' T).card : ℝ) * 6 := by exact_mod_cast h1
  linarith

/-! ## The reference angles of the tube on the net -/

/-- **Reference angles from the band.** For a property `D` of lattice faces, angles `P` on them
invariant under the period, and any angles `Q` on the faces of `N`: some `θ` takes the value
`P F j` at corner `j + r` of every face that is the image of a band face `F` with property `D`
under rotation `r`, and equals `Q` on every face that is no such image. -/
theorem exists_band_ref {x₀ : Fin N.V} {k₀ : ℕ} {R : ℝ} {c : ℤ × ℤ} (hc2 : 2 < ‖latZ c‖)
    (hR : 1 ≤ R) {Y : ℝ} (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c)
    (D : LatFace → Prop) (P : LatFace → Fin 3 → ℝ)
    (hP : ∀ (F : LatFace) (n : ℤ) (j : Fin 3), P (transFace F (n • c)) j = P F j)
    (Q : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ) :
    ∃ θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ,
      (∀ F ∈ bandFaces c Y, D F → ∀ (g : Fin N.V × Fin N.V × Fin N.V) (r : Fin 3),
        (∀ i, N.faceVertex g (i + r) = bandLabel N x₀ k₀ c (corner F i)) →
        ∀ j, θ g (j + r) = P F j) ∧
      ∀ g : Fin N.V × Fin N.V × Fin N.V, (∀ F ∈ bandFaces c Y, D F → ∀ r : Fin 3,
        ¬∀ i, N.faceVertex g (i + r) = bandLabel N x₀ k₀ c (corner F i)) → θ g = Q g := by
  classical
  refine ⟨fun g j => if hg : ∃ F ∈ bandFaces c Y, D F ∧ ∃ r : Fin 3,
      ∀ i, N.faceVertex g (i + r) = bandLabel N x₀ k₀ c (corner F i) then
      P hg.choose (j - hg.choose_spec.2.2.choose) else Q g j, ?_, ?_⟩
  · intro F hF hDF g r hr j
    have hg : ∃ F ∈ bandFaces c Y, D F ∧ ∃ r : Fin 3,
        ∀ i, N.faceVertex g (i + r) = bandLabel N x₀ k₀ c (corner F i) := ⟨F, hF, hDF, r, hr⟩
    dsimp only
    rw [dif_pos hg]
    obtain ⟨e1, n, e2⟩ := band_face_unique hc2 hR hband hembc hg.choose_spec.1 hF
      hg.choose_spec.2.2.choose_spec hr
    rw [e2, hP, e1, add_sub_cancel_right]
  · intro g hg
    funext j
    exact dif_neg fun ⟨F, hF, hDF, r, hr⟩ => hg F hF hDF r hr

/-- **The reference defect of the tube on the net.** Let `θ` be the chord angles of `devX A B` on
the image of every two-sided deep band face and the chord angles of the uniformizer on every other
face. At the label of a point `v` of the band at height `< Y − 1`, the reference defect of `θ` is
the two-sided reference defect `refDefect2` of the lattice model at `v`. -/
theorem tube_ref_defect (h : N.IsTriSurface) {f : N.FlatPt → ℂ} {x₀ : Fin N.V} {k₀ : ℕ}
    (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc2 : 2 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c)
    {T Tf : ℤ} {A B : ℂ} {θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ}
    (hθD : ∀ F ∈ bandFaces c Y, Deep2 c T Tf F → ∀ (g : Fin N.V × Fin N.V × Fin N.V) (r : Fin 3),
      (∀ i, N.faceVertex g (i + r) = bandLabel N x₀ k₀ c (corner F i)) →
      ∀ j, θ g (j + r) = chordAngle (devX A B) F j)
    (hθZ : ∀ g : Fin N.V × Fin N.V × Fin N.V, (∀ F ∈ bandFaces c Y, Deep2 c T Tf F →
      ∀ r : Fin 3, ¬∀ i, N.faceVertex g (i + r) = bandLabel N x₀ k₀ c (corner F i)) →
      θ g = chordAngle (fun x => f (N.vtxPt h.1 x)) g)
    {v : ℤ × ℤ} (hv : |bandY c (latZ v)| + 1 < Y) :
    (N.faces.map fun g => ∑ j, if N.faceVertex g j = bandLabel N x₀ k₀ c v then θ g j else 0).sum -
      2 * π = refDefect2 (latModel h.1 f x₀ k₀ c) (devX A B) c T Tf v := by
  have hc : 0 < ‖latZ c‖ := by linarith
  have hR : 1 ≤ R := by linarith [norm_nonneg (latZ c)]
  have hvI := mem_latInt_band hc hv
  unfold refDefect2
  congr 1
  refine star_sum_chart h (isLatChart_band h h6 hcone hc hcR hclose hband) hvI
    (deg_bandLabel h h6 hcone hc hcR hband (by linarith)) θ
    (fun F j => if Deep2 c T Tf F then chordAngle (devX A B) F j
      else chordAngle (latModel h.1 f x₀ k₀ c) F j) fun k g _ r hr => ?_
  beta_reduce
  by_cases hD : Deep2 c T Tf (sector v k).1
  · rw [if_pos hD]
    exact hθD _ (hvI k) hD g r hr _
  · have hnot : ∀ F ∈ bandFaces c Y, Deep2 c T Tf F → ∀ r' : Fin 3,
        ¬∀ i, N.faceVertex g (i + r') = bandLabel N x₀ k₀ c (corner F i) := by
      intro F hF hDF r' hr'
      obtain ⟨-, n, e⟩ := band_face_unique hc2 hR hband hembc (hvI k) hF hr hr'
      rw [e, deep2_transFace_zsmul] at hDF
      exact hD hDF
    rw [if_neg hD, hθZ g hnot, chordAngle_rot hr]
    congr 1
    funext u
    simp only [Function.comp_apply, latModel, latChart_latZ_vtxPt]

/-! ## The faces at the seam labels -/

/-- Every face of `N` at a label of a seam inside the band is the image of a band face with a
corner on that seam. -/
theorem seam_face_cover (h : N.IsTriSurface) {x₀ : Fin N.V} {k₀ : ℕ} (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2) {c' : ℤ × ℤ} {T' : ℤ}
    (hin : ∀ v, IsSeam c' T' v → |bandY c (latZ v)| + 1 < Y)
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces)
    (hS : ∃ j, N.faceVertex g j ∈ seamSet (bandLabel N x₀ k₀ c) c' T') :
    ∃ F ∈ bandFaces c Y, ∃ i₀ : Fin 3, IsSeam c' T' (corner F i₀) ∧
      ∃ r : Fin 3, ∀ i, N.faceVertex g (i + r) = bandLabel N x₀ k₀ c (corner F i) := by
  obtain ⟨j₀, hj₀⟩ := hS
  obtain ⟨v, hv, hφv⟩ := mem_seamSet.1 hj₀
  obtain ⟨k, r, hFb, hr⟩ :=
    exists_band_sector h h6 hcone hc hcR hclose hband (hin v hv) hg hφv.symm
  exact ⟨_, hFb, (sector v k).2, by rw [(corner_sector v k).1]; exact hv, r, hr⟩

theorem sum_fin3_add_right (G : Fin 3 → ℝ) (r : Fin 3) : ∑ j, G (j + r) = ∑ j, G j :=
  Equiv.sum_comp (Equiv.addRight r) G

/-- The trial's angles on a face at the seam labels, against the chord angles of `devX A B` on its
band preimage, from `tube_placed`'s face bound. -/
theorem seam_face_angle (h : N.IsTriSurface) {x₀ : Fin N.V} {k₀ : ℕ} (h6 : N.deg x₀ = 6)
    {R : ℝ} (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2) {c' : ℤ × ℤ} {T' : ℤ}
    (hin : ∀ v, IsSeam c' T' v → |bandY c (latZ v)| + 1 < Y) {A B : ℂ} {a : ℝ}
    {w : Fin N.V → ℝ}
    (hface : ∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam c' T' (corner F i₀) →
      ∀ t : ℤ × ℤ → ℝ,
      (∀ i, t (corner F i) = w (bandLabel N x₀ k₀ c (corner F i)) ∨
        t (corner F i) = rowX A B (corner F i) + a) →
      ∀ j, 9 * √3 / 32 ≤ Real.sin (rowAngle t F j) ∧
        |rowAngle t F j - chordAngle (devX A B) F j| ≤ 9200 / ‖latZ c‖ ^ 3)
    {q : Fin N.V → ℝ}
    (hq : ∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam c' T' (corner F i₀) → ∀ i,
      q (bandLabel N x₀ k₀ c (corner F i)) = w (bandLabel N x₀ k₀ c (corner F i)) ∨
        q (bandLabel N x₀ k₀ c (corner F i)) = rowX A B (corner F i) + a)
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces)
    (hS : ∃ j, N.faceVertex g j ∈ seamSet (bandLabel N x₀ k₀ c) c' T') :
    ∃ F ∈ bandFaces c Y, ∃ r : Fin 3,
      (∀ i, N.faceVertex g (i + r) = bandLabel N x₀ k₀ c (corner F i)) ∧
      ∀ j, 9 * √3 / 32 ≤ Real.sin (N.angle q g (j + r)) ∧
        |N.angle q g (j + r) - chordAngle (devX A B) F j| ≤ 9200 / ‖latZ c‖ ^ 3 := by
  obtain ⟨F, hF, i₀, hi₀, r, hr⟩ :=
    seam_face_cover h h6 hcone hc hcR hclose hband hin hg hS
  refine ⟨F, hF, r, hr, fun j => ?_⟩
  rw [angle_rot hr]
  exact hface F hF.1 i₀ hi₀ (q ∘ bandLabel N x₀ k₀ c) (hq F hF.1 i₀ hi₀) j

/-- The sines of the trial on a face at the seam labels. -/
theorem seam_face_sin (h : N.IsTriSurface) {x₀ : Fin N.V} {k₀ : ℕ} (h6 : N.deg x₀ = 6)
    {R : ℝ} (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2) {c' : ℤ × ℤ} {T' : ℤ}
    (hin : ∀ v, IsSeam c' T' v → |bandY c (latZ v)| + 1 < Y) {A B : ℂ} {a : ℝ}
    {w : Fin N.V → ℝ}
    (hface : ∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam c' T' (corner F i₀) →
      ∀ t : ℤ × ℤ → ℝ,
      (∀ i, t (corner F i) = w (bandLabel N x₀ k₀ c (corner F i)) ∨
        t (corner F i) = rowX A B (corner F i) + a) →
      ∀ j, 9 * √3 / 32 ≤ Real.sin (rowAngle t F j) ∧
        |rowAngle t F j - chordAngle (devX A B) F j| ≤ 9200 / ‖latZ c‖ ^ 3)
    {q : Fin N.V → ℝ}
    (hq : ∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam c' T' (corner F i₀) → ∀ i,
      q (bandLabel N x₀ k₀ c (corner F i)) = w (bandLabel N x₀ k₀ c (corner F i)) ∨
        q (bandLabel N x₀ k₀ c (corner F i)) = rowX A B (corner F i) + a)
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces)
    (hS : ∃ j, N.faceVertex g j ∈ seamSet (bandLabel N x₀ k₀ c) c' T') (j : Fin 3) :
    9 * √3 / 32 ≤ Real.sin (N.angle q g j) := by
  obtain ⟨F, -, r, -, hb⟩ :=
    seam_face_angle h h6 hcone hc hcR hclose hband hin hface hq hg hS
  have := (hb (j - r)).1
  rwa [sub_add_cancel] at this

/-- On a face at the seam labels that is the image of a two-sided deep band face, the squared
angle errors of the trial against `θ` sum to at most `3 (9200/ℓ³)²`. -/
theorem seam_face_sq_le (h : N.IsTriSurface) {x₀ : Fin N.V} {k₀ : ℕ} (h6 : N.deg x₀ = 6)
    {R : ℝ} (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc2 : 2 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c)
    {c' : ℤ × ℤ} {T' : ℤ} (hin : ∀ v, IsSeam c' T' v → |bandY c (latZ v)| + 1 < Y)
    {T Tf : ℤ} {A B : ℂ} {a : ℝ} {w : Fin N.V → ℝ}
    (hface : ∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam c' T' (corner F i₀) →
      ∀ t : ℤ × ℤ → ℝ,
      (∀ i, t (corner F i) = w (bandLabel N x₀ k₀ c (corner F i)) ∨
        t (corner F i) = rowX A B (corner F i) + a) →
      ∀ j, 9 * √3 / 32 ≤ Real.sin (rowAngle t F j) ∧
        |rowAngle t F j - chordAngle (devX A B) F j| ≤ 9200 / ‖latZ c‖ ^ 3)
    {θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ}
    (hθD : ∀ F ∈ bandFaces c Y, Deep2 c T Tf F → ∀ (g : Fin N.V × Fin N.V × Fin N.V) (r : Fin 3),
      (∀ i, N.faceVertex g (i + r) = bandLabel N x₀ k₀ c (corner F i)) →
      ∀ j, θ g (j + r) = chordAngle (devX A B) F j)
    {q : Fin N.V → ℝ}
    (hq : ∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam c' T' (corner F i₀) → ∀ i,
      q (bandLabel N x₀ k₀ c (corner F i)) = w (bandLabel N x₀ k₀ c (corner F i)) ∨
        q (bandLabel N x₀ k₀ c (corner F i)) = rowX A B (corner F i) + a)
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces)
    (hS : ∃ j, N.faceVertex g j ∈ seamSet (bandLabel N x₀ k₀ c) c' T')
    (hdeep : ∃ F ∈ bandFaces c Y, Deep2 c T Tf F ∧ ∃ r : Fin 3,
      ∀ i, N.faceVertex g (i + r) = bandLabel N x₀ k₀ c (corner F i)) :
    ∑ j, (N.angle q g j - θ g j) ^ 2 ≤ 3 * (9200 / ‖latZ c‖ ^ 3) ^ 2 := by
  have hc : 0 < ‖latZ c‖ := by linarith
  have hR : 1 ≤ R := by linarith [norm_nonneg (latZ c)]
  obtain ⟨F, hF, r, hr, hb⟩ :=
    seam_face_angle h h6 hcone hc hcR hclose hband hin hface hq hg hS
  obtain ⟨F', hF', hD', r', hr'⟩ := hdeep
  obtain ⟨-, n, e⟩ := band_face_unique hc2 hR hband hembc hF hF' hr hr'
  rw [e, deep2_transFace_zsmul] at hD'
  rw [← sum_fin3_add_right (fun j => (N.angle q g j - θ g j) ^ 2) r]
  calc ∑ j, (N.angle q g (j + r) - θ g (j + r)) ^ 2
      ≤ ∑ _j : Fin 3, (9200 / ‖latZ c‖ ^ 3) ^ 2 := Finset.sum_le_sum fun j _ => by
        rw [hθD F hF hD' g r hr j]
        exact sq_le_sq' (abs_le.1 (hb j).2).1 (abs_le.1 (hb j).2).2
    _ = 3 * (9200 / ‖latZ c‖ ^ 3) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

theorem sum_map_ite_const {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] (K : ℝ) :
    (l.map fun x => if p x then K else 0).sum = (l.filter fun x => decide (p x)).length * K := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : p x
    · simp only [List.map_cons, List.sum_cons, ih, if_pos hx, List.filter_cons, decide_eq_true hx,
        if_true, List.length_cons]
      push_cast
      ring
    · simp only [List.map_cons, List.sum_cons, ih, if_neg hx, List.filter_cons,
        decide_eq_false hx, Bool.false_eq_true, if_false]
      ring

theorem ite_le_two {A B C : Prop} {_ : Decidable A} {_ : Decidable B} {_ : Decidable C}
    {X K : ℝ} (hK : 0 ≤ K) (hBC : A → B ∨ C) (hX : A → X ≤ K) :
    (if A then X else 0) ≤ (if B then K else 0) + (if C then K else 0) := by
  by_cases hA : A
  · rw [if_pos hA]
    have := hX hA
    rcases hBC hA with hB | hC
    · rw [if_pos hB]
      split_ifs <;> linarith
    · rw [if_pos hC]
      split_ifs <;> linarith
  · rw [if_neg hA]
    split_ifs <;> linarith

/-! ## The tube on the net -/

open Classical in
/-- **The tube on the net** (E4 part 3; proof §5, "Seams", and §4's reference angles). Under the
band hypotheses of `tube_placed` and its placement of the seams, for Lemma P's pair `(A, B)` and
constants `a`, `b` with `tube_placed`'s face bounds at the near and far seam:
- fewer than `20ℓ` faces of `N` touch the labels of each seam;
- there are reference angles `θ` on the faces of `N`: the chord angles of `devX A B` on the image
  of every two-sided deep band face, and the chord angles of the uniformizer on every other face;
- at the label of every point of the band at height `< Y − 1`, the reference defect of `θ` is the
  two-sided reference defect `refDefect2` of the lattice model;
- for every trial on the net taking, at each corner of a lattice face with a corner on the near
  seam, the value of `qOut` or of `rowX A B + a` (on the far seam `qOut + b` or `rowX A B + a`):
  its sines are at least `9√3/32` on every face at the seam labels, and its squared angle errors
  against `θ` on the faces at the seam labels that are images of two-sided deep band faces sum to
  at most `10156800000/ℓ⁵ = 40ℓ · 3 · (9200/ℓ³)²`. -/
theorem tube_net (h : N.IsTriSurface) {f : N.FlatPt → ℂ} {x₀ : Fin N.V} {k₀ : ℕ}
    (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc2 : 2 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c)
    {z₀ : ℂ} {H : ℝ} (hz₀ : -Y + 1 + √3 / 3 ≤ bandY c z₀)
    (hz₀H : bandY c z₀ + H + 1 + √3 / 3 ≤ Y) (hH : 2 * seamHt ‖latZ c‖ + ‖latZ c‖ ≤ H)
    {T Tf : ℤ} (t2 : seamHt ‖latZ c‖ < thrHt c z₀ T) (t3 : thrHt c z₀ T < seamHt ‖latZ c‖ + 1)
    (t4 : H - seamHt ‖latZ c‖ - 1 ≤ thrHt c z₀ (Tf - 1))
    (t5 : thrHt c z₀ (Tf - 1) < H - seamHt ‖latZ c‖) {A B : ℂ} {a b : ℝ}
    (hnear : ∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam c T (corner F i₀) →
      ∀ t : ℤ × ℤ → ℝ,
      (∀ i, t (corner F i) = qOut h.1 f (bandLabel N x₀ k₀ c (corner F i)) ∨
        t (corner F i) = rowX A B (corner F i) + a) →
      ∀ j, 9 * √3 / 32 ≤ Real.sin (rowAngle t F j) ∧
        |rowAngle t F j - chordAngle (devX A B) F j| ≤ 9200 / ‖latZ c‖ ^ 3)
    (hfar : ∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam (-c.1, -c.2) (1 - Tf) (corner F i₀) →
      ∀ t : ℤ × ℤ → ℝ,
      (∀ i, t (corner F i) = qOut h.1 f (bandLabel N x₀ k₀ c (corner F i)) + b ∨
        t (corner F i) = rowX A B (corner F i) + a) →
      ∀ j, 9 * √3 / 32 ≤ Real.sin (rowAngle t F j) ∧
        |rowAngle t F j - chordAngle (devX A B) F j| ≤ 9200 / ‖latZ c‖ ^ 3) :
    ((N.faces.filter fun g =>
        decide (∃ j, N.faceVertex g j ∈ seamSet (bandLabel N x₀ k₀ c) c T)).length : ℝ) <
      20 * ‖latZ c‖ ∧
    ((N.faces.filter fun g => decide (∃ j,
        N.faceVertex g j ∈ seamSet (bandLabel N x₀ k₀ c) (-c.1, -c.2) (1 - Tf))).length : ℝ) <
      20 * ‖latZ c‖ ∧
    ∃ θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ,
      (∀ F ∈ bandFaces c Y, Deep2 c T Tf F → ∀ (g : Fin N.V × Fin N.V × Fin N.V) (r : Fin 3),
        (∀ i, N.faceVertex g (i + r) = bandLabel N x₀ k₀ c (corner F i)) →
        ∀ j, θ g (j + r) = chordAngle (devX A B) F j) ∧
      (∀ g : Fin N.V × Fin N.V × Fin N.V, (∀ F ∈ bandFaces c Y, Deep2 c T Tf F →
        ∀ r : Fin 3, ¬∀ i, N.faceVertex g (i + r) = bandLabel N x₀ k₀ c (corner F i)) →
        θ g = chordAngle (fun x => f (N.vtxPt h.1 x)) g) ∧
      (∀ v : ℤ × ℤ, |bandY c (latZ v)| + 1 < Y →
        (N.faces.map fun g =>
          ∑ j, if N.faceVertex g j = bandLabel N x₀ k₀ c v then θ g j else 0).sum - 2 * π =
          refDefect2 (latModel h.1 f x₀ k₀ c) (devX A B) c T Tf v) ∧
      ∀ q : Fin N.V → ℝ,
        (∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam c T (corner F i₀) → ∀ i,
          q (bandLabel N x₀ k₀ c (corner F i)) = qOut h.1 f (bandLabel N x₀ k₀ c (corner F i)) ∨
            q (bandLabel N x₀ k₀ c (corner F i)) = rowX A B (corner F i) + a) →
        (∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam (-c.1, -c.2) (1 - Tf) (corner F i₀) →
          ∀ i, q (bandLabel N x₀ k₀ c (corner F i)) =
              qOut h.1 f (bandLabel N x₀ k₀ c (corner F i)) + b ∨
            q (bandLabel N x₀ k₀ c (corner F i)) = rowX A B (corner F i) + a) →
        (∀ g ∈ N.faces, (∃ j, N.faceVertex g j ∈ seamSet (bandLabel N x₀ k₀ c) c T ∨
            N.faceVertex g j ∈ seamSet (bandLabel N x₀ k₀ c) (-c.1, -c.2) (1 - Tf)) →
          ∀ j, 9 * √3 / 32 ≤ Real.sin (N.angle q g j)) ∧
        (N.faces.map fun g =>
          if (∃ j, N.faceVertex g j ∈ seamSet (bandLabel N x₀ k₀ c) c T ∨
              N.faceVertex g j ∈ seamSet (bandLabel N x₀ k₀ c) (-c.1, -c.2) (1 - Tf)) ∧
            ∃ F ∈ bandFaces c Y, Deep2 c T Tf F ∧ ∃ r : Fin 3,
              ∀ i, N.faceVertex g (i + r) = bandLabel N x₀ k₀ c (corner F i)
          then ∑ j, (N.angle q g j - θ g j) ^ 2 else 0).sum ≤ 10156800000 / ‖latZ c‖ ^ 5 := by
  have hc : 0 < ‖latZ c‖ := by linarith
  have hℓ1 : 1 ≤ ‖latZ c‖ := by linarith
  have hR : 1 ≤ R := by linarith [norm_nonneg (latZ c)]
  have hin : ∀ v, IsSeam c T v → |bandY c (latZ v)| + 1 < Y :=
    fun v hv => abs_bandY_add_one_lt_near hℓ1 hz₀ hz₀H hH t2 t3 hv
  have hinf : ∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v → |bandY c (latZ v)| + 1 < Y :=
    fun v hv => abs_bandY_add_one_lt_far hℓ1 hz₀ hz₀H hH t4 t5 hv
  have hc0 := ne_zero_of_norm_pos hc
  have hc' : ((-c.1, -c.2) : ℤ × ℤ) ≠ 0 := fun e => hc0 (by
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at e1 e2
    exact Prod.ext e1 e2)
  have hperf : ∀ v, bandLabel N x₀ k₀ c (v + (-c.1, -c.2)) = bandLabel N x₀ k₀ c v := fun v => by
    rw [← bandLabel_add hc (v + (-c.1, -c.2))]
    congr 1
    ext <;> simp
  have hcnt := length_faces_seam_lt (k₀ := k₀) h h6 hcone hc hcR hband hc0 rfl (bandLabel_add hc)
    (T := T)
    fun v hv => by linarith [hin v hv, abs_nonneg (bandY c (latZ v))]
  have hcntf := length_faces_seam_lt (k₀ := k₀) h h6 hcone hc hcR hband hc' (ellOf_neg c.1 c.2)
    hperf
    (T := 1 - Tf) fun v hv => by linarith [hinf v hv, abs_nonneg (bandY c (latZ v))]
  obtain ⟨θ, hθD, hθZ⟩ := exists_band_ref (x₀ := x₀) (k₀ := k₀) hc2 hR hband hembc
    (Deep2 c T Tf) (chordAngle (devX A B)) (fun F n j => chordAngle_devX_transFace A B F (n • c) j)
    (chordAngle fun x => f (N.vtxPt h.1 x))
  refine ⟨hcnt, hcntf, θ, hθD, hθZ,
    fun v hv => tube_ref_defect h h6 hcone hc2 hcR hclose hband hembc hθD hθZ hv,
    fun q hqn hqf => ⟨fun g hg hS j => ?_, ?_⟩⟩
  · obtain ⟨j₀, hj₀ | hj₀⟩ := hS
    · exact seam_face_sin h h6 hcone hc hcR hclose hband hin (w := qOut h.1 f) hnear hqn hg
        ⟨j₀, hj₀⟩ j
    · exact seam_face_sin h h6 hcone hc hcR hclose hband hinf (w := fun x => qOut h.1 f x + b)
        hfar hqf hg ⟨j₀, hj₀⟩ j
  · set K := 3 * (9200 / ‖latZ c‖ ^ 3) ^ 2 with hK
    have hK0 : 0 ≤ K := by positivity
    calc _ ≤ (N.faces.map fun g =>
            (if ∃ j, N.faceVertex g j ∈ seamSet (bandLabel N x₀ k₀ c) c T then K else 0) +
            (if ∃ j, N.faceVertex g j ∈ seamSet (bandLabel N x₀ k₀ c) (-c.1, -c.2) (1 - Tf)
              then K else 0)).sum :=
          lsum_le_lsum fun g hg => ite_le_two hK0
            (fun ⟨⟨j, hj⟩, _⟩ => hj.imp (fun e => ⟨j, e⟩) (fun e => ⟨j, e⟩))
            (fun ⟨⟨j, hj⟩, hdeep⟩ => hj.elim
              (fun e => seam_face_sq_le h h6 hcone hc2 hcR hclose hband hembc hin
                (w := qOut h.1 f) hnear hθD hqn hg ⟨j, e⟩ hdeep)
              (fun e => seam_face_sq_le h h6 hcone hc2 hcR hclose hband hembc hinf
                (w := fun x => qOut h.1 f x + b) hfar hθD hqf hg ⟨j, e⟩ hdeep))
      _ = ((N.faces.filter fun g =>
              decide (∃ j, N.faceVertex g j ∈ seamSet (bandLabel N x₀ k₀ c) c T)).length : ℝ) * K +
            ((N.faces.filter fun g => decide (∃ j, N.faceVertex g j ∈
              seamSet (bandLabel N x₀ k₀ c) (-c.1, -c.2) (1 - Tf))).length : ℝ) * K := by
          rw [lsum_add, sum_map_ite_const, sum_map_ite_const]
      _ ≤ 20 * ‖latZ c‖ * K + 20 * ‖latZ c‖ * K :=
          add_le_add (mul_le_mul_of_nonneg_right hcnt.le hK0)
            (mul_le_mul_of_nonneg_right hcntf.le hK0)
      _ = 10156800000 / ‖latZ c‖ ^ 5 := by
          rw [hK]
          field_simp
          ring

end

end FixedSep.TubeNet
