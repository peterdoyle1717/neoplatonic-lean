import IdealPrime.Placed

/-!
# The walk to a Farey point (IdealPrime step 3b)

From a placed face `F = (A, B, C)` with `X` beyond `AB` and `W` on `F`'s side, cross the edge beyond which `W`
lies, again and again, until `W` is a vertex. Each crossing is a hinge comparison, so the development of `W` into
`F` is at least as far from every vertex `q` as `W`'s own vertex (`walk`). Termination needs no tiling theorem: the
crossed edges separate `X` from `W`, so their Farey points lie in a fixed box (`box_of_sep`), and the box points on
`W`'s side of the current edge lose at least one point at each step. G1 spec
`notes/g1-specs/2026-11-05-idealprime-arm.md`, items 2, 3, 6 and fixes 2, 4.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests Matrix

/-! ## Signs of `side` -/

theorem side_eq (A B Z : Z2) : side A B Z = -(det2 A Z * det2 B Z) * det2 A B := by
  simp only [side, det2]; ring

/-- Against a counterclockwise triangle, `Z` is beyond at most one edge. -/
theorem not_two_beyond {A B C Z : Z2} (h1 : 0 < det2 A B) (h2 : 0 < det2 B C) (h3 : 0 < det2 C A)
    (hab : side A B Z < 0) (hbc : side B C Z < 0) : False := by
  have hpl : det2 B C * det2 A Z + det2 C A * det2 B Z + det2 A B * det2 C Z = 0 := by
    simp only [det2]; ring
  rw [side_eq] at hab hbc
  have p1 : 0 < det2 A Z * det2 B Z := by nlinarith
  have p2 : 0 < det2 B Z * det2 C Z := by nlinarith
  rcases lt_trichotomy (det2 B Z) 0 with hb | hb | hb
  · have ha : det2 A Z < 0 := by nlinarith
    have hc : det2 C Z < 0 := by nlinarith
    nlinarith [mul_pos h2 (neg_pos.2 ha), mul_pos h3 (neg_pos.2 hb), mul_pos h1 (neg_pos.2 hc)]
  · rw [hb] at p1; simp at p1
  · have ha : 0 < det2 A Z := by nlinarith
    have hc : 0 < det2 C Z := by nlinarith
    nlinarith [mul_pos h2 ha, mul_pos h3 hb, mul_pos h1 hc]

/-- Against a counterclockwise triangle, a point off its three lines is beyond some edge. -/
theorem some_beyond {A B C Z : Z2} (h1 : 0 < det2 A B) (h2 : 0 < det2 B C) (h3 : 0 < det2 C A)
    (ha : det2 A Z ≠ 0) (hb : det2 B Z ≠ 0) (hc : det2 C Z ≠ 0) :
    side A B Z < 0 ∨ side B C Z < 0 ∨ side C A Z < 0 := by
  rw [side_eq, side_eq, side_eq]
  by_cases h1' : 0 < det2 A Z * det2 B Z
  · left; nlinarith
  by_cases h2' : 0 < det2 B Z * det2 C Z
  · right; left; nlinarith
  right; right
  have hab : det2 A Z * det2 B Z < 0 := lt_of_le_of_ne (not_lt.1 h1') (mul_ne_zero ha hb)
  have hbc : det2 B Z * det2 C Z < 0 := lt_of_le_of_ne (not_lt.1 h2') (mul_ne_zero hb hc)
  have hβ : 0 < det2 B Z ^ 2 := by positivity
  have hca : 0 < det2 C Z * det2 A Z := by
    by_contra h; push Not at h
    have e : (det2 A Z * det2 B Z) * (det2 B Z * det2 C Z) = (det2 C Z * det2 A Z) * det2 B Z ^ 2 := by ring
    nlinarith [mul_pos_of_neg_of_neg hab hbc, mul_nonpos_of_nonpos_of_nonneg h hβ.le]
  nlinarith

theorem side_ne_zero {A B Z : Z2} (h : side A B Z ≠ 0) : det2 A Z ≠ 0 ∧ det2 B Z ≠ 0 ∧ det2 A B ≠ 0 := by
  rw [side_eq] at h
  refine ⟨fun h0 => h (by rw [h0]; ring), fun h0 => h (by rw [h0]; ring), fun h0 => h (by rw [h0]; ring)⟩

/-- Collinear points have sides of the same sign. -/
theorem collinear_side {A B C X : Z2} (h : det2 C X = 0) : 0 ≤ side A B X * side A B C := by
  have key : side A B X * side A B C = (det2 A C * det2 X B * det2 A B) ^ 2 -
      det2 A B ^ 3 * det2 X B * det2 A C * det2 X C := by simp only [side, det2]; ring
  have hXC : det2 X C = 0 := by rw [det2_comm, h, neg_zero]
  rw [key, hXC]; simp only [mul_zero, sub_zero]; positivity

/-- Beyond one edge of a counterclockwise triangle, strictly inside the other two. -/
theorem beyond_pos {A B C Z : Z2} (h1 : 0 < det2 A B) (h2 : 0 < det2 B C) (h3 : 0 < det2 C A)
    (hZ : side B C Z < 0) : 0 < side A B Z ∧ 0 < side C A Z := by
  have hsA : 0 < side B C A := by rw [side_eq, det2_comm A B]; nlinarith [mul_pos (mul_pos h1 h3) h2]
  obtain ⟨hBZ, hCZ, -⟩ := side_ne_zero hZ.ne
  have hAZ : det2 A Z ≠ 0 := by
    intro h0
    have := collinear_side (A := B) (B := C) h0
    nlinarith
  have hne1 : side A B Z ≠ 0 := by rw [side_eq]; exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero hAZ hBZ)) h1.ne'
  have hne3 : side C A Z ≠ 0 := by rw [side_eq]; exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero hCZ hAZ)) h3.ne'
  refine ⟨lt_of_le_of_ne (not_lt.1 fun h => not_two_beyond h1 h2 h3 h hZ) hne1.symm,
    lt_of_le_of_ne (not_lt.1 fun h => not_two_beyond h2 h3 h1 hZ h) hne3.symm⟩

/-! ## The box -/

theorem abs_le_sq_int (d : ℤ) : |d| ≤ d ^ 2 := by
  rcases eq_or_ne d 0 with h | h
  · simp [h]
  · have : 1 ≤ |d| := Int.one_le_abs h
    nlinarith [sq_abs d]

/-- An edge separating `X` from `W` has both its determinants against each bounded. -/
theorem sep_bound {B C X W : Z2} (hX : 0 < side B C X) (hW : side B C W < 0) :
    |det2 X B| ≤ |det2 X W| * |det2 B C| ∧ |det2 X C| ≤ |det2 X W| * |det2 B C| ∧
      |det2 W B| ≤ |det2 X W| * |det2 B C| ∧ |det2 W C| ≤ |det2 X W| * |det2 B C| := by
  have hpl : det2 X W * det2 B C = det2 X B * det2 W C - det2 X C * det2 W B := by simp only [det2]; ring
  have hprod : det2 X B * det2 W C * (det2 X C * det2 W B) < 0 := by
    have : side B C X * side B C W < 0 := mul_neg_of_pos_of_neg hX hW
    have e : side B C X * side B C W = det2 B C ^ 2 * (det2 X B * det2 W C * (det2 X C * det2 W B)) := by
      simp only [side, det2]; ring
    rw [e] at this
    exact neg_of_mul_neg_right this (sq_nonneg _)
  have hs : |det2 X W * det2 B C| = |det2 X B * det2 W C| + |det2 X C * det2 W B| := by
    rw [hpl]
    rcases lt_or_gt_of_ne (show det2 X B * det2 W C ≠ 0 from fun h => by rw [h, zero_mul] at hprod; exact lt_irrefl _ hprod) with h | h
    · have h' : 0 < det2 X C * det2 W B := by nlinarith
      rw [abs_of_neg h, abs_of_pos h', abs_of_neg (by linarith)]; ring
    · have h' : det2 X C * det2 W B < 0 := by nlinarith
      rw [abs_of_pos h, abs_of_neg h', abs_of_pos (by linarith)]; ring
  have nz : det2 X B ≠ 0 ∧ det2 W C ≠ 0 ∧ det2 X C ≠ 0 ∧ det2 W B ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> rw [h0] at hprod <;> simp at hprod
  obtain ⟨n1, n2, n3, n4⟩ := nz
  have a1 := Int.one_le_abs n1; have a2 := Int.one_le_abs n2
  have a3 := Int.one_le_abs n3; have a4 := Int.one_le_abs n4
  rw [abs_mul, abs_mul, abs_mul] at hs
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The integer box `[-ρ, ρ]²`. -/
noncomputable def box (ρ : ℤ) : Finset Z2 :=
  ((Finset.Icc (-ρ) ρ) ×ˢ (Finset.Icc (-ρ) ρ)).image fun p => ![p.1, p.2]

theorem mem_box {ρ : ℤ} {Z : Z2} (h0 : |Z 0| ≤ ρ) (h1 : |Z 1| ≤ ρ) : Z ∈ box ρ := by
  simp only [box, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  refine ⟨Z 0, Z 1, ⟨abs_le.1 h0, abs_le.1 h1⟩, ?_⟩
  funext i; fin_cases i <;> rfl

/-- The Farey points of an edge separating `X` from `W` lie in the box of radius
`|det2 B C| (|X 0| + |X 1| + |W 0| + |W 1|)`. -/
theorem box_of_sep {B C X W : Z2} (hX : 0 < side B C X) (hW : side B C W < 0) {H : ℤ}
    (hH : |det2 B C| ≤ H) : B ∈ box (H * (|X 0| + |X 1| + |W 0| + |W 1|)) ∧
      C ∈ box (H * (|X 0| + |X 1| + |W 0| + |W 1|)) := by
  obtain ⟨b1, b2, b3, b4⟩ := sep_bound hX hW
  have hXW : 0 < |det2 X W| := by
    have hBX := (side_ne_zero hX.ne').1
    have : 1 ≤ |det2 X B| := by rw [det2_comm, abs_neg]; exact Int.one_le_abs hBX
    rcases (abs_nonneg (det2 X W)).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at b1; linarith
  have hH0 : 0 ≤ H := le_trans (abs_nonneg _) hH
  -- Cramer: `det2 X W • V = det2 V W • X + det2 X V • W`
  have cram : ∀ V : Z2, ∀ i : Fin 2, det2 X W * V i = det2 V W * X i + det2 X V * W i := by
    intro V i; fin_cases i <;> simp [det2] <;> ring
  have bound : ∀ V : Z2, |det2 V W| ≤ |det2 X W| * |det2 B C| → |det2 X V| ≤ |det2 X W| * |det2 B C| →
      ∀ i : Fin 2, |V i| ≤ H * (|X 0| + |X 1| + |W 0| + |W 1|) := by
    intro V hv1 hv2 i
    have e := congrArg abs (cram V i)
    rw [abs_mul] at e
    have t : |det2 V W * X i + det2 X V * W i| ≤ |det2 X W| * (|det2 B C| * (|X i| + |W i|)) := by
      calc _ ≤ |det2 V W * X i| + |det2 X V * W i| := abs_add_le _ _
        _ = |det2 V W| * |X i| + |det2 X V| * |W i| := by rw [abs_mul, abs_mul]
        _ ≤ |det2 X W| * |det2 B C| * |X i| + |det2 X W| * |det2 B C| * |W i| := by
          gcongr
        _ = _ := by ring
    rw [← e] at t
    have hVi : |V i| ≤ |det2 B C| * (|X i| + |W i|) := le_of_mul_le_mul_left t hXW
    have hsum : |X i| + |W i| ≤ |X 0| + |X 1| + |W 0| + |W 1| := by
      fin_cases i <;> simp <;> linarith [abs_nonneg (X 0), abs_nonneg (X 1), abs_nonneg (W 0), abs_nonneg (W 1)]
    calc |V i| ≤ |det2 B C| * (|X i| + |W i|) := hVi
      _ ≤ H * (|X 0| + |X 1| + |W 0| + |W 1|) := by
        apply mul_le_mul hH hsum (by positivity) hH0
  have hWB : |det2 B W| ≤ |det2 X W| * |det2 B C| := by rw [det2_comm, abs_neg]; exact b3
  have hWC : |det2 C W| ≤ |det2 X W| * |det2 B C| := by rw [det2_comm, abs_neg]; exact b4
  exact ⟨mem_box (bound B hWB b1 0) (bound B hWB b1 1), mem_box (bound C hWC b2 0) (bound C hWC b2 1)⟩

/-! ## The walk -/

variable {N : Net} {R : RivinWitness N}

/-- A bound for the Farey determinant of every edge of every placed face. -/
noncomputable def edgeBound (R : RivinWitness N) : ℤ := ⌈∑ a, ∑ b, |mink (R.vec a) (R.vec b)|⌉

theorem TFace.det2_le (F : TFace R) : |det2 F.pts.1 F.pts.2.1| ≤ edgeBound R := by
  have hl := F.faceData.lab
  have h1 : ((|det2 F.pts.1 F.pts.2.1| : ℤ) : ℝ) ≤ (det2 F.pts.1 F.pts.2.1 : ℝ) ^ 2 := by
    exact_mod_cast abs_le_sq_int _
  have h2 : (det2 F.pts.1 F.pts.2.1 : ℝ) ^ 2 ≤ |mink F.vecs.1 F.vecs.2.1| := by
    rw [← hl]; exact neg_le_abs _
  have h3 : |mink F.vecs.1 F.vecs.2.1| ≤ ∑ a, ∑ b, |mink (R.vec a) (R.vec b)| := by
    simp only [TFace.vecs]
    calc |mink (R.vec F.labs.1) (R.vec F.labs.2.1)|
        ≤ ∑ b, |mink (R.vec F.labs.1) (R.vec b)| :=
          Finset.single_le_sum (f := fun b => |mink (R.vec F.labs.1) (R.vec b)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
      _ ≤ ∑ a, ∑ b, |mink (R.vec a) (R.vec b)| :=
          Finset.single_le_sum (f := fun a => ∑ b, |mink (R.vec a) (R.vec b)|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  have h4 := Int.le_ceil (∑ a, ∑ b, |mink (R.vec a) (R.vec b)|)
  have : ((|det2 F.pts.1 F.pts.2.1| : ℤ) : ℝ) ≤ ((edgeBound R : ℤ) : ℝ) := by
    simp only [edgeBound]; linarith
  exact_mod_cast this

/-- One crossing: across the first edge of `G`, separating `X` from `W`, to the neighbour `F'`. -/
theorem cross_edge (hH : HingeCmp R) (G : TFace R) {X W : Z2}
    (hGX : 0 < side G.pts.1 G.pts.2.1 X) (hGW : side G.pts.1 G.pts.2.1 W < 0) :
    ∃ F' : TFace R, (∀ q, -mink (F'.dev W) (R.vec q) ≤ -mink (G.dev W) (R.vec q)) ∧
      side F'.pts.1 F'.pts.2.1 X < 0 ∧ 0 < side F'.pts.1 F'.pts.2.1 W ∧
      ∀ Z, side F'.pts.1 F'.pts.2.1 Z = -side G.pts.1 G.pts.2.1 Z := by
  obtain ⟨F', h1, h2, hB, hA⟩ := G.neighbor
  have hs : ∀ Z, side F'.pts.1 F'.pts.2.1 Z = -side G.pts.1 G.pts.2.1 Z := fun Z => by
    rw [side_peq hB hA (PEq.refl Z), side_swap]
  refine ⟨F', fun q => hH G F' h1 h2 hB hA _ hGW.le q, ?_, ?_, hs⟩
  · rw [hs]; linarith
  · rw [hs]; linarith

theorem TFace.pts_rot_rot (F : TFace R) : F.rot.rot.pts = (F.pts.2.2, F.pts.1, F.pts.2.1) := by
  rw [TFace.pts_rot, TFace.pts_rot]; rfl

/-- One step of the walk: the crossed edge is the first edge of `G` (a rotation of `F`), and the box points on
`W`'s side lose the vertex `C` of `F`. -/
theorem walk_step (hH : HingeCmp R) {X W : Z2} {ρ : ℤ} (F G : TFace R)
    (hGdev : G.dev W = F.dev W) (hGX : 0 < side G.pts.1 G.pts.2.1 X) (hGW : side G.pts.1 G.pts.2.1 W < 0)
    (incl : ∀ Z, side G.pts.1 G.pts.2.1 Z < 0 → 0 < side F.pts.1 F.pts.2.1 Z)
    (hCe : side G.pts.1 G.pts.2.1 F.pts.2.2 = 0) (hCbox : F.pts.2.2 ∈ box ρ) :
    ∃ F' : TFace R, (∀ q, -mink (F'.dev W) (R.vec q) ≤ -mink (F.dev W) (R.vec q)) ∧
      side F'.pts.1 F'.pts.2.1 X < 0 ∧ 0 < side F'.pts.1 F'.pts.2.1 W ∧
      ((box ρ).filter (fun Z => 0 < side F'.pts.1 F'.pts.2.1 Z)).card <
        ((box ρ).filter (fun Z => 0 < side F.pts.1 F.pts.2.1 Z)).card := by
  obtain ⟨F', hle, hX', hW', hs⟩ := cross_edge hH G hGX hGW
  refine ⟨F', fun q => by rw [← hGdev]; exact hle q, hX', hW', ?_⟩
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨F.pts.2.2, Finset.mem_filter.2 ⟨hCbox, F.side_pos⟩, ?_⟩
    rw [Finset.mem_filter, hs, hCe]; simp
  · intro Z hZ
    rw [Finset.mem_filter] at hZ ⊢
    rw [hs] at hZ
    exact ⟨hZ.1, incl Z (by linarith [hZ.2])⟩

/-- **The walk.** From a placed face with `X` beyond its first edge and `W` on its side, the development of `W`
into the face is at least as far from every vertex as `W`'s vertex. -/
theorem walk (hH : HingeCmp R) {X W : Z2} (hW : Primitive W) (n : ℕ) :
    ∀ F : TFace R, ((box (edgeBound R * (|X 0| + |X 1| + |W 0| + |W 1|))).filter
        (fun Z => 0 < side F.pts.1 F.pts.2.1 Z)).card ≤ n →
      side F.pts.1 F.pts.2.1 X < 0 → 0 < side F.pts.1 F.pts.2.1 W →
      ∀ q, -mink (R.vec (R.lab W)) (R.vec q) ≤ -mink (F.dev W) (R.vec q) := by
  set ρ := edgeBound R * (|X 0| + |X 1| + |W 0| + |W 1|)
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro F hcard hX hWs q
    obtain ⟨c1, c2, c3⟩ := F.ccw
    obtain ⟨-, -, pC⟩ := F.primitive
    by_cases hWC : det2 F.pts.2.2 W = 0
    · have hpeq : PEq W F.pts.2.2 := (pC.peq_of_det2_eq_zero hW hWC).symm
      have hdev : F.dev W = F.vecs.2.2 := by
        simp only [TFace.dev]
        rw [dev_peq _ _ _ (PEq.refl _) (PEq.refl _) (PEq.refl _) hpeq]
        exact dev_at_C _ _ _ c2.ne' c3.ne'
      have hlab : R.lab W = F.labs.2.2 := by
        rw [hpeq.lab R.farey.neg]; exact F.lab_pts.2.2
      rw [hdev, hlab]; rfl
    obtain ⟨hAW, hBW, -⟩ := side_ne_zero hWs.ne'
    -- `X` is strictly inside the other two edges
    obtain ⟨hXCA, hXBC⟩ := beyond_pos c3 c1 c2 hX
    -- `W` crosses `BC` or `CA`
    have hcases := some_beyond c1 c2 c3 hAW hBW hWC
    have hC : 0 < side F.pts.1 F.pts.2.1 F.pts.2.2 := F.side_pos
    have hlt : ∃ F' : TFace R, (∀ q, -mink (F'.dev W) (R.vec q) ≤ -mink (F.dev W) (R.vec q)) ∧
        side F'.pts.1 F'.pts.2.1 X < 0 ∧ 0 < side F'.pts.1 F'.pts.2.1 W ∧
        ((box ρ).filter (fun Z => 0 < side F'.pts.1 F'.pts.2.1 Z)).card <
          ((box ρ).filter (fun Z => 0 < side F.pts.1 F.pts.2.1 Z)).card := by
      rcases hcases with h | h | h
      · exact absurd h (not_lt.2 hWs.le)
      · -- across `BC`
        have hp : F.rot.pts.1 = F.pts.2.1 ∧ F.rot.pts.2.1 = F.pts.2.2 := by
          rw [TFace.pts_rot]; exact ⟨rfl, rfl⟩
        have hGX : 0 < side F.rot.pts.1 F.rot.pts.2.1 X := by rw [hp.1, hp.2]; exact hXBC
        have hGW : side F.rot.pts.1 F.rot.pts.2.1 W < 0 := by rw [hp.1, hp.2]; exact h
        have hbox := (box_of_sep hGX hGW (F.rot.det2_le)).2
        rw [hp.2] at hbox
        refine walk_step hH F F.rot (F.dev_rot' W) hGX hGW (fun Z hZ => ?_) ?_ hbox
        · rw [hp.1, hp.2] at hZ; exact (beyond_pos c1 c2 c3 hZ).1
        · rw [hp.1, hp.2]; simp [side, det2_self]
      · -- across `CA`
        have hp : F.rot.rot.pts.1 = F.pts.2.2 ∧ F.rot.rot.pts.2.1 = F.pts.1 := by
          rw [TFace.pts_rot_rot]; exact ⟨rfl, rfl⟩
        have hGX : 0 < side F.rot.rot.pts.1 F.rot.rot.pts.2.1 X := by rw [hp.1, hp.2]; exact hXCA
        have hGW : side F.rot.rot.pts.1 F.rot.rot.pts.2.1 W < 0 := by rw [hp.1, hp.2]; exact h
        have hbox := (box_of_sep hGX hGW (F.rot.rot.det2_le)).1
        rw [hp.1] at hbox
        refine walk_step hH F F.rot.rot (by rw [F.rot.dev_rot', F.dev_rot']) hGX hGW (fun Z hZ => ?_) ?_ hbox
        · rw [hp.1, hp.2] at hZ; exact (beyond_pos c2 c3 c1 hZ).2
        · rw [hp.1, hp.2]; simp [side, det2_self]
    obtain ⟨F', hle, hX', hW', hlt⟩ := hlt
    first
      | exact absurd hlt (by omega)
      | exact fun _ => (ih F' (by omega) hX' hW' q).trans (hle q)
      | exact (ih F' (by omega) hX' hW' q).trans (hle q)

end IdealPrime
