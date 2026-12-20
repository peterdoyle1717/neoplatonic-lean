import IdealPrime.Fold

/-!
# Placed faces of Rivin's triangulation (IdealPrime step 3b)

A placed face is a face `t` of `T` read from its `i`-th corner, its lift moved by a deck transformation
`g`: a face of `T` at one of its places in the universal cover. Its Farey points are counterclockwise, its
labels are the labels of its points, it carries `FaceData`, every vertex of `P` is on its inner side
(`PolyhedronFaces`), and across each edge there is a neighbouring placed face (`closed` and `glue`). The
hinge comparison then holds between neighbours, with folds excluded by `hconv_of_support`.
G1 spec `notes/g1-specs/2026-11-05-idealprime-arm.md`.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests Matrix

/-! ## Farey points and decks -/

theorem det2_comm (X Y : Z2) : det2 Y X = -det2 X Y := by simp [det2]; ring

theorem primitive_iff (X : Z2) : Primitive X ↔ IsCoprime (X 0) (X 1) := by
  rw [Primitive, Int.isCoprime_iff_gcd_eq_one]

theorem Primitive.ne_zero {X : Z2} (h : Primitive X) : X ≠ 0 := by
  intro h0; simp [Primitive, h0] at h

theorem Primitive.neg {X : Z2} (h : Primitive X) : Primitive (-X) := by
  rw [primitive_iff] at *; simpa using h.neg_neg

theorem Primitive.mulVec {X : Z2} (h : Primitive X) {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) :
    Primitive (g *ᵥ X) := by
  rw [primitive_iff] at *
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u * g 1 1 - v * g 1 0, -u * g 0 1 + v * g 0 0, ?_⟩
  rw [Matrix.det_fin_two] at hg
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (u * X 0 + v * X 1) * hg + huv

/-- Two primitive vectors on one line are equal up to sign. -/
theorem Primitive.peq_of_det2_eq_zero {X Y : Z2} (hX : Primitive X) (hY : Primitive Y)
    (h : det2 X Y = 0) : PEq X Y := by
  rw [primitive_iff] at hX hY
  obtain ⟨u, v, huv⟩ := hX
  obtain ⟨u', v', huv'⟩ := hY
  simp only [det2] at h
  have hY0 : Y 0 = (Y 0 * u + Y 1 * v) * X 0 := by linear_combination (-Y 0) * huv - v * h
  have hY1 : Y 1 = (Y 0 * u + Y 1 * v) * X 1 := by linear_combination (-Y 1) * huv + u * h
  have hX0 : X 0 = (X 0 * u' + X 1 * v') * Y 0 := by linear_combination (-X 0) * huv' + v' * h
  have hX1 : X 1 = (X 0 * u' + X 1 * v') * Y 1 := by linear_combination (-X 1) * huv' - u' * h
  set k := Y 0 * u + Y 1 * v
  set k' := X 0 * u' + X 1 * v'
  have hkk : k * k' = 1 := by
    have e : u' * Y 0 + v' * Y 1 = k * k' * (u' * Y 0 + v' * Y 1) := by
      linear_combination u' * hY0 + v' * hY1 + (u' * k) * hX0 + (v' * k) * hX1
    rw [show u' * Y 0 + v' * Y 1 = 1 by linarith] at e
    linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hkk with hk | hk
  · left; funext i; fin_cases i
    · simp [hY0, hk]
    · simp [hY1, hk]
  · right; funext i; fin_cases i
    · simp [hY0, hk]
    · simp [hY1, hk]

variable {N : Net}

theorem IsDeck.one (lab : Z2 → Fin N.V) : IsDeck lab 1 := ⟨by simp, fun X _ => by simp⟩

theorem IsDeck.mul {lab : Z2 → Fin N.V} {g h : Matrix (Fin 2) (Fin 2) ℤ} (hg : IsDeck lab g)
    (hh : IsDeck lab h) : IsDeck lab (g * h) :=
  ⟨by rw [Matrix.det_mul, hg.1, hh.1, one_mul], fun X hX => by
    rw [← Matrix.mulVec_mulVec, hg.2 _ (hX.mulVec hh.1), hh.2 X hX]⟩

theorem mulVec_adjugate {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (X : Z2) :
    g *ᵥ (g.adjugate *ᵥ X) = X := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hg, one_smul, Matrix.one_mulVec]

theorem adjugate_mulVec {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (X : Z2) :
    g.adjugate *ᵥ (g *ᵥ X) = X := by
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hg, one_smul, Matrix.one_mulVec]

theorem IsDeck.adj {lab : Z2 → Fin N.V} {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : IsDeck lab g) :
    IsDeck lab g.adjugate := by
  have hd : g.adjugate.det = 1 := by rw [Matrix.det_adjugate, hg.1]; simp
  refine ⟨hd, fun X hX => ?_⟩
  have := hg.2 _ (hX.mulVec hd)
  rw [mulVec_adjugate hg.1] at this
  exact this.symm

theorem det2_deck {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (X Y : Z2) :
    det2 (g *ᵥ X) (g *ᵥ Y) = det2 X Y := by rw [det2_mulVec, hg, one_mul]

/-! ## Sign invariance -/

theorem PEq.refl (X : Z2) : PEq X X := Or.inl rfl

theorem PEq.symm {X Y : Z2} (h : PEq X Y) : PEq Y X := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · right; simp

theorem PEq.neg_left {X Y : Z2} (h : PEq X Y) : PEq (-X) Y := by
  rcases h with rfl | rfl
  · right; rfl
  · left; simp

theorem PEq.mulVec {X Y : Z2} (h : PEq X Y) (g : Matrix (Fin 2) (Fin 2) ℤ) : PEq (g *ᵥ X) (g *ᵥ Y) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · right; rw [Matrix.mulVec_neg]

theorem PEq.lab {lab : Z2 → Fin N.V} (hl : ∀ X, lab (-X) = lab X) {X Y : Z2} (h : PEq X Y) :
    lab X = lab Y := by
  rcases h with rfl | rfl
  · rfl
  · exact hl Y

theorem PEq.det2_left {X X' : Z2} (h : PEq X X') (Y : Z2) : det2 X Y = det2 X' Y ∨ det2 X Y = -det2 X' Y := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · right; exact det2_neg_left _ _

theorem PEq.det2_right {Y Y' : Z2} (h : PEq Y Y') (X : Z2) : det2 X Y = det2 X Y' ∨ det2 X Y = -det2 X Y' := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · right; exact det2_neg_right _ _

theorem side_peq {A A' B B' Y Y' : Z2} (hA : PEq A A') (hB : PEq B B') (hY : PEq Y Y') :
    side A B Y = side A' B' Y' := by
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases hY with rfl | rfl <;>
    simp only [side, det2_neg_left, det2_neg_right] <;> ring

theorem dev_peq (a b c : Fin 4 → ℝ) {A A' B B' C C' Y Y' : Z2} (hA : PEq A A') (hB : PEq B B') (hC : PEq C C')
    (hY : PEq Y Y') : dev a b c A B C Y = dev a b c A' B' C' Y' := by
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases hC with rfl | rfl <;>
    rcases hY with rfl | rfl <;> simp only [dev, coef_neg_A, coef_neg_B, coef_neg_C, coef_neg_Y]

theorem sq_det2_peq {X X' Y Y' : Z2} (hX : PEq X X') (hY : PEq Y Y') :
    (det2 X Y : ℝ) ^ 2 = (det2 X' Y' : ℝ) ^ 2 := by
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
    simp only [det2_neg_left, det2_neg_right, Int.cast_neg, neg_sq, neg_neg]

theorem det2_ne_peq {X X' Y Y' : Z2} (hX : PEq X X') (hY : PEq Y Y') (h : det2 X' Y' ≠ 0) : det2 X Y ≠ 0 := by
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
    simp only [det2_neg_left, det2_neg_right, neg_neg, ne_eq, neg_eq_zero] <;> exact h

theorem FaceData.peq {a b c : Fin 4 → ℝ} {A A' B B' C C' : Z2} (h : FaceData a b c A' B' C')
    (hA : PEq A A') (hB : PEq B B') (hC : PEq C C') : FaceData a b c A B C :=
  ⟨h.na, h.nb, h.nc, det2_ne_peq hA hB h.hAB, det2_ne_peq hB hC h.hBC, det2_ne_peq hC hA h.hCA,
    by rw [h.lab, sq_det2_peq hA hB], by rw [h.lbc, sq_det2_peq hB hC], by rw [h.lca, sq_det2_peq hC hA]⟩

/-- The development at a vertex is that vertex. -/
theorem dev_at_A (a b c : Fin 4 → ℝ) {A B C : Z2} (hAB : det2 A B ≠ 0) (hCA : det2 C A ≠ 0) :
    dev a b c A B C A = a := by
  have h1 : (det2 A B : ℝ) ≠ 0 := by exact_mod_cast hAB
  have h2 : (det2 A C : ℝ) ≠ 0 := by
    rw [det2_comm, Int.cast_neg]; exact neg_ne_zero.2 (by exact_mod_cast hCA)
  have hAA : (det2 A A : ℝ) = 0 := by rw [det2_self]; simp
  simp only [dev, coef, hAA, mul_zero, zero_mul, zero_div, zero_smul, add_zero]
  rw [div_self (mul_ne_zero h1 h2), one_smul]

theorem dev_at_C (a b c : Fin 4 → ℝ) {A B C : Z2} (hBC : det2 B C ≠ 0) (hCA : det2 C A ≠ 0) :
    dev a b c A B C C = c := by
  rw [← dev_rot, ← dev_rot]; exact dev_at_A c a b hCA hBC

/-! ## Placed faces -/

theorem rot3_rot3_rot3 {α : Type*} (t : α × α × α) : rot3 (rot3 (rot3 t)) = t := by
  obtain ⟨a, b, c⟩ := t; rfl

theorem rot3_iter_succ {α : Type*} (t : α × α × α) (i : ℕ) : rot3^[i + 1] t = rot3 (rot3^[i] t) :=
  Function.iterate_succ_apply' _ _ _

theorem IsLift.rot {lab : Z2 → Fin N.V} {t : Fin N.V × Fin N.V × Fin N.V} {L : Z2 × Z2 × Z2}
    (h : IsLift lab t L) : IsLift lab (rot3 t) (rot3 L) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h2, h3, h1, h5, h6, h4, h8, h9, h7⟩

theorem IsLift.iter {lab : Z2 → Fin N.V} {t : Fin N.V × Fin N.V × Fin N.V} {L : Z2 × Z2 × Z2}
    (h : IsLift lab t L) (i : ℕ) : IsLift lab (rot3^[i] t) (rot3^[i] L) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [rot3_iter_succ, rot3_iter_succ]; exact ih.rot

/-- A placed face of `T`: a face of `T` read from its `i`-th corner, its lift moved by a deck transformation. -/
structure TFace (R : RivinWitness N) where
  t : Fin N.V × Fin N.V × Fin N.V
  mem : t ∈ R.T
  i : ℕ
  g : Matrix (Fin 2) (Fin 2) ℤ
  deck : IsDeck R.lab g

namespace TFace

variable {R : RivinWitness N}

/-- The vertex labels `(u, v, w)`. -/
def labs (F : TFace R) : Fin N.V × Fin N.V × Fin N.V := rot3^[F.i] F.t

/-- The lift read from the `i`-th corner, before the deck transformation. -/
def lft (F : TFace R) : Z2 × Z2 × Z2 := rot3^[F.i] (R.lift F.t)

/-- The Farey points `(A, B, C)`. -/
def pts (F : TFace R) : Z2 × Z2 × Z2 := (F.g *ᵥ F.lft.1, F.g *ᵥ F.lft.2.1, F.g *ᵥ F.lft.2.2)

/-- The vertex vectors. -/
def vecs (F : TFace R) : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
  (R.vec F.labs.1, R.vec F.labs.2.1, R.vec F.labs.2.2)

/-- The development of the Farey point `Y` into the plane of `F`. -/
noncomputable def dev (F : TFace R) (Y : Z2) : Fin 4 → ℝ :=
  IdealPrime.dev F.vecs.1 F.vecs.2.1 F.vecs.2.2 F.pts.1 F.pts.2.1 F.pts.2.2 Y

/-- `(A, B, C) ↦ (B, C, A)`. -/
def rot (F : TFace R) : TFace R := { F with i := F.i + 1 }

/-- Moved by a deck transformation. -/
def move (F : TFace R) (h : Matrix (Fin 2) (Fin 2) ℤ) (hh : IsDeck R.lab h) : TFace R :=
  { F with g := h * F.g, deck := hh.mul F.deck }

theorem isLift (F : TFace R) : IsLift R.lab F.labs F.lft := (R.isLift F.t F.mem).iter F.i

theorem ccw (F : TFace R) :
    0 < det2 F.pts.1 F.pts.2.1 ∧ 0 < det2 F.pts.2.1 F.pts.2.2 ∧ 0 < det2 F.pts.2.2 F.pts.1 := by
  obtain ⟨-, -, -, -, -, -, h7, h8, h9⟩ := F.isLift
  simp only [pts, det2_deck F.deck.1]
  exact ⟨h7, h8, h9⟩

theorem primitive (F : TFace R) : Primitive F.pts.1 ∧ Primitive F.pts.2.1 ∧ Primitive F.pts.2.2 := by
  obtain ⟨h1, h2, h3, -⟩ := F.isLift
  exact ⟨h1.mulVec F.deck.1, h2.mulVec F.deck.1, h3.mulVec F.deck.1⟩

theorem lab_pts (F : TFace R) :
    R.lab F.pts.1 = F.labs.1 ∧ R.lab F.pts.2.1 = F.labs.2.1 ∧ R.lab F.pts.2.2 = F.labs.2.2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := F.isLift
  simp only [pts]
  rw [F.deck.2 _ h1, F.deck.2 _ h2, F.deck.2 _ h3]
  exact ⟨h4, h5, h6⟩

theorem labs_rot (F : TFace R) : F.rot.labs = rot3 F.labs := rot3_iter_succ _ _

theorem pts_rot (F : TFace R) : F.rot.pts = rot3 F.pts := by
  simp only [pts, lft, rot, rot3_iter_succ]; rfl

theorem dev_rot' (F : TFace R) (Y : Z2) : F.rot.dev Y = F.dev Y := by
  simp only [dev, vecs, labs_rot, pts_rot]
  exact IdealPrime.dev_rot _ _ _ _ _ _ _

theorem lambda_i (F : TFace R) (j : ℕ) :
    -mink (R.vec (rot3^[j] F.labs).1) (R.vec (rot3^[j] F.labs).2.1) =
      ((det2 (rot3^[j] F.lft).1 (rot3^[j] F.lft).2.1 : ℤ) : ℝ) ^ 2 := by
  have := R.lambda F.t F.mem (j + F.i)
  simpa only [labs, lft, Function.iterate_add_apply] using this

theorem faceData (F : TFace R) : FaceData F.vecs.1 F.vecs.2.1 F.vecs.2.2 F.pts.1 F.pts.2.1 F.pts.2.2 := by
  obtain ⟨h1, h2, h3⟩ := F.ccw
  have l0 := F.lambda_i 0
  have l1 := F.lambda_i 1
  have l2 := F.lambda_i 2
  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply,
    rot3] at l0 l1 l2
  refine ⟨R.null _, R.null _, R.null _, h1.ne', h2.ne', h3.ne', ?_, ?_, ?_⟩
  · simp only [vecs, pts, det2_deck F.deck.1]; exact l0
  · simp only [vecs, pts, det2_deck F.deck.1]; exact l1
  · simp only [vecs, pts, det2_deck F.deck.1]; exact l2

theorem det4_cyc (a b c x : Fin 4 → ℝ) : det4 b c a x = det4 a b c x := by simp only [det4_eq]; ring

theorem support_iter (hP : PolyhedronFaces R.T R.vec) {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T)
    (j : ℕ) (x : Fin N.V) :
    0 ≤ det4 (R.vec (rot3^[j] t).1) (R.vec (rot3^[j] t).2.1) (R.vec (rot3^[j] t).2.2) (R.vec x) := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply]
    by_cases h1 : x = t.1
    · subst h1; simp only [det4_eq]; ring_nf; rfl
    by_cases h2 : x = t.2.1
    · subst h2; simp only [det4_eq]; ring_nf; rfl
    by_cases h3 : x = t.2.2
    · subst h3; simp only [det4_eq]; ring_nf; rfl
    exact hP.1 t ht x h1 h2 h3
  | succ j ih =>
    rw [rot3_iter_succ]
    simp only [rot3]
    rw [det4_cyc]; exact ih

/-- Every vertex is on the inner side of every placed face. -/
theorem support (hP : PolyhedronFaces R.T R.vec) (F : TFace R) (x : Fin N.V) :
    0 ≤ det4 F.vecs.1 F.vecs.2.1 F.vecs.2.2 (R.vec x) := support_iter hP F.mem F.i x

theorem mem_dedges {T : List (Fin N.V × Fin N.V × Fin N.V)} {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ T)
    (j : ℕ) : ((rot3^[j] t).1, (rot3^[j] t).2.1) ∈ (Net.mk N.V T).dedges := by
  have key : ∀ j, rot3^[j] t = t ∨ rot3^[j] t = rot3 t ∨ rot3^[j] t = rot3 (rot3 t) := by
    intro j
    induction j with
    | zero => exact Or.inl rfl
    | succ j ih =>
      rw [rot3_iter_succ]
      rcases ih with h | h | h <;> rw [h]
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (rot3_rot3_rot3 t)
  simp only [Net.dedges, List.mem_flatMap]
  refine ⟨t, ht, ?_⟩
  rcases key j with h | h | h <;> rw [h] <;> simp [rot3]

theorem of_mem_dedges {T : List (Fin N.V × Fin N.V × Fin N.V)} {e : Fin N.V × Fin N.V}
    (he : e ∈ (Net.mk N.V T).dedges) : ∃ t ∈ T, ∃ j : ℕ, ((rot3^[j] t).1, (rot3^[j] t).2.1) = e := by
  simp only [Net.dedges, List.mem_flatMap] at he
  obtain ⟨t, ht, he⟩ := he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  refine ⟨t, ht, ?_⟩
  rcases he with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

theorem reverse_mem (R : RivinWitness N) {e : Fin N.V × Fin N.V} (he : e ∈ (Net.mk N.V R.T).dedges) :
    (e.2, e.1) ∈ (Net.mk N.V R.T).dedges := by
  have h := R.closed
  simp only [Net.ClosedOriented, Net.closedOrientedB, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq, List.contains_iff_mem] at h
  exact (h.1.1.2 e he).2

/-- Across the edge `AB` of a placed face there is a placed face `(B, A, D)`, its first two points equal to
`B, A` up to sign. -/
theorem neighbor (F : TFace R) : ∃ F' : TFace R, F'.labs.1 = F.labs.2.1 ∧ F'.labs.2.1 = F.labs.1 ∧
    PEq F'.pts.1 F.pts.2.1 ∧ PEq F'.pts.2.1 F.pts.1 := by
  have he := reverse_mem R (mem_dedges (N := N) F.mem F.i)
  obtain ⟨t', ht', j, hj⟩ := of_mem_dedges he
  simp only [Prod.mk.injEq] at hj
  obtain ⟨g', hg', hp1, hp2⟩ := R.glue F.t F.mem t' ht' F.i j hj.1 hj.2
  refine ⟨⟨t', ht', j, F.g * g', F.deck.mul hg'⟩, hj.1, hj.2, ?_, ?_⟩
  · simp only [pts, lft]; rw [← Matrix.mulVec_mulVec]; exact hp1.mulVec F.g
  · simp only [pts, lft]; rw [← Matrix.mulVec_mulVec]; exact hp2.mulVec F.g

theorem side_pos (F : TFace R) : 0 < side F.pts.1 F.pts.2.1 F.pts.2.2 := by
  obtain ⟨h1, h2, h3⟩ := F.ccw
  have : side F.pts.1 F.pts.2.1 F.pts.2.2 =
      det2 F.pts.2.2 F.pts.1 * det2 F.pts.2.1 F.pts.2.2 * det2 F.pts.1 F.pts.2.1 := by
    simp only [side, det2]; ring
  rw [this]; positivity

/-- **The hinge comparison between neighbouring placed faces.** -/
theorem hinge (hP : PolyhedronFaces R.T R.vec) (F F' : TFace R) (h1 : F'.labs.1 = F.labs.2.1)
    (h2 : F'.labs.2.1 = F.labs.1) (hB : PEq F'.pts.1 F.pts.2.1) (hA : PEq F'.pts.2.1 F.pts.1) {Y : Z2}
    (hY : side F.pts.1 F.pts.2.1 Y ≤ 0) (q : Fin N.V) :
    -mink (F'.dev Y) (R.vec q) ≤ -mink (F.dev Y) (R.vec q) := by
  have hv : F'.vecs = (F.vecs.2.1, F.vecs.1, F'.vecs.2.2) := by simp only [vecs, h1, h2]
  have hF := F.faceData
  have hF' : FaceData F.vecs.2.1 F.vecs.1 F'.vecs.2.2 F.pts.2.1 F.pts.1 F'.pts.2.2 := by
    have := F'.faceData; rw [hv] at this; exact this.peq hB.symm hA.symm (PEq.refl _)
  have hC := F.side_pos
  have hD : side F.pts.1 F.pts.2.1 F'.pts.2.2 < 0 := by
    have := F'.side_pos
    rw [side_peq hB hA (PEq.refl _), side_swap] at this
    linarith
  have hsupF' : ∀ x, 0 ≤ det4 F.vecs.2.1 F.vecs.1 F'.vecs.2.2 (R.vec x) := fun x => by
    have := F'.support hP x; rwa [hv] at this
  have hconv := hconv_of_support hF hF' hC hD (Set.range R.vec) ⟨_, rfl⟩
    (fun v hv => by obtain ⟨x, rfl⟩ := hv; exact ⟨F.support hP x, hsupF' x⟩)
    (by
      obtain ⟨t, ht, x, hx⟩ := hP.2
      exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, hx.ne'⟩)
  have := hinge_le hF hF' hC hD hconv hY (F.support hP q) (hsupF' q)
  have hdev : F'.dev Y = IdealPrime.dev F.vecs.2.1 F.vecs.1 F'.vecs.2.2 F.pts.2.1 F.pts.1 F'.pts.2.2 Y := by
    unfold dev; rw [hv]; exact dev_peq _ _ _ hB hA (PEq.refl _) (PEq.refl _)
  rw [hdev]; exact this

end TFace

/-- The hinge comparison between neighbouring placed faces, as a property of `R`: the one input of the arm walk
(`cross_edge`, `walk`, `arm`) that depends on `R.shape`. -/
def HingeCmp (R : RivinWitness N) : Prop :=
  ∀ F F' : TFace R, F'.labs.1 = F.labs.2.1 → F'.labs.2.1 = F.labs.1 → PEq F'.pts.1 F.pts.2.1 →
    PEq F'.pts.2.1 F.pts.1 → ∀ Y, side F.pts.1 F.pts.2.1 Y ≤ 0 →
      ∀ q, -mink (F'.dev Y) (R.vec q) ≤ -mink (F.dev Y) (R.vec q)

theorem hingeCmp_of_poly (hP : PolyhedronFaces R.T R.vec) : HingeCmp R :=
  fun F F' h1 h2 hB hA _ hY q => TFace.hinge hP F F' h1 h2 hB hA hY q

end IdealPrime
