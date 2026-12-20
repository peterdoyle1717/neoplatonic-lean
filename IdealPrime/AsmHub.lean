import IdealPrime.RivinCore
import IdealPrime.Faces
import FixedSep.Develop

/-!
# The assembly, packet A1: lengths, hub and count

Spec `notes/g1-specs/2026-11-06-idealprime-assembly.md` §1–2 (G1 APPROVE WITH FIXES, 2026-11-06 16:41, Sol,
`notes/codex-consults/2026-11-06-163656-g1-assembly.md`). For `R : Realizable N`:

* `Realizable.M`, `Realizable.len`, `Realizable.ang`: `T` as a net, the length of a directed edge of `T` read from the
  face holding it, and the corner angles;
* the bridge between `rot3^[i]` indexing (`RivinCore`) and `faceVertex` (`FixedSep`), period-3 lemmas;
* `len_face`, `len_symm`, `len_pos`; the strict triangle inequalities and the angle sum `π` of a disk face;
* (GB) the pins' angle sums total `(n − 2)π`, and each is positive.
-/

namespace IdealPrime

open FixedSep FixedSep.Develop Matrix Finset
open scoped Real

variable {N : Net}

/-! ## Indexing -/

/-- Corner `j` of `t` in `rot3` form: `(rot3^[j] t) = (t_j, t_{j+1}, t_{j+2})`. -/
theorem rot3_iter_fin (M : Net) (t : Fin M.V × Fin M.V × Fin M.V) (j : Fin 3) :
    rot3^[j.val] t = (M.faceVertex t j, M.faceVertex t (j + 1), M.faceVertex t (j + 2)) := by
  obtain ⟨a, b, c⟩ := t
  fin_cases j <;> rfl

theorem rot3_iter_add_three {α : Type*} (t : α × α × α) (i : ℕ) : rot3^[i + 3] t = rot3^[i] t := by
  rw [rot3_iter_mod _ (i + 3), rot3_iter_mod _ i, Nat.add_mod_right]

theorem elen_add_three {V : ℕ} (u : Fin V → ℝ) (lift : Fin V × Fin V × Fin V → Z2 × Z2 × Z2)
    (t : Fin V × Fin V × Fin V) (i : ℕ) : elen u lift t (i + 3) = elen u lift t i := by
  simp only [elen, rot3_iter_add_three]

theorem elen_mod {V : ℕ} (u : Fin V → ℝ) (lift : Fin V × Fin V × Fin V → Z2 × Z2 × Z2)
    (t : Fin V × Fin V × Fin V) (i : ℕ) : elen u lift t i = elen u lift t (i % 3) := by
  simp only [elen]
  rw [rot3_iter_mod (lift t) i, rot3_iter_mod t i]

theorem cornerAng_add_three {V : ℕ} (u : Fin V → ℝ) (lift : Fin V × Fin V × Fin V → Z2 × Z2 × Z2)
    (t : Fin V × Fin V × Fin V) (i : ℕ) : cornerAng u lift t (i + 3) = cornerAng u lift t i := by
  simp only [cornerAng, show i + 3 + 2 = i + 2 + 3 by ring, show i + 3 + 1 = i + 1 + 3 by ring, elen_add_three]

/-- The corner angle is the law-of-cosines angle opposite side `i + 1`. -/
theorem cornerAng_eq_triAngle {V : ℕ} (u : Fin V → ℝ) (lift : Fin V × Fin V × Fin V → Z2 × Z2 × Z2)
    (t : Fin V × Fin V × Fin V) (i : ℕ) :
    cornerAng u lift t i = triAngle (elen u lift t (i + 1)) (elen u lift t i) (elen u lift t (i + 2)) := rfl

theorem triAngle_swap (a b c : ℝ) : triAngle a b c = triAngle a c b := by
  unfold triAngle
  rw [add_comm (b ^ 2), mul_right_comm]

namespace Realizable

variable (R : Realizable N)

/-- `T` as a net. -/
abbrev M : Net := Net.mk N.V R.T

/-- The length of the directed edge `x → y` of `T`: `elen` of the face holding it, at that edge (`atDedge`: the sum
over the faces and corners holding `x → y`, exactly one by `closed`). -/
noncomputable def len (x y : Fin N.V) : ℝ :=
  atDedge R.M (fun t j => elen R.u R.lift t j.val) x y

/-- The angle at corner `j` of `t`, as a function on faces for `Developed`. -/
noncomputable def ang (t : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) : ℝ :=
  cornerAng R.u R.lift t j.val

theorem closedM : R.M.ClosedOriented := R.closed

theorem sphereM : R.M.SphereLike := R.sphere

theorem connectedM : R.M.connectedB = true := by
  have h := R.sphere
  simp only [Net.SphereLike, Net.sphereLikeB, Bool.and_eq_true] at h
  exact h.1.1

theorem linkCycleM (w : Fin N.V) : R.M.linkCycleB w = true := by
  have h := R.sphere
  simp only [Net.SphereLike, Net.sphereLikeB, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.2 w (List.mem_finRange w)

theorem eulerM : R.M.eulerB = true := eulerB_of_sphere R.sphere

/-- The vertices of `t` in `rot3` form are `faceVertex`. -/
theorem rot3_iter_eq (t : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    rot3^[j.val] t = (R.M.faceVertex t j, R.M.faceVertex t (j + 1), R.M.faceVertex t (j + 2)) :=
  rot3_iter_fin R.M t j

/-! ## Lengths -/

theorem det2_pos {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T) (i : ℕ) :
    0 < det2 (rot3^[i] (R.lift t)).1 (rot3^[i] (R.lift t)).2.1 := by
  obtain ⟨-, -, -, -, -, -, h1, h2, h3⟩ := R.isLift t ht
  rw [rot3_iter_mod]
  have := Nat.mod_lt i (show 0 < 3 by norm_num)
  interval_cases i % 3
  · exact h1
  · exact h2
  · exact h3

theorem elen_pos {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T) (i : ℕ) : 0 < elen R.u R.lift t i := by
  unfold elen
  have h := R.det2_pos ht i
  have : (0 : ℝ) < |((det2 (rot3^[i] (R.lift t)).1 (rot3^[i] (R.lift t)).2.1 : ℤ) : ℝ)| := by
    rw [abs_pos]; exact_mod_cast h.ne'
  positivity

theorem len_face {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T) (j : Fin 3) :
    R.len (R.M.faceVertex t j) (R.M.faceVertex t (j + 1)) = elen R.u R.lift t j.val :=
  atDedge_eq (N := R.M) R.closed (fun t j => elen R.u R.lift t j.val) ht j

/-- The directed edges of `T` at a face and corner. -/
theorem exists_corner {x y : Fin N.V} (h : (x, y) ∈ R.M.dedges) :
    ∃ t ∈ R.T, ∃ j : Fin 3, R.M.faceVertex t j = x ∧ R.M.faceVertex t (j + 1) = y := by
  obtain ⟨t, ht, j, h1, h2⟩ := FlatMargins.exists_face_of_dedge (N := R.M) h
  exact ⟨t, ht, j + 1, h1, by rw [add_assoc]; exact h2⟩

theorem len_pos {x y : Fin N.V} (h : (x, y) ∈ R.M.dedges) : 0 < R.len x y := by
  obtain ⟨t, ht, j, rfl, rfl⟩ := R.exists_corner h
  rw [R.len_face ht]
  exact R.elen_pos ht _

theorem det2_swap (X Y : Z2) : det2 Y X = -det2 X Y := by simp only [det2]; ring

/-- The two faces at an edge give it the same length: `glue` relates their lifts by a deck motion of determinant 1,
up to sign at each end, and `|det2|` is invariant under both. -/
theorem len_symm {x y : Fin N.V} (h : (x, y) ∈ R.M.dedges) : R.len y x = R.len x y := by
  have h' := (closedOriented_parts R.closed).2.1 _ h
  obtain ⟨t₁, ht₁, i, rfl, rfl⟩ := R.exists_corner h
  obtain ⟨t₂, ht₂, j, hj1, hj2⟩ := R.exists_corner h'
  simp only at hj1 hj2
  conv_lhs => rw [← hj1, ← hj2]
  rw [R.len_face ht₁, R.len_face ht₂]
  have e1 := R.rot3_iter_eq t₁ i
  have e2 := R.rot3_iter_eq t₂ j
  obtain ⟨g, hg, hp1, hp2⟩ := R.glue t₁ ht₁ t₂ ht₂ i.val j.val (by rw [e1, e2]; exact hj1)
    (by rw [e1, e2]; exact hj2)
  have hsq := sq_det2_peq (PEq.symm hp2) (PEq.symm hp1)
  rw [det2_deck hg.1, det2_swap (rot3^[j.val] (R.lift t₂)).1 (rot3^[j.val] (R.lift t₂)).2.1] at hsq
  push_cast at hsq
  rw [neg_sq] at hsq
  have habs := (sq_eq_sq_iff_abs_eq_abs _ _).1 hsq
  unfold elen
  rw [e1, e2] at *
  simp only at hj1 hj2 ⊢
  rw [hj1, hj2, habs, add_comm (R.u (R.M.faceVertex t₁ (i + 1)))]

/-! ## Disk faces -/

/-- The strict triangle inequalities for the sides at corner `i` of a disk face, in `triAngle`'s order. -/
theorem tri_strict_at {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T) (hoff : OffInf R.vinf t) (i : ℕ) :
    TriStrict (elen R.u R.lift t (i + 1)) (elen R.u R.lift t i) (elen R.u R.lift t (i + 2)) := by
  have h0 := R.tri t ht hoff i
  have h1 := R.tri t ht hoff (i + 1)
  have h2 := R.tri t ht hoff (i + 2)
  rw [show i + 1 + 1 = i + 2 by ring, show i + 1 + 2 = i + 3 by ring, elen_add_three] at h1
  rw [show i + 2 + 1 = i + 3 by ring, show i + 2 + 2 = i + 1 + 3 by ring, elen_add_three, elen_add_three] at h2
  exact ⟨R.elen_pos ht _, R.elen_pos ht _, R.elen_pos ht _, by linarith, by linarith, by linarith⟩

theorem cornerAng_pos {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T) (hoff : OffInf R.vinf t) (i : ℕ) :
    0 < cornerAng R.u R.lift t i := by
  have hs := sin_triAngle_pos (R.tri_strict_at ht hoff i)
  rw [cornerAng_eq_triAngle]
  rcases (triAngle_nonneg _ _ _).lt_or_eq with h | h
  · exact h
  · rw [← h, Real.sin_zero] at hs; exact absurd hs (lt_irrefl _)

theorem cornerAng_lt_pi {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T) (hoff : OffInf R.vinf t) (i : ℕ) :
    cornerAng R.u R.lift t i < π := by
  have hs := sin_triAngle_pos (R.tri_strict_at ht hoff i)
  rw [cornerAng_eq_triAngle]
  rcases (triAngle_le_pi _ _ _).lt_or_eq with h | h
  · exact h
  · rw [h, Real.sin_pi] at hs; exact absurd hs (lt_irrefl _)

theorem cornerAng_nonneg (t : Fin N.V × Fin N.V × Fin N.V) (i : ℕ) : 0 ≤ cornerAng R.u R.lift t i :=
  Real.arccos_nonneg _

/-- The angles of a disk face sum to `π`. -/
theorem angle_sum {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T) (hoff : OffInf R.vinf t) :
    cornerAng R.u R.lift t 0 + cornerAng R.u R.lift t 1 + cornerAng R.u R.lift t 2 = π := by
  have h := triAngle_add_add (R.tri_strict_at ht hoff 0)
  have e3 : elen R.u R.lift t 3 = elen R.u R.lift t 0 := elen_add_three _ _ t 0
  have e4 : elen R.u R.lift t 4 = elen R.u R.lift t 1 := elen_add_three _ _ t 1
  simp only [cornerAng_eq_triAngle, zero_add, Nat.reduceAdd, e3, e4] at h ⊢
  linarith

/-! ## The count -/

theorem rot3_iter_fst_mem (t : Fin N.V × Fin N.V × Fin N.V) (i : ℕ) :
    (rot3^[i] t).1 = t.1 ∨ (rot3^[i] t).1 = t.2.1 ∨ (rot3^[i] t).1 = t.2.2 := by
  rw [rot3_iter_mod]
  have := Nat.mod_lt i (show 0 < 3 by norm_num)
  obtain ⟨a, b, c⟩ := t
  interval_cases i % 3 <;> simp [rot3]

theorem sum_fin_list_real {V : ℕ} {α : Type*} (l : List α) (g : Fin V → α → ℝ) :
    ∑ v, (l.map (g v)).sum = (l.map fun t => ∑ v, g v t).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- The angle sums at all vertices total `π` per disk face. -/
theorem sum_angSum :
    ∑ v, angSum R.T R.u R.lift R.vinf v = (R.T.map fun t => if OffInf R.vinf t then π else 0).sum := by
  unfold angSum
  rw [sum_fin_list_real]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  by_cases hoff : OffInf R.vinf t
  · simp only [if_pos hoff]
    rw [sum_fin_list_real, ← R.angle_sum ht hoff]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp [List.range_succ]
    ring
  · simp [hoff]

theorem angSum_vinf : angSum R.T R.u R.lift R.vinf R.vinf = 0 := by
  unfold angSum
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
  split_ifs with hoff
  · apply List.sum_eq_zero
    intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    rw [if_neg]
    obtain ⟨h1, h2, h3⟩ := hoff
    rcases rot3_iter_fst_mem t i with e | e | e <;> rw [e] <;> assumption
  · rfl

theorem angSum_nonneg (v : Fin N.V) : 0 ≤ angSum R.T R.u R.lift R.vinf v := by
  unfold angSum
  apply List.sum_nonneg
  intro x hx
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · apply List.sum_nonneg
    intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    split_ifs
    · exact R.cornerAng_nonneg t i
    · exact le_rfl
  · exact le_rfl

/-- The faces at `v` counted: `deg v` of them. -/
theorem length_filterMap_rotAt_eq (M : Net) (v : Fin M.V) (l : List (Fin M.V × Fin M.V × Fin M.V)) :
    ((l.filterMap (M.rotAt v)).length : ℝ) = (l.map fun t => if OffInf v t then (0 : ℝ) else 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have key : (M.rotAt v a).isSome = !decide (OffInf v a) := by
      obtain ⟨x, y, z⟩ := a
      unfold Net.rotAt OffInf
      by_cases h1 : x = v <;> by_cases h2 : y = v <;> by_cases h3 : z = v <;> simp [h1, h2, h3]
    rw [List.map_cons, List.sum_cons]
    cases hr : M.rotAt v a with
    | none =>
      have h : OffInf v a := by simpa [hr] using key
      simp only [List.filterMap_cons, hr, if_pos h, zero_add]
      exact ih
    | some b =>
      have h : ¬ OffInf v a := by simpa [hr] using key
      simp only [List.filterMap_cons, hr, if_neg h, List.length_cons]
      push_cast
      rw [ih]
      ring

theorem sum_hub_faces : (R.T.map fun t => if OffInf R.vinf t then (0 : ℝ) else 1).sum = R.M.deg R.vinf := by
  rw [← length_filterMap_rotAt_eq R.M R.vinf R.T, ← length_linkArcs (N := R.M) R.closed R.vinf]
  rfl

/-- `|T| = 2V − 4`. -/
theorem length_T : (R.T.length : ℝ) = 2 * N.V - 4 := by
  have hT := sum_deg_sphere R.closed R.eulerM
  have h1 := length_dedges (N := R.M)
  have h2 := length_dedges_eq R.closed
  have h3 := sum_deg R.closed
  have : (∑ v, (R.M.deg v : ℤ)) = 3 * R.T.length := by
    have : (∑ v, R.M.deg v) = 3 * R.T.length := by rw [h3, ← h2, h1]
    exact_mod_cast this
  have h4 : (3 * R.T.length : ℤ) = 6 * N.V - 12 := by rw [← this]; exact hT
  have h5 : ((3 * R.T.length : ℤ) : ℝ) = ((6 * N.V - 12 : ℤ) : ℝ) := by rw [h4]
  push_cast at h5
  linarith

theorem sum_ite_const_list {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] (c : ℝ) :
    (l.map fun t => if p t then c else 0).sum = c * l.length - c * (l.map fun t => if p t then (0 : ℝ) else 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    split_ifs <;> push_cast <;> ring

/-- The angle sums total `π (|T| − n)`. -/
theorem sum_angSum_eq : ∑ v, angSum R.T R.u R.lift R.vinf v = π * (2 * N.V - 4 - R.M.deg R.vinf) := by
  rw [R.sum_angSum, sum_ite_const_list, R.sum_hub_faces, R.length_T]
  ring

/-! ## The pins -/

/-- `AdjInf` is the directed edge `v → vinf` of `T`. -/
theorem adjInf_iff (v : Fin N.V) : AdjInf R.T R.vinf v ↔ (v, R.vinf) ∈ R.M.dedges := by
  constructor
  · rintro ⟨t, ht, i, h1, h2⟩
    rw [rot3_iter_mod] at h1 h2
    have hj : i % 3 < 3 := Nat.mod_lt i (by norm_num)
    have e := R.rot3_iter_eq t ⟨i % 3, hj⟩
    simp only at e
    rw [e] at h1 h2
    simp only at h1 h2
    rw [← h1, ← h2]
    exact mem_dedges_of_mem (N := R.M) ht (corner_mem_fedges (N := R.M) t _)
  · intro h
    obtain ⟨t, ht, j, h1, h2⟩ := R.exists_corner h
    refine ⟨t, ht, j.val, ?_, ?_⟩ <;> rw [R.rot3_iter_eq t j]
    · exact h1
    · exact h2

theorem deg_pos : 0 < R.M.deg R.vinf := by
  have := three_le_deg (N := R.M) R.closed R.connectedM R.linkCycleM R.vinf
  omega

/-- The directed edges into `vinf` come from the pins `lv vinf k`, `k < n`. -/
theorem dedge_vinf_iff (v : Fin N.V) :
    (v, R.vinf) ∈ R.M.dedges ↔ ∃ k < R.M.deg R.vinf, R.M.lv R.vinf k = v := by
  have hL := R.linkCycleM R.vinf
  constructor
  · intro h
    obtain ⟨t, ht, j, h1, h2⟩ := R.exists_corner h
    have harc : (R.M.faceVertex t (j + 2), v) ∈ R.M.linkArcs R.vinf := by
      rw [mem_linkArcs_iff (N := R.M) R.closed]
      obtain ⟨a, b, c⟩ := t
      fin_cases j <;> simp only [Net.faceVertex] at h1 h2 ⊢ <;> subst h1 h2 <;> simp_all
    obtain ⟨k, hk, -, hk2⟩ := exists_lv_of_mem (N := R.M) R.closed hL harc
    rcases Nat.lt_or_ge (k + 1) (R.M.deg R.vinf) with hlt | hge
    · exact ⟨k + 1, hlt, hk2⟩
    · refine ⟨0, R.deg_pos, ?_⟩
      have e : k + 1 = R.M.deg R.vinf := by omega
      rw [← hk2, e, ← add_zero (R.M.deg R.vinf), lv_deg_add (N := R.M) R.closed hL]
  · rintro ⟨k, -, rfl⟩
    have harc := lv_arc (N := R.M) R.closed hL (k + R.M.deg R.vinf - 1)
    have e : k + R.M.deg R.vinf - 1 + 1 = R.M.deg R.vinf + k := by have := R.deg_pos; omega
    rw [e, lv_deg_add (N := R.M) R.closed hL] at harc
    exact (dedges_of_mem_linkArcs (N := R.M) harc).2.2

/-- The pins as a finset. -/
noncomputable def pins : Finset (Fin N.V) := (Finset.range (R.M.deg R.vinf)).image (R.M.lv R.vinf)

theorem card_pins : R.pins.card = R.M.deg R.vinf := by
  unfold pins
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  exact lv_inj (N := R.M) R.closed (R.linkCycleM R.vinf) (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h

theorem mem_pins_iff (v : Fin N.V) : v ∈ R.pins ↔ AdjInf R.T R.vinf v := by
  rw [R.adjInf_iff, R.dedge_vinf_iff]
  unfold pins
  simp only [Finset.mem_image, Finset.mem_range]

theorem vinf_not_mem_pins : R.vinf ∉ R.pins := by
  unfold pins
  simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
  intro k _ h
  exact (lv_ne (N := R.M) R.closed (R.linkCycleM R.vinf) k).1 h.symm

/-- **(GB)** The pins' angle sums total `(n − 2)π`. -/
theorem sum_pins_angSum :
    ∑ k ∈ Finset.range (R.M.deg R.vinf), angSum R.T R.u R.lift R.vinf (R.M.lv R.vinf k) =
      (R.M.deg R.vinf - 2) * π := by
  have hinj : Set.InjOn (R.M.lv R.vinf) (Finset.range (R.M.deg R.vinf)) := fun i hi j hj h =>
    lv_inj (N := R.M) R.closed (R.linkCycleM R.vinf) (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h
  rw [← Finset.sum_image hinj]
  change ∑ v ∈ R.pins, _ = _
  have htot := R.sum_angSum_eq
  rw [← Finset.sum_add_sum_compl R.pins] at htot
  have hrest : ∑ v ∈ R.pinsᶜ, angSum R.T R.u R.lift R.vinf v = 2 * π * ((N.V : ℝ) - R.M.deg R.vinf - 1) := by
    have hv : R.vinf ∈ R.pinsᶜ := Finset.mem_compl.2 R.vinf_not_mem_pins
    rw [← Finset.add_sum_erase _ _ hv, R.angSum_vinf, zero_add]
    rw [Finset.sum_congr rfl (g := fun _ => 2 * π)]
    · rw [Finset.sum_const, Finset.card_erase_of_mem hv, Finset.card_compl, R.card_pins, nsmul_eq_mul]
      have h3 := three_le_deg (N := R.M) R.closed R.connectedM R.linkCycleM R.vinf
      have hle : R.M.deg R.vinf + 1 ≤ N.V := by
        have := Finset.card_le_univ (R.pins ∪ {R.vinf})
        rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 R.vinf_not_mem_pins), R.card_pins,
          Finset.card_singleton, Fintype.card_fin] at this
        exact this
      rw [Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    · intro v hv
      obtain ⟨hne, hv⟩ := Finset.mem_erase.1 hv
      have hnp : ¬ AdjInf R.T R.vinf v := fun h => Finset.mem_compl.1 hv ((R.mem_pins_iff v).2 h)
      exact R.flat v hne hnp
  rw [hrest] at htot
  linarith

theorem lv_dedge (k : ℕ) : (R.M.lv R.vinf k, R.vinf) ∈ R.M.dedges := by
  have hL := R.linkCycleM R.vinf
  have harc := lv_arc (N := R.M) R.closed hL (k + R.M.deg R.vinf - 1)
  have e : k + R.M.deg R.vinf - 1 + 1 = R.M.deg R.vinf + k := by have := R.deg_pos; omega
  rw [e, lv_deg_add (N := R.M) R.closed hL] at harc
  exact (dedges_of_mem_linkArcs (N := R.M) harc).2.2

/-- One face's term in `angSum`. -/
theorem term_nonneg (v : Fin N.V) (t : Fin N.V × Fin N.V × Fin N.V) :
    0 ≤ (if OffInf R.vinf t then ((List.range 3).map fun i =>
      if (rot3^[i] t).1 = v then cornerAng R.u R.lift t i else 0).sum else 0) := by
  split_ifs
  · apply List.sum_nonneg
    intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    split_ifs
    · exact R.cornerAng_nonneg t i
    · exact le_rfl
  · exact le_rfl

theorem cornerAng_le_angSum {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T) (hoff : OffInf R.vinf t)
    {i : ℕ} (hi : i < 3) {v : Fin N.V} (hv : (rot3^[i] t).1 = v) :
    cornerAng R.u R.lift t i ≤ angSum R.T R.u R.lift R.vinf v := by
  unfold angSum
  refine le_trans ?_ (List.single_le_sum (fun x hx => ?_) _ (List.mem_map.2 ⟨t, ht, rfl⟩))
  · rw [if_pos hoff]
    refine le_trans ?_ (List.single_le_sum (fun y hy => ?_) _
      (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
    · rw [if_pos hv]
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      split_ifs
      · exact R.cornerAng_nonneg t j
      · exact le_rfl
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
    exact R.term_nonneg v s

/-- Each pin is a corner of a disk face (G1: three faces at a pin, two at `vinf`), so its angle sum is positive. -/
theorem angSum_pin_pos (k : ℕ) : 0 < angSum R.T R.u R.lift R.vinf (R.M.lv R.vinf k) := by
  set p := R.M.lv R.vinf k with hp
  have hLp := R.linkCycleM p
  have hd := three_le_deg (N := R.M) R.closed R.connectedM R.linkCycleM p
  have hpv : p ≠ R.vinf := fun e => (lv_ne (N := R.M) R.closed (R.linkCycleM R.vinf) k).1 e.symm
  -- the arc `(vinf, w)` of `p`'s link, from the face holding `p → vinf`
  obtain ⟨t, ht, j, h1, h2⟩ := R.exists_corner (R.lv_dedge k)
  have harc : (R.vinf, R.M.faceVertex t (j + 2)) ∈ R.M.linkArcs p := by
    rw [mem_linkArcs_iff (N := R.M) R.closed]
    obtain ⟨a, b, c⟩ := t
    fin_cases j <;> simp only [Net.faceVertex] at h1 h2 ⊢ <;> rw [← hp] at h1 <;> subst h1 h2 <;> simp_all
  obtain ⟨m, hm, hm1, -⟩ := exists_lv_of_mem (N := R.M) R.closed hLp harc
  -- the next arc `(lv p (m+1), lv p (m+2))` misses `vinf`
  have hx : R.M.lv p (m + 1) ≠ R.vinf := by
    rw [← hm1]
    exact lv_ne_lv (N := R.M) R.closed hLp (by omega) hm.le (by omega) (by omega) (by omega)
  have hy : R.M.lv p (m + 2) ≠ R.vinf := by
    rw [← hm1]
    rcases Nat.lt_or_ge (m + 2) (R.M.deg p + 1) with hlt | hge
    · exact lv_ne_lv (N := R.M) R.closed hLp (by omega) hm.le (by omega) (by omega) (by omega)
    · have e : m + 2 = R.M.deg p + 1 := by omega
      rw [e, lv_deg_add (N := R.M) R.closed hLp]
      exact lv_ne_lv (N := R.M) R.closed hLp (by omega) hm.le (by omega) (by omega) (by omega)
  have harc2 := lv_arc (N := R.M) R.closed hLp (m + 1)
  rw [show m + 1 + 1 = m + 2 by ring] at harc2
  rw [mem_linkArcs_iff (N := R.M) R.closed] at harc2
  rcases harc2 with hf | hf | hf
  · have hoff : OffInf R.vinf (p, R.M.lv p (m + 1), R.M.lv p (m + 2)) := ⟨hpv, hx, hy⟩
    exact lt_of_lt_of_le (R.cornerAng_pos hf hoff 0) (R.cornerAng_le_angSum hf hoff (by norm_num) rfl)
  · have hoff : OffInf R.vinf (R.M.lv p (m + 2), p, R.M.lv p (m + 1)) := ⟨hy, hpv, hx⟩
    exact lt_of_lt_of_le (R.cornerAng_pos hf hoff 1) (R.cornerAng_le_angSum hf hoff (by norm_num) rfl)
  · have hoff : OffInf R.vinf (R.M.lv p (m + 1), R.M.lv p (m + 2), p) := ⟨hx, hy, hpv⟩
    exact lt_of_lt_of_le (R.cornerAng_pos hf hoff 2) (R.cornerAng_le_angSum hf hoff (by norm_num) rfl)

/-- A disk face exists (G1 fix 7): the pin `lv vinf 0` is a corner of one. -/
theorem disk_face_exists : ∃ t ∈ R.T, OffInf R.vinf t := by
  by_contra h
  push Not at h
  have hpos := R.angSum_pin_pos 0
  have : angSum R.T R.u R.lift R.vinf (R.M.lv R.vinf 0) = 0 := by
    unfold angSum
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    rw [if_neg (h t ht)]
  linarith

/-! ## The turns at the pins -/

theorem adjInf_lv (k : ℕ) : AdjInf R.T R.vinf (R.M.lv R.vinf k) := (R.adjInf_iff _).2 (R.lv_dedge k)

/-- The turn at a pin, `π − angSum`, lies in `[0, π)`. -/
theorem turn_mem (k : ℕ) :
    0 ≤ π - angSum R.T R.u R.lift R.vinf (R.M.lv R.vinf k) ∧ π - angSum R.T R.u R.lift R.vinf (R.M.lv R.vinf k) < π :=
  ⟨by linarith [R.convex _ (R.adjInf_lv k)], by linarith [R.angSum_pin_pos k]⟩

/-- The `n` turns total `2π`. -/
theorem turn_sum :
    ∑ k ∈ Finset.range (R.M.deg R.vinf), (π - angSum R.T R.u R.lift R.vinf (R.M.lv R.vinf k)) = 2 * π := by
  rw [Finset.sum_sub_distrib, R.sum_pins_angSum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end Realizable

/-! ## Definitions for the development and the empty circles (spec §1) -/

/-- The boundary of the disk turns left by `τ (p_k) ∈ [0, π)` at each pin, the `n` turns summing to `2π`: the
`(G-n)`, `(G-≤)` version of `FixedSep.Embed.Turning`. -/
def TurningN (M : Net) (h : Fin M.V) (n : ℕ) (z : Fin M.V → ℂ) (τ : Fin M.V → ℝ) : Prop :=
  (∀ i : ℕ, 0 ≤ τ (M.lv h i) ∧ τ (M.lv h i) < π ∧ ∃ r : ℝ, 0 < r ∧
    z (M.lv h (i + n - 1)) - z (M.lv h i) =
      (r : ℂ) * Complex.exp ((τ (M.lv h i) : ℂ) * Complex.I) * (z (M.lv h i) - z (M.lv h (i + 1)))) ∧
  ∑ i ∈ Finset.range n, τ (M.lv h i) = 2 * π

/-- Non-strict `FixedSep.EmptyCircle.DiskGap`: the two angles opposite an edge held both ways by disk faces sum to at
most `π`. -/
def DiskGapLe (M : Net) (h : Fin M.V) (θ : Fin M.V × Fin M.V × Fin M.V → Fin 3 → ℝ) : Prop :=
  ∀ f ∈ M.faces, ∀ f' ∈ M.faces, ∀ j j' : Fin 3, (¬∃ a, M.faceVertex f a = h) → (¬∃ a, M.faceVertex f' a = h) →
    M.faceVertex f' (j' + 1) = M.faceVertex f (j + 2) → M.faceVertex f' (j' + 2) = M.faceVertex f (j + 1) →
    θ f j + θ f' j' ≤ π

namespace Realizable

variable (R : Realizable N)

theorem offInf_of_not {f : Fin N.V × Fin N.V × Fin N.V} (hf : ¬∃ a, R.M.faceVertex f a = R.vinf) :
    OffInf R.vinf f :=
  ⟨fun e => hf ⟨0, by simpa [Net.faceVertex] using e⟩, fun e => hf ⟨1, by simpa [Net.faceVertex] using e⟩,
    fun e => hf ⟨2, by simpa [Net.faceVertex] using e⟩⟩

theorem cornerAng_succ_add_two (t : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    cornerAng R.u R.lift t ((j + 1 : Fin 3).val + 2) = cornerAng R.u R.lift t j.val := by
  fin_cases j
  · exact cornerAng_add_three _ _ t 0
  · exact cornerAng_add_three _ _ t 1
  · rfl

/-- `R.delaunay` as `DiskGapLe` (spec §1): at `f`'s corner `j`, the shared edge is `f`'s edge from corner `j + 1`,
which is `R.delaunay`'s `(t₁, i) = (f, j + 1)`, `(t₂, j) = (f', j' + 1)`. -/
theorem diskGapLe : DiskGapLe R.M R.vinf R.ang := by
  intro f hf f' hf' j j' hno hno' e1 e2
  have h := R.delaunay f hf f' hf' (R.offInf_of_not hno) (R.offInf_of_not hno') (j + 1).val (j' + 1).val
    (by rw [R.rot3_iter_eq, R.rot3_iter_eq]; simp only [fin3_add_one_add_one]; exact e1)
    (by rw [R.rot3_iter_eq, R.rot3_iter_eq]; simp only [fin3_add_one_add_one]; exact e2)
  rw [R.cornerAng_succ_add_two, R.cornerAng_succ_add_two] at h
  exact h

end Realizable

end IdealPrime
