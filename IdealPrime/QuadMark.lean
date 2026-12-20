import IdealPrime.SmallQuad

/-!
# The other apex of a long-cap quadrilateral is supplied mark `4`

Second proof, nw3000 §1 ("the other apex is supplied mark 4; the dropped marks 1, 2 are distinct from it"). At a head
`x` with cap end `V` at fan position `−3` and unit neighbour `W` at `−5`, the face across `W V` has its third point
`Z` with `det2 V Z = det2 Z W = 1` (unit edges). In the coordinates `U = α Y₀ − β X` of the fan at `x`, `V = ±(Y₀ + 3X)`
and `W = ±(Y₀ + 5X)`, and the two determinants force `Z = ±(Y₀ + 4X)`, the supplied mark `4`. Marks `1, 2, 4` are
distinct at a vertex of degree at least five, which discharges `small_quad`'s mark hypotheses.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests Finset
open scoped Real

noncomputable section

variable {N : Net} {R : RivinWitness N}

/-- The Plücker identity in the frame `det2 X Y = 1`. -/
theorem det2_frame {X Y : Z2} (hXY : det2 X Y = 1) (U V : Z2) :
    det2 U V = det2 X U * det2 Y V - det2 Y U * det2 X V := by
  rw [← mul_one (det2 U V), ← hXY]; simp only [det2]; ring

/-- A fan vertex at an integer position `−j`: `det2 Y₀ V = −j det2 X V`. -/
theorem fan_int (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) {s : ℕ} {j : ℤ}
    (h : fanB F₀ Y₀ s = j) {B : Z2} (hB : PEq B (fseq F₀ s).pts.2.1) :
    det2 Y₀ B = j * det2 F₀.pts.1 B := by
  obtain ⟨h0, -, -⟩ := fan_face hXY (fseq F₀ s) (fseq_X F₀ s)
  have h0' : (det2 F₀.pts.1 (fseq F₀ s).pts.2.1 : ℝ) ≠ 0 := by exact_mod_cast h0
  have h' : (det2 Y₀ (fseq F₀ s).pts.2.1 : ℝ) / det2 F₀.pts.1 (fseq F₀ s).pts.2.1 = j := h
  rw [div_eq_iff h0'] at h'
  have e : det2 Y₀ (fseq F₀ s).pts.2.1 = j * det2 F₀.pts.1 (fseq F₀ s).pts.2.1 := by exact_mod_cast h'
  rcases hB with rfl | rfl
  · exact e
  · simp only [det2, Pi.neg_apply] at e ⊢; linear_combination -e

/-- **The other apex is mark `4`.** `F` is a face `(W, V, z)` across the edge `W V` of the face `(x, V, W)`, with
`V, W` at fan positions `−3, −5` and unit edges `V z`, `W z`. -/
theorem quad_mark (hN : N.ClosedOriented) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) {m : ℕ}
    (hcap : fanB F₀ Y₀ (m + 1) = -3) (hfive : fanB F₀ Y₀ (m + 2) = -5) {F : TFace R}
    (h1 : F.labs.1 = ell F₀ (m + 2)) (h2 : F.labs.2.1 = ell F₀ (m + 1))
    (hzV : -mink (R.vec (ell F₀ (m + 1))) (R.vec F.labs.2.2) = 1)
    (hzW : -mink (R.vec (ell F₀ (m + 2))) (R.vec F.labs.2.2) = 1) :
    F.labs.2.2 = N.linkIter F₀.labs.1 (R.lab Y₀) 4 := by
  set G := fseq F₀ (m + 1) with hG
  obtain ⟨F', e1, e2, p1, p2⟩ := G.rot.neighbor
  rw [G.labs_rot] at e1 e2
  rw [G.pts_rot] at p1 p2
  simp only [rot3] at e1 e2 p1 p2
  rw [hG, fseq_labs] at e1 e2
  simp only at e1 e2
  -- the same face across `W V`
  have hz : F'.labs.2.2 = F.labs.2.2 := by
    have a := F.arc_mem
    have a' := F'.arc_mem
    rw [h1, h2] at a
    rw [e1, e2] at a'
    rw [← linkNext_eq_of_mem R.closed a, ← linkNext_eq_of_mem R.closed a']
  rw [← hz] at hzV hzW ⊢
  -- the lattice
  set X := F₀.pts.1
  set A := F'.pts.1
  set B := F'.pts.2.1
  set Z := F'.pts.2.2
  have hA : det2 Y₀ A = -5 * det2 X A := by
    have hQ : PEq A (fseq F₀ (m + 2)).pts.2.1 := by
      rw [fseq_succ]; exact p1.trans G.turn_spec.2.symm
    have := fan_int F₀ hXY (j := -5) (by rw [hfive]; norm_num) hQ
    linear_combination this
  have hB : det2 Y₀ B = -3 * det2 X B := by
    have := fan_int F₀ hXY (j := -3) (by rw [hcap]; norm_num) p2
    linear_combination this
  obtain ⟨c1, c2, c3⟩ := F'.ccw
  have hd := F'.faceData
  have lbc : -mink (R.vec (ell F₀ (m + 1))) (R.vec F'.labs.2.2) = (det2 B Z : ℝ) ^ 2 := by
    have := hd.lbc; simp only [TFace.vecs, e2] at this; exact this
  have lca : -mink (R.vec (ell F₀ (m + 2))) (R.vec F'.labs.2.2) = (det2 Z A : ℝ) ^ 2 := by
    have := hd.lca; simp only [TFace.vecs, e1] at this; rw [mink_comm]; exact this
  have uBZ : det2 B Z = 1 := by
    have h : ((det2 B Z : ℤ) : ℝ) ^ 2 = 1 := by rw [← lbc, hzV]
    have h' : det2 B Z ^ 2 = 1 := by exact_mod_cast h
    nlinarith
  have uZA : det2 Z A = 1 := by
    have h : ((det2 Z A : ℤ) : ℝ) ^ 2 = 1 := by rw [← lca, hzW]
    have h' : det2 Z A ^ 2 = 1 := by exact_mod_cast h
    nlinarith
  rw [det2_frame hXY] at c1 uBZ uZA
  rw [hA, hB] at c1
  rw [hB] at uBZ
  rw [hA] at uZA
  have k1 : det2 X B * (det2 Y₀ Z + 3 * det2 X Z) = 1 := by linear_combination uBZ
  have k2 : det2 X A * (-(5 * det2 X Z) - det2 Y₀ Z) = 1 := by linear_combination uZA
  have k3 : 0 < det2 X A * det2 X B := by nlinarith
  have hcoef : det2 Y₀ Z = -4 * det2 X Z ∧ (det2 X Z = 1 ∨ det2 X Z = -1) := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' k1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' k2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    rw [a1, b1] at k3 <;> norm_num at k3 <;> omega
  obtain ⟨hβ, hα⟩ := hcoef
  have hZ := eq_of_coords hXY (V := Z) rfl rfl
  rw [hβ] at hZ
  have hlab : R.lab Z = N.linkIter F₀.labs.1 (R.lab Y₀) 4 := by
    rw [← F₀.lab_pts.1, ← lab_line hN hXY 4]
    rcases hα with e | e <;> rw [e] at hZ <;> rw [hZ]
    · congr 1; funext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    · rw [← R.farey.neg]; congr 1; funext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [← hlab, F'.lab_pts.2.2]

/-- **§1 at a head, with the face across `W V`** (`small_quad` with its mark hypotheses discharged by `quad_mark`). -/
theorem small_quad_face (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 543 / 1000 < q)
    (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (h0 : fanB F₀ Y₀ 0 = 0)
    (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1) {m : ℕ} (hcap : fanB F₀ Y₀ (m + 1) = -3)
    (hfive : fanB F₀ Y₀ (m + 2) = -5) {F : TFace R} (h1 : F.labs.1 = ell F₀ (m + 2))
    (h2 : F.labs.2.1 = ell F₀ (m + 1)) (hzV : -mink (R.vec (ell F₀ (m + 1))) (R.vec F.labs.2.2) = 1)
    (hzW : -mink (R.vec (ell F₀ (m + 2))) (R.vec F.labs.2.2) = 1) :
    16 < 17 * -mink (R.vec F₀.labs.1) (R.vec F.labs.2.2) := by
  have hz := quad_mark hN F₀ hXY hcap hfive h1 h2 hzV hzW
  have hd5 := head_deg hN hP F₀ hXY h0 hlong
  have hL' := hL F₀.labs.1
  have arc : ∀ j, (N.linkIter F₀.labs.1 (R.lab Y₀) j, N.linkIter F₀.labs.1 (R.lab Y₀) (j + 1)) ∈
      N.linkArcs F₀.labs.1 := fun j => by
    have := line_arc (R := R) hN hXY j; rwa [F₀.lab_pts.1] at this
  have hne : ∀ i j, i < j → j < 5 → N.linkIter F₀.labs.1 (R.lab Y₀) i ≠ N.linkIter F₀.labs.1 (R.lab Y₀) j :=
    fun i j hij hj => by
      have h := linkIter_ne hN hL' (arc i) (j := j - i) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rw [← linkIter_add, Nat.add_sub_cancel' hij.le] at h
      exact fun e => h e.symm
  refine small_quad hN hP hM hmin hq F₀ hXY h0 hlong hcap hfive ?_ hzV hzW ?_ ?_
  · rw [hz]; exact (ne_of_mem_linkArcs hN (arc 4)).1.symm
  · rw [hz]; exact hne 1 4 (by norm_num) (by norm_num)
  · rw [hz]; exact hne 2 4 (by norm_num) (by norm_num)

end

end IdealPrime
