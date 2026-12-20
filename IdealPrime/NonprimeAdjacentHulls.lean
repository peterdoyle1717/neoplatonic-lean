import IdealPrime.NonprimeSeamLabels
import IdealPrime.NonprimeExposedHulls
import FixedSep.Nondeg
import FixedSep.Tests

/-! Adjacent prime leaves meet exactly in their closed Klein seam triangle. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Tests FiniteRadius

theorem adjacent_prime_leaf_hulls_inter {N : Net} (T : PrimeCutTree N)
    (p q : List Bool) (hp : p ∈ primeLeafAddresses T) (hq : q ∈ primeLeafAddresses T)
    (h : primeBlockAdjacent T p q) (Z : Fin N.V → Fin 4 → ℝ)
    (L : IdealRealization (primeLeafAt T p hp).net)
    (R : IdealRealization (primeLeafAt T q hq).net)
    (hL : FixedSep.StrictlyConvex L) (hR : FixedSep.StrictlyConvex R)
    (hZL : ∀ i, L.vec i = Z ((primeLeafAt T p hp).decode i))
    (hZR : ∀ i, R.vec i = Z ((primeLeafAt T q hq).decode i)) :
    let S := Finset.univ.image (primeLeafAt T p hp).decode
    let U := Finset.univ.image (primeLeafAt T q hq).decode
    hull Z S ∩ hull Z U = hull Z (S ∩ U) := by
  intro S U
  let D := (primeLeafAt T p hp).decode
  let E := (primeLeafAt T q hq).decode
  obtain ⟨f,hf,g,hg,horder,hseam⟩ := prime_leaf_seam_labels T p q hp hq h
  let F := mapFace D f
  let G := mapFace E g
  change G = (F.1,F.2.2,F.2.1) at horder
  change Set.range D ∩ Set.range E = {F.1,F.2.1,F.2.2} at hseam
  have left_mem (v : Fin N.V) : v ∈ S ↔ v ∈ Set.range D := by simp [S,D]
  have right_mem (v : Fin N.V) : v ∈ U ↔ v ∈ Set.range E := by simp [U,E]
  have common (v : Fin N.V) : v ∈ S ∧ v ∈ U ↔ v = F.1 ∨ v = F.2.1 ∨ v = F.2.2 := by
    rw [left_mem,right_mem,← Set.mem_inter_iff,hseam]
    rfl
  let n := faceNormal (Z F.1) (Z F.2.1) (Z F.2.2)
  let height : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => n 0 * y 0 + n 1 * y 1 + n 2 * y 2
      map_add' := by intro x y; simp only [Pi.add_apply]; ring
      map_smul' := by intro s x; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  let C (v : Fin N.V) := det4 (Z F.1) (Z F.2.1) (Z F.2.2) (Z v)
  have hscale (v : Fin N.V) (ht : 0 < Z v 3) :
      Z v 3 * (height (klein (Z v)) - n 3) = C v := by
    change _ = det4 (Z F.1) (Z F.2.1) (Z F.2.2) (Z v)
    rw [← mink_faceNormal]
    change Z v 3 * (n 0 * (Z v 0 / Z v 3) + n 1 * (Z v 1 / Z v 3) +
      n 2 * (Z v 2 / Z v 3) - n 3) = _root_.mink n (Z v)
    change _ = FixedSep.mink n (Z v)
    unfold FixedSep.mink
    field_simp [ht.ne']
  have left_time (v) (hv : v ∈ S) : 0 < Z v 3 := by
    obtain ⟨i,rfl⟩ := (left_mem v).mp hv
    rw [← show L.vec i = Z (D i) from hZL i]
    exact L.future i
  have right_time (v) (hv : v ∈ U) : 0 < Z v 3 := by
    obtain ⟨i,rfl⟩ := (right_mem v).mp hv
    rw [← show R.vec i = Z (E i) from hZR i]
    exact R.future i
  have seam_zero (v) (hs : v ∈ S) (hu : v ∈ U) : height (klein (Z v)) = n 3 := by
    have hz : C v = 0 := by
      rcases (common v).mp ⟨hs,hu⟩ with rfl | rfl | rfl
      · exact Matrix.det_zero_of_row_eq (i := (3 : Fin 4)) (j := 0) (by decide) rfl
      · exact Matrix.det_zero_of_row_eq (i := (3 : Fin 4)) (j := 1) (by decide) rfl
      · exact Matrix.det_zero_of_row_eq (i := (3 : Fin 4)) (j := 2) (by decide) rfl
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((hscale v (left_time v hs)).trans hz)).resolve_left
      (left_time v hs).ne')
  have left_sign (v) (hs : v ∈ S) (hu : v ∉ U) : n 3 < height (klein (Z v)) := by
    obtain ⟨i,rfl⟩ := (left_mem v).mp hs
    have hi : OffFace f i := by
      by_contra! he
      apply hu
      simp only [OffFace,not_and_or,not_not] at he
      rcases he with rfl | rfl | rfl
      · exact ((common _).mpr (Or.inl rfl)).2
      · exact ((common _).mpr (Or.inr (Or.inl rfl))).2
      · exact ((common _).mpr (Or.inr (Or.inr rfl))).2
    have hd : 0 < C (D i) := by
      simpa only [C,F,mapFace,D,faceDet,hZL] using hL f hf i hi
    rw [← hscale _ (left_time _ hs)] at hd
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (left_time _ hs)).mp hd)
  have right_sign (v) (hs : v ∉ S) (hu : v ∈ U) : height (klein (Z v)) < n 3 := by
    obtain ⟨i,rfl⟩ := (right_mem v).mp hu
    have hi : OffFace g i := by
      by_contra! he
      apply hs
      have corners : E i = G.1 ∨ E i = G.2.1 ∨ E i = G.2.2 := by
        simp only [OffFace,not_and_or,not_not] at he
        rcases he with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rw [horder] at corners
      exact ((common _).mpr (by simpa [or_comm] using corners)).1
    have hd : 0 < det4 (Z G.1) (Z G.2.1) (Z G.2.2) (Z (E i)) := by
      simpa only [G,mapFace,E,faceDet,hZR] using hR g hg i hi
    rw [horder] at hd
    have hsigned : det4 (Z F.1) (Z F.2.2) (Z F.2.1) (Z (E i)) = -C (E i) := by
      simp only [C,det4_eq]
      ring
    rw [hsigned,← hscale _ (right_time _ hu)] at hd
    by_contra! hheight
    exact (not_lt_of_ge (mul_nonneg (right_time _ hu).le (sub_nonneg.mpr hheight))) (neg_pos.mp hd)
  refine finite_hulls_inter_of_separator (fun v => klein (Z v)) S U height (n 3)
    (fun v hs => ?_) (fun v hu => ?_) (fun v hs => ?_)
  · by_cases hu : v ∈ U
    · exact (seam_zero _ hs hu).ge
    · exact (left_sign _ hs hu).le
  · by_cases hs : v ∈ S
    · exact (seam_zero _ hs hu).le
    · exact (right_sign _ hs hu).le
  · exact ⟨fun he => by_contra fun hu => (ne_of_gt (left_sign _ hs hu)) he, seam_zero _ hs⟩

end IdealPrime.Nonprime
