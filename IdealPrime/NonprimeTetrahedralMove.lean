import IdealPrime.NonprimeSeamLabels
import IdealPrime.NonprimeTetrahedralTransition

/-! The exact finite move on original labels along a tetrahedral seam. -/
namespace IdealPrime.Nonprime

open FixedSep BigOperators

theorem exists_actual_tetrahedral_move {N : Net} (T : PrimeCutTree N)
    (p q : List Bool) (hp : p ∈ primeLeafAddresses T) (hq : q ∈ primeLeafAddresses T)
    (h : primeBlockAdjacent T p q)
    (hp4 : (primeLeafAt T p hp).net.V = 4) (hq4 : (primeLeafAt T q hq).net.V = 4)
    (Z : Fin N.V → Fin 4 → ℝ)
    (L : IdealRealization (primeLeafAt T p hp).net) (R : IdealRealization (primeLeafAt T q hq).net)
    (hL : FixedSep.StrictlyConvex L) (hR : FixedSep.StrictlyConvex R)
    (hZL : ∀ i, L.vec i = Z ((primeLeafAt T p hp).decode i))
    (hZR : ∀ i, R.vec i = Z ((primeLeafAt T q hq).decode i)) :
    let S := Finset.univ.image (primeLeafAt T p hp).decode
    let U := Finset.univ.image (primeLeafAt T q hq).decode
    ∃ d ∈ S \ U, ∃ e ∈ U \ S,
      S \ U = {d} ∧ U \ S = {e} ∧ S.erase d = S ∩ U ∧ U.erase e = S ∩ U ∧
      U = insert e (S.erase d) ∧ Z e = (∑ a ∈ S.erase d, Z a) - Z d := by
  classical
  intro S U
  let D := (primeLeafAt T p hp).decode
  let E := (primeLeafAt T q hq).decode
  obtain ⟨f,hf,g,hg,horder,hseam⟩ := prime_leaf_seam_labels T p q hp hq h
  let F := mapFace D f
  let G := mapFace E g
  change G = (F.1,F.2.2,F.2.1) at horder
  change Set.range D ∩ Set.range E = {F.1,F.2.1,F.2.2} at hseam
  have hD := (primeLeafAt T p hp).injective
  have hE := (primeLeafAt T q hq).injective
  have hPN := (primeLeafAt T p hp).prime
  have hQN := (primeLeafAt T q hq).prime
  have left_mem (v : Fin N.V) : v ∈ S ↔ v ∈ Set.range D := by simp [S,D]
  have right_mem (v : Fin N.V) : v ∈ U ↔ v ∈ Set.range E := by simp [U,E]
  have hF : S ∩ U = {F.1,F.2.1,F.2.2} := by
    ext v
    rw [Finset.mem_inter,left_mem,right_mem,← Set.mem_inter_iff,hseam]
    simp
  obtain ⟨hf₁,hf₂,hf₃⟩ := (closedOriented_parts hPN.1).2.2 f hf
  have hAB : F.1 ≠ F.2.1 := fun he => hf₁ (hD he)
  have hBC : F.2.1 ≠ F.2.2 := fun he => hf₂ (hD he)
  have hCA : F.2.2 ≠ F.1 := fun he => hf₃ (hD he)
  have hS4 : S.card = 4 := by
    change (Finset.univ.image D).card = _
    rw [Finset.card_image_of_injective _ hD]
    simp [hp4]
  have hU4 : U.card = 4 := by
    change (Finset.univ.image E).card = _
    rw [Finset.card_image_of_injective _ hE]
    simp [hq4]
  have hs3 : (S ∩ U).card = 3 := by
    rw [hF]
    simp [hAB,hBC,hCA.symm]
  have diff_card (A B : Finset (Fin N.V)) (hA : A.card = 4) (hAB : (A ∩ B).card = 3) :
      (A \ B).card = 1 := by
    have he : A \ B = A \ (A ∩ B) := by
      ext x
      simp only [Finset.mem_sdiff,Finset.mem_inter]
      tauto
    rw [he,Finset.card_sdiff_of_subset Finset.inter_subset_left,hA,hAB]
  obtain ⟨d,hd⟩ := Finset.card_eq_one.mp (diff_card S U hS4 hs3)
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp (diff_card U S hU4 (Finset.inter_comm S U ▸ hs3))
  have hdm : d ∈ S \ U := by simp [hd]
  have hem : e ∈ U \ S := by simp [he]
  have erase_eq (A B : Finset (Fin N.V)) (i : Fin N.V) (hi : A \ B = {i}) :
      A.erase i = A ∩ B := by
    ext x
    have hx : x ∈ A ∧ x ∉ B ↔ x = i := by simpa using Finset.ext_iff.mp hi x
    simp only [Finset.mem_erase,Finset.mem_inter]
    tauto
  have hSd := erase_eq S U d hd
  have hUe := (erase_eq U S e he).trans (Finset.inter_comm U S)
  have hinsert : U = insert e (S.erase d) := by
    rw [hSd,← hUe,Finset.insert_erase (Finset.mem_sdiff.mp hem).1]
  obtain ⟨i,hi⟩ := (left_mem d).mp (Finset.mem_sdiff.mp hdm).1
  obtain ⟨j,hj⟩ := (right_mem e).mp (Finset.mem_sdiff.mp hem).1
  have hi' : OffFace f i := by
    by_contra! hif
    apply (Finset.mem_sdiff.mp hdm).2
    have hd' : d ∈ S ∩ U := by
      rw [hF,← hi]
      simp only [OffFace,not_and_or,not_not] at hif
      rcases hif with rfl | rfl | rfl <;> simp [F,mapFace]
    exact (Finset.mem_inter.mp hd').2
  have hj' : OffFace g j := by
    by_contra! hjg
    apply (Finset.mem_sdiff.mp hem).2
    have he' : e ∈ S ∩ U := by
      rw [hF,← hj,← show ({G.1,G.2.1,G.2.2} : Finset (Fin N.V)) = {F.1,F.2.1,F.2.2} by
        rw [horder]; ext v; simp [or_comm]]
      simp only [OffFace,not_and_or,not_not] at hjg
      rcases hjg with rfl | rfl | rfl <;> simp [G,mapFace]
    exact (Finset.mem_inter.mp he').1
  have matchA : R.vec g.1 = L.vec f.1 := by
    rw [hZR,hZL]
    exact congrArg Z (congrArg Prod.fst horder)
  have matchB : R.vec g.2.2 = L.vec f.2.1 := by
    rw [hZR,hZL]
    exact congrArg Z (congrArg (fun f => f.2.2) horder)
  have matchC : R.vec g.2.1 = L.vec f.2.2 := by
    rw [hZR,hZL]
    exact congrArg Z (congrArg (fun f => f.2.1) horder)
  have href := actual_tetrahedral_seam_reflects hPN hQN hp4 hq4 L R hL hR hf hg
    matchA matchB matchC hi' hj'
  rw [hZR,hZL,hZL,hZL,hZL] at href
  change Z (E j) = reflectedApex (Z F.1) (Z F.2.1) (Z F.2.2) (Z (D i)) at href
  rw [hi,hj] at href
  refine ⟨d,hdm,e,hem,hd,he,hSd,hUe,hinsert,?_⟩
  rw [hSd,hF,href]
  simp [reflectedApex,hAB,hBC,hCA.symm,add_assoc]

end IdealPrime.Nonprime
