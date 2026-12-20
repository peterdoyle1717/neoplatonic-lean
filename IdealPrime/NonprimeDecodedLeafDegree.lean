import IdealPrime.NonprimeLeafDecoder
import IdealPrime.NonprimeLeafDegree

/-! The budget records contain the degrees of decoded actual leaf vertices. -/
namespace IdealPrime.Nonprime

private theorem choose_decode_eq {N : Net}
    (L : List (Fin N.V × Fin N.V × Fin N.V)) (u : Fin (reindexFaces L).V)
    (h : decodeVertex L u ∈ Set.range (decodeVertex L)) :
    Classical.choose h = u :=
  (faceListNumbering L).symm.injective (Subtype.ext (Classical.choose_spec h))

theorem decoded_prime_leaf_degree_mem {N : Net} (T : PrimeCutTree N) :
    ∀ (p : List Bool) (hp : p ∈ primeLeafAddresses T) (i : Fin (primeLeafAt T p hp).net.V),
      ⟨p,(primeLeafAt T p hp).net.V,(primeLeafAt T p hp).net.deg i⟩ ∈
        primeLeafDegrees T ((primeLeafAt T p hp).decode i) := by
  classical
  induction T with
  | leaf hP =>
    intro p hp i
    change p = [] at hp
    subst p
    simp [primeLeafAt,primeLeafDegrees]
  | @split N hN a b c hab hbc hca X hX hB g h hg hh hs₁ hs₂ left right ihL ihR =>
    let T := PrimeCutTree.split hN a b c hab hbc hca X hX hB g h hg hh hs₁ hs₂ left right
    intro p hp i
    cases p with
    | nil => exact False.elim hp
    | cons b p =>
      cases b
      · let A := primeLeafAt left p hp
        let L := g :: N.faces.filter (· ∈ X)
        change ⟨false :: p,A.net.V,A.net.deg i⟩ ∈ primeLeafDegrees T (decodeVertex L (A.decode i))
        have hr : decodeVertex L (A.decode i) ∈ Set.range (decodeVertex L) := ⟨_,rfl⟩
        rw [show T = _ from rfl,primeLeafDegrees,List.mem_append]
        left
        rw [dif_pos hr]
        refine List.mem_map.mpr ⟨⟨p,A.net.V,A.net.deg i⟩,?_,rfl⟩
        have he : Classical.choose hr = A.decode i := choose_decode_eq L (A.decode i) hr
        change ⟨p,A.net.V,A.net.deg i⟩ ∈ primeLeafDegrees left (Classical.choose hr)
        exact he.symm ▸ ihL p hp i
      · let A := primeLeafAt right p hp
        let L := h :: N.faces.filter (· ∈ (N.faces.toFinset \ X))
        change ⟨true :: p,A.net.V,A.net.deg i⟩ ∈ primeLeafDegrees T (decodeVertex L (A.decode i))
        have hr : decodeVertex L (A.decode i) ∈ Set.range (decodeVertex L) := ⟨_,rfl⟩
        rw [show T = _ from rfl,primeLeafDegrees,List.mem_append]
        right
        rw [dif_pos hr]
        refine List.mem_map.mpr ⟨⟨p,A.net.V,A.net.deg i⟩,?_,rfl⟩
        have he : Classical.choose hr = A.decode i := choose_decode_eq L (A.decode i) hr
        change ⟨p,A.net.V,A.net.deg i⟩ ∈ primeLeafDegrees right (Classical.choose hr)
        exact he.symm ▸ ihR p hp i

end IdealPrime.Nonprime
