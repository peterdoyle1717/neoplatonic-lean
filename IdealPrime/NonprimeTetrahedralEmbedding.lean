import IdealPrime.NonprimeBoundaryAssembly
import IdealPrime.NonprimeActualShortPath

/-! Embedded ideal existence when the actual prime decomposition is tetrahedral. -/
namespace IdealPrime.Nonprime

open FixedSep FiniteRadius

theorem ideal_six_net_embedded_of_tetrahedral_prime_leaves (N : Net) (hN : N.IsSixNet)
    (T : PrimeCutTree N)
    (hTet : ∀ (p : List Bool) (hp : p ∈ primeLeafAddresses T), (primeLeafAt T p hp).net.V = 4) :
    ∃ R : IdealRealization N, Embedded N R.vec := by
  obtain ⟨R,hR⟩ := exists_ideal_realization_with_prime_leaves hN.1 T
  refine ⟨R,ideal_embedded_of_prime_leaf_hulls hN.1 T R hR ?_⟩
  intro p q
  let labels (a : {p // p ∈ primeLeafAddresses T}) :=
    Finset.univ.image (primeLeafAt T a.val a.property).decode
  let S := labels p
  let U := labels q
  change hull R.vec S ∩ hull R.vec U = hull R.vec (S ∩ U)
  refine ((prime_block_graph_connected T).preconnected p q).elim_path (fun path => ?_)
  let w := path.1
  have start : primePathCell T w 0 = S := by
    change labels (w.getVert 0) = labels p
    rw [w.getVert_zero]
  have stop : primePathCell T w w.length = U := by
    change labels (w.getVert w.length) = labels q
    rw [w.getVert_of_length_le le_rfl]
  have ht k (_ : k ≤ w.length) := hTet (w.getVert k).val (w.getVert k).property
  have hr k (_ : k ≤ w.length) := hR (w.getVert k).val (w.getVert k).property
  by_cases hzero : w.length = 0
  · rw [hzero,start] at stop
    rw [← stop,Set.inter_self,Finset.inter_self]
  by_cases hshort : w.length ≤ 3
  · rw [← start,← stop]
    exact actual_short_tetrahedral_path_hulls_inter T w path.2 (by omega) hshort R ht hr
  · have empty := actual_long_tetrahedral_path_hulls_disjoint T w path.2 (by omega) R ht hr
    rw [start,stop] at empty
    have sub : hull R.vec (S ∩ U) ⊆ hull R.vec S ∩ hull R.vec U :=
      fun _ h => ⟨convexHull_mono (Set.image_mono Finset.inter_subset_left) h,
        convexHull_mono (Set.image_mono Finset.inter_subset_right) h⟩
    rw [empty] at sub ⊢
    exact Set.Subset.antisymm (Set.empty_subset _) sub

end IdealPrime.Nonprime
