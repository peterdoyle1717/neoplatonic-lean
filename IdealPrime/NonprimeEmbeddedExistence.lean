import IdealPrime.NonprimeActualShortPath
import IdealPrime.NonprimeActualSingleCoreBranches
import IdealPrime.NonprimeBoundaryAssembly
import IdealPrime.NonprimeMixedPathInterval
import IdealPrime.NonprimeMultiCoreRouteSeparation

/-! Embedded equilateral ideal existence for all six-nets. -/
namespace IdealPrime.Nonprime

open FixedSep FiniteRadius

set_option maxHeartbeats 1300000 in
/-- Every six-net admits an embedded equilateral ideal realization in the Klein model. -/
theorem ideal_six_net_embedded (N : Net) (hN : N.IsSixNet) :
    ∃ Z : IdealRealization N, Embedded N Z.vec := by
  classical
  obtain ⟨T⟩ := exists_prime_cut_tree N hN
  obtain ⟨Z,hZ⟩ := exists_ideal_realization_with_prime_leaves hN.1 T
  refine ⟨Z,ideal_embedded_of_prime_leaf_hulls hN.1 T Z hZ ?_⟩
  intro p q
  let labels (a : {p // p ∈ primeLeafAddresses T}) :=
    Finset.univ.image (primeLeafAt T a.val a.property).decode
  change hull Z.vec (labels p) ∩ hull Z.vec (labels q) = hull Z.vec (labels p ∩ labels q)
  refine ((prime_block_graph_connected T).preconnected p q).elim_path (fun path => ?_)
  let w := path.1
  let C := primePathCell T w
  have hStart : C 0 = labels p := by
    change labels (w.getVert 0) = labels p
    rw [w.getVert_zero]
  have hEnd : C w.length = labels q := by
    change labels (w.getVert w.length) = labels q
    rw [w.getVert_of_length_le le_rfl]
  rw [← hStart,← hEnd]
  by_cases hzero : w.length = 0
  · rw [hzero,Set.inter_self,Finset.inter_self]
  by_cases hOne : w.length = 1
  · have hpq : primeBlockAdjacent T p.val q.val := by
      have hAdj := w.adj_getVert_succ (show 0 < w.length by omega)
      have hStop : w.getVert 1 = q := by
        rw [← hOne, w.getVert_of_length_le le_rfl]
      simpa only [Nat.zero_add,w.getVert_zero,hStop] using hAdj
    rw [hStart,hEnd]
    obtain ⟨L,hL,hLZ⟩ := hZ p.val p.property
    obtain ⟨R,hR,hRZ⟩ := hZ q.val q.property
    exact adjacent_prime_leaf_hulls_inter T p.val q.val p.property q.property hpq Z.vec
      L R hL hR hLZ hRZ
  have hLen : 2 ≤ w.length := by omega
  have exact_of_disjoint (hEmpty : hull Z.vec (C 0) ∩ hull Z.vec (C w.length) = ∅) :
      hull Z.vec (C 0) ∩ hull Z.vec (C w.length) = hull Z.vec (C 0 ∩ C w.length) := by
    have hSub : hull Z.vec (C 0 ∩ C w.length) ⊆ hull Z.vec (C 0) ∩ hull Z.vec (C w.length) :=
      fun _ h => ⟨convexHull_mono (Set.image_mono Finset.inter_subset_left) h,
        convexHull_mono (Set.image_mono Finset.inter_subset_right) h⟩
    rw [hEmpty] at hSub ⊢
    exact Set.Subset.antisymm (Set.empty_subset _) hSub
  by_cases hasCore : ∃ k ≤ w.length, 4 < (primeLeafAt T (w.getVert k).val (w.getVert k).property).net.V
  · obtain ⟨i,j,hij,hjl,hi2,hlj,hCore⟩ := prime_block_mixed_path_core_interval hN T w path.2 hasCore
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact exact_of_disjoint (ideal_multi_core_route_hulls_disjoint hN T w path.2 hLen Z hZ hlt hjl hi2 hlj hCore)
    · apply ideal_single_core_route_hulls_inter hN T w path.2 hLen i hjl hi2 hlj _ Z hZ
      intro k hk
      rw [hCore k hk]
      exact ⟨fun h => le_antisymm h.2 h.1,fun h => h ▸ ⟨le_rfl,le_rfl⟩⟩
  · have hTet (k : ℕ) (hk : k ≤ w.length) :
        (primeLeafAt T (w.getVert k).val (w.getVert k).property).net.V = 4 := by
      have hLower := FixedSep.Topo.four_le_V (primeLeafAt T (w.getVert k).val (w.getVert k).property).prime.1
      have hUpper := fun h => hasCore ⟨k,hk,h⟩
      exact le_antisymm (le_of_not_gt hUpper) hLower
    have hPlace (k : ℕ) (_ : k ≤ w.length) := hZ (w.getVert k).val (w.getVert k).property
    by_cases hShort : w.length ≤ 3
    · exact actual_short_tetrahedral_path_hulls_inter T w path.2 (by omega) hShort Z hTet hPlace
    · exact exact_of_disjoint (actual_long_tetrahedral_path_hulls_disjoint T w path.2 (by omega) Z hTet hPlace)

end IdealPrime.Nonprime
