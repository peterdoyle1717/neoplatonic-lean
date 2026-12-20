import IdealPrime.NonprimeOctahedralSeam
import IdealPrime.NonprimeDistinctSeams
import Lob.L1
import Mathlib.Data.Set.Card

/-! A seam between non-tetrahedral leaves leaves just the opposite face available. -/
namespace IdealPrime.Nonprime

open FiniteRadius

theorem adjacent_decoded_seam_ncard {N : Net} (T : PrimeCutTree N)
    (p q : List Bool) (hp : p ∈ primeLeafAddresses T) (hq : q ∈ primeLeafAddresses T)
    (hpq : primeBlockAdjacent T p q) :
    (Set.range (primeLeafAt T p hp).decode ∩ Set.range (primeLeafAt T q hq).decode).ncard = 3 := by
  let P := primeLeafAt T p hp
  obtain ⟨⟨a,b,c⟩,hf,_,_,_,hs⟩ := prime_leaf_seam_labels T p q hp hq hpq
  change Set.range P.decode ∩ Set.range (primeLeafAt T q hq).decode =
    {P.decode a,P.decode b,P.decode c} at hs
  have ⟨hab,hbc,hca⟩ := closed_oriented_face_distinct P.net P.prime.1 (a,b,c) hf
  have ab : P.decode a ≠ P.decode b := fun h => hab (P.injective h)
  have bc : P.decode b ≠ P.decode c := fun h => hbc (P.injective h)
  have ac : P.decode a ≠ P.decode c := fun h => hca (P.injective h.symm)
  change (Set.range P.decode ∩ Set.range (primeLeafAt T q hq).decode).ncard = 3
  rw [hs,Set.ncard_insert_of_notMem (by simp [ab,ac]),
    Set.ncard_insert_of_notMem (by simp [bc]),Set.ncard_singleton]

theorem non_tetrahedral_opposite_seam {N : Net} (hN : N.IsSixNet)
    (T : PrimeCutTree N) (p q r : List Bool) (hp : p ∈ primeLeafAddresses T)
    (hq : q ∈ primeLeafAddresses T) (hr : r ∈ primeLeafAddresses T)
    (hpq : primeBlockAdjacent T p q) (hpr : primeBlockAdjacent T p r) (hrq : r ≠ q)
    (hp4 : 4 < (primeLeafAt T p hp).net.V) (hq4 : 4 < (primeLeafAt T q hq).net.V) :
    let P := Set.range (primeLeafAt T p hp).decode
    let Q := Set.range (primeLeafAt T q hq).decode
    let R := Set.range (primeLeafAt T r hr).decode
    P ∩ R = P \ (P ∩ Q) := by
  intro P Q R
  have hrp : r ≠ p := fun he => prime_block_adjacent_irrefl T p (he ▸ hpr)
  have hclass := adjacent_non_tetrahedral_prime_leaves_octahedral hN T p q hp hq hpq hp4 hq4
  have hP : P.ncard = 6 := by
    change (Set.range (primeLeafAt T p hp).decode).ncard = 6
    rw [Set.ncard_range_of_injective (primeLeafAt T p hp).injective,Nat.card_eq_fintype_card,Fintype.card_fin,hclass.1]
  have hPQ : (P ∩ Q).ncard = 3 := adjacent_decoded_seam_ncard T p q hp hq hpq
  have hPR : (P ∩ R).ncard = 3 := adjacent_decoded_seam_ncard T p r hp hr hpr
  have hsub : P ∩ R ⊆ P \ (P ∩ Q) := by
    intro v hv
    refine ⟨hv.1,?_⟩
    intro hvq
    have hpv := (prime_leaf_decode_range T p hp v).mp hv.1
    have hqv := (prime_leaf_decode_range T q hq v).mp hvq.2
    have hrv := (prime_leaf_decode_range T r hr v).mp hv.2
    exact ((hclass.2.2.2.2 v hpv hqv).2 r hrv).elim hrp hrq
  apply Set.eq_of_subset_of_ncard_le hsub
  rw [Set.ncard_diff Set.inter_subset_left,hP,hPQ,hPR]

theorem non_tetrahedral_other_neighbor_unique {N : Net} (hN : N.IsSixNet)
    (T : PrimeCutTree N) (p q r s : List Bool)
    (hp : p ∈ primeLeafAddresses T) (hq : q ∈ primeLeafAddresses T)
    (hpq : primeBlockAdjacent T p q) (hpr : primeBlockAdjacent T p r)
    (hps : primeBlockAdjacent T p s) (hrq : r ≠ q) (hsq : s ≠ q)
    (hp4 : 4 < (primeLeafAt T p hp).net.V) (hq4 : 4 < (primeLeafAt T q hq).net.V) : s = r := by
  have hr := (prime_block_adjacent_endpoints T hpr).2
  have hs := (prime_block_adjacent_endpoints T hps).2
  have he := (non_tetrahedral_opposite_seam hN T p q r hp hq hr hpq hpr hrq hp4 hq4).trans
    (non_tetrahedral_opposite_seam hN T p q s hp hq hs hpq hps hsq hp4 hq4).symm
  by_contra! hne
  apply prime_block_distinct_seams T p r s hpr hps hne.symm
  ext v
  simpa only [Set.mem_setOf_eq,Set.mem_inter_iff,prime_leaf_decode_range] using Set.ext_iff.mp he v

end IdealPrime.Nonprime
