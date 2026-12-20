import IdealPrime.NonprimeMixedBranchBudget

/-! The two carried labels of a depth-two branch saturate the core edge. -/
namespace IdealPrime.Nonprime

open FiniteRadius

theorem decoded_three_leaf_core_degree {N : Net} (hN : N.IsSixNet) (T : PrimeCutTree N)
    {p q r : List Bool} (hp : p ∈ primeLeafAddresses T)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp4 : 4 < (primeLeafAt T p hp).net.V) (i : Fin (primeLeafAt T p hp).net.V)
    (hivq : primeLeafHasVertex T q ((primeLeafAt T p hp).decode i))
    (hivr : primeLeafHasVertex T r ((primeLeafAt T p hp).decode i)) :
    (primeLeafAt T p hp).net.deg i = 4 ∧ N.deg ((primeLeafAt T p hp).decode i) = 6 := by
  classical
  let v := (primeLeafAt T p hp).decode i
  let L := primeLeafDegrees T v
  let a : PrimeLeafDegree := ⟨p,(primeLeafAt T p hp).net.V,(primeLeafAt T p hp).net.deg i⟩
  have ha : a ∈ L := decoded_prime_leaf_degree_mem T p hp i
  obtain ⟨b,hb,hbq⟩ := List.mem_map.mp ((prime_leaf_degree_address_iff T q v).mpr hivq)
  obtain ⟨c,hc,hcr⟩ := List.mem_map.mp ((prime_leaf_degree_address_iff T r v).mpr hivr)
  have hab : a ≠ b := fun e => hpq ((congrArg PrimeLeafDegree.address e).trans hbq)
  have hac : a ≠ c := fun e => hpr ((congrArg PrimeLeafDegree.address e).trans hcr)
  have hbc : b ≠ c := fun e => hqr (hbq.symm.trans ((congrArg PrimeLeafDegree.address e).trans hcr))
  have hsubset : ({a,b,c} : Finset PrimeLeafDegree) ⊆ L.toFinset := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton,List.mem_toFinset] at hx ⊢
    rcases hx with rfl | rfl | rfl
    exacts [ha,hb,hc]
  let weight (x : PrimeLeafDegree) := x.degree - 2
  have hweights := Finset.sum_le_sum_of_subset (f := weight) hsubset
  simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,hab,hac,hbc,
    or_false,not_false_eq_true,Finset.sum_singleton] at hweights
  have hsum (M : List PrimeLeafDegree) (hM : M.Nodup) :
      ∑ x ∈ M.toFinset, weight x = (M.map weight).sum := by
    induction M with
    | nil => simp
    | cons x M ih =>
      obtain ⟨hx,hM⟩ := List.nodup_cons.mp hM
      rw [List.toFinset_cons,Finset.sum_insert (by simpa using hx),ih hM]
      rfl
  rw [hsum L ((prime_leaf_degree_addresses_nodup T v).of_map PrimeLeafDegree.address)] at hweights
  have hdegree := prime_leaf_degree_sum T v
  have hmax := (FixedSep.deg_le_maxDeg v).trans hN.2.2
  have ha4 := (prime_leaf_degree_bounds T v a ha).2.2 hp4
  have hb3 := (prime_leaf_degree_bounds T v b hb).1
  have hc3 := (prime_leaf_degree_bounds T v c hc).1
  change a.degree = 4 ∧ N.deg v = 6
  dsimp only [weight,L] at hweights
  omega

theorem decoded_depth_two_attachment_edge {N : Net} (hN : N.IsSixNet)
    (T : PrimeCutTree N) (p q r : List Bool)
    (hp : p ∈ primeLeafAddresses T) (hq : q ∈ primeLeafAddresses T)
    (hr : r ∈ primeLeafAddresses T) (hpq : primeBlockAdjacent T p q)
    (hqr : primeBlockAdjacent T q r) (hpr : p ≠ r)
    (hp4 : 4 < (primeLeafAt T p hp).net.V) (hq4 : (primeLeafAt T q hq).net.V = 4) :
    let P := Set.range (primeLeafAt T p hp).decode
    let Q := Set.range (primeLeafAt T q hq).decode
    let R := Set.range (primeLeafAt T r hr).decode
    ((P ∩ Q) ∩ (Q ∩ R)).ncard = 2 ∧
      ∃ f ∈ (primeLeafAt T p hp).net.faces,
        P ∩ Q = (primeLeafAt T p hp).decode '' (faceVerts f : Set _) ∧
        ∀ i : Fin (primeLeafAt T p hp).net.V, (primeLeafAt T p hp).decode i ∈ (P ∩ Q) ∩ (Q ∩ R) →
          i ∈ faceVerts f ∧ (primeLeafAt T p hp).net.deg i = 4 ∧ N.deg ((primeLeafAt T p hp).decode i) = 6 := by
  intro P Q R
  let F := P ∩ Q
  let G := Q ∩ R
  have hF : F.ncard = 3 := adjacent_decoded_seam_ncard T p q hp hq hpq
  have hG : G.ncard = 3 := adjacent_decoded_seam_ncard T q r hq hr hqr
  have hQ : Q.ncard = 4 := by
    change (Set.range (primeLeafAt T q hq).decode).ncard = 4
    rw [Set.ncard_range_of_injective (primeLeafAt T q hq).injective,
      Nat.card_eq_fintype_card,Fintype.card_fin,hq4]
  have hqp := prime_block_adjacent_symm T hpq
  have hne : F ≠ G := by
    intro he
    apply prime_block_distinct_seams T q p r hqp hqr hpr
    ext x
    simp only [Set.mem_setOf_eq,← prime_leaf_decode_range T q hq x,
      ← prime_leaf_decode_range T p hp x,← prime_leaf_decode_range T r hr x]
    change (x ∈ Q ∧ x ∈ P) ↔ x ∈ G
    rw [← he]
    exact and_comm
  have hle := Set.ncard_le_ncard
    (Set.union_subset (s := F) (t := G) Set.inter_subset_right Set.inter_subset_left)
  change (F ∪ G).ncard ≤ Q.ncard at hle
  have hsum := Set.ncard_union_add_ncard_inter F G
  have hgt : 3 < (F ∪ G).ncard := by
    by_contra! h
    have hleft : F ∪ G = F :=
      (Set.eq_of_subset_of_ncard_le Set.subset_union_left (h.trans_eq hF.symm)).symm
    have hright : F ∪ G = G :=
      (Set.eq_of_subset_of_ncard_le Set.subset_union_right (h.trans_eq hG.symm)).symm
    exact hne (hleft.symm.trans hright)
  have hcard : (F ∩ G).ncard = 2 := by omega
  refine ⟨hcard,?_⟩
  obtain ⟨⟨a,b,c⟩,hf,_,_,_,hlabels⟩ := prime_leaf_seam_labels T p q hp hq hpq
  have himage : F = (primeLeafAt T p hp).decode '' (faceVerts (a,b,c) : Set _) := by
    rw [show F = { (primeLeafAt T p hp).decode a,(primeLeafAt T p hp).decode b,
      (primeLeafAt T p hp).decode c } from hlabels]
    simp only [faceVerts,Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton]
  refine ⟨(a,b,c),hf,himage,?_⟩
  intro i hi
  have hm : (primeLeafAt T p hp).decode i ∈ F := hi.1
  rw [himage] at hm
  obtain ⟨j,hj,hji⟩ := hm
  have hji' : j = i := (primeLeafAt T p hp).injective hji
  have hqv := (prime_leaf_decode_range T q hq _).mp hi.1.2
  have hrv := (prime_leaf_decode_range T r hr _).mp hi.2.2
  have hpq' : p ≠ q := fun he => prime_block_adjacent_irrefl T p (he ▸ hpq)
  have hqr' : q ≠ r := fun he => prime_block_adjacent_irrefl T q (he ▸ hqr)
  exact ⟨hji' ▸ hj,
    decoded_three_leaf_core_degree hN T hp hpq' hpr hqr' hp4 i hqv hrv⟩

end IdealPrime.Nonprime
