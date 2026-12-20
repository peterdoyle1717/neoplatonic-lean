import IdealPrime.NonprimeOppositeSeams

/-! Actual tetrahedral branches off a non-tetrahedral prime leaf have length at most two. -/
namespace IdealPrime.Nonprime

open FiniteRadius

private theorem ncard_inter_add_ge {α : Type*} [Finite α] {A B C : Set α}
    (hA : A ⊆ C) (hB : B ⊆ C) : A.ncard + B.ncard ≤ (A ∩ B).ncard + C.ncard := by
  have hu := Set.ncard_le_ncard (Set.union_subset hA hB)
  have hc := Set.ncard_union_add_ncard_inter A B
  omega

theorem no_four_supports_with_non_tetrahedral {N : Net} (hN : N.IsSixNet)
    (T : PrimeCutTree N) (p q r s : List Bool) (hp : p ∈ primeLeafAddresses T)
    (hp4 : 4 < (primeLeafAt T p hp).net.V) (v : Fin N.V)
    (hpv : primeLeafHasVertex T p v) (hqv : primeLeafHasVertex T q v)
    (hrv : primeLeafHasVertex T r v) (hsv : primeLeafHasVertex T s v)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) : False := by
  classical
  obtain ⟨i,hi⟩ := (prime_leaf_decode_range T p hp v).mpr hpv
  let L := primeLeafDegrees T v
  let a : PrimeLeafDegree := ⟨p,(primeLeafAt T p hp).net.V,(primeLeafAt T p hp).net.deg i⟩
  have ha : a ∈ L := by
    change a ∈ primeLeafDegrees T v
    rw [← hi]
    exact decoded_prime_leaf_degree_mem T p hp i
  obtain ⟨b,hb,hbq⟩ := List.mem_map.mp ((prime_leaf_degree_address_iff T q v).mpr hqv)
  obtain ⟨c,hc,hcr⟩ := List.mem_map.mp ((prime_leaf_degree_address_iff T r v).mpr hrv)
  obtain ⟨d,hd,hds⟩ := List.mem_map.mp ((prime_leaf_degree_address_iff T s v).mpr hsv)
  have ha4 : 4 ≤ a.degree := (prime_leaf_degree_bounds T v a ha).2.2 hp4
  have hb3 := (prime_leaf_degree_bounds T v b hb).1
  have hc3 := (prime_leaf_degree_bounds T v c hc).1
  have hd3 := (prime_leaf_degree_bounds T v d hd).1
  have hab : a ≠ b := fun e => hpq ((congrArg PrimeLeafDegree.address e).trans hbq)
  have hac : a ≠ c := fun e => hpr ((congrArg PrimeLeafDegree.address e).trans hcr)
  have had : a ≠ d := fun e => hps ((congrArg PrimeLeafDegree.address e).trans hds)
  have hbc : b ≠ c := fun e => hqr (hbq.symm.trans ((congrArg PrimeLeafDegree.address e).trans hcr))
  have hbd : b ≠ d := fun e => hqs (hbq.symm.trans ((congrArg PrimeLeafDegree.address e).trans hds))
  have hcd : c ≠ d := fun e => hrs (hcr.symm.trans ((congrArg PrimeLeafDegree.address e).trans hds))
  have hsubset : ({a,b,c,d} : Finset PrimeLeafDegree) ⊆ L.toFinset := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton,List.mem_toFinset] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    exacts [ha,hb,hc,hd]
  let weight (e : PrimeLeafDegree) := e.degree - 2
  have hlow := Finset.sum_le_sum_of_subset (f := weight) hsubset
  simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,hab,hac,had,hbc,hbd,hcd,
    or_false,not_false_eq_true,Finset.sum_singleton] at hlow
  have hlist : ∀ (M : List PrimeLeafDegree), M.Nodup →
      ∑ x ∈ M.toFinset, weight x = (M.map weight).sum := by
    intro M hM
    induction M with
    | nil => simp
    | cons e M ih =>
      obtain ⟨he,hM⟩ := List.nodup_cons.mp hM
      rw [List.toFinset_cons,Finset.sum_insert (by simpa using he),ih hM]
      rfl
  rw [hlist L ((prime_leaf_degree_addresses_nodup T v).of_map PrimeLeafDegree.address)] at hlow
  have hdegree := prime_leaf_degree_sum T v
  have hmax := (FixedSep.deg_le_maxDeg v).trans hN.2.2
  dsimp only [weight,L] at hlow
  omega

theorem mixed_prime_branch_depth_and_width {N : Net} (hN : N.IsSixNet)
    (T : PrimeCutTree N) (p q r : List Bool) (hp : p ∈ primeLeafAddresses T)
    (hq : q ∈ primeLeafAddresses T) (hr : r ∈ primeLeafAddresses T)
    (hpq : primeBlockAdjacent T p q) (hqr : primeBlockAdjacent T q r) (hpr : p ≠ r)
    (hp4 : 4 < (primeLeafAt T p hp).net.V) (hq4 : (primeLeafAt T q hq).net.V = 4) :
    (primeLeafAt T r hr).net.V = 4 ∧
    (∀ s, s ≠ p → s ≠ q → s ≠ r → ¬primeBlockAdjacent T r s) ∧
    (∀ s, primeBlockAdjacent T q s → s = p ∨ s = r) := by
  let P := Set.range (primeLeafAt T p hp).decode
  let Q := Set.range (primeLeafAt T q hq).decode
  let R := Set.range (primeLeafAt T r hr).decode
  let F := P ∩ Q
  let G := Q ∩ R
  have hpq' : p ≠ q := fun h => prime_block_adjacent_irrefl T p (h.symm ▸ hpq)
  have hqr' : q ≠ r := fun h => prime_block_adjacent_irrefl T q (h.symm ▸ hqr)
  have hQ : Q.ncard = 4 := by
    change (Set.range (primeLeafAt T q hq).decode).ncard = 4
    rw [Set.ncard_range_of_injective (primeLeafAt T q hq).injective,
      Nat.card_eq_fintype_card,Fintype.card_fin,hq4]
  have hF : F.ncard = 3 := adjacent_decoded_seam_ncard T p q hp hq hpq
  have hG : G.ncard = 3 := adjacent_decoded_seam_ncard T q r hq hr hqr
  have hFG : 2 ≤ (F ∩ G).ncard := by
    have h := ncard_inter_add_ge (A := F) (B := G) (C := Q) Set.inter_subset_right Set.inter_subset_left
    omega
  have hr4 : (primeLeafAt T r hr).net.V = 4 := by
    have hmin := FixedSep.Topo.four_le_V (primeLeafAt T r hr).prime.1
    by_contra! hn
    have hrgt : 4 < (primeLeafAt T r hr).net.V := by omega
    obtain ⟨v,hv : v ∈ F ∩ G⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (F ∩ G).ncard ≠ 0)
    obtain ⟨i,hi⟩ := hv.1.1
    obtain ⟨j,hj⟩ := hv.2.2
    have hd := decoded_non_tetrahedral_pair_saturates hN T p r hp hr hpr hp4 hrgt i j
      (hi.trans hj.symm)
    have hqv := (prime_leaf_decode_range T q hq v).mp hv.1.2
    rw [← hi] at hqv
    exact (hd.2.2.2 q hqv).elim hpq'.symm hqr'
  refine ⟨hr4,?_,?_⟩
  · intro s hsp hsq hsr hrs
    have hs := (prime_block_adjacent_endpoints T hrs).2
    let S := Set.range (primeLeafAt T s hs).decode
    let H := R ∩ S
    have hH : H.ncard = 3 := adjacent_decoded_seam_ncard T r s hr hs hrs
    have hR : R.ncard = 4 := by
      change (Set.range (primeLeafAt T r hr).decode).ncard = 4
      rw [Set.ncard_range_of_injective (primeLeafAt T r hr).injective,
        Nat.card_eq_fintype_card,Fintype.card_fin,hr4]
    have h := ncard_inter_add_ge (A := F ∩ G) (B := H) (C := R)
      (fun _ hx => hx.2.2) Set.inter_subset_left
    obtain ⟨v,hv : v ∈ (F ∩ G) ∩ H⟩ :=
      Set.nonempty_of_ncard_ne_zero (by omega : ((F ∩ G) ∩ H).ncard ≠ 0)
    exact no_four_supports_with_non_tetrahedral hN T p q r s hp hp4 v
      ((prime_leaf_decode_range T p hp v).mp hv.1.1.1)
      ((prime_leaf_decode_range T q hq v).mp hv.1.1.2)
      ((prime_leaf_decode_range T r hr v).mp hv.1.2.2)
      ((prime_leaf_decode_range T s hs v).mp hv.2.2)
      hpq' hpr hsp.symm hqr' hsq.symm hsr.symm
  · intro s hqs
    by_contra! hn
    have hs := (prime_block_adjacent_endpoints T hqs).2
    have hsq : s ≠ q := fun e => prime_block_adjacent_irrefl T q (e ▸ hqs)
    let S := Set.range (primeLeafAt T s hs).decode
    let H := Q ∩ S
    have hH : H.ncard = 3 := adjacent_decoded_seam_ncard T q s hq hs hqs
    have hFH : 2 ≤ (F ∩ H).ncard := by
      have h := ncard_inter_add_ge (A := F) (B := H) (C := Q) Set.inter_subset_right Set.inter_subset_left
      omega
    have h := ncard_inter_add_ge (A := F ∩ G) (B := F ∩ H) (C := F)
      Set.inter_subset_left Set.inter_subset_left
    obtain ⟨v,hv : v ∈ (F ∩ G) ∩ (F ∩ H)⟩ :=
      Set.nonempty_of_ncard_ne_zero (by omega : ((F ∩ G) ∩ (F ∩ H)).ncard ≠ 0)
    exact no_four_supports_with_non_tetrahedral hN T p q r s hp hp4 v
      ((prime_leaf_decode_range T p hp v).mp hv.1.1.1)
      ((prime_leaf_decode_range T q hq v).mp hv.1.1.2)
      ((prime_leaf_decode_range T r hr v).mp hv.1.2.2)
      ((prime_leaf_decode_range T s hs v).mp hv.2.2.2)
      hpq' hpr hn.1.symm hqr' hsq.symm hn.2.symm

end IdealPrime.Nonprime
