import IdealPrime.NonprimeDecodedLeafDegree
import IdealPrime.NonprimeSeamLabels
import IdealPrime.NonprimeOctahedralClose

/-! Adjacent non-tetrahedral prime blocks saturate all three seam vertices. -/
namespace IdealPrime.Nonprime

open FixedSep FiniteRadius

private theorem sum_toFinset_eq_sum_map {A : Type*} [DecidableEq A]
    (g : A → ℕ) (L : List A) (hL : L.Nodup) :
    ∑ x ∈ L.toFinset, g x = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha,hL⟩ := List.nodup_cons.mp hL
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using ha),ih hL]
    rfl

theorem decoded_non_tetrahedral_pair_saturates {N : Net} (hN : N.IsSixNet)
    (T : PrimeCutTree N) (p q : List Bool)
    (hp : p ∈ primeLeafAddresses T) (hq : q ∈ primeLeafAddresses T) (hne : p ≠ q)
    (hp4 : 4 < (primeLeafAt T p hp).net.V) (hq4 : 4 < (primeLeafAt T q hq).net.V)
    (i : Fin (primeLeafAt T p hp).net.V) (j : Fin (primeLeafAt T q hq).net.V)
    (hm : (primeLeafAt T p hp).decode i = (primeLeafAt T q hq).decode j) :
    let v := (primeLeafAt T p hp).decode i
    (primeLeafAt T p hp).net.deg i = 4 ∧ (primeLeafAt T q hq).net.deg j = 4 ∧
    N.deg v = 6 ∧ ∀ r, primeLeafHasVertex T r v → r = p ∨ r = q := by
  classical
  intro v
  let a : PrimeLeafDegree := ⟨p,(primeLeafAt T p hp).net.V,(primeLeafAt T p hp).net.deg i⟩
  let b : PrimeLeafDegree := ⟨q,(primeLeafAt T q hq).net.V,(primeLeafAt T q hq).net.deg j⟩
  let entries := primeLeafDegrees T v
  let weight (x : PrimeLeafDegree) := x.degree - 2
  have ha : a ∈ entries := decoded_prime_leaf_degree_mem T p hp i
  have hb : b ∈ entries := by
    change b ∈ primeLeafDegrees T ((primeLeafAt T p hp).decode i)
    rw [hm]
    exact decoded_prime_leaf_degree_mem T q hq j
  have hab : a ≠ b := fun he => hne (congrArg PrimeLeafDegree.address he)
  have ha4 : 4 ≤ a.degree := (prime_leaf_degree_bounds T v a ha).2.2 hp4
  have hb4 : 4 ≤ b.degree := (prime_leaf_degree_bounds T v b hb).2.2 hq4
  have hn := (prime_leaf_degree_addresses_nodup T v).of_map PrimeLeafDegree.address
  have hsum : N.deg v = 2 + ∑ x ∈ entries.toFinset, weight x := by
    rw [sum_toFinset_eq_sum_map weight entries hn]
    exact prime_leaf_degree_sum T v
  have hmax := (FixedSep.deg_le_maxDeg v).trans hN.2.2
  have hs : ({a,b} : Finset PrimeLeafDegree) ⊆ entries.toFinset := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton,List.mem_toFinset] at hx ⊢
    exact hx.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
  have h2 := Finset.sum_le_sum_of_subset (f := weight) hs
  have hweights : a.degree - 2 + (b.degree - 2) ≤ ∑ x ∈ entries.toFinset, weight x := by
    simpa [Finset.sum_insert,hab,weight] using h2
  have had : a.degree = 4 := by omega
  have hbd : b.degree = 4 := by omega
  refine ⟨had,hbd,by omega,?_⟩
  intro r hr
  obtain ⟨e,he,her⟩ := List.mem_map.mp ((prime_leaf_degree_address_iff T r v).mpr hr)
  by_contra! hd
  have hea : e ≠ a := fun h => hd.1 (her.symm.trans (congrArg PrimeLeafDegree.address h))
  have heb : e ≠ b := fun h => hd.2 (her.symm.trans (congrArg PrimeLeafDegree.address h))
  have hs3 : ({e,a,b} : Finset PrimeLeafDegree) ⊆ entries.toFinset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact List.mem_toFinset.mpr he
    · exact hs hx
  have h3 := Finset.sum_le_sum_of_subset (f := weight) hs3
  have hweights3 : e.degree - 2 + (a.degree - 2 + (b.degree - 2)) ≤
      ∑ x ∈ entries.toFinset, weight x := by
    simpa [Finset.sum_insert,hea,heb,hab,weight] using h3
  have he3 := (prime_leaf_degree_bounds T v e he).1
  omega

theorem adjacent_non_tetrahedral_prime_leaves_octahedral {N : Net} (hN : N.IsSixNet)
    (T : PrimeCutTree N) (p q : List Bool)
    (hp : p ∈ primeLeafAddresses T) (hq : q ∈ primeLeafAddresses T)
    (h : primeBlockAdjacent T p q)
    (hp4 : 4 < (primeLeafAt T p hp).net.V) (hq4 : 4 < (primeLeafAt T q hq).net.V) :
    let P := (primeLeafAt T p hp).net
    let Q := (primeLeafAt T q hq).net
    P.V = 6 ∧ P.faces.length = 8 ∧ Q.V = 6 ∧ Q.faces.length = 8 ∧
      ∀ v, primeLeafHasVertex T p v → primeLeafHasVertex T q v →
        N.deg v = 6 ∧ ∀ r, primeLeafHasVertex T r v → r = p ∨ r = q := by
  intro P Q
  let D := (primeLeafAt T p hp).decode
  let E := (primeLeafAt T q hq).decode
  have hne : p ≠ q := fun he => prime_block_adjacent_irrefl T p (he.symm ▸ h)
  obtain ⟨⟨a,b,c⟩,hf,⟨x,y,z⟩,hg,ho,_⟩ := prime_leaf_seam_labels T p q hp hq h
  change (E x,E y,E z) = (D a,D c,D b) at ho
  have ha : D a = E x := (congrArg Prod.fst ho).symm
  have hb : D b = E z := (congrArg (fun f => f.2.2) ho).symm
  have hc : D c = E y := (congrArg (fun f => f.2.1) ho).symm
  obtain ⟨hpa,hqx,_,_⟩ := decoded_non_tetrahedral_pair_saturates hN T p q hp hq hne hp4 hq4 a x ha
  obtain ⟨hpb,hqz,_,_⟩ := decoded_non_tetrahedral_pair_saturates hN T p q hp hq hne hp4 hq4 b z hb
  obtain ⟨hpc,hqy,_,_⟩ := decoded_non_tetrahedral_pair_saturates hN T p q hp hq hne hp4 hq4 c y hc
  have hP := prime_degree_four_face_octahedron (primeLeafAt T p hp).prime hf hpa hpb hpc
  have hQ := prime_degree_four_face_octahedron (primeLeafAt T q hq).prime hg hqx hqy hqz
  refine ⟨hP.1,hP.2.1,hQ.1,hQ.2.1,?_⟩
  intro v hvp hvq
  obtain ⟨i,hi⟩ := (prime_leaf_decode_range T p hp v).mpr hvp
  obtain ⟨j,hj⟩ := (prime_leaf_decode_range T q hq v).mpr hvq
  have hd := decoded_non_tetrahedral_pair_saturates hN T p q hp hq hne hp4 hq4 i j (hi.trans hj.symm)
  exact hi ▸ hd.2.2

end IdealPrime.Nonprime
