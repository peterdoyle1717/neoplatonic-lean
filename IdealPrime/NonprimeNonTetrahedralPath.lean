import IdealPrime.NonprimeMixedBranchBudget
import IdealPrime.NonprimeLeafTree

/-! The non-tetrahedral part of an actual prime-cut path is connected. -/
namespace IdealPrime.Nonprime

open FiniteRadius

theorem prime_block_path_non_tetrahedral {N : Net} (hN : N.IsSixNet) (T : PrimeCutTree N)
    {p q : {p // p ∈ primeLeafAddresses T}} (w : (primeBlockGraph T).Walk p q) (hw : w.IsPath)
    (hp : 4 < (primeLeafAt T p.val p.property).net.V)
    (hq : 4 < (primeLeafAt T q.val q.property).net.V) :
    ∀ k, k ≤ w.length → 4 < (primeLeafAt T (w.getVert k).val (w.getVert k).property).net.V := by
  classical
  let V (i : ℕ) := (primeLeafAt T (w.getVert i).val (w.getVert i).property).net.V
  have hmin (i : ℕ) : 4 ≤ V i :=
    FixedSep.Topo.four_le_V (primeLeafAt T (w.getVert i).val (w.getVert i).property).prime.1
  have hfirst : 4 < V 0 := by simpa only [V,w.getVert_zero] using hp
  have hlast : 4 < V w.length := by simpa only [V,w.getVert_of_length_le le_rfl] using hq
  intro k hk
  change 4 < V k
  by_contra! hbad
  have hex : ∃ j, j ≤ w.length ∧ V j = 4 := ⟨k,hk,by have := hmin k; omega⟩
  let j := Nat.find hex
  have hj : j ≤ w.length ∧ V j = 4 := Nat.find_spec hex
  have hjpos : 0 < j := by
    by_contra! hn
    have he : j = 0 := by omega
    exact (ne_of_gt hfirst) (he ▸ hj.2)
  have hjlast : j < w.length := by
    by_contra! hn
    have he : j = w.length := by omega
    exact (ne_of_gt hlast) (he ▸ hj.2)
  let i := j-1
  have hij : i+1 = j := by dsimp [i]; omega
  have hi : i < j := by omega
  have hVi : 4 < V i := by
    have hn : ¬ (i ≤ w.length ∧ V i = 4) := Nat.find_min hex hi
    have := hmin i
    omega
  have diff (a b : ℕ) (ha : a ≤ w.length) (hb : b ≤ w.length) (hne : a ≠ b) :
      (w.getVert a).val ≠ (w.getVert b).val := by
    intro he
    exact hne (hw.getVert_injOn ha hb (Subtype.ext he))
  have hijAdj : primeBlockAdjacent T (w.getVert i).val (w.getVert j).val := by
    exact hij ▸ w.adj_getVert_succ (by omega : i < w.length)
  have hjjAdj : primeBlockAdjacent T (w.getVert j).val (w.getVert (j+1)).val :=
    w.adj_getVert_succ hjlast
  obtain ⟨hVnext,hnonext,_⟩ := mixed_prime_branch_depth_and_width hN T
    (w.getVert i).val (w.getVert j).val (w.getVert (j+1)).val
    (w.getVert i).property (w.getVert j).property (w.getVert (j+1)).property
    hijAdj hjjAdj (diff i (j+1) (by omega) (by omega) (by omega)) hVi hj.2
  change V (j+1) = 4 at hVnext
  have hnext : j+1 < w.length := by
    by_contra! hn
    have he : j+1 = w.length := by omega
    exact (ne_of_gt hlast) (he ▸ hVnext)
  exact hnonext (w.getVert (j+1+1)).val
    (diff (j+1+1) i (by omega) (by omega) (by omega))
    (diff (j+1+1) j (by omega) (by omega) (by omega))
    (diff (j+1+1) (j+1) (by omega) (by omega) (by omega)) (w.adj_getVert_succ hnext)

theorem prime_block_neighbors_of_core_edge {N : Net} (hN : N.IsSixNet)
    (T : PrimeCutTree N) {p q r : List Bool}
    (hp : p ∈ primeLeafAddresses T) (hq : q ∈ primeLeafAddresses T)
    (hpq : primeBlockAdjacent T p q) (hpr : primeBlockAdjacent T p r) (hrq : r ≠ q)
    (hp4 : 4 < (primeLeafAt T p hp).net.V) (hq4 : 4 < (primeLeafAt T q hq).net.V) :
    ∀ s, primeBlockAdjacent T p s → s = q ∨ s = r := by
  intro s hps
  by_cases hsq : s = q
  · exact Or.inl hsq
  · exact Or.inr (non_tetrahedral_other_neighbor_unique hN T p q r s hp hq
      hpq hpr hps hrq hsq hp4 hq4)

end IdealPrime.Nonprime
