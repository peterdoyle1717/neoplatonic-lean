import IdealPrime.NonprimeLeafTree
import IdealPrime.NonprimeLeafDegree

/-! Degree controls how many cells of an actual simple path carry a vertex. -/
namespace IdealPrime.Nonprime

theorem prime_block_path_vertex_budget {N : Net} (T : PrimeCutTree N)
    {p q : {a // a ∈ primeLeafAddresses T}} (w : (primeBlockGraph T).Walk p q)
    (hw : w.IsPath) (v : Fin N.V) :
    letI := Classical.propDecidable
    ((Finset.range (w.length + 1)).filter
      (fun k => primeLeafHasVertex T (w.getVert k).val v)).card ≤ 4 := by
  classical
  let K := (Finset.range (w.length + 1)).filter
    (fun k => primeLeafHasVertex T (w.getVert k).val v)
  let address (k : ℕ) := (w.getVert k).val
  let entries := (primeLeafDegrees T v).map PrimeLeafDegree.address
  have hinj : Set.InjOn address (↑K : Set ℕ) := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1
    exact hw.getVert_injOn (Nat.le_of_lt_succ hi') (Nat.le_of_lt_succ hj') (Subtype.ext he)
  have hsub : K.image address ⊆ entries.toFinset := by
    intro p hp
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hp
    exact List.mem_toFinset.mpr ((prime_leaf_degree_address_iff T _ v).mpr
      (Finset.mem_filter.mp hk).2)
  change K.card ≤ 4
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans (entries.toFinset_card_le.trans
    (by simpa [entries] using prime_leaf_degree_length_le_four T v))

end IdealPrime.Nonprime
