import IdealPrime.NonprimeVertexNoReturn

/-! A supporting label occurs throughout every indexed subpath of an actual walk. -/
namespace IdealPrime.Nonprime

theorem prime_block_path_vertex_interval {N : Net} (T : PrimeCutTree N)
    {p q : {a // a ∈ primeLeafAddresses T}} (w : (primeBlockGraph T).Walk p q)
    (hw : w.IsPath) (v : Fin N.V) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (hi : primeLeafHasVertex T (w.getVert i).val v)
    (hk : primeLeafHasVertex T (w.getVert k).val v) :
    primeLeafHasVertex T (w.getVert j).val v := by
  let s := (w.drop i).take (k-i)
  have hs : s.IsPath := (hw.drop i).take (k-i)
  have hend : (w.drop i).getVert (k-i) = w.getVert k := by
    rw [w.drop_getVert,Nat.add_sub_of_le (hij.trans hjk)]
  have hindex : s.getVert (j-i) = w.getVert j := by
    dsimp only [s]
    rw [SimpleGraph.Walk.take_getVert,min_eq_right (Nat.sub_le_sub_right hjk i),
      w.drop_getVert,Nat.add_sub_of_le hij]
  rw [← hindex]
  exact prime_block_path_has_vertex T v ⟨s,hs⟩ hi (hend.symm ▸ hk)
    _ (s.getVert_mem_support (j-i))

end IdealPrime.Nonprime
