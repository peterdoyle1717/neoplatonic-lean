import IdealPrime.NonprimeVertexConnected

/-! A vertex shared by the endpoints of a simple path occurs throughout it. -/
namespace IdealPrime.Nonprime

theorem prime_block_path_has_vertex {N : Net} (T : PrimeCutTree N) (v : Fin N.V)
    {a b : {p // p ∈ primeLeafAddresses T}} (path : (primeBlockGraph T).Path a b)
    (ha : primeLeafHasVertex T a.1 v) (hb : primeLeafHasVertex T b.1 v) :
    ∀ p ∈ path.1.support, primeLeafHasVertex T p.1 v := by
  let S : Set {p // p ∈ primeLeafAddresses T} := {p | primeLeafHasVertex T p.1 v}
  let G := primeBlockGraph T
  let incl : G.induce S →g G := ⟨Subtype.val,fun h => h⟩
  have hc : (G.induce S).Connected := prime_block_vertex_connected T v
  have hr := hc.preconnected (⟨a,ha⟩ : S) (⟨b,hb⟩ : S)
  refine hr.elim_path (fun p => ?_)
  let mapped : G.Walk a b := p.1.map incl
  have hm : mapped.IsPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    rw [show mapped.support = p.1.support.map incl from SimpleGraph.Walk.support_map incl _]
    exact p.2.support_nodup.map (show Function.Injective incl from Subtype.val_injective)
  have he : path = (⟨mapped,hm⟩ : G.Path a b) :=
    (prime_block_graph_isTree T).isAcyclic.path_unique path ⟨mapped,hm⟩
  intro q hq
  rw [he] at hq
  change q ∈ mapped.support at hq
  rw [show mapped.support = p.1.support.map incl from SimpleGraph.Walk.support_map incl _] at hq
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hq
  exact x.2

end IdealPrime.Nonprime
