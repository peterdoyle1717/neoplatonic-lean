import IdealPrime.NonprimeLeafEdges

/-! The graph of actual prime leaves is finite and connected. -/
namespace IdealPrime.Nonprime

open Relation

def primeBlockAdjacent {N : Net} (T : PrimeCutTree N) (p q : List Bool) : Prop :=
  primeBlockEdges T p q ∨ primeBlockEdges T q p

theorem prime_block_adjacent_symm {N : Net} (T : PrimeCutTree N) :
    Symmetric (primeBlockAdjacent T) := fun _ _ h => h.symm

theorem prime_block_adjacent_irrefl {N : Net} (T : PrimeCutTree N) :
    ∀ p, ¬primeBlockAdjacent T p p := by
  intro p h
  rcases h with h | h <;> exact prime_block_edge_asymm T h h

theorem prime_block_adjacent_endpoints {N : Net} (T : PrimeCutTree N) {p q : List Bool}
    (h : primeBlockAdjacent T p q) : p ∈ primeLeafAddresses T ∧ q ∈ primeLeafAddresses T := by
  rcases h with h | h
  · exact prime_block_edge_endpoints T h
  · exact (prime_block_edge_endpoints T h).symm

theorem prime_leaf_addresses_finite {N : Net} (T : PrimeCutTree N) :
    (primeLeafAddresses T).Finite := by
  induction T with
  | leaf _ => exact Set.finite_singleton _
  | split hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right ihL ihR =>
    apply ((ihL.image (List.cons false)).union (ihR.image (List.cons true))).subset
    intro p hp
    cases p with
    | nil => exact False.elim hp
    | cons side p =>
      cases side with
      | false => exact Or.inl ⟨p,hp,rfl⟩
      | true => exact Or.inr ⟨p,hp,rfl⟩

theorem prime_leaf_addresses_nonempty {N : Net} (T : PrimeCutTree N) :
    (primeLeafAddresses T).Nonempty := by
  induction T with
  | leaf _ => exact ⟨[],rfl⟩
  | split hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right ihL ihR =>
    obtain ⟨p,hp⟩ := ihL
    exact ⟨false :: p,hp⟩

theorem prime_block_reachable {N : Net} (T : PrimeCutTree N) :
    ∀ {p q}, p ∈ primeLeafAddresses T → q ∈ primeLeafAddresses T →
      ReflTransGen (primeBlockAdjacent T) p q := by
  induction T with
  | @leaf N hN =>
    intro p q hp hq
    change p = [] at hp
    change q = [] at hq
    subst p q
    exact ReflTransGen.refl
  | @split N hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right ihL ihR =>
    let T := PrimeCutTree.split hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right
    obtain ⟨⟨u,v⟩,huv,_⟩ :=
      exists_unique_split_bridge hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right
    obtain ⟨hu,hv⟩ := prime_block_edge_endpoints T huv
    have hu' : u ∈ primeLeafAddresses left := hu
    have hv' : v ∈ primeLeafAddresses right := hv
    have liftL {p q : List Bool} (h : ReflTransGen (primeBlockAdjacent left) p q) :
        ReflTransGen (primeBlockAdjacent T) (false :: p) (false :: q) :=
      ReflTransGen.lift (List.cons false) (fun _ _ he => he) h
    have liftR {p q : List Bool} (h : ReflTransGen (primeBlockAdjacent right) p q) :
        ReflTransGen (primeBlockAdjacent T) (true :: p) (true :: q) :=
      ReflTransGen.lift (List.cons true) (fun _ _ he => he) h
    have huv' : ReflTransGen (primeBlockAdjacent T) (false :: u) (true :: v) :=
      ReflTransGen.single (Or.inl huv)
    have hvu' : ReflTransGen (primeBlockAdjacent T) (true :: v) (false :: u) :=
      ReflTransGen.single (Or.inr huv)
    intro p q hp hq
    cases p with
    | nil => exact False.elim hp
    | cons i p =>
      cases q with
      | nil => exact False.elim hq
      | cons j q =>
        cases i <;> cases j
        · exact liftL (ihL hp hq)
        · exact (liftL (ihL hp hu')).trans (huv'.trans (liftR (ihR hv' hq)))
        · exact (liftR (ihR hp hv')).trans (hvu'.trans (liftL (ihL hu' hq)))
        · exact liftR (ihR hp hq)

end IdealPrime.Nonprime
