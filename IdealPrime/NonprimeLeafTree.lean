import IdealPrime.NonprimeLeafConnected
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! The actual cap adjacency of the prime leaves is a tree. -/
namespace IdealPrime.Nonprime

open Relation
open scoped Sym2

def primeBlockGraph {N : Net} (T : PrimeCutTree N) :
    SimpleGraph {p // p ∈ primeLeafAddresses T} where
  Adj p q := primeBlockAdjacent T p.1 q.1
  symm _ _ h := h.symm
  loopless := ⟨fun p => prime_block_adjacent_irrefl T p.1⟩

private theorem reachable_on_subtype_iff {α : Type*} {S : α → Prop} {r : α → α → Prop}
    (hS : ∀ {x y}, r x y → S x ∧ S y) (p q : {x // S x}) :
    ReflTransGen (fun a b : {x // S x} => r a.1 b.1) p q ↔ ReflTransGen r p.1 q.1 := by
  refine ⟨ReflTransGen.lift Subtype.val (fun _ _ h => h),?_⟩
  have hlift {x y} (h : ReflTransGen r x y) : ∀ (hx : S x) (hy : S y),
      ReflTransGen (fun a b : {x // S x} => r a.1 b.1) ⟨x,hx⟩ ⟨y,hy⟩ := by
    induction h with
    | refl => intro _ _; exact .refl
    | tail _ hadj ih =>
      intro hx hy
      exact (ih hx (hS hadj).1).tail hadj
  intro hr
  exact hlift hr p.2 q.2

theorem prime_block_graph_connected {N : Net} (T : PrimeCutTree N) :
    (primeBlockGraph T).Connected := by
  obtain ⟨p,hp⟩ := prime_leaf_addresses_nonempty T
  letI : Nonempty {p // p ∈ primeLeafAddresses T} := ⟨⟨p,hp⟩⟩
  refine ⟨?_⟩
  intro u v
  apply (SimpleGraph.reachable_iff_reflTransGen (G := primeBlockGraph T) u v).mpr
  exact (reachable_on_subtype_iff (r := primeBlockAdjacent T)
    (fun h => prime_block_adjacent_endpoints T h) u v).mpr
    (prime_block_reachable T u.2 v.2)

def primeBlockStepAvoiding {N : Net} (T : PrimeCutTree N) (p q x y : List Bool) : Prop :=
  primeBlockAdjacent T x y ∧ ¬(x = p ∧ y = q ∨ x = q ∧ y = p)

private theorem avoiding_symm {N : Net} (T : PrimeCutTree N) (p q : List Bool) :
    Symmetric (primeBlockStepAvoiding T p q) := by
  intro x y h
  exact ⟨h.1.symm,fun h' => h.2 (h'.elim (fun hp => Or.inr hp.symm) (fun hq => Or.inl hq.symm))⟩

private def retractPrefix (side : Bool) (endpoint : List Bool) : List Bool → List Bool
  | [] => endpoint
  | b :: p => if b = side then p else endpoint

private theorem avoids_prefix {b : Bool} {p q x y : List Bool}
    (h : ¬(b :: x = b :: p ∧ b :: y = b :: q ∨ b :: x = b :: q ∧ b :: y = b :: p)) :
    ¬(x = p ∧ y = q ∨ x = q ∧ y = p) := by
  intro hp
  apply h
  exact hp.elim (fun hp => Or.inl ⟨congrArg (b :: ·) hp.1,congrArg (b :: ·) hp.2⟩)
    (fun hp => Or.inr ⟨congrArg (b :: ·) hp.1,congrArg (b :: ·) hp.2⟩)

private theorem path_preserves {α β : Type*} {r : α → α → Prop} {x y : α}
    (f : α → β) (h : ∀ a b, r a b → f a = f b) (hr : ReflTransGen r x y) :
    f x = f y := by
  induction hr with
  | refl => rfl
  | tail _ he ih => exact ih.trans (h _ _ he)

theorem prime_block_edge_disconnects {N : Net} (T : PrimeCutTree N) :
    ∀ {p q}, primeBlockEdges T p q → ¬ReflTransGen (primeBlockStepAvoiding T p q) p q := by
  induction T with
  | leaf _ => intro _ _ h; exact h.elim
  | @split N hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right ihL ihR =>
    let T := PrimeCutTree.split hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right
    obtain ⟨⟨u,v⟩,huv,hunique⟩ :=
      exists_unique_split_bridge hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right
    have hbridge {x y : List Bool} (h : primeBlockEdges T (false :: x) (true :: y)) :
        x = u ∧ y = v := Prod.mk.inj (hunique (x,y) h)
    have leftStep (p q x y : List Bool) (he : primeBlockEdges T x y)
        (hn : ¬(x = false :: p ∧ y = false :: q ∨ x = false :: q ∧ y = false :: p)) :
        ReflTransGen (primeBlockStepAvoiding left p q) (retractPrefix false u x) (retractPrefix false u y) := by
      cases x with
      | nil => exact he.elim
      | cons i x =>
        cases y with
        | nil => cases i <;> exact he.elim
        | cons j y =>
          cases i <;> cases j
          · exact .single ⟨Or.inl he,avoids_prefix hn⟩
          · have hx := (hbridge he).1
            subst x
            exact .refl
          · exact he.elim
          · exact .refl
    have rightStep (p q x y : List Bool) (he : primeBlockEdges T x y)
        (hn : ¬(x = true :: p ∧ y = true :: q ∨ x = true :: q ∧ y = true :: p)) :
        ReflTransGen (primeBlockStepAvoiding right p q) (retractPrefix true v x) (retractPrefix true v y) := by
      cases x with
      | nil => exact he.elim
      | cons i x =>
        cases y with
        | nil => cases i <;> exact he.elim
        | cons j y =>
          cases i <;> cases j
          · exact .refl
          · have hy := (hbridge he).2
            subst y
            exact .refl
          · exact he.elim
          · exact .single ⟨Or.inl he,avoids_prefix hn⟩
    have rootStep (x y : List Bool) (he : primeBlockEdges T x y)
        (hn : ¬(x = false :: u ∧ y = true :: v)) : x.head? = y.head? := by
      cases x with
      | nil => exact he.elim
      | cons i x =>
        cases y with
        | nil => cases i <;> exact he.elim
        | cons j y =>
          cases i <;> cases j
          · rfl
          · obtain ⟨hx,hy⟩ := hbridge he
            exact (hn ⟨congrArg (false :: ·) hx,congrArg (true :: ·) hy⟩).elim
          · exact he.elim
          · rfl
    intro p q he hpath
    cases p with
    | nil => exact he.elim
    | cons i p =>
      cases q with
      | nil => cases i <;> exact he.elim
      | cons j q =>
        cases i <;> cases j
        · apply ihL he
          refine ReflTransGen.lift' (retractPrefix false u) (fun x y h => ?_) hpath
          rcases h.1 with hd | hd
          · exact leftStep p q x y hd h.2
          · exact ReflTransGen.symmetric (avoiding_symm left p q)
              (leftStep p q y x hd (fun h' => h.2
                (h'.elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm))))
        · obtain ⟨hp,hq⟩ := hbridge he
          subst p q
          have hEq : (some false : Option Bool) = some true :=
            path_preserves List.head? (fun x y h => h.1.elim
              (fun hxy => rootStep x y hxy (fun hn => h.2 (Or.inl hn)))
              (fun hyx => (rootStep y x hyx (fun hn => h.2 (Or.inr hn.symm))).symm)) hpath
          cases hEq
        · exact he.elim
        · apply ihR he
          refine ReflTransGen.lift' (retractPrefix true v) (fun x y h => ?_) hpath
          rcases h.1 with hd | hd
          · exact rightStep p q x y hd h.2
          · exact ReflTransGen.symmetric (avoiding_symm right p q)
              (rightStep p q y x hd (fun h' => h.2
                (h'.elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm))))

private theorem graph_without_edge_adj {N : Net} (T : PrimeCutTree N)
    (p q x y : {a // a ∈ primeLeafAddresses T}) :
    (primeBlockGraph T \ SimpleGraph.fromEdgeSet {s(p,q)}).Adj x y ↔
      primeBlockStepAvoiding T p.1 q.1 x.1 y.1 := by
  rw [SimpleGraph.sdiff_adj,SimpleGraph.fromEdgeSet_adj]
  change (primeBlockAdjacent T x.1 y.1 ∧ ¬(s(x,y) ∈ ({s(p,q)} : Set _) ∧ x ≠ y)) ↔ _
  simp only [Set.mem_singleton_iff,Sym2.eq_iff,Subtype.ext_iff,primeBlockStepAvoiding]
  constructor
  · rintro ⟨hadj,hn⟩
    refine ⟨hadj,fun he => hn ⟨he,?_⟩⟩
    rintro h
    exact prime_block_adjacent_irrefl T x.1 (h ▸ hadj)
  · rintro ⟨hadj,hn⟩
    exact ⟨hadj,fun h => hn h.1⟩

theorem prime_block_graph_isTree {N : Net} (T : PrimeCutTree N) : (primeBlockGraph T).IsTree := by
  refine ⟨prime_block_graph_connected T,SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  intro p q hadj
  rw [SimpleGraph.isBridge_iff]
  refine ⟨hadj,fun hpq => ?_⟩
  have hraw : ReflTransGen (primeBlockStepAvoiding T p.1 q.1) p.1 q.1 :=
    ReflTransGen.lift Subtype.val (fun a b h => (graph_without_edge_adj T p q a b).mp h)
      ((SimpleGraph.reachable_iff_reflTransGen _ _).mp hpq)
  change primeBlockAdjacent T p.1 q.1 at hadj
  rcases hadj with he | he
  · exact prime_block_edge_disconnects T he hraw
  · have hr := ReflTransGen.symmetric (avoiding_symm T p.1 q.1) hraw
    exact prime_block_edge_disconnects T he
      (ReflTransGen.mono (fun _ _ h => ⟨h.1,fun hn => h.2 hn.symm⟩) hr)

end IdealPrime.Nonprime
