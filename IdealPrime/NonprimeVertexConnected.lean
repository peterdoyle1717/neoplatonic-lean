import IdealPrime.NonprimeLeafSupport
import IdealPrime.NonprimeLeafTree

/-! The leaves containing a fixed vertex form a connected subtree. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Topo Relation

def primeBlockVertexStep {N : Net} (T : PrimeCutTree N) (v : Fin N.V)
    (p q : List Bool) : Prop :=
  primeBlockAdjacent T p q ∧ primeLeafHasVertex T p v ∧ primeLeafHasVertex T q v

private theorem restrict_prefix {W V : Type*} {r : List Bool → List Bool → Prop}
    {R : List Bool → List Bool → Prop} {A : List Bool → W → Prop}
    {B : List Bool → V → Prop} (b : Bool) {w : W} {v : V}
    (hstep : ∀ {p q}, r p q → R (b :: p) (b :: q))
    (hsupport : ∀ {p}, A p w → B (b :: p) v)
    {p q : List Bool} (h : ReflTransGen (fun x y => r x y ∧ A x w ∧ A y w) p q) :
    ReflTransGen (fun x y => R x y ∧ B x v ∧ B y v) (b :: p) (b :: q) :=
  ReflTransGen.lift (List.cons b) (fun _ _ e => ⟨hstep e.1,hsupport e.2.1,hsupport e.2.2⟩) h

theorem prime_block_vertex_reachable {N : Net} (T : PrimeCutTree N) :
    ∀ {v p q}, primeLeafHasVertex T p v → primeLeafHasVertex T q v →
      ReflTransGen (primeBlockVertexStep T v) p q := by
  induction T with
  | leaf _ =>
    intro v p q hp hq
    change p = [] at hp
    change q = [] at hq
    subst p q
    exact .refl
  | @split N hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right ihL ihR =>
    let T := PrimeCutTree.split hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right
    let L := cap₁ :: N.faces.filter (· ∈ X)
    let R := cap₂ :: N.faces.filter (· ∈ (N.faces.toFinset \ X))
    have inj {l : List (Fin N.V × Fin N.V × Fin N.V)} : Function.Injective (decodeVertex l) :=
      fun _ _ e => (faceListNumbering l).symm.injective (Subtype.ext e)
    have sameL {v : Fin N.V} {p q : List Bool}
        (hp : primeLeafHasVertex T (false :: p) v) (hq : primeLeafHasVertex T (false :: q) v) :
        ReflTransGen (primeBlockVertexStep T v) (false :: p) (false :: q) := by
      obtain ⟨u,hu,hpu⟩ := hp
      obtain ⟨w,hw,hqw⟩ := hq
      have e : u = w := inj (hu.trans hw.symm)
      exact restrict_prefix false (fun he => he) (fun hs => ⟨u,hu,hs⟩) (ihL hpu (e ▸ hqw))
    have sameR {v : Fin N.V} {p q : List Bool}
        (hp : primeLeafHasVertex T (true :: p) v) (hq : primeLeafHasVertex T (true :: q) v) :
        ReflTransGen (primeBlockVertexStep T v) (true :: p) (true :: q) := by
      obtain ⟨u,hu,hpu⟩ := hp
      obtain ⟨w,hw,hqw⟩ := hq
      have e : u = w := inj (hu.trans hw.symm)
      exact restrict_prefix true (fun he => he) (fun hs => ⟨u,hu,hs⟩) (ihR hpu (e ▸ hqw))
    have cross {v : Fin N.V} {p q : List Bool}
        (hp : primeLeafHasVertex T (false :: p) v) (hq : primeLeafHasVertex T (true :: q) v) :
        ReflTransGen (primeBlockVertexStep T v) (false :: p) (true :: q) := by
      have hp' := hp
      have hq' := hq
      obtain ⟨u,hu,_⟩ := hp'
      obtain ⟨w,hw,_⟩ := hq'
      have hS := hN.2.1
      unfold Net.SphereLike Net.sphereLikeB at hS
      simp only [Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies] at hS
      have hv : v ∈ ({a,b,c} : Finset (Fin N.V)) := by
        rw [← capped_support_inter hN.1 hS.1.2 a b c X hX hB cap₁ cap₂ hc₁ hc₂]
        exact Finset.mem_inter.mpr ⟨(mem_decodeVertex_range_iff L v).mp ⟨u,hu⟩,
          (mem_decodeVertex_range_iff R v).mp ⟨w,hw⟩⟩
      have hcap {f : Fin N.V × Fin N.V × Fin N.V}
          (hf : f = (a,b,c) ∨ f = (a,c,b)) : IsCornerOf v f := by
        rcases hf with rfl | rfl <;>
          simpa only [IsCornerOf,Finset.mem_insert,Finset.mem_singleton,eq_comm,or_comm] using hv
      have hc₂' : cap₂ = (a,b,c) ∨ cap₂ = (a,c,b) := by
        rw [hc₂]
        rcases hc₁ with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      obtain ⟨⟨s,t⟩,hst,_⟩ :=
        exists_unique_split_bridge hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right
      have hraw : primeBlockEdges T (false :: s) (true :: t) := hst
      have hs : primeLeafHasVertex T (false :: s) v := cap_route_has_corner hraw.1 (hcap hc₁)
      have ht : primeLeafHasVertex T (true :: t) v := cap_route_has_corner hraw.2 (hcap hc₂')
      exact (sameL hp hs).trans ((ReflTransGen.single ⟨Or.inl hraw,hs,ht⟩).trans (sameR ht hq))
    intro v p q hp hq
    cases p with
    | nil => exact hp.elim
    | cons i p =>
      cases q with
      | nil => exact hq.elim
      | cons j q =>
        cases i <;> cases j
        · exact sameL hp hq
        · exact cross hp hq
        · exact ReflTransGen.symmetric (fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩) (cross hq hp)
        · exact sameR hp hq

theorem exists_prime_leaf_has_vertex {N : Net} (T : PrimeCutTree N) (v : Fin N.V) :
    ∃ p, primeLeafHasVertex T p v := by
  have hN : N.ClosedOriented := by
    cases T with
    | leaf h => exact h.1
    | split h => exact h.1
  obtain ⟨f,hf,hv⟩ := exists_face_of_closedOriented hN v
  obtain ⟨p,hp,_⟩ := exists_unique_face_route T f hf
  exact ⟨p,face_route_has_corner T hp (by simpa only [IsCornerOf,eq_comm] using hv)⟩

theorem prime_block_vertex_connected {N : Net} (T : PrimeCutTree N) (v : Fin N.V) :
    ((primeBlockGraph T).induce {p | primeLeafHasVertex T p.1 v}).Connected := by
  let G := (primeBlockGraph T).induce {p | primeLeafHasVertex T p.1 v}
  obtain ⟨p,hp⟩ := exists_prime_leaf_has_vertex T v
  letI : Nonempty ↑{q : {q // q ∈ primeLeafAddresses T} | primeLeafHasVertex T q.1 v} :=
    ⟨⟨⟨p,prime_leaf_has_vertex_address T hp⟩,hp⟩⟩
  refine ⟨?_⟩
  intro x y
  apply (SimpleGraph.reachable_iff_reflTransGen (G := G) x y).mpr
  have lift {a b : List Bool} (h : ReflTransGen (primeBlockVertexStep T v) a b) :
      ∀ (ha : primeLeafHasVertex T a v) (hb : primeLeafHasVertex T b v),
        ReflTransGen G.Adj ⟨⟨a,prime_leaf_has_vertex_address T ha⟩,ha⟩
          ⟨⟨b,prime_leaf_has_vertex_address T hb⟩,hb⟩ := by
    induction h with
    | refl => intro _ _; exact .refl
    | tail _ hstep ih =>
      intro ha hb
      exact (ih ha hstep.2.1).tail hstep.1
  exact lift (prime_block_vertex_reachable T x.2 y.2) x.2 y.2

end IdealPrime.Nonprime
