import IdealPrime.NonprimeLeafSupport

/-! Decode the actual prime leaf of a cut-tree address into the original net. -/
namespace IdealPrime.Nonprime

open FixedSep.Topo

structure PrimeLeafAt (N : Net) where
  net : Net
  prime : net.IsPrimeSixNet
  decode : Fin net.V → Fin N.V
  injective : Function.Injective decode

private theorem decode_injective {V : Type*} [DecidableEq V] (L : List (V × V × V)) :
    Function.Injective (decodeVertex L) := fun _ _ h =>
  (faceListNumbering L).symm.injective (Subtype.ext h)

private noncomputable def PrimeLeafAt.lift {N : Net} (L : List (Fin N.V × Fin N.V × Fin N.V))
    (leaf : PrimeLeafAt (reindexFaces L)) : PrimeLeafAt N :=
  ⟨leaf.net,leaf.prime,decodeVertex L ∘ leaf.decode,(decode_injective L).comp leaf.injective⟩

noncomputable def primeLeafAt : ∀ {N : Net} (T : PrimeCutTree N) (p : List Bool),
    p ∈ primeLeafAddresses T → PrimeLeafAt N
  | N, .leaf hN, _, _ => ⟨N,hN,id,Function.injective_id⟩
  | N, .split _ _ _ _ _ _ _ X _ _ cap₁ cap₂ _ _ _ _ left right, p, hp =>
    match p with
    | [] => False.elim hp
    | false :: q => (primeLeafAt left q hp).lift (cap₁ :: N.faces.filter (· ∈ X))
    | true :: q => (primeLeafAt right q hp).lift (cap₂ :: N.faces.filter (· ∈ (N.faces.toFinset \ X)))

theorem prime_leaf_decode_range {N : Net} (T : PrimeCutTree N) :
    ∀ (p : List Bool) (hp : p ∈ primeLeafAddresses T) (v : Fin N.V),
      v ∈ Set.range (primeLeafAt T p hp).decode ↔ primeLeafHasVertex T p v := by
  have step {X Y Z : Type} (D : X → Y) (E : Y → Z) (v : Z) :
      v ∈ Set.range (E ∘ D) ↔ ∃ w, E w = v ∧ w ∈ Set.range D := by
    constructor
    · rintro ⟨s,hs⟩
      exact ⟨D s,hs,⟨s,rfl⟩⟩
    · rintro ⟨_,hw,⟨s,rfl⟩⟩
      exact ⟨s,hw⟩
  induction T with
  | leaf _ =>
    intro p hp v
    exact ⟨fun _ => hp,fun _ => ⟨v,rfl⟩⟩
  | @split N hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right ihL ihR =>
    intro p hp v
    cases p with
    | nil => exact False.elim hp
    | cons side p =>
      cases side
      · simpa only [primeLeafAt,PrimeLeafAt.lift,primeLeafHasVertex,← ihL p hp] using
          step (primeLeafAt left p hp).decode (decodeVertex (cap₁ :: N.faces.filter (· ∈ X))) v
      · simpa only [primeLeafAt,PrimeLeafAt.lift,primeLeafHasVertex,← ihR p hp] using
          step (primeLeafAt right p hp).decode
            (decodeVertex (cap₂ :: N.faces.filter (· ∈ (N.faces.toFinset \ X)))) v

theorem prime_leaf_decode_face {N : Net} (T : PrimeCutTree N) :
    ∀ (p : List Bool) (hp : p ∈ primeLeafAddresses T) (f : Fin N.V × Fin N.V × Fin N.V),
      p ∈ faceRoutes T f →
      ∃ g ∈ (primeLeafAt T p hp).net.faces, mapFace (primeLeafAt T p hp).decode g = f := by
  induction T with
  | leaf _ =>
    intro p hp f hf
    exact ⟨f,hf.2,rfl⟩
  | @split N hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right ihL ihR =>
    intro p hp f hf
    cases p with
    | nil => exact False.elim hp
    | cons side p =>
      cases side
      · obtain ⟨g,_,hgf,hroute⟩ := hf
        obtain ⟨r,hr,hrg⟩ := ihL p hp g hroute
        refine ⟨r,hr,?_⟩
        exact (congrArg (mapFace _) hrg).trans hgf
      · obtain ⟨g,_,hgf,hroute⟩ := hf
        obtain ⟨r,hr,hrg⟩ := ihR p hp g hroute
        refine ⟨r,hr,?_⟩
        exact (congrArg (mapFace _) hrg).trans hgf

end IdealPrime.Nonprime
