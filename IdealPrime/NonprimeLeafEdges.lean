import IdealPrime.NonprimeFaceRoute

/-! Pair the prime leaves whose installed cap faces meet at a cut. -/
namespace IdealPrime.Nonprime

def primeLeafAddresses : ∀ {N : Net}, PrimeCutTree N → Set (List Bool)
  | _, .leaf _ => {p | p = []}
  | _, .split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ left right =>
      {p | match p with
        | [] => False
        | false :: q => q ∈ primeLeafAddresses left
        | true :: q => q ∈ primeLeafAddresses right}

theorem face_route_is_prime_leaf {N : Net} (T : PrimeCutTree N) :
    ∀ {f p}, p ∈ faceRoutes T f → p ∈ primeLeafAddresses T := by
  induction T with
  | leaf _ => intro _ _ hr; exact hr.1
  | split hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right ihL ihR =>
    intro f p hp
    cases p with
    | nil => exact hp
    | cons side p =>
      cases side with
      | false =>
        obtain ⟨_,_,_,hr⟩ := hp
        exact ihL hr
      | true =>
        obtain ⟨_,_,_,hr⟩ := hp
        exact ihR hr

def capRoutes {N : Net} (cap : Fin N.V × Fin N.V × Fin N.V)
    (retained : List (Fin N.V × Fin N.V × Fin N.V))
    (T : PrimeCutTree (reindexFaces (cap :: retained))) : Set (List Bool) :=
  {p | ∃ g, (reindexFaces (cap :: retained)).faces.head? = some g ∧
    mapFace (decodeVertex (cap :: retained)) g = cap ∧ p ∈ faceRoutes T g}

theorem exists_unique_cap_route {N : Net} (cap : Fin N.V × Fin N.V × Fin N.V)
    (retained : List (Fin N.V × Fin N.V × Fin N.V))
    (T : PrimeCutTree (reindexFaces (cap :: retained))) : ∃! p, p ∈ capRoutes cap retained T := by
  let L := cap :: retained
  let M := reindexFaces L
  have hd : M.faces.map (mapFace (decodeVertex L)) = L := reindexed_faces_decode L
  cases hs : M.faces with
  | nil =>
    rw [hs] at hd
    change [] = cap :: retained at hd
    cases hd
  | cons g rest =>
    have hg : g ∈ M.faces := by simp only [hs,List.mem_cons, true_or]
    have hh : M.faces.head? = some g := by simp only [hs,List.head?_cons]
    have hdec : mapFace (decodeVertex L) g = cap := by
      rw [hs] at hd
      change mapFace (decodeVertex L) g :: _ = cap :: retained at hd
      exact (List.cons.inj hd).1
    obtain ⟨p,hp,hep⟩ := exists_unique_face_route T g hg
    refine ⟨p,⟨g,hh,hdec,hp⟩,?_⟩
    intro q hq
    obtain ⟨g',hh',_,hq⟩ := hq
    have hgg : g' = g := Option.some.inj (hh'.symm.trans hh)
    exact hep q (hgg ▸ hq)

private theorem cap_route_is_prime_leaf {N : Net} {cap : Fin N.V × Fin N.V × Fin N.V}
    {retained : List (Fin N.V × Fin N.V × Fin N.V)}
    {T : PrimeCutTree (reindexFaces (cap :: retained))} {p : List Bool}
    (hp : p ∈ capRoutes cap retained T) : p ∈ primeLeafAddresses T := by
  obtain ⟨_,_,_,hr⟩ := hp
  exact face_route_is_prime_leaf T hr

def primeBlockEdges : ∀ {N : Net}, PrimeCutTree N → List Bool → List Bool → Prop
  | _, .leaf _, _, _ => False
  | N, .split _ _ _ _ _ _ _ X _ _ cap₁ cap₂ _ _ _ _ left right, p, q =>
      match p, q with
      | false :: p', false :: q' => primeBlockEdges left p' q'
      | true :: p', true :: q' => primeBlockEdges right p' q'
      | false :: p', true :: q' =>
        p' ∈ capRoutes cap₁ (N.faces.filter (· ∈ X)) left ∧
          q' ∈ capRoutes cap₂ (N.faces.filter (· ∈ (N.faces.toFinset \ X))) right
      | _, _ => False

theorem prime_block_edge_endpoints {N : Net} (T : PrimeCutTree N) :
    ∀ {p q}, primeBlockEdges T p q → p ∈ primeLeafAddresses T ∧ q ∈ primeLeafAddresses T := by
  induction T with
  | leaf _ => intro _ _ he; exact he.elim
  | split hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right ihL ihR =>
    intro p q he
    cases p with
    | nil => exact he.elim
    | cons i p =>
      cases q with
      | nil => cases i <;> exact he.elim
      | cons j q =>
        cases i <;> cases j
        · exact ihL he
        · exact ⟨cap_route_is_prime_leaf he.1,cap_route_is_prime_leaf he.2⟩
        · exact he.elim
        · exact ihR he

theorem prime_block_edge_asymm {N : Net} (T : PrimeCutTree N) :
    ∀ {p q}, primeBlockEdges T p q → ¬primeBlockEdges T q p := by
  induction T with
  | leaf _ => intro _ _ he; exact he.elim
  | split hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right ihL ihR =>
    intro p q he
    cases p with
    | nil => exact he.elim
    | cons i p =>
      cases q with
      | nil => cases i <;> exact he.elim
      | cons j q =>
        cases i <;> cases j
        · exact ihL he
        · exact fun hr => hr
        · exact he.elim
        · exact ihR he

open FixedSep.Topo in
theorem exists_unique_split_bridge {N : Net} (hN : N.IsSixNet) (a b c : Fin N.V)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (X : Finset (Fin N.V × Fin N.V × Fin N.V)) (hX : X ⊆ N.faces.toFinset)
    (hB : faceBdry N X = triangleBoundary N a b c)
    (cap₁ cap₂ : Fin N.V × Fin N.V × Fin N.V)
    (hc₁ : cap₁ = (a,b,c) ∨ cap₁ = (a,c,b))
    (hc₂ : cap₂ = (cap₁.1,cap₁.2.2,cap₁.2.1))
    (hs₁ : (reindexFaces (cap₁ :: N.faces.filter (· ∈ X))).V < N.V)
    (hs₂ : (reindexFaces (cap₂ :: N.faces.filter (· ∈ (N.faces.toFinset \ X)))).V < N.V)
    (left : PrimeCutTree (reindexFaces (cap₁ :: N.faces.filter (· ∈ X))))
    (right : PrimeCutTree (reindexFaces (cap₂ :: N.faces.filter (· ∈ (N.faces.toFinset \ X))))) :
    ∃! pq : List Bool × List Bool,
      primeBlockEdges (.split hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right)
        (false :: pq.1) (true :: pq.2) := by
  obtain ⟨p,hp,hep⟩ := exists_unique_cap_route cap₁ _ left
  obtain ⟨q,hq,heq⟩ := exists_unique_cap_route cap₂ _ right
  exact ⟨(p,q),⟨hp,hq⟩,fun next hn => Prod.ext (hep _ hn.1) (heq _ hn.2)⟩

end IdealPrime.Nonprime
