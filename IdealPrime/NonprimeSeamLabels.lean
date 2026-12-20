import IdealPrime.NonprimeLeafDecoder
import IdealPrime.NonprimeLeafConnected

/-! The two actual listed faces at every prime-block seam. -/
namespace IdealPrime.Nonprime

open FixedSep.Topo

private theorem composed_ranges_inter {U V W Z : Type*}
    (E : W → Z) (hE : Function.Injective E) (D : U → W) (D' : V → W)
    (f : W × W × W) (h : Set.range D ∩ Set.range D' = {f.1,f.2.1,f.2.2}) :
    Set.range (E ∘ D) ∩ Set.range (E ∘ D') = {E f.1,E f.2.1,E f.2.2} := by
  ext z
  constructor
  · rintro ⟨⟨u,rfl⟩,⟨v,hv⟩⟩
    have hv' : D' v = D u := hE hv
    have hu : D u ∈ Set.range D ∩ Set.range D' := ⟨⟨u,rfl⟩,⟨v,hv'⟩⟩
    rw [h] at hu
    rcases hu with hu | hu | hu
    · exact Or.inl (congrArg E hu)
    · exact Or.inr (Or.inl (congrArg E hu))
    · exact Or.inr (Or.inr (congrArg E hu))
  · have step (w : W) (hw : w ∈ ({f.1,f.2.1,f.2.2} : Set W)) :
        E w ∈ Set.range (E ∘ D) ∩ Set.range (E ∘ D') := by
      rw [← h] at hw
      obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hw
      exact ⟨⟨u,congrArg E hu⟩,⟨v,congrArg E hv⟩⟩
    rintro (rfl | rfl | rfl)
    · exact step _ (Or.inl rfl)
    · exact step _ (Or.inr (Or.inl rfl))
    · exact step _ (Or.inr (Or.inr rfl))

private theorem range_contains_face {U V : Type*} (D : U → V) (f : U × U × U) :
    ({(mapFace D f).1,(mapFace D f).2.1,(mapFace D f).2.2} : Set V) ⊆ Set.range D := by
  rintro _ (rfl | rfl | rfl)
  · exact ⟨f.1,rfl⟩
  · exact ⟨f.2.1,rfl⟩
  · exact ⟨f.2.2,rfl⟩

private theorem decoded_cap_face {N : Net} (cap : Fin N.V × Fin N.V × Fin N.V)
    (rest : List (Fin N.V × Fin N.V × Fin N.V))
    (T : PrimeCutTree (reindexFaces (cap :: rest))) (p : List Bool) (hp : p ∈ primeLeafAddresses T)
    (hc : p ∈ capRoutes cap rest T) :
    ∃ f ∈ (primeLeafAt T p hp).net.faces, mapFace
      (decodeVertex (cap :: rest) ∘ (primeLeafAt T p hp).decode) f = cap := by
  obtain ⟨g,_,hg,hr⟩ := hc
  obtain ⟨f,hf,hfg⟩ := prime_leaf_decode_face T p hp g hr
  exact ⟨f,hf,(congrArg (mapFace _) hfg).trans hg⟩

private theorem directed_seam {N : Net} (T : PrimeCutTree N) :
    ∀ (p q : List Bool) (hp : p ∈ primeLeafAddresses T) (hq : q ∈ primeLeafAddresses T),
      primeBlockEdges T p q →
      ∃ f ∈ (primeLeafAt T p hp).net.faces, ∃ g ∈ (primeLeafAt T q hq).net.faces,
        let F := mapFace (primeLeafAt T p hp).decode f
        let G := mapFace (primeLeafAt T q hq).decode g
        G = (F.1,F.2.2,F.2.1) ∧
        Set.range (primeLeafAt T p hp).decode ∩ Set.range (primeLeafAt T q hq).decode =
          {F.1,F.2.1,F.2.2} := by
  induction T with
  | leaf _ => intro _ _ _ _ h; exact h.elim
  | @split N hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right ihL ihR =>
    intro p q hp hq he
    cases p with
    | nil => exact he.elim
    | cons i p =>
      cases q with
      | nil => cases i <;> exact he.elim
      | cons j q =>
        let L := cap₁ :: N.faces.filter (· ∈ X)
        let R := cap₂ :: N.faces.filter (· ∈ (N.faces.toFinset \ X))
        have inj (list : List (Fin N.V × Fin N.V × Fin N.V)) :
            Function.Injective (decodeVertex list) := fun _ _ h =>
          (faceListNumbering list).symm.injective (Subtype.ext h)
        cases i <;> cases j
        · obtain ⟨f,hf,g,hg,ho,hs⟩ := ihL p q hp hq he
          exact ⟨f,hf,g,hg,congrArg (mapFace (decodeVertex L)) ho,
            composed_ranges_inter _ (inj L) _ _ _ hs⟩
        · obtain ⟨f,hf,hF⟩ := decoded_cap_face cap₁ _ left p hp he.1
          obtain ⟨g,hg,hG⟩ := decoded_cap_face cap₂ _ right q hq he.2
          let D := decodeVertex L ∘ (primeLeafAt left p hp).decode
          let E := decodeVertex R ∘ (primeLeafAt right q hq).decode
          change mapFace D f = cap₁ at hF
          change mapFace E g = cap₂ at hG
          refine ⟨f,hf,g,hg,?_⟩
          change mapFace E g = ((mapFace D f).1,(mapFace D f).2.2,(mapFace D f).2.1) ∧
            Set.range D ∩ Set.range E = {(mapFace D f).1,(mapFace D f).2.1,(mapFace D f).2.2}
          rw [hF,hG]
          refine ⟨hc₂,?_⟩
          have links := hN.2.1
          unfold Net.SphereLike Net.sphereLikeB at links
          simp only [Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies] at links
          have hc := capped_support_inter hN.1 links.1.2 a b c X hX hB cap₁ cap₂ hc₁ hc₂
          ext v
          constructor
          · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
            have hleft := (mem_decodeVertex_range_iff L v).mp ⟨_,hx⟩
            have hright := (mem_decodeVertex_range_iff R v).mp ⟨_,hy⟩
            have hv : v ∈ faceListSupport L ∩ faceListSupport R := Finset.mem_inter.mpr ⟨hleft,hright⟩
            change v ∈ _ at hv
            rw [show faceListSupport L ∩ faceListSupport R = {a,b,c} from hc] at hv
            rcases hc₁ with h | h <;>
              simpa [h, Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm] using hv
          · intro hv
            have hcapRight : v ∈ ({cap₂.1,cap₂.2.1,cap₂.2.2} : Set (Fin N.V)) := by
              rw [hc₂]
              simpa [or_comm,or_left_comm] using hv
            exact ⟨range_contains_face D f (hF.symm ▸ hv),range_contains_face E g (hG.symm ▸ hcapRight)⟩
        · exact he.elim
        · obtain ⟨f,hf,g,hg,ho,hs⟩ := ihR p q hp hq he
          exact ⟨f,hf,g,hg,congrArg (mapFace (decodeVertex R)) ho,
            composed_ranges_inter _ (inj R) _ _ _ hs⟩

theorem prime_leaf_seam_labels {N : Net} (T : PrimeCutTree N) (p q : List Bool)
    (hp : p ∈ primeLeafAddresses T) (hq : q ∈ primeLeafAddresses T)
    (h : primeBlockAdjacent T p q) :
    ∃ f ∈ (primeLeafAt T p hp).net.faces, ∃ g ∈ (primeLeafAt T q hq).net.faces,
      let F := mapFace (primeLeafAt T p hp).decode f
      let G := mapFace (primeLeafAt T q hq).decode g
      G = (F.1,F.2.2,F.2.1) ∧
      Set.range (primeLeafAt T p hp).decode ∩ Set.range (primeLeafAt T q hq).decode =
        {F.1,F.2.1,F.2.2} := by
  rcases h with h | hr
  · exact directed_seam T p q hp hq h
  obtain ⟨g,hg,f,hf,ho,hs⟩ := directed_seam T q p hq hp hr
  refine ⟨f,hf,g,hg,?_⟩
  dsimp only at ho hs ⊢
  rw [ho,Set.inter_comm,hs]
  simp [or_comm,Set.ext_iff]

end IdealPrime.Nonprime
