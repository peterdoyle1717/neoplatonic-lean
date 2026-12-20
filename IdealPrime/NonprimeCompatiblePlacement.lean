import IdealPrime.CoreReal
import IdealPrime.NonprimeLeafDecoder
import IdealPrime.NonprimeSeamAlignment
import IdealPrime.NonprimeLorentzAction

/-! A common vector field whose restrictions are strictly convex on every prime leaf. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Topo Matrix

private theorem cap_face_at_leaf {N : Net} (cap : Fin N.V × Fin N.V × Fin N.V)
    (rest : List (Fin N.V × Fin N.V × Fin N.V))
    (T : PrimeCutTree (reindexFaces (cap :: rest))) :
    ∃ p, ∃ hp : p ∈ primeLeafAddresses T,
      ∃ f ∈ (primeLeafAt T p hp).net.faces,
        mapFace (decodeVertex (cap :: rest) ∘ (primeLeafAt T p hp).decode) f = cap := by
  obtain ⟨p,⟨g,_,hg,hroute⟩,_⟩ := exists_unique_cap_route cap rest T
  let hp := face_route_is_prime_leaf T hroute
  obtain ⟨f,hf,hfg⟩ := prime_leaf_decode_face T p hp g hroute
  exact ⟨p,hp,f,hf,(congrArg (mapFace _) hfg).trans hg⟩

private theorem merge_vector_fields {U V W : Type*}
    (D : U → W) (E : V → W) (hD : Function.Injective D) (hE : Function.Injective E)
    (L : U → (Fin 4 → ℝ)) (R : V → (Fin 4 → ℝ))
    (hab : ∀ u v, D u = E v → L u = R v) :
    ∃ Z : W → (Fin 4 → ℝ), (∀ u, Z (D u) = L u) ∧ (∀ v, Z (E v) = R v) := by
  classical
  let Z : W → (Fin 4 → ℝ) := fun w => if hp : w ∈ Set.range D then L (Classical.choose hp)
    else if hq : w ∈ Set.range E then R (Classical.choose hq) else 0
  refine ⟨Z,fun u => ?_,fun v => ?_⟩
  · have hp : D u ∈ Set.range D := ⟨u,rfl⟩
    change (if h : D u ∈ Set.range D then L (Classical.choose h) else _) = _
    rw [dif_pos hp,hD (Classical.choose_spec hp)]
  · change (if h : E v ∈ Set.range D then L (Classical.choose h) else _) = _
    by_cases hp : E v ∈ Set.range D
    · rw [dif_pos hp]
      exact hab _ v (Classical.choose_spec hp)
    · have hq : E v ∈ Set.range E := ⟨v,rfl⟩
      rw [dif_neg hp,dif_pos hq,hE (Classical.choose_spec hq)]

theorem exists_compatible_prime_leaf_placements {N : Net} (T : PrimeCutTree N) :
    ∃ Z : Fin N.V → (Fin 4 → ℝ), ∀ (p : List Bool) (hp : p ∈ primeLeafAddresses T),
      ∃ R : IdealRealization (primeLeafAt T p hp).net, FixedSep.StrictlyConvex R ∧
        ∀ v, R.vec v = Z ((primeLeafAt T p hp).decode v) := by
  induction T with
  | @leaf N hN =>
    obtain ⟨R,hR⟩ := IdealPrime.idealPrime N hN
    exact ⟨R.vec,fun _ _ => ⟨R,hR,fun _ => rfl⟩⟩
  | @split N hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right ihL ihR =>
    obtain ⟨ZL,hZL⟩ := ihL
    obtain ⟨ZR,hZR⟩ := ihR
    let D := decodeVertex (cap₁ :: N.faces.filter (· ∈ X))
    let E := decodeVertex (cap₂ :: N.faces.filter (· ∈ (N.faces.toFinset \ X)))
    have inj (list : List (Fin N.V × Fin N.V × Fin N.V)) :
        Function.Injective (decodeVertex list) := fun _ _ h =>
      (faceListNumbering list).symm.injective (Subtype.ext h)
    obtain ⟨p,hp,f,hf,hF⟩ := cap_face_at_leaf cap₁ _ left
    obtain ⟨q,hq,g,hg,hG⟩ := cap_face_at_leaf cap₂ _ right
    obtain ⟨L,hL,hLvec⟩ := hZL p hp
    obtain ⟨R,hR,hRvec⟩ := hZR q hq
    let d := (primeLeafAt left p hp).decode
    let e := (primeLeafAt right q hq).decode
    obtain ⟨P,hP,hA,hB',hC',_,_⟩ := exists_ideal_seam_alignment
      (primeLeafAt left p hp).prime.1 (primeLeafAt right q hq).prime.1 L R hL hR hf hg
    have hG' := hG.trans hc₂
    have links := hN.2.1
    unfold Net.SphereLike Net.sphereLikeB at links
    simp only [Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies] at links
    have hs := capped_support_inter hN.1 links.1.2 a b c X hX hB cap₁ cap₂ hc₁ hc₂
    obtain ⟨Z,hmergeL,hmergeR⟩ := merge_vector_fields D E (inj _) (inj _) ZL (P.mulVec ∘ ZR) (by
      intro u v huv
      have hcommon : D u ∈ faceListSupport (cap₁ :: N.faces.filter (· ∈ X)) ∩
          faceListSupport (cap₂ :: N.faces.filter (· ∈ (N.faces.toFinset \ X))) :=
        Finset.mem_inter.mpr ⟨(mem_decodeVertex_range_iff _ _).mp ⟨u,rfl⟩,
          (mem_decodeVertex_range_iff _ _).mp ⟨v,huv.symm⟩⟩
      rw [hs] at hcommon
      have hcorner : D u = cap₁.1 ∨ D u = cap₁.2.1 ∨ D u = cap₁.2.2 := by
        rcases hc₁ with h | h <;>
          simpa [h,Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm] using hcommon
      have step (i : Fin (primeLeafAt left p hp).net.V) (j : Fin (primeLeafAt right q hq).net.V)
          (z : Fin N.V) (hu : D u = z) (hi : D (d i) = z) (hj : E (e j) = z)
          (hij : P *ᵥ R.vec j = L.vec i) : ZL u = (P.mulVec ∘ ZR) v := by
        have hu' : u = d i := (inj _) (hu.trans hi.symm)
        have hv' : v = e j := (inj _) (huv.symm.trans (hu.trans hj.symm))
        rw [hu',hv']
        change ZL (d i) = P *ᵥ ZR (e j)
        rw [← hLvec i,← hRvec j]
        exact hij.symm
      rcases hcorner with hu | hu | hu
      · exact step f.1 g.1 _ hu (congrArg Prod.fst hF) (congrArg Prod.fst hG') hA
      · exact step f.2.1 g.2.2 _ hu (congrArg (fun s => s.2.1) hF)
          (congrArg (fun s => s.2.2) hG') hB'
      · exact step f.2.2 g.2.1 _ hu (congrArg (fun s => s.2.2) hF)
          (congrArg (fun s => s.2.1) hG') hC')
    refine ⟨Z,fun addr haddr => ?_⟩
    cases addr with
    | nil => exact False.elim haddr
    | cons side rest =>
      cases side
      · obtain ⟨R,hR,hRvec⟩ := hZL rest haddr
        exact ⟨R,hR,fun v => (hRvec v).trans (hmergeL _).symm⟩
      · obtain ⟨R,hR,hRvec⟩ := hZR rest haddr
        refine ⟨transportIdealRealization P hP R,transport_ideal_strictly_convex P hP hR,fun v => ?_⟩
        exact (congrArg P.mulVec (hRvec v)).trans (hmergeR _).symm

end IdealPrime.Nonprime
