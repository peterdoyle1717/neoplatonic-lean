import IdealPrime.NonprimeRouteFaceSeparation

/-! Distinct incident edges of the prime-block tree use distinct cap seams. -/
namespace IdealPrime.Nonprime

open FixedSep.Topo

private theorem decoded_support_iff {A B : Type*} {D : A → B}
    (hD : Function.Injective D) (P : A → Prop) (v : A) :
    (∃ w, D w = D v ∧ P w) ↔ P v := by
  constructor
  · rintro ⟨w,hw,hP⟩
    exact hD hw ▸ hP
  · exact fun h => ⟨v,rfl,h⟩

private theorem decode_injective {N : Net}
    (L : List (Fin N.V × Fin N.V × Fin N.V)) : Function.Injective (decodeVertex L) :=
  fun _ _ h => (faceListNumbering L).symm.injective (Subtype.ext h)

private theorem corner_on_mapped_face {M N : Net} (D : Fin M.V → Fin N.V)
    {f : Fin M.V × Fin M.V × Fin M.V} {v : Fin M.V} (h : IsCornerOf v f) :
    IsCornerOf (D v) (mapFace D f) := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem same_side_seams {A B : Type*} {D : A → B}
    (hD : Function.Injective D) (P Q R : A → Prop)
    (h : {v | P v ∧ Q v} ≠ {v | P v ∧ R v}) :
    {v | (∃ w, D w = v ∧ P w) ∧ (∃ w, D w = v ∧ Q w)} ≠
    {v | (∃ w, D w = v ∧ P w) ∧ (∃ w, D w = v ∧ R w)} := by
  intro he
  apply h
  ext v
  have hv := Set.ext_iff.mp he (D v)
  simpa only [Set.mem_setOf_eq,decoded_support_iff hD] using hv

private theorem cross_seam_differs_from_internal {N : Net}
    {g h : Fin N.V × Fin N.V × Fin N.V}
    {L R : List (Fin N.V × Fin N.V × Fin N.V)}
    {T : PrimeCutTree (reindexFaces (g :: L))}
    {U : PrimeCutTree (reindexFaces (h :: R))}
    {p q r : List Bool} (hpg : p ∈ capRoutes g L T) (hqh : q ∈ capRoutes h R U)
    (hpr : primeBlockAdjacent T p r) (hc : ∀ v, IsCornerOf v g → IsCornerOf v h) :
    {v | (∃ w, decodeVertex (g :: L) w = v ∧ primeLeafHasVertex T p w) ∧
         (∃ w, decodeVertex (h :: R) w = v ∧ primeLeafHasVertex U q w)} ≠
    {v | (∃ w, decodeVertex (g :: L) w = v ∧ primeLeafHasVertex T p w) ∧
         (∃ w, decodeVertex (g :: L) w = v ∧ primeLeafHasVertex T r w)} := by
  intro he
  obtain ⟨f,_,hf,hpf⟩ := hpg
  obtain ⟨w,hw,hn⟩ := routed_face_has_corner_missing_from_adjacent_leaf T f p r hpf hpr
  let v := decodeVertex (g :: L) w
  have hvg : IsCornerOf v g := hf ▸ corner_on_mapped_face _ hw
  have hvq := cap_route_has_corner hqh (hc v hvg)
  have hvr := (Set.ext_iff.mp he v).mp ⟨⟨w,rfl,face_route_has_corner T hpf hw⟩,hvq⟩
  exact hn ((decoded_support_iff (decode_injective (g :: L)) _ w).mp hvr.2)

theorem prime_block_distinct_seams {N : Net} (T : PrimeCutTree N) :
    ∀ (p q r : List Bool), primeBlockAdjacent T p q → primeBlockAdjacent T p r → q ≠ r →
      {v | primeLeafHasVertex T p v ∧ primeLeafHasVertex T q v} ≠
      {v | primeLeafHasVertex T p v ∧ primeLeafHasVertex T r v} := by
  induction T with
  | leaf _ =>
      intro p q r hpq
      exact hpq.elim False.elim False.elim
  | @split N hN a b c hab hbc hca X hX hB g h hg hh hs₁ hs₂ left right ihL ihR =>
      let L := g :: N.faces.filter (· ∈ X)
      let R := h :: N.faces.filter (· ∈ (N.faces.toFinset \ X))
      have corner : ∀ v, IsCornerOf v g ↔ IsCornerOf v h := by
        intro v
        rw [hh]
        simp [IsCornerOf,or_comm]
      have cross_unique {p q p' q'} (hpq :
          p ∈ capRoutes g L.tail left ∧ q ∈ capRoutes h R.tail right)
          (hpq' : p' ∈ capRoutes g L.tail left ∧ q' ∈ capRoutes h R.tail right) :
          (p,q) = (p',q') := by
        obtain ⟨x,_,hx⟩ := exists_unique_split_bridge hN a b c hab hbc hca X hX hB
          g h hg hh hs₁ hs₂ left right
        exact (hx (p,q) hpq).trans (hx (p',q') hpq').symm
      intro p q r hpq hpr hne
      cases p with
      | nil =>
          cases q with
          | nil => exact hpq.elim False.elim False.elim
          | cons j q => cases j <;> exact hpq.elim False.elim False.elim
      | cons i p =>
        cases q with
        | nil => cases i <;> exact hpq.elim False.elim False.elim
        | cons j q =>
          cases r with
          | nil => cases i <;> exact hpr.elim False.elim False.elim
          | cons k r =>
            cases i <;> cases j <;> cases k
            · exact same_side_seams (decode_injective L) _ _ _
                (ihL _ _ _ hpq hpr (fun e => hne (congrArg _ e)))
            · have hr := hpr.elim id False.elim
              exact (cross_seam_differs_from_internal hr.1 hr.2 hpq
                (fun v => (corner v).mp)).symm
            · have hq := hpq.elim id False.elim
              exact cross_seam_differs_from_internal hq.1 hq.2 hpr (fun v => (corner v).mp)
            · have e := cross_unique (hpq.elim id False.elim) (hpr.elim id False.elim)
              exact False.elim (hne (congrArg (fun x => true :: x.2) e))
            · have e := cross_unique (hpq.elim False.elim id) (hpr.elim False.elim id)
              exact False.elim (hne (congrArg (fun x => false :: x.1) e))
            · have hq := hpq.elim False.elim id
              exact cross_seam_differs_from_internal hq.2 hq.1 hpr (fun v => (corner v).mpr)
            · have hr := hpr.elim False.elim id
              exact (cross_seam_differs_from_internal hr.2 hr.1 hpq
                (fun v => (corner v).mpr)).symm
            · exact same_side_seams (decode_injective R) _ _ _
                (ihR _ _ _ hpq hpr (fun e => hne (congrArg _ e)))

end IdealPrime.Nonprime
