import IdealPrime.NonprimeOctahedralClose
import IdealPrime.NonprimeRegularOctaGram
import FixedSep.UnitCauchy

/-! The actual strictly convex ideal octahedron has the regular Gram data. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg

set_option maxHeartbeats 900000 in
theorem ideal_actual_octahedron_gram {N : Net} (hP : N.IsPrimeSixNet)
    (R : IdealRealization N) (hR : StrictlyConvex R) {a b c : Fin N.V}
    (hf : (a,b,c) ∈ N.faces) (ha : N.deg a = 4) (hb : N.deg b = 4) (hc : N.deg c = 4) :
    ∃ x y z : Fin N.V, [a,b,c,x,y,z].Nodup ∧ (∀ v, v ∈ [a,b,c,x,y,z]) ∧
      (z,y) ∈ N.linkArcs x ∧
      let U := ![R.vec a,R.vec b,R.vec c]
      let V := ![R.vec y,R.vec z,R.vec x]
      (∀ i : Fin 3, FixedSep.mink (U i) (V i) = -2) ∧
      (∀ i j : Fin 3, i ≠ j → FixedSep.mink (U i) (U j) = -1 ∧ FixedSep.mink (U i) (V j) = -1 ∧
        FixedSep.mink (V i) (U j) = -1 ∧ FixedSep.mink (V i) (V j) = -1) ∧
      ∀ i j : Fin 3, U i+V i = U j+V j := by
  obtain ⟨hsize,_,x,y,z,hn,habc,hbax,hcby,hacz,hazx,hbxy,hcyz,hxzy⟩ :=
    prime_degree_four_face_octahedron hP hf ha hb hc
  have huniv : [a,b,c,x,y,z].toFinset = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,Fintype.card_fin,List.toFinset_card_of_nodup hn]
    change N.V ≤ 6
    exact hsize.le
  refine ⟨x,y,z,hn,fun v => List.mem_toFinset.mp (huniv.symm ▸ Finset.mem_univ v),hxzy,?_⟩
  dsimp only
  let U := ![R.vec a,R.vec b,R.vec c]
  let V := ![R.vec y,R.vec z,R.vec x]
  change (∀ i, FixedSep.mink (U i) (V i) = -2) ∧
    (∀ i j, i ≠ j → FixedSep.mink (U i) (U j) = -1 ∧ FixedSep.mink (U i) (V j) = -1 ∧
      FixedSep.mink (V i) (U j) = -1 ∧ FixedSep.mink (V i) (V j) = -1) ∧
    ∀ i j, U i+V i = U j+V j
  have edge {i j : Fin N.V} (h : (i,j) ∈ N.dedges) : N.graph.Adj i j :=
    (graph_adj_iff_adjB N i j).mpr ⟨fst_ne_snd_of_mem_dedges hP.1 h,(adjB_of_dedge h).1⟩
  have symmPair {X Y : Fin 4 → ℝ} (h : FixedSep.mink X Y = -1) : FixedSep.mink Y X = -1 :=
    (mink_comm _ _).trans h
  obtain ⟨hab,hbc,hca⟩ := dedges_of_mem_linkArcs habc
  obtain ⟨_,hax,hxb⟩ := dedges_of_mem_linkArcs hbax
  obtain ⟨_,hby,hyc⟩ := dedges_of_mem_linkArcs hcby
  obtain ⟨_,hcz,hza⟩ := dedges_of_mem_linkArcs hacz
  obtain ⟨_,hzx,_⟩ := dedges_of_mem_linkArcs hazx
  obtain ⟨_,hxy,_⟩ := dedges_of_mem_linkArcs hbxy
  obtain ⟨_,hyz,_⟩ := dedges_of_mem_linkArcs hcyz
  have pAB := R.equilateral _ _ (edge hab)
  have pBC := R.equilateral _ _ (edge hbc)
  have pCA := R.equilateral _ _ (edge hca)
  have pAX := R.equilateral _ _ (edge hax)
  have pXB := R.equilateral _ _ (edge hxb)
  have pBY := R.equilateral _ _ (edge hby)
  have pYC := R.equilateral _ _ (edge hyc)
  have pCZ := R.equilateral _ _ (edge hcz)
  have pZA := R.equilateral _ _ (edge hza)
  have pZX := R.equilateral _ _ (edge hzx)
  have pXY := R.equilateral _ _ (edge hxy)
  have pYZ := R.equilateral _ _ (edge hyz)
  have hcross : ∀ i j : Fin 3, i ≠ j → FixedSep.mink (U i) (U j) = -1 ∧
      FixedSep.mink (U i) (V j) = -1 ∧ FixedSep.mink (V i) (U j) = -1 ∧ FixedSep.mink (V i) (V j) = -1 := by
    intro i j hne
    fin_cases i <;> fin_cases j
    all_goals
      first
      | contradiction
      | exact ⟨pAB,symmPair pZA,symmPair pBY,pYZ⟩
      | exact ⟨symmPair pCA,pAX,pYC,symmPair pXY⟩
      | exact ⟨symmPair pAB,pBY,pZA,symmPair pYZ⟩
      | exact ⟨pBC,symmPair pXB,symmPair pCZ,pZX⟩
      | exact ⟨pCA,symmPair pYC,symmPair pAX,pXY⟩
      | exact ⟨symmPair pBC,pCZ,pXB,symmPair pZX⟩
  have hU (i : Fin 3) : FixedSep.mink (U i) (U i) = 0 := by
    fin_cases i <;> exact R.null _
  have hV (i : Fin 3) : FixedSep.mink (V i) (V i) = 0 := by
    fin_cases i <;> exact R.null _
  have hUt (i : Fin 3) : 0 < U i 3 := by fin_cases i <;> exact R.future _
  have hVt (i : Fin 3) : 0 < V i 3 := by fin_cases i <;> exact R.future _
  have hn' := hn
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn'
  have hpos (i : Fin 3) : 0 < -FixedSep.mink (U i) (V i) := by
    fin_cases i
    · exact aV_pos hP.1 hR (h := a) (v := y) (by tauto)
    · exact aV_pos hP.1 hR (h := b) (v := z) (by tauto)
    · exact aV_pos hP.1 hR (h := c) (v := x) (by tauto)
  have hpair (i : Fin 3) : FixedSep.mink (U i) (V i) = -2 := by
    have h := ideal_octahedral_opposite_pairings U V (fun i => -FixedSep.mink (U i) (V i))
      hU hV hpos (fun i => (neg_neg _).symm) hcross i
    linarith only [h]
  let P (i : Fin 3) : Fin 4 → ℝ := (1/2 : ℝ) • (U i+V i)
  have hunit (i : Fin 3) : FutureUnitTimelike (P i) := by
    have hu := hU i
    have hv := hV i
    have hp := hpair i
    constructor
    · change FixedSep.mink (P i) (P i) = -1
      simp only [P,FixedSep.mink,Pi.smul_apply,Pi.add_apply,smul_eq_mul] at hu hv hp ⊢
      linear_combination (hu+hv+2*hp)/4
    · change 0 < (1/2 : ℝ)*(U i 3+V i 3)
      exact mul_pos (by norm_num) (add_pos (hUt i) (hVt i))
  refine ⟨hpair,hcross,fun i j => ?_⟩
  by_cases he : i = j
  · subst j
    rfl
  · obtain ⟨huu,huv,hvu,hvv⟩ := hcross i j he
    have he' : -FixedSep.mink (P i) (P j) = 1 := by
      simp only [P,FixedSep.mink,Pi.smul_apply,Pi.add_apply,smul_eq_mul] at huu huv hvu hvv ⊢
      linear_combination -(huu+huv+hvu+hvv)/4
    have h := eq_of_neg_mink_eq_one (hunit i) (hunit j) he'
    simpa [P,smul_smul] using congrArg (fun x : Fin 4 → ℝ => (2 : ℝ) • x) h

end IdealPrime.Nonprime
