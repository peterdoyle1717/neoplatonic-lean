import IdealPrime.NonprimePlacedBranchApex
import IdealPrime.NonprimeTetrahedralMove
import IdealPrime.NonprimeDepthTwoEdgeDegrees
import IdealPrime.NonprimeVertexNoReturn

/-! The actual label sets and normalized lifts of a tetrahedral branch. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FiniteRadius BigOperators

set_option maxHeartbeats 1000000 in
theorem ideal_actual_first_branch_labels {N : Net} (T : PrimeCutTree N)
    {p q : List Bool} (hp : p ∈ primeLeafAddresses T) (hq : q ∈ primeLeafAddresses T)
    (hpq : primeBlockAdjacent T p q) (hq4 : (primeLeafAt T q hq).net.V = 4)
    (Z : IdealRealization N)
    (L : IdealRealization (primeLeafAt T p hp).net) (R : IdealRealization (primeLeafAt T q hq).net)
    (hL : StrictlyConvex L) (hR : StrictlyConvex R)
    (hLZ : ∀ i, L.vec i = Z.vec ((primeLeafAt T p hp).decode i))
    (hRZ : ∀ i, R.vec i = Z.vec ((primeLeafAt T q hq).decode i)) :
    let D := (primeLeafAt T p hp).decode
    let S := Finset.univ.image D
    let U := Finset.univ.image (primeLeafAt T q hq).decode
    ∃ f ∈ (primeLeafAt T p hp).net.faces, ∃ d ∉ S,
      S ∩ U = {D f.1,D f.2.1,D f.2.2} ∧ U = {d,D f.1,D f.2.1,D f.2.2} ∧
        Z.vec d = outwardApex (L.vec f.1) (L.vec f.2.1) (L.vec f.2.2) (idealFaceOutwardNormal L f) := by
  classical
  intro D S U
  let Q := (primeLeafAt T q hq).decode
  obtain ⟨f,hf,g,hg,ho,hs⟩ := prime_leaf_seam_labels T p q hp hq hpq
  have hm₁ : Q g.1 = D f.1 := congrArg Prod.fst ho
  have hm₂ : Q g.2.2 = D f.2.1 := congrArg (fun t => t.2.2) ho
  have hm₃ : Q g.2.1 = D f.2.2 := congrArg (fun t => t.2.1) ho
  obtain ⟨i,hi⟩ := exists_offFace_of_closedOriented (primeLeafAt T q hq).prime.1 g
  let d := Q i
  have dU : d ∈ U := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hs' : S ∩ U = {D f.1,D f.2.1,D f.2.2} := by
    ext u
    have hmem : u ∈ S ∩ U ↔ u ∈ Set.range D ∩ Set.range Q := by
      simp [S,U,Q]
    rw [hmem,hs]
    simp [mapFace,D]
  have hds : d ∉ S := by
    intro hd
    have h : d ∈ S ∩ U := Finset.mem_inter.mpr ⟨hd,dU⟩
    rw [hs',← hm₁,← hm₂,← hm₃] at h
    simp only [d,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with e | e | e
    · exact hi.1 ((primeLeafAt T q hq).injective e)
    · exact hi.2.2 ((primeLeafAt T q hq).injective e)
    · exact hi.2.1 ((primeLeafAt T q hq).injective e)
  have hsub : insert d (S ∩ U) ⊆ U := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact dU
    · exact (Finset.mem_inter.mp hv).2
  have hU4 : U.card = 4 := by
    change (Finset.univ.image Q).card = _
    rw [Finset.card_image_of_injective _ (primeLeafAt T q hq).injective]
    simp [hq4]
  obtain ⟨hab,hbc,hca⟩ := face_adj (primeLeafAt T p hp).prime.1 hf
  have hAB : D f.1 ≠ D f.2.1 := fun h => hab.ne ((primeLeafAt T p hp).injective h)
  have hBC : D f.2.1 ≠ D f.2.2 := fun h => hbc.ne ((primeLeafAt T p hp).injective h)
  have hCA : D f.2.2 ≠ D f.1 := fun h => hca.ne ((primeLeafAt T p hp).injective h)
  have hcard : (insert d (S ∩ U)).card = 4 := by
    rw [Finset.card_insert_of_notMem (fun he => hds (Finset.mem_inter.mp he).1),hs']
    simp [hAB,hBC,hCA.symm]
  have hU : U = insert d (S ∩ U) :=
    (Finset.eq_of_subset_of_card_le hsub (hU4.trans hcard.symm).le).symm
  rw [hs'] at hU
  refine ⟨f,hf,d,hds,hs',hU,?_⟩
  change Z.vec (Q i) = _
  rw [← hRZ]
  exact ideal_tetrahedral_neighbor_apex (primeLeafAt T p hp).prime.1 (primeLeafAt T q hq).prime hq4
    L R hL hR hf hg (by rw [hRZ,hLZ]; exact congrArg Z.vec hm₁)
    (by rw [hRZ,hLZ]; exact congrArg Z.vec hm₂) (by rw [hRZ,hLZ]; exact congrArg Z.vec hm₃) hi

set_option maxHeartbeats 1300000 in
theorem ideal_actual_second_branch_labels {N : Net} (hN : N.IsSixNet) (T : PrimeCutTree N)
    {p q r : List Bool} (hp : p ∈ primeLeafAddresses T) (hq : q ∈ primeLeafAddresses T)
    (hr : r ∈ primeLeafAddresses T) (hpq : primeBlockAdjacent T p q) (hqr : primeBlockAdjacent T q r)
    (hpr : p ≠ r) (hp4 : 4 < (primeLeafAt T p hp).net.V) (hq4 : (primeLeafAt T q hq).net.V = 4)
    (Z : IdealRealization N)
    (L : IdealRealization (primeLeafAt T p hp).net) (R : IdealRealization (primeLeafAt T q hq).net)
    (W : IdealRealization (primeLeafAt T r hr).net)
    (hL : StrictlyConvex L) (hR : StrictlyConvex R) (hW : StrictlyConvex W)
    (hLZ : ∀ i, L.vec i = Z.vec ((primeLeafAt T p hp).decode i))
    (hRZ : ∀ i, R.vec i = Z.vec ((primeLeafAt T q hq).decode i))
    (hWZ : ∀ i, W.vec i = Z.vec ((primeLeafAt T r hr).decode i)) :
    let D := (primeLeafAt T p hp).decode
    let S := Finset.univ.image D
    let U := Finset.univ.image (primeLeafAt T q hq).decode
    let V := Finset.univ.image (primeLeafAt T r hr).decode
    ∃ a b c : Fin (primeLeafAt T p hp).net.V, (b,c) ∈ (primeLeafAt T p hp).net.linkArcs a ∧
      (primeLeafAt T p hp).net.deg a = 4 ∧ (primeLeafAt T p hp).net.deg b = 4 ∧
      ∃ d ∉ S, ∃ e ∉ S, S ∩ U = {D a,D b,D c} ∧ U = {d,D a,D b,D c} ∧
        S ∩ V = {D a,D b} ∧ V = {e,d,D a,D b} ∧
        Z.vec d = outwardApex (L.vec a) (L.vec b) (L.vec c) (idealFaceOutwardNormal L (a,b,c)) ∧
        Z.vec e = reflectedApex (L.vec a) (L.vec b) (Z.vec d) (L.vec c) := by
  classical
  intro D S U V
  have hr4 := (mixed_prime_branch_depth_and_width hN T p q r hp hq hr hpq hqr hpr hp4 hq4).1
  obtain ⟨⟨a,b,c⟩,hf,d,hd,hSU,hU,hdVec⟩ := ideal_actual_first_branch_labels T hp hq hpq hq4 Z L R
    hL hR hLZ hRZ
  change S ∩ U = {D a,D b,D c} at hSU
  change U = {d,D a,D b,D c} at hU
  obtain ⟨del,hdel,e,he,_,_,hErase,_,hV,heVec⟩ :=
    exists_actual_tetrahedral_move T q r hq hr hqr hq4 hr4 Z.vec R W hR hW hRZ hWZ
  change del ∈ U \ V at hdel
  change e ∈ V \ U at he
  change U.erase del = U ∩ V at hErase
  change V = insert e (U.erase del) at hV
  change Z.vec e = (∑ v ∈ U.erase del, Z.vec v)-Z.vec del at heVec
  have hqP := prime_block_adjacent_symm T hpq
  have hpq' : p ≠ q := fun h => prime_block_adjacent_irrefl T p (h.symm ▸ hpq)
  have hqr' : q ≠ r := fun h => prime_block_adjacent_irrefl T q (h.symm ▸ hqr)
  have label (x : List Bool) (hx : x ∈ primeLeafAddresses T) (v : Fin N.V) :
      v ∈ Finset.univ.image (primeLeafAt T x hx).decode ↔ primeLeafHasVertex T x v := by
    simpa only [Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using prime_leaf_decode_range T x hx v
  have hdiff : U ∩ V ≠ S ∩ U := by
    intro equ
    apply prime_block_distinct_seams T q p r hqP hqr hpr
    ext v
    simpa only [S,U,V,D,Finset.mem_inter,label,Set.mem_setOf_eq,and_comm] using (Finset.ext_iff.mp equ v).symm
  have hDelNe : del ≠ d := by
    intro equ
    have heq : U.erase d = S ∩ U := by
      rw [hSU,hU]
      refine Finset.erase_insert ?_
      intro h
      exact hd ((Finset.mem_inter.mp (hSU.symm ▸ h)).1)
    rw [equ] at hErase
    exact hdiff (hErase.symm.trans heq)
  have hdel' : del = D a ∨ del = D b ∨ del = D c := by
    have ht := (Finset.mem_sdiff.mp hdel).1
    rw [hU] at ht
    simpa only [Finset.mem_insert,Finset.mem_singleton,hDelNe,false_or] using ht
  have heU : e ∉ U := (Finset.mem_sdiff.mp he).2
  have heV : e ∈ V := (Finset.mem_sdiff.mp he).1
  have eNotS : e ∉ S := by
    intro heS
    let P : {p // p ∈ primeLeafAddresses T} := ⟨p,hp⟩
    let Q : {p // p ∈ primeLeafAddresses T} := ⟨q,hq⟩
    let RR : {p // p ∈ primeLeafAddresses T} := ⟨r,hr⟩
    have adj₁ : (primeBlockGraph T).Adj P Q := hpq
    have adj₂ : (primeBlockGraph T).Adj Q RR := hqr
    let w : (primeBlockGraph T).Walk P RR := .cons adj₁ (.cons adj₂ .nil)
    have hPath : w.IsPath := by
      apply SimpleGraph.Walk.IsPath.mk'
      simp [w,P,Q,RR,hpq',hqr',hpr]
    apply heU
    exact (label q hq e).mpr (prime_block_path_has_vertex T e ⟨w,hPath⟩
      ((label p hp e).mp heS) ((label r hr e).mp heV) Q (by simp [w]))
  have finish {i j k : Fin (primeLeafAt T p hp).net.V}
      (harc : (j,k) ∈ (primeLeafAt T p hp).net.linkArcs i)
      (hfS : S ∩ U = {D i,D j,D k}) (hU' : U = {d,D i,D j,D k}) (hdelK : del = D k)
      (hdVec' : Z.vec d = outwardApex (L.vec i) (L.vec j) (L.vec k) (idealFaceOutwardNormal L (i,j,k))) :
      (primeLeafAt T p hp).net.deg i = 4 ∧ (primeLeafAt T p hp).net.deg j = 4 ∧
        S ∩ V = {D i,D j} ∧ V = {e,d,D i,D j} ∧
        Z.vec e = reflectedApex (L.vec i) (L.vec j) (Z.vec d) (L.vec k) := by
    obtain ⟨hij,hjk,hki⟩ := arc_face_edges (primeLeafAt T p hp).prime.1 harc
    have hij' : D i ≠ D j := fun h => hij.ne ((primeLeafAt T p hp).injective h)
    have hjk' : D j ≠ D k := fun h => hjk.ne ((primeLeafAt T p hp).injective h)
    have hki' : D k ≠ D i := fun h => hki.ne ((primeLeafAt T p hp).injective h)
    have hdi : d ≠ D i := fun h => hd (h.symm ▸ Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    have hdj : d ≠ D j := fun h => hd (h.symm ▸ Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    have hdk : d ≠ D k := fun h => hd (h.symm ▸ Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
    have hErase' : U.erase del = {d,D i,D j} := by
      rw [hU',hdelK]
      ext v
      simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      grind
    have V' : V = {e,d,D i,D j} := by rw [hV,hErase']
    have core : S ∩ V = {D i,D j} := by
      have his : D i ∈ S := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      have hjs : D j ∈ S := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
      rw [V']
      ext v
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      grind
    have deg (l : Fin (primeLeafAt T p hp).net.V) (hu : D l ∈ U) (hv : D l ∈ V) :
        (primeLeafAt T p hp).net.deg l = 4 :=
      (decoded_three_leaf_core_degree hN T hp hpq' hpr hqr' hp4 l
        ((label q hq _).mp hu) ((label r hr _).mp hv)).1
    refine ⟨deg i (by simp [hU']) (by simp [V']),deg j (by simp [hU']) (by simp [V']),core,V',?_⟩
    rw [heVec,hErase',hdelK,hLZ,hLZ,hLZ]
    simp [Finset.sum_insert,hdi,hdj,hij',reflectedApex]
    abel
  have hbase := (mem_linkArcs_iff (primeLeafAt T p hp).prime.1).mpr (Or.inl hf)
  have hrot₁ : (c,a) ∈ (primeLeafAt T p hp).net.linkArcs b :=
    (mem_linkArcs_iff (primeLeafAt T p hp).prime.1).mpr (Or.inr (Or.inl hf))
  have hrot₂ : (a,b) ∈ (primeLeafAt T p hp).net.linkArcs c :=
    (mem_linkArcs_iff (primeLeafAt T p hp).prime.1).mpr (Or.inr (Or.inr hf))
  rcases hdel' with hda | hdb | hdc
  · have hSU' : S ∩ U = {D b,D c,D a} := by rw [hSU]; ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
    have hU' : U = {d,D b,D c,D a} := by rw [hU]; ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
    have hd' := hdVec.trans (ideal_outward_apex_cycle L a b c).symm
    obtain ⟨hb,hc,hs,hv,he'⟩ := finish hrot₁ hSU' hU' hda hd'
    exact ⟨b,c,a,hrot₁,hb,hc,d,hd,e,eNotS,hSU',hU',hs,hv,hd',he'⟩
  · have hSU' : S ∩ U = {D c,D a,D b} := by rw [hSU]; ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
    have hU' : U = {d,D c,D a,D b} := by rw [hU]; ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
    have hd' := (hdVec.trans (ideal_outward_apex_cycle L a b c).symm).trans
      (ideal_outward_apex_cycle L b c a).symm
    obtain ⟨hc,ha,hs,hv,he'⟩ := finish hrot₂ hSU' hU' hdb hd'
    exact ⟨c,a,b,hrot₂,hc,ha,d,hd,e,eNotS,hSU',hU',hs,hv,hd',he'⟩
  · obtain ⟨ha,hb,hs,hv,he'⟩ := finish hbase hSU hU hdc hdVec
    exact ⟨a,b,c,hbase,ha,hb,d,hd,e,eNotS,hSU,hU,hs,hv,hdVec,he'⟩

end IdealPrime.Nonprime
