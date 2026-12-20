import IdealPrime.NonprimeAdjacentHulls
import IdealPrime.NonprimeBranchLabelCoordinates
import IdealPrime.NonprimeClosedBranchContact
import IdealPrime.NonprimeDistinctBranchHulls
import IdealPrime.NonprimePathInterval
import IdealPrime.NonprimePathMoves

/-! Closed hull intersections along a cut route through a single non-tetrahedral leaf. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FixedSep.Tests FiniteRadius

private theorem hull_decode_image {N M : Net} (Z : IdealRealization N) (L : IdealRealization M)
    (D : Fin M.V → Fin N.V) (hD : ∀ v, L.vec v = Z.vec (D v)) (S : Finset (Fin M.V)) :
    hull Z.vec (S.image D) = hull L.vec S := by
  unfold hull
  rw [Finset.coe_image,Set.image_image]
  congr 1
  exact Set.image_congr (fun v _ => congrArg klein (hD v).symm)

private theorem hull_decode_univ {N M : Net} (Z : IdealRealization N) (L : IdealRealization M)
    (D : Fin M.V → Fin N.V) (hD : ∀ v, L.vec v = Z.vec (D v)) :
    hull Z.vec (Finset.univ.image D) = convexHull ℝ (Set.range (klein ∘ L.vec)) := by
  rw [hull_decode_image Z L D hD]
  simp [hull,Function.comp_def]

private theorem hull_four {N : Net} (Z : IdealRealization N) (a b c d : Fin N.V) :
    hull Z.vec {a,b,c,d} =
      convexHull ℝ ({klein (Z.vec a),klein (Z.vec b),klein (Z.vec c),klein (Z.vec d)} :
        Set (Fin 3 → ℝ)) := by
  unfold hull
  congr 1
  ext y
  simp only [Set.mem_image,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton,
    Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨v,hv,rfl⟩
    rcases hv with rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨a,Or.inl rfl,rfl⟩,⟨b,Or.inr (Or.inl rfl),rfl⟩,
      ⟨c,Or.inr (Or.inr (Or.inl rfl)),rfl⟩,⟨d,Or.inr (Or.inr (Or.inr rfl)),rfl⟩]

private theorem arc_face_exposed {M : Net} (hM : M.ClosedOriented) {a b c : Fin M.V}
    (harc : (b,c) ∈ M.linkArcs a) : ∀ v ∉ faceVerts (a,b,c),
      ∃ f ∈ M.faces, faceVerts (a,b,c) ⊆ faceVerts f ∧ v ∉ faceVerts f := by
  intro v hv
  rcases (mem_linkArcs_iff hM).mp harc with hf | hf | hf
  · exact ⟨(a,b,c),hf,Finset.Subset.rfl,hv⟩
  · have he : faceVerts (a,b,c) = faceVerts (c,a,b) := by
      ext i; simp only [faceVerts,Finset.mem_insert,Finset.mem_singleton]; tauto
    exact ⟨(c,a,b),hf,he.le,he ▸ hv⟩
  · have he : faceVerts (a,b,c) = faceVerts (b,c,a) := by
      ext i; simp only [faceVerts,Finset.mem_insert,Finset.mem_singleton]; tauto
    exact ⟨(b,c,a),hf,he.le,he ▸ hv⟩

private theorem faceVerts_card_of_arc {M : Net} (hM : M.ClosedOriented) {a b c : Fin M.V}
    (harc : (b,c) ∈ M.linkArcs a) : (faceVerts (a,b,c)).card = 3 := by
  obtain ⟨ha,hb,hc⟩ := arc_face_edges hM harc
  simp [faceVerts,ha.ne,hb.ne,hc.ne.symm]

set_option maxHeartbeats 1200000 in
private theorem depth_two_hull_inter {N M : Net} (hM : M.ClosedOriented)
    (Z : IdealRealization N) (L : IdealRealization M) (hL : StrictlyConvex L)
    (D : Fin M.V → Fin N.V) (hD : ∀ v, L.vec v = Z.vec (D v))
    {a b c : Fin M.V} (harc : (b,c) ∈ M.linkArcs a) {d e : Fin N.V}
    (hd : d ∉ Finset.univ.image D) (he : e ∉ Finset.univ.image D)
    (hdVec : Z.vec d = outwardApex (L.vec a) (L.vec b) (L.vec c) (idealFaceOutwardNormal L (a,b,c)))
    (heVec : Z.vec e = reflectedApex (L.vec a) (L.vec b) (Z.vec d) (L.vec c)) :
    convexHull ℝ (Set.range (klein ∘ L.vec)) ∩ hull Z.vec {e,d,D a,D b} =
      hull Z.vec ((Finset.univ.image D) ∩ {e,d,D a,D b}) := by
  let n := idealFaceOutwardNormal L (a,b,c)
  let H : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := FixedSep.mink n
      map_add' _ _ := by simp only [FixedSep.mink,Pi.add_apply]; ring
      map_smul' := by intro s x; exact mink_smul_right s n x }
  obtain ⟨hn,ha,hb,hc,hout⟩ := ideal_arc_face_outward_normal hM L hL harc
  have hA : H (L.vec a) = 0 := (mink_comm _ _).trans ha
  have hB : H (L.vec b) = 0 := (mink_comm _ _).trans hb
  have hC : H (L.vec c) = 0 := (mink_comm _ _).trans hc
  have hDn : 0 < H (Z.vec d) := by
    rw [hdVec]
    change H ((1/2 : ℝ) • (L.vec a+L.vec b+L.vec c)+Real.sqrt (3/2) • n) > 0
    have hnn : H n = 1 := hn
    simp [map_add,map_smul,hA,hB,hC,hnn]
  have hEn : H (Z.vec e) = H (Z.vec d) := by
    rw [heVec]
    change H (L.vec a+L.vec b+Z.vec d-L.vec c) = _
    simp [map_sub,map_add,hA,hB,hC]
  have haS : D a ∈ Finset.univ.image D := Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  have hbS : D b ∈ Finset.univ.image D := Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩
  have hcore (v) (hv : v ∈ Finset.univ.image D) : H (Z.vec v) ≤ 0 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    rw [← hD]
    by_cases hi : OffFace (a,b,c) i
    · exact (hout i hi).le
    · simp only [OffFace,not_and_or,not_not] at hi
      rcases hi with rfl | rfl | rfl
      exacts [hA.le,hB.le,hC.le]
  have hpair (v) (hv : v ∈ ({e,d,D a,D b} : Finset (Fin N.V))) :
      0 ≤ H (Z.vec v) ∧ (H (Z.vec v) = 0 ↔ v ∈ Finset.univ.image D) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨(hEn.symm ▸ hDn).le,iff_of_false (hEn.symm ▸ hDn).ne' he⟩
    · exact ⟨hDn.le,iff_of_false hDn.ne' hd⟩
    · rw [← hD]; exact ⟨hA.ge,iff_of_true hA haS⟩
    · rw [← hD]; exact ⟨hB.ge,iff_of_true hB hbS⟩
  rw [← hull_decode_univ Z L D hD,Set.inter_comm]
  rw [klein_hulls_inter_of_homogeneous_separator Z.vec Z.future _ _ H
    (fun v hv => (hpair v hv).1) hcore (fun v hv => (hpair v hv).2),Finset.inter_comm]

set_option maxHeartbeats 2200000 in
private theorem ideal_actual_branch_endpoint {N : Net} (hN : N.IsSixNet) (T : PrimeCutTree N)
    (Z : IdealRealization N)
    (hZ : ∀ (p : List Bool) (hp : p ∈ primeLeafAddresses T),
      ∃ L : IdealRealization (primeLeafAt T p hp).net, StrictlyConvex L ∧
        ∀ i, L.vec i = Z.vec ((primeLeafAt T p hp).decode i))
    {p q r : {a // a ∈ primeLeafAddresses T}}
    (L : IdealRealization (primeLeafAt T p.val p.property).net) (hL : StrictlyConvex L)
    (hLZ : ∀ i, L.vec i = Z.vec ((primeLeafAt T p.val p.property).decode i))
    (hp4 : 4 < (primeLeafAt T p.val p.property).net.V)
    (hq4 : (primeLeafAt T q.val q.property).net.V = 4)
    (hpq : (primeBlockGraph T).Adj p q)
    (hr : r = q ∨ ((primeBlockGraph T).Adj q r ∧ p.val ≠ r.val)) :
    let M := (primeLeafAt T p.val p.property).net
    let D := (primeLeafAt T p.val p.property).decode
    let K := Finset.univ.image D
    let U := Finset.univ.image (primeLeafAt T q.val q.property).decode
    let V := Finset.univ.image (primeLeafAt T r.val r.property).decode
    ∃ F S : Finset (Fin M.V), F.card = 3 ∧ S ⊆ F ∧
      (S = F ∨ (S.card = 2 ∧ r ≠ q)) ∧ F.image D = K ∩ U ∧ S.image D = K ∩ V ∧
      (∀ A, (A = F ∨ A = S) → ∀ i ∉ A, ∃ f ∈ M.faces, A ⊆ faceVerts f ∧ i ∉ faceVerts f) ∧
      convexHull ℝ (Set.range (klein ∘ L.vec)) ∩ hull Z.vec V = hull L.vec S ∧
      ∀ X : Fin 4 → ℝ, 0 < X 3 → klein X ∈ hull Z.vec V →
        klein X ∉ convexHull ℝ (Set.range (klein ∘ L.vec)) →
        ∃ A, (A = F ∨ A = S) ∧ ∃ t ∈ idealUnitCore L, ∃ h : ℝ, ∃ s : Fin M.V → ℝ,
          (∀ i ∈ A, 0 < s i) ∧ t = (∑ i ∈ A, s i • L.vec i) ∧
          ∀ x ∈ idealUnitCore L, h ≤ -FixedSep.mink X x ∧ (-FixedSep.mink X x = h ↔ x = t) := by
  classical
  obtain ⟨R,hR,hRZ⟩ := hZ q.val q.property
  let M := (primeLeafAt T p.val p.property).net
  let D := (primeLeafAt T p.val p.property).decode
  let K := Finset.univ.image D
  let U := Finset.univ.image (primeLeafAt T q.val q.property).decode
  have hP := (primeLeafAt T p.val p.property).prime
  have hM := hP.1
  have hLink := (isPrimeSixNet_parts hP).2.2.1
  rcases hr with h | ⟨hqr,hpr⟩
  · subst r
    dsimp only
    obtain ⟨⟨a,b,c⟩,hf,d,_,hKU,hU,hdVec⟩ :=
      ideal_actual_first_branch_labels T p.property q.property hpq hq4 Z L R hL hR hLZ hRZ
    let F := faceVerts (a,b,c)
    have harc : (b,c) ∈ M.linkArcs a := (mem_linkArcs_iff hM).mpr (Or.inl hf)
    change K ∩ U = {D a,D b,D c} at hKU
    change U = {d,D a,D b,D c} at hU
    have hF : F.image D = K ∩ U := by
      rw [hKU]
      simp [F,faceVerts]
    have h4 : hull Z.vec U =
        convexHull ℝ ({klein (L.vec a),klein (L.vec b),klein (L.vec c),klein (Z.vec d)} :
          Set (Fin 3 → ℝ)) := by
      have hz (i : Fin M.V) : Z.vec (D i) = L.vec i := (hLZ i).symm
      rw [hU,hull_four,hz a,hz b,hz c]
      congr 1
      ext y; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
    refine ⟨F,F,faceVerts_card_of_arc hM harc,Finset.Subset.rfl,Or.inl rfl,hF,hF,?_,?_,?_⟩
    · rintro A (rfl | rfl) <;> exact arc_face_exposed hM harc
    · change _ ∩ hull Z.vec U = _
      rw [← hull_decode_univ Z L D hLZ]
      change hull Z.vec K ∩ hull Z.vec U = _
      rw [adjacent_prime_leaf_hulls_inter T _ _ p.property q.property
        hpq Z.vec L R hL hR hLZ hRZ]
      change hull Z.vec (K ∩ U) = _
      rw [← hF,hull_decode_image Z L D hLZ]
    · intro X hX hx hOut
      change klein X ∈ hull Z.vec U at hx
      rw [h4,hdVec] at hx
      exact ⟨F,Or.inl rfl,ideal_first_closed_branch_contact hM L hL hf X hX hx hOut⟩
  · dsimp only
    obtain ⟨W,hW,hWZ⟩ := hZ r.val r.property
    obtain ⟨a,b,c,harc,ha,hb,d,hd,e,he,hKU,_,hKV,hV,hdVec,heVec⟩ :=
      ideal_actual_second_branch_labels hN T p.property q.property r.property hpq hqr hpr hp4 hq4
        Z L R W hL hR hW hLZ hRZ hWZ
    let V := Finset.univ.image (primeLeafAt T r.val r.property).decode
    let F := faceVerts (a,b,c)
    let S : Finset (Fin M.V) := {a,b}
    change K ∩ U = {D a,D b,D c} at hKU
    change K ∩ V = {D a,D b} at hKV
    change V = {e,d,D a,D b} at hV
    have hF : F.image D = K ∩ U := by rw [hKU]; simp [F,faceVerts]
    have hS : S.image D = K ∩ V := by rw [hKV]; simp [S]
    have hab := (arc_face_edges hM harc).1.ne
    have hrc : r ≠ q := fun h => hqr.ne h.symm
    have hSS : S ⊆ F := by simp [S,F,faceVerts,Finset.insert_subset_iff]
    have h4 : hull Z.vec V =
        convexHull ℝ ({klein (L.vec a),klein (L.vec b),klein (Z.vec d),klein (Z.vec e)} :
          Set (Fin 3 → ℝ)) := by
      have hz (i : Fin M.V) : Z.vec (D i) = L.vec i := (hLZ i).symm
      rw [hV,hull_four,hz a,hz b]
      congr 1
      ext y; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
    refine ⟨F,S,faceVerts_card_of_arc hM harc,hSS,Or.inr ⟨by simp [S,hab],hrc⟩,hF,hS,?_,?_,?_⟩
    · rintro A (rfl | rfl)
      · exact arc_face_exposed hM harc
      · exact degree_four_arc_edge_exposed hM harc (hLink a) ha
    · change _ ∩ hull Z.vec V = _
      rw [hV,depth_two_hull_inter hM Z L hL D hLZ harc hd he hdVec heVec,← hV]
      change hull Z.vec (K ∩ V) = _
      rw [← hS,hull_decode_image Z L D hLZ]
    · intro X hX hx hOut
      change klein X ∈ hull Z.vec V at hx
      rw [h4,heVec,hdVec] at hx
      exact ideal_second_closed_branch_contact hM L hL harc (hLink a) (hLink b) ha hb X hX hx hOut

set_option maxHeartbeats 2200000 in
theorem ideal_single_core_route_hulls_inter {N : Net} (hN : N.IsSixNet) (T : PrimeCutTree N)
    {p q : {a // a ∈ primeLeafAddresses T}} (w : (primeBlockGraph T).Walk p q)
    (hw : w.IsPath) (hlen : 2 ≤ w.length) (i : ℕ)
    (hil : i ≤ w.length) (hi2 : i ≤ 2) (hEnd : w.length ≤ i+2)
    (hcore : ∀ k ≤ w.length, 4 < (primeLeafAt T (w.getVert k).val (w.getVert k).property).net.V ↔ k = i)
    (Z : IdealRealization N)
    (hZ : ∀ (p : List Bool) (hp : p ∈ primeLeafAddresses T),
      ∃ L : IdealRealization (primeLeafAt T p hp).net, StrictlyConvex L ∧
        ∀ j, L.vec j = Z.vec ((primeLeafAt T p hp).decode j)) :
    let C := primePathCell T w
    hull Z.vec (C 0) ∩ hull Z.vec (C w.length) = hull Z.vec (C 0 ∩ C w.length) := by
  classical
  dsimp only
  let x := w.getVert i
  let M := (primeLeafAt T x.val x.property).net
  let D := (primeLeafAt T x.val x.property).decode
  let C := primePathCell T w
  let l := i-1
  let r := i+1
  change hull Z.vec (C 0) ∩ hull Z.vec (C w.length) = hull Z.vec (C 0 ∩ C w.length)
  obtain ⟨L,hL,hLZ⟩ := hZ x.val x.property
  have hM := (primeLeafAt T x.val x.property).prime.1
  have hx : 4 < M.V := (hcore i hil).mpr rfl
  have tet (k : ℕ) (hk : k ≤ w.length) (hki : k ≠ i) :
      (primeLeafAt T (w.getVert k).val (w.getVert k).property).net.V = 4 := by
    have h4 := FixedSep.Topo.four_le_V (primeLeafAt T (w.getVert k).val (w.getVert k).property).prime.1
    have hn := mt (hcore k hk).mp hki
    omega
  have diff {a b : ℕ} (ha : a ≤ w.length) (hb : b ≤ w.length) (hab : a ≠ b) :
      (w.getVert a).val ≠ (w.getVert b).val := fun he => hab (hw.getVert_injOn ha hb (Subtype.ext he))
  have adj (k : ℕ) (hk : k < w.length) :
      (primeBlockGraph T).Adj (w.getVert k) (w.getVert (k+1)) := w.adj_getVert_succ hk
  have hK : hull Z.vec (C i) = convexHull ℝ (Set.range (klein ∘ L.vec)) :=
    hull_decode_univ Z L D hLZ
  have hleft (hi : 0 < i) :
      (primeBlockGraph T).Adj x (w.getVert l) ∧ (w.getVert 0 = w.getVert l ∨
        ((primeBlockGraph T).Adj (w.getVert l) (w.getVert 0) ∧ x.val ≠ (w.getVert 0).val)) := by
    have hl : l+1 = i := by dsimp [l]; omega
    have hix : (primeBlockGraph T).Adj (w.getVert l) x := by
      change (primeBlockGraph T).Adj (w.getVert l) (w.getVert i)
      rw [← hl]
      exact adj l (by dsimp [l]; omega)
    refine ⟨hix.symm,?_⟩
    by_cases h : l = 0
    · exact Or.inl (congrArg w.getVert h.symm)
    · have hl' : l = 1 := by dsimp [l] at *; omega
      refine Or.inr ⟨?_,diff hil (Nat.zero_le _) (by omega)⟩
      rw [hl']
      exact (adj 0 (by omega)).symm
  have hright (hi : i < w.length) :
      (primeBlockGraph T).Adj x (w.getVert r) ∧ (w.getVert w.length = w.getVert r ∨
        ((primeBlockGraph T).Adj (w.getVert r) (w.getVert w.length) ∧ x.val ≠ (w.getVert w.length).val)) := by
    refine ⟨adj i hi,?_⟩
    by_cases h : w.length = r
    · exact Or.inl (congrArg w.getVert h)
    · have hlen' : r+1 = w.length := by dsimp [r] at *; omega
      exact Or.inr ⟨hlen' ▸ adj r (by omega),diff hil le_rfl hi.ne⟩
  by_cases hstart : i = 0
  · have hi : i < w.length := by omega
    obtain ⟨hq,hr⟩ := hright hi
    obtain ⟨F,S,_,_,_,_,hS,_,hI,_⟩ := ideal_actual_branch_endpoint hN T Z hZ L hL hLZ hx
      (tet r (by dsimp [r]; omega) (by dsimp [r]; omega)) hq hr
    change S.image D = C i ∩ C w.length at hS
    change _ ∩ hull Z.vec (C w.length) = _ at hI
    rw [← hK,← hull_decode_image Z L D hLZ S,hS,hstart] at hI
    exact hI
  by_cases hstop : i = w.length
  · have hi : 0 < i := by omega
    obtain ⟨hq,hr⟩ := hleft hi
    obtain ⟨F,S,_,_,_,_,hS,_,hI,_⟩ := ideal_actual_branch_endpoint hN T Z hZ L hL hLZ hx
      (tet l (by dsimp [l]; omega) (by dsimp [l]; omega)) hq hr
    change S.image D = C i ∩ C 0 at hS
    change _ ∩ hull Z.vec (C 0) = _ at hI
    rw [← hK,← hull_decode_image Z L D hLZ S,hS,hstop,Set.inter_comm,Finset.inter_comm] at hI
    exact hI
  have hpos : 0 < i := by omega
  have hlt : i < w.length := by omega
  have hll : l ≤ w.length := by dsimp [l]; omega
  have hrl : r ≤ w.length := by dsimp [r]; omega
  have hli : l ≠ i := by dsimp [l]; omega
  have hri : r ≠ i := by dsimp [r]; omega
  have hlr : l ≠ r := by dsimp [l,r]; omega
  obtain ⟨hal,hel⟩ := hleft hpos
  obtain ⟨har,her⟩ := hright hlt
  obtain ⟨F,S,hF3,hSF,hSl,hF,hS,hLE,hLI,hLC⟩ :=
    ideal_actual_branch_endpoint hN T Z hZ L hL hLZ hx (tet l hll hli) hal hel
  obtain ⟨G,U,hG3,hUG,hUr,hG,hU,hRE,hRI,hRC⟩ :=
    ideal_actual_branch_endpoint hN T Z hZ L hL hLZ hx (tet r hrl hri) har her
  change F.image D = C i ∩ C l at hF
  change G.image D = C i ∩ C r at hG
  change S.image D = C i ∩ C 0 at hS
  change U.image D = C i ∩ C w.length at hU
  have hfne : F ≠ G := by
    intro he
    have he' := hF.symm.trans ((congrArg (Finset.image D) he).trans hG)
    apply prime_block_distinct_seams T x.val (w.getVert l).val (w.getVert r).val hal har (diff hll hrl hlr)
    ext v
    simpa only [C,x,Set.mem_setOf_eq,Finset.mem_inter,mem_primePathCell] using Finset.ext_iff.mp he' v
  have hdist (A : Finset (Fin M.V)) (ha : A = F ∨ A = S) (hb : A = G ∨ A = U) : False := by
    rcases hSl with heS | ⟨hS2,h0l⟩
    · have ha' : A = F := ha.elim id (fun e => e.trans heS)
      rcases hUr with heU | ⟨hU2,_⟩
      · exact hfne (ha'.symm.trans (hb.elim id (fun e => e.trans heU)))
      · rcases hb with h | h
        · exact hfne (ha'.symm.trans h)
        · have hc := congrArg Finset.card (ha'.symm.trans h)
          omega
    · rcases ha with ha | ha
      · rcases hb with hb | hb
        · exact hfne (ha.symm.trans hb)
        · rcases hUr with h | ⟨hU2,_⟩
          · exact hfne (ha.symm.trans (hb.trans h))
          · have hc := congrArg Finset.card (ha.symm.trans hb)
            omega
      · have edge_ne (h : A = G) : False := by
          have hc := congrArg Finset.card (ha.symm.trans h)
          omega
        rcases hb with hb | hb
        · exact edge_ne hb
        rcases hUr with heU | ⟨_,_⟩
        · exact edge_ne (hb.trans heU)
        obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
        have hvU : v ∈ U := (ha.symm.trans hb) ▸ hv
        have hDF : D v ∈ F.image D := Finset.mem_image.mpr ⟨v,hSF hv,rfl⟩
        have hDG : D v ∈ G.image D := Finset.mem_image.mpr ⟨v,hUG hvU,rfl⟩
        have hDS : D v ∈ S.image D := Finset.mem_image.mpr ⟨v,hv,rfl⟩
        rw [hF] at hDF
        rw [hG] at hDG
        rw [hS] at hDS
        exact no_four_supports_with_non_tetrahedral hN T x.val (w.getVert l).val
          (w.getVert 0).val (w.getVert r).val x.property hx (D v)
          ((mem_primePathCell T w i _).mp (Finset.mem_inter.mp hDF).1)
          ((mem_primePathCell T w l _).mp (Finset.mem_inter.mp hDF).2)
          ((mem_primePathCell T w 0 _).mp (Finset.mem_inter.mp hDS).2)
          ((mem_primePathCell T w r _).mp (Finset.mem_inter.mp hDG).2)
          (diff hil hll hli.symm) (diff hil (Nat.zero_le _) hstart)
          (diff hil hrl hri.symm) (diff hll (Nat.zero_le _) (fun e => h0l (congrArg w.getVert e.symm)))
          (diff hll hrl hlr) (diff (Nat.zero_le _) hrl (by dsimp [r]; omega))
  have hFoot : (S ∩ U).image D = C 0 ∩ C w.length := by
    have hInj := (primeLeafAt T x.val x.property).injective
    ext v
    constructor
    · intro hv
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hs,hu⟩ := Finset.mem_inter.mp hj
      have hs' : D j ∈ S.image D := Finset.mem_image.mpr ⟨j,hs,rfl⟩
      have hu' : D j ∈ U.image D := Finset.mem_image.mpr ⟨j,hu,rfl⟩
      rw [hS] at hs'
      rw [hU] at hu'
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hs').2,(Finset.mem_inter.mp hu').2⟩
    · intro hv
      obtain ⟨hs,hu⟩ := Finset.mem_inter.mp hv
      have hk : v ∈ C i := (mem_primePathCell T w i v).mpr (prime_block_path_vertex_interval T w hw v
        (Nat.zero_le _) hil ((mem_primePathCell T w 0 v).mp hs) ((mem_primePathCell T w w.length v).mp hu))
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (hS.symm ▸ Finset.mem_inter.mpr ⟨hk,hs⟩)
      obtain ⟨k,hk',he⟩ := Finset.mem_image.mp (hU.symm ▸ Finset.mem_inter.mpr ⟨hk,hu⟩)
      have hjk := hInj he
      exact Finset.mem_image.mpr ⟨j,Finset.mem_inter.mpr ⟨hj,hjk ▸ hk'⟩,rfl⟩
  rw [← hFoot,hull_decode_image Z L D hLZ]
  exact ideal_distinct_branches_closed_inter hM L hL _ _ S U
    (hRE U (Or.inr rfl)) hLI hRI _ _ hdist hLE hRE hLC hRC

end IdealPrime.Nonprime
