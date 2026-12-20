import IdealPrime.NonprimeCutRouteSeamFrames
import IdealPrime.NonprimeBranchLabelCoordinates
import IdealPrime.NonprimeOctahedralSlabSigns
import IdealPrime.NonprimeHomogeneousSeparator

/-! A strict seam separator along an actual route through at least two octahedra. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FiniteRadius BigOperators

private noncomputable def seamLinear (n : Fin 4 → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun := FixedSep.mink n
  map_add' _ _ := by simp only [FixedSep.mink,Pi.add_apply]; ring
  map_smul' c _ := mink_smul_right c n _

private theorem future_timelike_null_pair_negative {P X : Fin 4 → ℝ}
    (hP : FixedSep.mink P P < 0) (hPt : 0 < P 3) (hX : FixedSep.mink X X = 0) (hXt : 0 < X 3) :
    FixedSep.mink P X < 0 := by
  simp only [FixedSep.mink] at hP hX ⊢
  let S := P 0*X 0+P 1*X 1+P 2*X 2
  have hcs : S^2 ≤ (P 0^2+P 1^2+P 2^2)*(X 0^2+X 1^2+X 2^2) := by
    dsimp [S]
    nlinarith [sq_nonneg (P 0*X 1-P 1*X 0),sq_nonneg (P 0*X 2-P 2*X 0),
      sq_nonneg (P 1*X 2-P 2*X 1)]
  have hx : X 0^2+X 1^2+X 2^2 = X 3^2 := by nlinarith only [hX]
  have hp : P 0^2+P 1^2+P 2^2 < P 3^2 := by nlinarith only [hP]
  rw [hx] at hcs
  have hsq : S^2 < (P 3*X 3)^2 := by
    rw [mul_pow]
    exact hcs.trans_lt (mul_lt_mul_of_pos_right hp (sq_pos_of_pos hXt))
  have hlt : S < P 3*X 3 := (abs_lt_of_sq_lt_sq' hsq (mul_pos hPt hXt).le).2
  exact sub_neg.mpr hlt

private theorem ideal_route_two_tetrahedra_on_side {N : Net} (hN : N.IsSixNet) (T : PrimeCutTree N)
    {p q r : {a // a ∈ primeLeafAddresses T}} (hpq : primeBlockAdjacent T p.val q.val)
    (hqr : primeBlockAdjacent T q.val r.val) (hpr : p.val ≠ r.val)
    (hp4 : 4 < (primeLeafAt T p.val p.property).net.V)
    (hq4 : (primeLeafAt T q.val q.property).net.V = 4)
    (Z : IdealRealization N)
    (hZ : ∀ (p : List Bool) (hp : p ∈ primeLeafAddresses T),
      ∃ R : IdealRealization (primeLeafAt T p hp).net, StrictlyConvex R ∧
        ∀ i, R.vec i = Z.vec ((primeLeafAt T p hp).decode i))
    (F : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) :
    let D := (primeLeafAt T p.val p.property).decode
    let S := Finset.univ.image D
    let U := Finset.univ.image (primeLeafAt T q.val q.property).decode
    let V := Finset.univ.image (primeLeafAt T r.val r.property).decode
    (∀ v ∈ S ∩ U, F (Z.vec v) = 0) → (∀ v ∈ U \ S, F (Z.vec v) ≤ 0) →
      ∀ v ∈ V, F (Z.vec v) ≤ 0 := by
  classical
  intro D S U V hzero hsign v hv
  obtain ⟨P,hP,hPZ⟩ := hZ p.val p.property
  obtain ⟨Q,hQ,hQZ⟩ := hZ q.val q.property
  obtain ⟨R,hR,hRZ⟩ := hZ r.val r.property
  obtain ⟨a,b,c,_,_,_,d,hd,e,_,hSU,hU,_,hV,_,he⟩ :=
    ideal_actual_second_branch_labels hN T p.property q.property r.property hpq hqr hpr hp4 hq4 Z
      P Q R hP hQ hR hPZ hQZ hRZ
  change S ∩ U = {D a,D b,D c} at hSU
  change U = {d,D a,D b,D c} at hU
  change V = {e,d,D a,D b} at hV
  have z (x : Fin N.V) (hx : x ∈ ({D a,D b,D c} : Finset (Fin N.V))) : F (Z.vec x) = 0 :=
    hzero x (hSU ▸ hx)
  have za := z (D a) (by simp)
  have zb := z (D b) (by simp)
  have zc := z (D c) (by simp)
  have ds : F (Z.vec d) ≤ 0 := hsign d (Finset.mem_sdiff.mpr ⟨by simp [hU],hd⟩)
  have es : F (Z.vec e) ≤ 0 := by
    rw [he,hPZ,hPZ,hPZ]
    change F (Z.vec (D a)+Z.vec (D b)+Z.vec d-Z.vec (D c)) ≤ 0
    simpa only [map_sub,map_add,za,zb,zc,zero_add,sub_zero] using ds
  rw [hV] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  exacts [es,ds,za.le,zb.le]

set_option maxHeartbeats 2800000 in
theorem ideal_multi_core_route_hulls_disjoint {N : Net} (hN : N.IsSixNet) (T : PrimeCutTree N)
    {p q : {a // a ∈ primeLeafAddresses T}} (w : (primeBlockGraph T).Walk p q) (hw : w.IsPath)
    (hLen : 2 ≤ w.length) (Z : IdealRealization N)
    (hZ : ∀ (p : List Bool) (hp : p ∈ primeLeafAddresses T),
      ∃ R : IdealRealization (primeLeafAt T p hp).net, StrictlyConvex R ∧
        ∀ i, R.vec i = Z.vec ((primeLeafAt T p hp).decode i))
    {i j : ℕ} (hij : i < j) (hjl : j ≤ w.length) (hi2 : i ≤ 2) (hlj : w.length ≤ j+2)
    (hCore : ∀ k ≤ w.length, 4 < (primeLeafAt T (w.getVert k).val (w.getVert k).property).net.V ↔ i ≤ k ∧ k ≤ j) :
    hull Z.vec (primePathCell T w 0) ∩ hull Z.vec (primePathCell T w w.length) = ∅ := by
  classical
  let C := primePathCell T w
  let B (k : ℕ) := primeLeafAt T (w.getVert k).val (w.getVert k).property
  let lo := i-1
  let hi := if j = w.length then j-1 else j
  have hiDef (h : j = w.length) : hi = j-1 := if_pos h
  have hiDef' (h : j ≠ w.length) : hi = j := if_neg h
  have hloi : lo ≤ i := Nat.sub_le _ _
  have hihi : i ≤ hi := by dsimp [hi]; split <;> omega
  have hhlt : hi < w.length := by dsimp [hi]; split <;> omega
  obtain ⟨P,E,hP,hSide,hStep⟩ := ideal_cut_route_seam_frames hN T w hw Z hZ
  have adj (k : ℕ) (hk : k < w.length) :
      primeBlockAdjacent T (w.getVert k).val (w.getVert (k+1)).val := w.adj_getVert_succ hk
  have diff {a b : ℕ} (ha : a ≤ w.length) (hb : b ≤ w.length) (hne : a ≠ b) :
      (w.getVert a).val ≠ (w.getVert b).val :=
    fun h => hne (hw.getVert_injOn ha hb (Subtype.ext h))
  have seam_nonempty (k : ℕ) (hk : k < w.length) : (C k ∩ C (k+1)).Nonempty := by
    obtain ⟨f,_,_,_,_,hs⟩ := prime_leaf_seam_labels T _ _ (w.getVert k).property
      (w.getVert (k+1)).property (adj k hk)
    let v := (B k).decode f.1
    refine ⟨v,Finset.mem_inter.mpr ?_⟩
    have hm : v ∈ Set.range (B k).decode ∩ Set.range (B (k+1)).decode := by
      rw [hs]
      exact Set.mem_insert _ _
    exact ⟨Finset.mem_image.mpr ⟨f.1,Finset.mem_univ _,rfl⟩,by
      obtain ⟨b,hb⟩ := hm.2
      exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,hb⟩⟩
  have Pneg (k : ℕ) (hk : k < w.length) (v : Fin N.V) :
      FixedSep.mink (P k) (Z.vec v) < 0 := by
    have ht : 0 < P k 3 := by
      rw [hP k hk]
      simp only [Finset.sum_apply]
      exact Finset.sum_pos (fun u _ => Z.future u) (seam_nonempty k hk)
    have hs : FixedSep.mink (P k) (P k) < 0 := by
      have he : seamLinear (P k) (P k) = ∑ u ∈ C k ∩ C (k+1), seamLinear (P k) (Z.vec u) := by
        exact (congrArg (seamLinear (P k)) (hP k hk)).trans (map_sum (seamLinear (P k)) _ _)
      change seamLinear (P k) (P k) < 0
      rw [he]
      exact Finset.sum_neg (fun u hu => by
        change FixedSep.mink (P k) (Z.vec u) < 0
        rw [(hSide k hk u).1 hu |>.2]
        norm_num) (seam_nonempty k hk)
    exact future_timelike_null_pair_negative hs ht (Z.null v) (Z.future v)
  have left_base (v : Fin N.V) (hv : v ∈ C 0) : FixedSep.mink (E lo) (Z.vec v) ≤ 0 := by
    have incident {k : ℕ} (hk : k < w.length) (h : v ∈ C k) :
        FixedSep.mink (E k) (Z.vec v) ≤ 0 := by
      by_cases hm : v ∈ C (k+1)
      · exact ((hSide k hk v).1 (Finset.mem_inter.mpr ⟨h,hm⟩)).1.le
      · exact ((hSide k hk v).2.1 (Finset.mem_sdiff.mpr ⟨h,hm⟩)).le
    by_cases h : i ≤ 1
    · have he : lo = 0 := by dsimp [lo]; omega
      rw [he]
      exact incident (by omega) hv
    · have he : i = 2 := by omega
      have hlo : lo = 1 := by dsimp [lo]; omega
      have ht : (B 1).net.V = 4 := by
        have hl := FixedSep.Topo.four_le_V (B 1).prime.1
        have hh := hCore 1 (by omega)
        change (4 < (B 1).net.V ↔ _) at hh
        omega
      have hpc : 4 < (B 2).net.V := (hCore 2 (by omega)).mpr ⟨by omega,by omega⟩
      rw [hlo]
      exact ideal_route_two_tetrahedra_on_side hN T (p := w.getVert 2) (q := w.getVert 1) (r := w.getVert 0)
        (prime_block_adjacent_symm T (adj 1 (by omega))) (prime_block_adjacent_symm T (adj 0 (by omega)))
        (diff (a := 2) (b := 0) (by omega) (by omega) (by decide)) hpc ht Z hZ (seamLinear (E 1))
        (fun u hu => ((hSide 1 (by omega) u).1 (by rw [Finset.inter_comm]; exact hu)).1)
        (fun u hu => ((hSide 1 (by omega) u).2.1 hu).le) v hv
  have right_base (v : Fin N.V) (hv : v ∈ C w.length) : 0 ≤ FixedSep.mink (E hi) (Z.vec v) := by
    have incident {k : ℕ} (hk : k < w.length) (h : v ∈ C (k+1)) :
        0 ≤ FixedSep.mink (E k) (Z.vec v) := by
      by_cases hm : v ∈ C k
      · exact ((hSide k hk v).1 (Finset.mem_inter.mpr ⟨hm,h⟩)).1.ge
      · exact ((hSide k hk v).2.2 (Finset.mem_sdiff.mpr ⟨h,hm⟩)).le
    by_cases he : j = w.length
    · have hn : hi+1 = w.length := by rw [hiDef he]; omega
      exact incident hhlt (hn.symm ▸ hv)
    · by_cases hd : j+1 = w.length
      · have hn : hi+1 = w.length := by rw [hiDef' he,hd]
        exact incident hhlt (hn.symm ▸ hv)
      · have hl : j+2 = w.length := by omega
        have ht : (B (j+1)).net.V = 4 := by
          have hh := hCore (j+1) (by omega)
          have he := FixedSep.Topo.four_le_V (B (j+1)).prime.1
          change (4 < (B (j+1)).net.V ↔ _) at hh
          omega
        have hpc : 4 < (B j).net.V := (hCore j hjl).mpr ⟨hij.le,le_rfl⟩
        rw [hiDef' he]
        have hn := ideal_route_two_tetrahedra_on_side hN T
          (p := w.getVert j) (q := w.getVert (j+1)) (r := w.getVert (j+2))
          (adj j (by omega)) (adj (j+1) (by omega))
          (diff (a := j) (b := j+2) hjl (by omega) (by omega)) hpc ht Z hZ (-seamLinear (E j))
          (fun u hu => by
            change -FixedSep.mink (E j) (Z.vec u) = 0
            rw [((hSide j (by omega) u).1 hu).1,neg_zero])
          (fun u hu => neg_nonpos.mpr ((hSide j (by omega) u).2.2 hu).le) v (hl.symm ▸ hv)
        exact neg_nonpos.mp hn
  have step (k : ℕ) (hl : lo ≤ k) (hh : k < hi) :
      P (k+1) = (2 : ℝ) • P k+(3 : ℝ) • E k ∧ E (k+1) = P k+(2 : ℝ) • E k := by
    have hhi : hi ≤ j := by dsimp [hi]; split <;> omega
    have hlo : i ≤ k+1 := by dsimp [lo] at hl; omega
    have hm : 4 < (B (k+1)).net.V := (hCore (k+1) (by omega)).mpr ⟨hlo,by omega⟩
    have hn : 4 < (B k).net.V ∨ 4 < (B (k+2)).net.V := by
      by_cases h : i ≤ k
      · exact Or.inl ((hCore k (by omega)).mpr ⟨h,by omega⟩)
      · exact Or.inr ((hCore (k+2) (by omega)).mpr ⟨by omega,by omega⟩)
    exact hStep k (by omega) hm hn
  have advance (v : Fin N.V) (k : ℕ) (hk : k < hi-lo) :
      FixedSep.mink (P (lo+k+1)) (Z.vec v) = 2*FixedSep.mink (P (lo+k)) (Z.vec v)+
        3*FixedSep.mink (E (lo+k)) (Z.vec v) ∧
      FixedSep.mink (E (lo+k+1)) (Z.vec v) = FixedSep.mink (P (lo+k)) (Z.vec v)+
        2*FixedSep.mink (E (lo+k)) (Z.vec v) := by
    obtain ⟨hp,he⟩ := step (lo+k) (by omega) (by omega)
    constructor
    · simp only [hp,FixedSep.mink,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    · simp only [he,FixedSep.mink,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  have left (v : Fin N.V) (hv : v ∈ C 0) :
      FixedSep.mink (E i) (Z.vec v) ≤ 0 ∧ (0 < i → FixedSep.mink (E i) (Z.vec v) < 0) := by
    have hh := octahedral_forward_evaluation_sign (m := hi-lo) (j := 0)
      (p := fun k => FixedSep.mink (P (lo+k)) (Z.vec v)) (e := fun k => FixedSep.mink (E (lo+k)) (Z.vec v))
      (fun k hk => by simpa only [Nat.add_assoc] using (advance v k hk).1)
      (fun k hk => by simpa only [Nat.add_assoc] using (advance v k hk).2)
      (by simpa using Pneg lo (by omega) v) (by simpa using left_base v hv)
      (i-lo) (Nat.zero_le _) (by omega)
    dsimp only at hh
    rw [Nat.add_sub_of_le hloi] at hh
    exact ⟨hh.2.1,fun h => hh.2.2 (by dsimp [lo]; omega)⟩
  have right (v : Fin N.V) (hv : v ∈ C w.length) :
      0 ≤ FixedSep.mink (E i) (Z.vec v) ∧ (i+1 < w.length → 0 < FixedSep.mink (E i) (Z.vec v)) := by
    have he : lo+(hi-lo) = hi := Nat.add_sub_of_le (hloi.trans hihi)
    have hh := octahedral_backward_evaluation_sign (m := hi-lo) (j := hi-lo)
      (p := fun k => FixedSep.mink (P (lo+k)) (Z.vec v)) (e := fun k => FixedSep.mink (E (lo+k)) (Z.vec v))
      (fun k hk => by simpa only [Nat.add_assoc] using (advance v k hk).1)
      (fun k hk => by simpa only [Nat.add_assoc] using (advance v k hk).2) le_rfl
      (by simpa only [he] using Pneg hi hhlt v) (by simpa only [he] using right_base v hv)
      (i-lo) (by omega)
    dsimp only at hh
    rw [Nat.add_sub_of_le hloi] at hh
    refine ⟨hh.2.1,fun h => hh.2.2 ?_⟩
    have hi' : i < hi := by dsimp [hi]; split <;> omega
    omega
  have hCommon : C 0 ∩ C w.length = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have h₁ := left v (Finset.mem_inter.mp hv).1
    have h₂ := right v (Finset.mem_inter.mp hv).2
    by_cases hz : 0 < i
    · exact (not_lt_of_ge h₂.1) (h₁.2 hz)
    · exact (not_lt_of_ge h₁.1) (h₂.2 (by omega))
  change hull Z.vec (C 0) ∩ hull Z.vec (C w.length) = ∅
  by_cases hz : 0 < i
  · have he := klein_hulls_inter_of_homogeneous_separator Z.vec Z.future (C 0) (C w.length)
      (-seamLinear (E i)) (fun v hv => neg_nonneg.mpr (left v hv).1)
      (fun v hv => neg_nonpos.mpr (right v hv).1) (by
        intro v hv
        have hne : FixedSep.mink (E i) (Z.vec v) ≠ 0 := ne_of_lt ((left v hv).2 hz)
        have hn : v ∉ C w.length := by
          intro hu
          have hie := Finset.mem_inter.mpr ⟨hv,hu⟩
          rw [hCommon] at hie
          exact Finset.notMem_empty v hie
        simpa only [LinearMap.neg_apply,seamLinear,neg_eq_zero] using iff_of_false hne hn)
    simpa [hCommon,hull] using he
  · have hzi : i+1 < w.length := by omega
    have he := klein_hulls_inter_of_homogeneous_separator Z.vec Z.future (C w.length) (C 0)
      (seamLinear (E i)) (fun v hv => (right v hv).1)
      (fun v hv => (left v hv).1) (by
        intro v hv
        have hne : FixedSep.mink (E i) (Z.vec v) ≠ 0 := ne_of_gt ((right v hv).2 hzi)
        have hn : v ∉ C 0 := by
          intro hu
          have hie := Finset.mem_inter.mpr ⟨hu,hv⟩
          rw [hCommon] at hie
          exact Finset.notMem_empty v hie
        exact iff_of_false hne hn)
    rw [Finset.inter_comm] at he
    simpa [Set.inter_comm,hCommon,hull] using he

end IdealPrime.Nonprime
