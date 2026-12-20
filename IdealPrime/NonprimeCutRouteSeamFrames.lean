import IdealPrime.NonprimeOctahedronRouteFrame
import IdealPrime.NonprimePathMoves

/-! Normalized common lifts and oriented planes along the actual cut route. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FiniteRadius BigOperators

set_option maxHeartbeats 1800000 in
theorem ideal_cut_route_seam_frames {N : Net} (hN : N.IsSixNet) (T : PrimeCutTree N)
    {p q : {a // a ∈ primeLeafAddresses T}} (w : (primeBlockGraph T).Walk p q) (hw : w.IsPath)
    (Z : IdealRealization N)
    (hZ : ∀ (p : List Bool) (hp : p ∈ primeLeafAddresses T),
      ∃ R : IdealRealization (primeLeafAt T p hp).net, StrictlyConvex R ∧
        ∀ i, R.vec i = Z.vec ((primeLeafAt T p hp).decode i)) :
    let C := primePathCell T w
    ∃ P E : ℕ → Fin 4 → ℝ,
      (∀ k < w.length, P k = ∑ v ∈ C k ∩ C (k+1), Z.vec v) ∧
      (∀ k < w.length, ∀ v,
        (v ∈ C k ∩ C (k+1) → FixedSep.mink (E k) (Z.vec v) = 0 ∧ FixedSep.mink (P k) (Z.vec v) = -2) ∧
        (v ∈ C k \ C (k+1) → FixedSep.mink (E k) (Z.vec v) < 0) ∧
        (v ∈ C (k+1) \ C k → 0 < FixedSep.mink (E k) (Z.vec v))) ∧
      (∀ k, k+1 < w.length →
        4 < (primeLeafAt T (w.getVert (k+1)).val (w.getVert (k+1)).property).net.V →
        (4 < (primeLeafAt T (w.getVert k).val (w.getVert k).property).net.V ∨
          4 < (primeLeafAt T (w.getVert (k+2)).val (w.getVert (k+2)).property).net.V) →
        P (k+1) = (2 : ℝ) • P k+(3 : ℝ) • E k ∧ E (k+1) = P k+(2 : ℝ) • E k) := by
  classical
  intro C
  let L (k : ℕ) := primeLeafAt T (w.getVert k).val (w.getVert k).property
  let D (k : ℕ) := (L k).decode
  have hreal (k : ℕ) : ∃ R : IdealRealization (L k).net, StrictlyConvex R ∧
      ∀ i, R.vec i = Z.vec (D k i) := hZ _ _
  choose R hR hRZ using hreal
  have adj (k : ℕ) (hk : k < w.length) :
      primeBlockAdjacent T (w.getVert k).val (w.getVert (k+1)).val := w.adj_getVert_succ hk
  have available (k : ℕ) (hk : k < w.length) :
      ∃ f ∈ (L k).net.faces, ∃ g ∈ (L (k+1)).net.faces,
        let F := mapFace (D k) f
        let G := mapFace (D (k+1)) g
        G = (F.1,F.2.2,F.2.1) ∧ Set.range (D k) ∩ Set.range (D (k+1)) = {F.1,F.2.1,F.2.2} :=
    prime_leaf_seam_labels T _ _ _ _ (adj k hk)
  choose f hf g hg hpair using available
  have horder (k : ℕ) (hk : k < w.length) :
      mapFace (D (k+1)) (g k hk) =
        (D k (f k hk).1,D k (f k hk).2.2,D k (f k hk).2.1) := (hpair k hk).1
  have labels (k : ℕ) (v : Fin N.V) : v ∈ C k ↔ v ∈ Set.range (D k) := by
    simp [C,primePathCell,D,L]
  have left_cut (k : ℕ) (hk : k < w.length) :
      C k ∩ C (k+1) = {D k (f k hk).1,D k (f k hk).2.1,D k (f k hk).2.2} := by
    ext v
    rw [Finset.mem_inter,labels,labels,← Set.mem_inter_iff,(hpair k hk).2]
    simp [mapFace]
  have right_cut (k : ℕ) (hk : k < w.length) :
      C k ∩ C (k+1) =
        {D (k+1) (g k hk).1,D (k+1) (g k hk).2.1,D (k+1) (g k hk).2.2} := by
    have ho := horder k hk
    change (D (k+1) (g k hk).1,D (k+1) (g k hk).2.1,D (k+1) (g k hk).2.2) = _ at ho
    have h₁ : D (k+1) (g k hk).1 = D k (f k hk).1 := congrArg Prod.fst ho
    have h₂ : D (k+1) (g k hk).2.1 = D k (f k hk).2.2 := congrArg (fun t => t.2.1) ho
    have h₃ : D (k+1) (g k hk).2.2 = D k (f k hk).2.1 := congrArg (fun t => t.2.2) ho
    rw [left_cut k hk,h₁,h₂,h₃]
    ext v
    simp [or_left_comm,or_comm]
  let P (k : ℕ) := ∑ v ∈ C k ∩ C (k+1), Z.vec v
  let E (k : ℕ) := if hk : k < w.length then (Real.sqrt 2) • idealFaceOutwardNormal (R k) (f k hk) else 0
  have Eleft (k : ℕ) (hk : k < w.length) :
      E k = (Real.sqrt 2) • idealFaceOutwardNormal (R k) (f k hk) := dif_pos hk
  have Eright (k : ℕ) (hk : k < w.length) :
      E k = (-Real.sqrt 2) • idealFaceOutwardNormal (R (k+1)) (g k hk) := by
    have ho := horder k hk
    change (D (k+1) (g k hk).1,D (k+1) (g k hk).2.1,D (k+1) (g k hk).2.2) = _ at ho
    have n := ideal_outward_normal_reverse (R k) (R (k+1)) (f k hk).1 (f k hk).2.1 (f k hk).2.2
      (g k hk).1 (g k hk).2.1 (g k hk).2.2
      (by rw [hRZ,hRZ]; exact congrArg Z.vec (congrArg Prod.fst ho))
      (by rw [hRZ,hRZ]; exact congrArg Z.vec (congrArg (fun t => t.2.2) ho))
      (by rw [hRZ,hRZ]; exact congrArg Z.vec (congrArg (fun t => t.2.1) ho))
    rw [Eleft k hk,n,smul_neg,neg_smul,neg_neg]
  have left_distinct (k : ℕ) (hk : k < w.length) :
      D k (f k hk).1 ≠ D k (f k hk).2.1 ∧ D k (f k hk).2.1 ≠ D k (f k hk).2.2 ∧
        D k (f k hk).2.2 ≠ D k (f k hk).1 := by
    obtain ⟨h₁,h₂,h₃⟩ := face_adj (L k).prime.1 (hf k hk)
    exact ⟨fun h => h₁.ne ((L k).injective h),fun h => h₂.ne ((L k).injective h),
      fun h => h₃.ne ((L k).injective h)⟩
  have right_distinct (k : ℕ) (hk : k < w.length) :
      D (k+1) (g k hk).1 ≠ D (k+1) (g k hk).2.1 ∧ D (k+1) (g k hk).2.1 ≠ D (k+1) (g k hk).2.2 ∧
        D (k+1) (g k hk).2.2 ≠ D (k+1) (g k hk).1 := by
    obtain ⟨h₁,h₂,h₃⟩ := face_adj (L (k+1)).prime.1 (hg k hk)
    exact ⟨fun h => h₁.ne ((L (k+1)).injective h),fun h => h₂.ne ((L (k+1)).injective h),
      fun h => h₃.ne ((L (k+1)).injective h)⟩
  have left_sum (k : ℕ) (hk : k < w.length) :
      P k = (R k).vec (f k hk).1+(R k).vec (f k hk).2.1+(R k).vec (f k hk).2.2 := by
    obtain ⟨h₁,h₂,h₃⟩ := left_distinct k hk
    simp [P,left_cut k hk,Finset.sum_insert,h₁,h₂,h₃.symm,hRZ,add_assoc]
  have right_sum (k : ℕ) (hk : k < w.length) :
      P k = (R (k+1)).vec (g k hk).1+(R (k+1)).vec (g k hk).2.1+(R (k+1)).vec (g k hk).2.2 := by
    obtain ⟨h₁,h₂,h₃⟩ := right_distinct k hk
    simp [P,right_cut k hk,Finset.sum_insert,h₁,h₂,h₃.symm,hRZ,add_assoc]
  refine ⟨P,E,fun _ _ => rfl,?_,?_⟩
  · intro k hk v
    let a := (f k hk).1
    let b := (f k hk).2.1
    let c := (f k hk).2.2
    let A := (R k).vec a
    let B := (R k).vec b
    let C' := (R k).vec c
    let n := idealFaceOutwardNormal (R k) (f k hk)
    obtain ⟨_,ha,hb,hc,hoff⟩ := ideal_face_outward_normal (L k).prime.1 (R k) (hR k) (hf k hk)
    have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    refine ⟨?_,?_,?_⟩
    · intro hv
      rw [left_cut k hk] at hv
      obtain ⟨hab,hbc,hca⟩ := face_adj (L k).prime.1 (hf k hk)
      have hAA := (R k).null a
      have hBB := (R k).null b
      have hCC := (R k).null c
      have hAB := (R k).equilateral _ _ hab
      have hBC := (R k).equilateral _ _ hbc
      have hCA := (R k).equilateral _ _ hca
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rw [Eleft k hk,left_sum k hk]
      rcases hv with rfl | rfl | rfl
      all_goals
        rw [← hRZ k]
        constructor
        · rw [mink_comm,mink_smul_right]
          first | rw [ha,mul_zero] | rw [hb,mul_zero] | rw [hc,mul_zero]
        · simp only [FixedSep.mink,Pi.add_apply] at hAA hBB hCC hAB hBC hCA ⊢
          linarith only [hAA,hBB,hCC,hAB,hBC,hCA]
    · intro hv
      obtain ⟨i,rfl⟩ := (labels k v).mp (Finset.mem_sdiff.mp hv).1
      have hOff : OffFace (f k hk) i := by
        by_contra! hh
        simp only [OffFace,not_and_or,not_not] at hh
        apply (Finset.mem_sdiff.mp hv).2
        suffices D k i ∈ C k ∩ C (k+1) from (Finset.mem_inter.mp this).2
        rw [left_cut k hk]
        rcases hh with rfl | rfl | rfl <;> simp
      rw [Eleft k hk,← hRZ k,mink_comm,mink_smul_right,mink_comm]
      exact mul_neg_of_pos_of_neg hr (hoff i hOff)
    · intro hv
      obtain ⟨i,rfl⟩ := (labels (k+1) v).mp (Finset.mem_sdiff.mp hv).1
      have hOff : OffFace (g k hk) i := by
        by_contra! hh
        simp only [OffFace,not_and_or,not_not] at hh
        apply (Finset.mem_sdiff.mp hv).2
        suffices D (k+1) i ∈ C k ∩ C (k+1) from (Finset.mem_inter.mp this).1
        rw [right_cut k hk]
        rcases hh with rfl | rfl | rfl <;> simp
      rw [Eright k hk,← hRZ (k+1),mink_comm,mink_smul_right,mink_comm]
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hr)
        ((ideal_face_outward_normal (L (k+1)).prime.1 (R (k+1)) (hR (k+1)) (hg k hk)).2.2.2.2 i hOff)
  · intro k hk hp4 hb4
    have hk' : k < w.length := by omega
    have hk2 : k+2 ≤ w.length := by omega
    have hneq : (w.getVert (k+2)).val ≠ (w.getVert k).val := fun he =>
      (by omega : k+2 ≠ k) (hw.getVert_injOn hk2 hk'.le (Subtype.ext he))
    have hF : D (k+1) '' (faceVerts (g k hk') : Set _) =
        Set.range (D (k+1)) ∩ Set.range (D k) := by
      ext v
      have hr := Finset.ext_iff.mp (right_cut k hk') v
      simpa [faceVerts,Set.image_insert_eq,Set.image_singleton,labels,and_comm,Finset.mem_inter] using hr.symm
    have hG : D (k+1) '' (faceVerts (f (k+1) hk) : Set _) =
        Set.range (D (k+1)) ∩ Set.range (D (k+2)) := by
      ext v
      have hl := Finset.ext_iff.mp (left_cut (k+1) hk) v
      simpa [faceVerts,Set.image_insert_eq,Set.image_singleton,labels,Finset.mem_inter] using hl.symm
    rw [right_sum k hk',left_sum (k+1) hk,Eright k hk',Eleft (k+1) hk]
    exact ideal_actual_routed_octahedron_frame hN T (w.getVert (k+1)).property
      (w.getVert k).property (w.getVert (k+2)).property
      (prime_block_adjacent_symm T (adj k hk')) (adj (k+1) hk) hneq hp4 hb4 (R (k+1)) (hR (k+1))
        (hg k hk') (hf (k+1) hk) hF hG

end IdealPrime.Nonprime
