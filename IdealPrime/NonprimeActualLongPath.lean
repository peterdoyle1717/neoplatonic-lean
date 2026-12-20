import IdealPrime.NonprimePathMoves
import IdealPrime.NonprimeTetCoordinates
import IdealPrime.NonprimeHelixPrefix
import IdealPrime.NonprimeHomogeneousSeparator
import IdealPrime.NonprimeLongPath

/-! Actual tetrahedral paths of at least four moves have disjoint closed endpoint cells. -/
namespace IdealPrime.Nonprime

open FixedSep FiniteRadius

theorem decoded_tetrahedron_frame_gram {N M : Net} (Z : Fin N.V → Fin 4 → ℝ)
    (R : IdealRealization M) (hM : M.IsPrimeSixNet) (h4 : M.V = 4)
    (D : Fin M.V → Fin N.V) (hZ : ∀ i, R.vec i = Z (D i))
    (a : Fin 4 → Fin N.V) (ha : Function.Injective a) (hmem : ∀ i, a i ∈ Set.range D)
    {i j : Fin 4} (hne : i ≠ j) : FixedSep.mink (Z (a i)) (Z (a j)) = -1 := by
  obtain ⟨u,hu⟩ := hmem i
  obtain ⟨v,hv⟩ := hmem j
  have huv : u ≠ v := fun he => hne (ha (hu.symm.trans ((congrArg D he).trans hv)))
  rw [← hu,← hv,← hZ,← hZ]
  exact R.equilateral _ _ (prime_four_vertices_adjacent hM h4 huv)

theorem actual_long_tetrahedral_path_hulls_disjoint {N : Net} (T : PrimeCutTree N)
    {p q : {a // a ∈ primeLeafAddresses T}} (w : (primeBlockGraph T).Walk p q)
    (hw : w.IsPath) (hlen : 4 ≤ w.length) (Z : IdealRealization N)
    (ht : ∀ k ≤ w.length, (primeLeafAt T (w.getVert k).val (w.getVert k).property).net.V = 4)
    (hZ : ∀ k ≤ w.length,
      ∃ R : IdealRealization (primeLeafAt T (w.getVert k).val (w.getVert k).property).net,
        FixedSep.StrictlyConvex R ∧
        ∀ i, R.vec i = Z.vec ((primeLeafAt T (w.getVert k).val (w.getVert k).property).decode i)) :
    hull Z.vec (primePathCell T w 0) ∩ hull Z.vec (primePathCell T w w.length) = ∅ := by
  classical
  let C := primePathCell T w
  obtain ⟨hcard,hbudget,d,b,hm,_⟩ := actual_tetrahedral_path_moves T w hw Z.vec ht hZ
  have move (k : ℕ) (hk : k < w.length) : C (k+1) = insert (b k) ((C k).erase (d k)) :=
    (hm k hk).2.2.1
  have fresh (k : ℕ) (hk : k < w.length) : b k ∉ C k :=
    (Finset.mem_sdiff.mp (hm k hk).2.1).2
  let label (i : ℕ) := if i < 4 then d i else b (i-4)
  obtain ⟨hdrop,hborn,hwin⟩ :
      (∀ k < w.length, label k = d k) ∧ (∀ k, label (k+4) = b k) ∧
        (∀ k ≤ w.length, C k = {label k,label (k+1),label (k+2),label (k+3)}) :=
    helical_order C d b hlen hcard move fresh hbudget
  let a (k : ℕ) (i : Fin 4) := label (k+i.val)
  have himage (k : ℕ) (hk : k ≤ w.length) : C k = Finset.univ.image (a k) := by
    rw [hwin k hk]
    ext v
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0,by simp [a]⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [a]
  have hinj (k : ℕ) (hk : k ≤ w.length) : Function.Injective (a k) := by
    have he : (Finset.univ.image (a k)).card = (Finset.univ : Finset (Fin 4)).card := by
      rw [← himage k hk,hcard k hk]
      simp
    simpa only [Finset.coe_univ,Set.injOn_univ] using Finset.card_image_iff.mp he
  obtain ⟨R,_,hR⟩ := hZ 0 (Nat.zero_le _)
  let P (i : Fin 4) := Z.vec (a 0 i)
  have hrange (i : Fin 4) :
      a 0 i ∈ Set.range (primeLeafAt T (w.getVert 0).val (w.getVert 0).property).decode := by
    have hi : a 0 i ∈ C 0 := by rw [himage 0 (Nat.zero_le _)]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simpa only [C,primePathCell,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using hi
  have hgram (i j : Fin 4) (hij : i ≠ j) : FixedSep.mink (P i) (P j) = -1 :=
    decoded_tetrahedron_frame_gram Z.vec R (primeLeafAt T _ _).prime (ht 0 (Nat.zero_le _))
      _ hR (a 0) (hinj 0 (Nat.zero_le _)) hrange hij
  let L := helicalForm.comp (tetrahedronCoordinates P)
  let h (k : ℕ) := L (Z.vec (label k))
  have hbase (i : Fin 4) : h i.val = (![8,4,2,1] : Fin 4 → ℝ) i := by
    have hb := tetrahedronCoordinates_on_frame P (fun i => Z.null (a 0 i)) hgram i
    simpa only [h,L,LinearMap.comp_apply,P,a,Nat.zero_add] using
      (congrArg helicalForm hb).trans (helix_form_initial i)
  have hstep (k : ℕ) (hk : k < w.length) :
      h (k+4) = -h k + h (k+1) + h (k+2) + h (k+3) := by
    have hne (i j : Fin 4) (hij : i ≠ j) : label (k+i.val) ≠ label (k+j.val) :=
      fun he => hij (hinj k hk.le he)
    have h01 : label k ≠ label (k+1) := hne 0 1 (by decide)
    have h02 : label k ≠ label (k+2) := hne 0 2 (by decide)
    have h03 : label k ≠ label (k+3) := hne 0 3 (by decide)
    have h12 : label (k+1) ≠ label (k+2) := hne 1 2 (by decide)
    have h13 : label (k+1) ≠ label (k+3) := hne 1 3 (by decide)
    have h23 : label (k+2) ≠ label (k+3) := hne 2 3 (by decide)
    have herase : (C k).erase (label k) = {label (k+1),label (k+2),label (k+3)} := by
      rw [hwin k hk.le]
      ext v
      simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      grind
    have hsum : (∑ v ∈ (C k).erase (label k), Z.vec v) =
        Z.vec (label (k+1)) + Z.vec (label (k+2)) + Z.vec (label (k+3)) := by
      rw [herase]
      simp [Finset.sum_insert,h12,h13,h23,add_assoc]
    have href := (hm k hk).2.2.2
    rw [← hdrop k hk,← hborn k,hsum] at href
    dsimp only [h]
    rw [href,map_sub]
    simp only [map_add]
    abel
  have positive_start (v : Fin N.V) (hv : v ∈ C 0) : 0 < L (Z.vec v) := by
    rw [himage 0 (Nat.zero_le _)] at hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    have hi : 0 < h i.val := by
      rw [hbase i]
      fin_cases i <;> norm_num
    simpa only [h,a,Nat.zero_add] using hi
  have negative_end (v : Fin N.V) (hv : v ∈ C w.length) : L (Z.vec v) < 0 := by
    rw [himage _ le_rfl] at hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    change h (w.length+i.val) < 0
    exact helix_scalar_tail_bounded h (hbase 0) (hbase 1) (hbase 2) (hbase 3) hstep
      (by omega) (by omega)
  have hnone : C 0 ∩ C w.length = ∅ := by
    ext v
    simp only [Finset.mem_inter,Finset.notMem_empty,iff_false]
    exact fun ⟨hv,hw⟩ => (not_lt_of_ge (positive_start v hv).le) (negative_end v hw)
  change hull Z.vec (C 0) ∩ hull Z.vec (C w.length) = ∅
  rw [klein_hulls_inter_of_homogeneous_separator Z.vec Z.future _ _ L
    (fun v hv => (positive_start v hv).le) (fun v hv => (negative_end v hv).le)
    (fun v hv => ⟨fun he => ((positive_start v hv).ne' he).elim,
      fun hw => ((not_lt_of_ge (positive_start v hv).le) (negative_end v hw)).elim⟩),
    hnone]
  simp [hull]

end IdealPrime.Nonprime
