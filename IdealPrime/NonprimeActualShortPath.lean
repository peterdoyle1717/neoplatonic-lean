import IdealPrime.NonprimeActualLongPath
import IdealPrime.NonprimeTetPath
import IdealPrime.NonprimeShortPathLabels
import IdealPrime.NonprimePathInterval

/-! The five short separating rows apply to the actual prime-block paths. -/
namespace IdealPrime.Nonprime

open FixedSep FiniteRadius Matrix

private theorem image_univ_four {V : Type*} [DecidableEq V] (f : Fin 4 → V) :
    Finset.univ.image f = {f 0,f 1,f 2,f 3} := by
  ext v
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

private theorem sum_erase_four {V E : Type*} [DecidableEq V] [AddCommMonoid E]
    (Z : V → E) {C : Finset V} (hcard : C.card = 4) {d a b c : V}
    (h : C = {d,a,b,c}) :
    (∑ v ∈ C.erase d, Z v) = Z a + Z b + Z c := by
  let f : Fin 4 → V := ![d,a,b,c]
  have hf : Finset.univ.image f = C := by rw [image_univ_four,h]; rfl
  have hi : Function.Injective f := by
    have he : (Finset.univ.image f).card = (Finset.univ : Finset (Fin 4)).card := by
      rw [hf,hcard]
      simp
    simpa only [Finset.coe_univ,Set.injOn_univ] using Finset.card_image_iff.mp he
  have hda : d ≠ a := fun he => (by decide : (0 : Fin 4) ≠ 1) (hi he)
  have hdb : d ≠ b := fun he => (by decide : (0 : Fin 4) ≠ 2) (hi he)
  have hdc : d ≠ c := fun he => (by decide : (0 : Fin 4) ≠ 3) (hi he)
  have hab : a ≠ b := fun he => (by decide : (1 : Fin 4) ≠ 2) (hi he)
  have hac : a ≠ c := fun he => (by decide : (1 : Fin 4) ≠ 3) (hi he)
  have hbc : b ≠ c := fun he => (by decide : (2 : Fin 4) ≠ 3) (hi he)
  have he : C.erase d = {a,b,c} := by
    rw [h]
    ext v
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    grind
  rw [he]
  simp [Finset.sum_insert,hab,hac,hbc,add_assoc]

private theorem insert_erase_four {V : Type*} [DecidableEq V] {d a b c e : V}
    (ha : d ≠ a) (hb : d ≠ b) (hc : d ≠ c) :
    insert e (({d,a,b,c} : Finset V).erase d) = {a,b,c,e} := by
  ext v
  simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
  grind

private def shortHeight (r : Fin 5) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, (shortSeparator r i : ℝ) * x i
  map_add' x y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem shortHeight_at (r : Fin 5) (i : Fin 4) :
    shortHeight r (Pi.single i 1) = shortSeparator r i := by
  change (∑ j, (shortSeparator r j : ℝ) * (Pi.single i 1 : Fin 4 → ℝ) j) = _
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [hj]

private theorem short_scalar_terminal_sign (r : Fin 5) (s : Fin 7 → ℝ)
    (h0 : s 0 = shortSeparator r 0) (h1 : s 1 = shortSeparator r 1)
    (h2 : s 2 = shortSeparator r 2) (h3 : s 3 = shortSeparator r 3)
    (h4 : s 4 = s 1 + s 2 + s 3 - s 0)
    (h5 : r ≠ 0 → s 5 = s 2 + s 3 + s 4 - s 1)
    (h62 : r = 2 → s 6 = s 3 + s 4 + s 5 - s 2)
    (h63 : r = 3 → s 6 = s 2 + s 4 + s 5 - s 3)
    (h64 : r = 4 → s 6 = s 2 + s 3 + s 5 - s 4) (j : Fin 4) :
    s (shortLastLabels r j) ≤ 0 := by
  fin_cases r
  · change s 0 = ((1 : ℤ) : ℝ) at h0
    change s 1 = ((0 : ℤ) : ℝ) at h1
    change s 2 = ((0 : ℤ) : ℝ) at h2
    change s 3 = ((0 : ℤ) : ℝ) at h3
    norm_num at h0 h1 h2 h3
    have hs4 : s 4 = -1 := by linarith
    fin_cases j <;> norm_num [shortLastLabels,h1,h2,h3,hs4]
  · change s 0 = ((2 : ℤ) : ℝ) at h0
    change s 1 = ((1 : ℤ) : ℝ) at h1
    change s 2 = ((0 : ℤ) : ℝ) at h2
    change s 3 = ((0 : ℤ) : ℝ) at h3
    norm_num at h0 h1 h2 h3
    have hp5 := h5 (by decide)
    have hs4 : s 4 = -1 := by linarith
    have hs5 : s 5 = -2 := by linarith
    fin_cases j <;> norm_num [shortLastLabels,h2,h3,hs4,hs5]
  · change s 0 = ((3 : ℤ) : ℝ) at h0
    change s 1 = ((1 : ℤ) : ℝ) at h1
    change s 2 = ((1 : ℤ) : ℝ) at h2
    change s 3 = ((0 : ℤ) : ℝ) at h3
    norm_num at h0 h1 h2 h3
    have hp5 := h5 (by decide)
    have hp6 := h62 rfl
    have hs4 : s 4 = -1 := by linarith
    have hs5 : s 5 = -1 := by linarith
    have hs6 : s 6 = -3 := by linarith
    fin_cases j <;> norm_num [shortLastLabels,h3,hs4,hs5,hs6]
  · change s 0 = ((3 : ℤ) : ℝ) at h0
    change s 1 = ((1 : ℤ) : ℝ) at h1
    change s 2 = ((0 : ℤ) : ℝ) at h2
    change s 3 = ((1 : ℤ) : ℝ) at h3
    norm_num at h0 h1 h2 h3
    have hp5 := h5 (by decide)
    have hp6 := h63 rfl
    have hs4 : s 4 = -1 := by linarith
    have hs5 : s 5 = -1 := by linarith
    have hs6 : s 6 = -3 := by linarith
    fin_cases j <;> norm_num [shortLastLabels,h2,hs4,hs5,hs6]
  · change s 0 = ((1 : ℤ) : ℝ) at h0
    change s 1 = ((1 : ℤ) : ℝ) at h1
    change s 2 = ((0 : ℤ) : ℝ) at h2
    change s 3 = ((0 : ℤ) : ℝ) at h3
    norm_num at h0 h1 h2 h3
    have hp5 := h5 (by decide)
    have hp6 := h64 rfl
    have hs4 : s 4 = 0 := by linarith
    have hs5 : s 5 = -1 := by linarith
    have hs6 : s 6 = -1 := by linarith
    fin_cases j <;> norm_num [shortLastLabels,h2,h3,hs5,hs6]

set_option maxHeartbeats 1200000 in
theorem actual_short_tetrahedral_path_hulls_inter {N : Net} (T : PrimeCutTree N)
    {p q : {a // a ∈ primeLeafAddresses T}} (w : (primeBlockGraph T).Walk p q)
    (hw : w.IsPath) (hlow : 1 ≤ w.length) (hup : w.length ≤ 3) (Z : IdealRealization N)
    (ht : ∀ k ≤ w.length, (primeLeafAt T (w.getVert k).val (w.getVert k).property).net.V = 4)
    (hZ : ∀ k ≤ w.length,
      ∃ R : IdealRealization (primeLeafAt T (w.getVert k).val (w.getVert k).property).net,
        FixedSep.StrictlyConvex R ∧
        ∀ i, R.vec i = Z.vec ((primeLeafAt T (w.getVert k).val (w.getVert k).property).decode i)) :
    hull Z.vec (primePathCell T w 0) ∩ hull Z.vec (primePathCell T w w.length) =
      hull Z.vec (primePathCell T w 0 ∩ primePathCell T w w.length) := by
  classical
  let C := primePathCell T w
  obtain ⟨hcard,_,drop,born,hm,hback⟩ := actual_tetrahedral_path_moves T w hw Z.vec ht hZ
  have interval (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (_ : k ≤ w.length) (v : Fin N.V)
      (hi : v ∈ C i) (hk : v ∈ C k) : v ∈ C j := by
    simpa only [C,mem_primePathCell] using prime_block_path_vertex_interval T w hw v hij hjk
      ((mem_primePathCell T w i v).mp hi) ((mem_primePathCell T w k v).mp hk)
  obtain ⟨b,c,d,hstart,hab,hac,had,hbc,hbd,hcd,hcell1,hsecond,hthird,hprior⟩ :=
    short_path_labels C drop born hlow (hcard 0 (Nat.zero_le _))
      (fun k hk => (Finset.mem_sdiff.mp (hm k hk).1).1)
      (fun k hk => (Finset.mem_sdiff.mp (hm k hk).2.1).2)
      (fun k hk => (hm k hk).2.2.1) hback interval
  let first : Fin 4 → Fin N.V := ![drop 0,b,c,d]
  let label : Fin 7 → Fin N.V := ![drop 0,b,c,d,born 0,born 1,born 2]
  have hfirst : C 0 = Finset.univ.image first := by rw [image_univ_four,hstart]; rfl
  have first_inj : Function.Injective first := by
    have he : (Finset.univ.image first).card = (Finset.univ : Finset (Fin 4)).card := by
      rw [← hfirst,hcard 0 (Nat.zero_le _)]
      simp
    simpa only [Finset.coe_univ,Set.injOn_univ] using Finset.card_image_iff.mp he
  have hfirst_label (i : Fin 4) : label (Fin.castLE (by decide : 4 ≤ 7) i) = first i := by
    fin_cases i <;> rfl
  have hborn_label (i : Fin 7) (hi : 4 ≤ i.val) : label i = born (i.val-4) := by
    fin_cases i <;> first | rfl | (norm_num at hi)
  have C2 (h : 2 ≤ w.length) : C 2 = {c,d,born 0,born 1} := (hsecond h).2
  have C2d (h : 2 ≤ w.length) : C 2 = {d,c,born 0,born 1} := by
    rw [C2 h]
    ext v
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  have C2e (h : 2 ≤ w.length) : C 2 = {born 0,c,d,born 1} := by
    rw [C2 h]
    ext v
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  have three (h3 : 3 ≤ w.length) :
      C 3 = insert (born 2) ((C 2).erase (drop 2)) := (hm 2 (by omega)).2.2.1
  have birth_fresh (j : ℕ) (hj : j < w.length) : born j ∉ C 0 :=
    hprior j hj 0 (Nat.zero_le _)
  obtain ⟨r,hend,hstep1,hcase2,hcase3,hcase4,hindex⟩ :
      ∃ r : Fin 5, C w.length = Finset.univ.image (label ∘ shortLastLabels r) ∧
        (r ≠ 0 → 2 ≤ w.length) ∧
        (r = 2 → 3 ≤ w.length ∧ drop 2 = c) ∧
        (r = 3 → 3 ≤ w.length ∧ drop 2 = d) ∧
        (r = 4 → 3 ≤ w.length ∧ drop 2 = born 0) ∧
        (∀ j, (shortLastLabels r j).val < w.length+4) := by
    by_cases h1 : w.length = 1
    · refine ⟨0,?_,fun h => (h rfl).elim,fun e => ((by decide : (0 : Fin 5) ≠ 2) e).elim,fun e => ((by decide : (0 : Fin 5) ≠ 3) e).elim,fun e => ((by decide : (0 : Fin 5) ≠ 4) e).elim,?_⟩
      · rw [h1,image_univ_four]
        exact hcell1
      · rw [h1]
        decide
    by_cases h2 : w.length = 2
    · refine ⟨1,?_,fun _ => by omega,fun e => ((by decide : (1 : Fin 5) ≠ 2) e).elim,fun e => ((by decide : (1 : Fin 5) ≠ 3) e).elim,fun e => ((by decide : (1 : Fin 5) ≠ 4) e).elim,?_⟩
      · rw [h2,image_univ_four]
        exact (hsecond (by omega)).2
      · rw [h2]
        decide
    have h3 : w.length = 3 := by omega
    have h0c : born 0 ≠ c := fun he => birth_fresh 0 (by omega) (by rw [hstart,he]; simp)
    have h0d : born 0 ≠ d := fun he => birth_fresh 0 (by omega) (by rw [hstart,he]; simp)
    have h1c : born 1 ≠ c := fun he => birth_fresh 1 (by omega) (by rw [hstart,he]; simp)
    have h1d : born 1 ≠ d := fun he => birth_fresh 1 (by omega) (by rw [hstart,he]; simp)
    have h10 : born 1 ≠ born 0 := fun he => hprior 1 (by omega) 1 (by omega)
      (he.symm ▸ show born 0 ∈ C 1 by rw [hcell1]; simp)
    rcases hthird (by omega) with h | h | h
    · refine ⟨2,?_,fun _ => by omega,fun _ => ⟨by omega,h⟩,fun e => ((by decide : (2 : Fin 5) ≠ 3) e).elim,fun e => ((by decide : (2 : Fin 5) ≠ 4) e).elim,?_⟩
      · rw [h3,image_univ_four,three (by omega),C2 (by omega),h]
        change insert (born 2) (({c,d,born 0,born 1} : Finset (Fin N.V)).erase c) = {d,born 0,born 1,born 2}
        exact insert_erase_four hcd h0c.symm h1c.symm
      · rw [h3]
        decide
    · refine ⟨3,?_,fun _ => by omega,fun e => ((by decide : (3 : Fin 5) ≠ 2) e).elim,fun _ => ⟨by omega,h⟩,fun e => ((by decide : (3 : Fin 5) ≠ 4) e).elim,?_⟩
      · rw [h3,image_univ_four,three (by omega),C2d (by omega),h]
        exact insert_erase_four hcd.symm h0d.symm h1d.symm
      · rw [h3]
        decide
    · refine ⟨4,?_,fun _ => by omega,fun e => ((by decide : (4 : Fin 5) ≠ 2) e).elim,fun e => ((by decide : (4 : Fin 5) ≠ 3) e).elim,fun _ => ⟨by omega,h⟩,?_⟩
      · rw [h3,image_univ_four,three (by omega),C2e (by omega),h]
        exact insert_erase_four h0c h0d h10.symm
      · rw [h3]
        decide
  obtain ⟨R,_,hR⟩ := hZ 0 (Nat.zero_le _)
  let P (i : Fin 4) := Z.vec (first i)
  have hrange (i : Fin 4) :
      first i ∈ Set.range (primeLeafAt T (w.getVert 0).val (w.getVert 0).property).decode := by
    have hi : first i ∈ C 0 := by rw [hfirst]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simpa only [C,primePathCell,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using hi
  have hgram (i j : Fin 4) (hij : i ≠ j) : FixedSep.mink (P i) (P j) = -1 :=
    decoded_tetrahedron_frame_gram Z.vec R (primeLeafAt T _ _).prime (ht 0 (Nat.zero_le _))
      _ hR first first_inj hrange hij
  let L := (shortHeight r).comp (tetrahedronCoordinates P)
  let s (i : Fin 7) := L (Z.vec (label i))
  have hsfirst (i : Fin 4) : L (Z.vec (first i)) = shortSeparator r i := by
    change shortHeight r (tetrahedronCoordinates P (P i)) = _
    rw [tetrahedronCoordinates_on_frame P (fun i => Z.null (first i)) hgram,shortHeight_at]
  have hscalar (k : ℕ) (hk : k < w.length) {a b c : Fin N.V}
      (hcell : C k = {drop k,a,b,c}) :
      L (Z.vec (born k)) = L (Z.vec a) + L (Z.vec b) + L (Z.vec c) - L (Z.vec (drop k)) := by
    have href : Z.vec (born k) = (∑ v ∈ (C k).erase (drop k), Z.vec v) - Z.vec (drop k) :=
      (hm k hk).2.2.2
    rw [href,sum_erase_four Z.vec (hcard k hk.le) hcell]
    simp only [map_sub,map_add]
  have he0 : s 4 = s 1 + s 2 + s 3 - s 0 := hscalar 0 (by omega) hstart
  have he1 (hr : r ≠ 0) : s 5 = s 2 + s 3 + s 4 - s 1 := by
    have h := hstep1 hr
    have hd := (hsecond h).1
    have hc : C 1 = {drop 1,c,d,born 0} := hd.symm ▸ hcell1
    have hv := hscalar 1 (by omega) hc
    rw [hd] at hv
    exact hv
  have he2 (hr : r = 2) : s 6 = s 3 + s 4 + s 5 - s 2 := by
    obtain ⟨h,hd⟩ := hcase2 hr
    have hc : C 2 = {drop 2,d,born 0,born 1} := hd.symm ▸ C2 (by omega)
    have hv := hscalar 2 (by omega) hc
    rw [hd] at hv
    exact hv
  have he3 (hr : r = 3) : s 6 = s 2 + s 4 + s 5 - s 3 := by
    obtain ⟨h,hd⟩ := hcase3 hr
    have hc : C 2 = {drop 2,c,born 0,born 1} := hd.symm ▸ C2d (by omega)
    have hv := hscalar 2 (by omega) hc
    rw [hd] at hv
    exact hv
  have he4 (hr : r = 4) : s 6 = s 2 + s 3 + s 5 - s 4 := by
    obtain ⟨h,hd⟩ := hcase4 hr
    have hc : C 2 = {drop 2,c,d,born 1} := by rw [hd]; exact C2e (by omega)
    have hv := hscalar 2 (by omega) hc
    rw [hd] at hv
    exact hv
  have lastSign (v : Fin N.V) (hv : v ∈ C w.length) : L (Z.vec v) ≤ 0 := by
    rw [hend] at hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact short_scalar_terminal_sign r s (hsfirst 0) (hsfirst 1) (hsfirst 2) (hsfirst 3)
      he0 he1 he2 he3 he4 j
  have shared (i : Fin 4) :
      first i ∈ C w.length ↔ ∃ j : Fin 4, (shortLastLabels r j).val = i.val := by
    rw [hend]
    constructor
    · intro hi
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
      change label (shortLastLabels r j) = first i at hj
      have hlt : (shortLastLabels r j).val < 4 := by
        by_contra! ha
        have hh := hindex j
        rw [hborn_label _ ha] at hj
        apply birth_fresh ((shortLastLabels r j).val-4) (by omega)
        rw [hj,hfirst]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      let k : Fin 4 := ⟨(shortLastLabels r j).val,hlt⟩
      have hcast : Fin.castLE (by decide : 4 ≤ 7) k = shortLastLabels r j := Fin.ext rfl
      rw [← hcast,hfirst_label] at hj
      exact ⟨j,congrArg Fin.val (first_inj hj)⟩
    · rintro ⟨j,hj⟩
      refine Finset.mem_image.mpr ⟨j,Finset.mem_univ _,?_⟩
      change label (shortLastLabels r j) = first i
      rw [show shortLastLabels r j = Fin.castLE (by decide : 4 ≤ 7) i from Fin.ext hj,hfirst_label]
  refine klein_hulls_inter_of_homogeneous_separator Z.vec Z.future (C 0) (C w.length) L ?_ lastSign ?_
  · intro v hv
    rw [hfirst] at hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    rw [hsfirst]
    exact_mod_cast (short_first_signs r i).1
  · intro v hv
    rw [hfirst] at hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    rw [hsfirst,shared]
    exact (Int.cast_eq_zero (α := ℝ)).trans (short_first_signs r i).2

end IdealPrime.Nonprime
