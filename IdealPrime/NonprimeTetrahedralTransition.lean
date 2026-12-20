import IdealPrime.NonprimeActualApex
import IdealPrime.Informal.Background

/-! The unique actual fourth lift across a regular tetrahedral seam. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FixedSep.Tests Matrix

theorem prime_four_vertices_adjacent {N : Net} (hN : N.IsPrimeSixNet) (hV : N.V = 4)
    {u v : Fin N.V} (hne : u ≠ v) : N.graph.Adj u v := by
  classical
  let darts := (N.dedges.filter fun e => e.1 == u).toFinset
  let targets := darts.image Prod.snd
  have hout {e} (he : e ∈ darts) : e ∈ N.dedges ∧ e.1 = u := by
    simpa only [darts,List.mem_toFinset,List.mem_filter,beq_iff_eq] using he
  have hinj : Set.InjOn (fun e : Fin N.V × Fin N.V => e.2) (darts : Set (Fin N.V × Fin N.V)) := by
    intro a ha b hb hab
    exact Prod.ext ((hout ha).2.trans (hout hb).2.symm) hab
  have hcard : targets.card = N.deg u := by
    change (darts.image Prod.snd).card = _
    rw [Finset.card_image_of_injOn hinj]
    dsimp [darts]
    rw [List.toFinset_card_of_nodup ((closedOriented_parts hN.1).1.filter _),length_out_eq_deg hN.1]
  have hsub : targets ⊆ Finset.univ.erase u := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_erase.mpr ⟨fun h => (fst_ne_snd_of_mem_dedges hN.1 (hout he).1)
      ((hout he).2.trans h.symm),Finset.mem_univ _⟩
  have hother : (Finset.univ.erase u).card = 3 := by simp [hV]
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [hother,hcard]
    exact (IdealPrime.Informal.nets_deg hN).1 u |>.1)
  obtain ⟨e,he,he₂⟩ := Finset.mem_image.mp (show v ∈ targets from
    heq.symm ▸ Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩)
  exact adj_of_dedge hN.1 (show (u,v) ∈ N.dedges from
    (show e = (u,v) from Prod.ext (hout he).2 he₂) ▸ (hout he).1)

private theorem regular_tet_det_sq (a b c d : Fin 4 → ℝ)
    (haa : FixedSep.mink a a = 0) (hbb : FixedSep.mink b b = 0)
    (hcc : FixedSep.mink c c = 0) (hdd : FixedSep.mink d d = 0)
    (hab : FixedSep.mink a b = -1) (hac : FixedSep.mink a c = -1) (hbc : FixedSep.mink b c = -1)
    (had : FixedSep.mink a d = -1) (hbd : FixedSep.mink b d = -1) (hcd : FixedSep.mink c d = -1) :
    det4 a b c d ^ 2 = 3 := by
  have h := gram_det a b c d a b c d
  rw [haa,hbb,hcc,hdd,hab,hac,hbc,had,hbd,hcd,
    (mink_comm b a).trans hab,(mink_comm c a).trans hac,(mink_comm c b).trans hbc,
    (mink_comm d a).trans had,(mink_comm d b).trans hbd,(mink_comm d c).trans hcd] at h
  conv at h =>
    rhs
    norm_num [det4_eq,Matrix.cons_val_two,Matrix.cons_val_three]
  simpa only [pow_two] using h

private theorem regular_tet_reflection (a b c d e : Fin 4 → ℝ)
    (haa : FixedSep.mink a a = 0) (hbb : FixedSep.mink b b = 0)
    (hcc : FixedSep.mink c c = 0) (hdd : FixedSep.mink d d = 0) (hee : FixedSep.mink e e = 0)
    (hab : FixedSep.mink a b = -1) (hac : FixedSep.mink a c = -1) (hbc : FixedSep.mink b c = -1)
    (had : FixedSep.mink a d = -1) (hbd : FixedSep.mink b d = -1) (hcd : FixedSep.mink c d = -1)
    (hae : FixedSep.mink a e = -1) (hbe : FixedSep.mink b e = -1) (hce : FixedSep.mink c e = -1)
    (hm : FixedSep.mink (FiniteRadius.faceNormal a b c) (FiniteRadius.faceNormal a b c) = 2)
    (hd : 0 < det4 a b c d) (he : det4 a b c e < 0) : e = reflectedApex a b c d := by
  have hD := regular_tet_det_sq a b c d haa hbb hcc hdd hab hac hbc had hbd hcd
  have hE := regular_tet_det_sq a b c e haa hbb hcc hee hab hac hbc hae hbe hce
  have hcancel : det4 a b c e + det4 a b c d = 0 := by
    have hprod : (det4 a b c e + det4 a b c d) * (det4 a b c e - det4 a b c d) = 0 := by
      nlinarith only [hD,hE]
    exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr (ne_of_lt (he.trans hd)))
  let m := FiniteRadius.faceNormal a b c
  let w := e+d-a-b-c
  have hba := (mink_comm b a).trans hab
  have hca := (mink_comm c a).trans hac
  have hcb := (mink_comm c b).trans hbc
  have haw : FixedSep.mink a w = 0 := by
    simp only [w,FixedSep.mink,Pi.add_apply,Pi.sub_apply] at haa hab hac had hae ⊢
    linear_combination hae + had - haa - hab - hac
  have hbw : FixedSep.mink b w = 0 := by
    simp only [w,FixedSep.mink,Pi.add_apply,Pi.sub_apply] at hba hbb hbc hbd hbe ⊢
    linear_combination hbe + hbd - hba - hbb - hbc
  have hcw : FixedSep.mink c w = 0 := by
    simp only [w,FixedSep.mink,Pi.add_apply,Pi.sub_apply] at hca hcb hcc hcd hce ⊢
    linear_combination hce + hcd - hca - hcb - hcc
  have hmw : FixedSep.mink m w = 0 := by
    have hma : FixedSep.mink m a = 0 := by
      rw [show FixedSep.mink m a = det4 a b c a from FiniteRadius.mink_faceNormal _ _ _ _]
      exact Matrix.det_zero_of_row_eq (i := (3 : Fin 4)) (j := 0) (by decide) rfl
    have hmb : FixedSep.mink m b = 0 := by
      rw [show FixedSep.mink m b = det4 a b c b from FiniteRadius.mink_faceNormal _ _ _ _]
      exact Matrix.det_zero_of_row_eq (i := (3 : Fin 4)) (j := 1) (by decide) rfl
    have hmc : FixedSep.mink m c = 0 := by
      rw [show FixedSep.mink m c = det4 a b c c from FiniteRadius.mink_faceNormal _ _ _ _]
      exact Matrix.det_zero_of_row_eq (i := (3 : Fin 4)) (j := 2) (by decide) rfl
    rw [← show FixedSep.mink m e = det4 a b c e from FiniteRadius.mink_faceNormal _ _ _ _,
      ← show FixedSep.mink m d = det4 a b c d from FiniteRadius.mink_faceNormal _ _ _ _] at hcancel
    simp only [w,FixedSep.mink,Pi.add_apply,Pi.sub_apply] at hma hmb hmc hcancel ⊢
    linear_combination hcancel - hma - hmb - hmc
  let M := Matrix.of ![a,b,c,m]
  let y : Fin 4 → ℝ := ![w 0,w 1,w 2,-w 3]
  have hdet : M.det = 2 := (FiniteRadius.mink_faceNormal a b c m).symm.trans hm
  have hunit : IsUnit M.det := by rw [hdet]; norm_num
  have hMy : M *ᵥ y = 0 := by
    ext i
    fin_cases i
    · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,M,y,FixedSep.mink,sub_eq_add_neg] using haw
    · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,M,y,FixedSep.mink,sub_eq_add_neg] using hbw
    · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,M,y,FixedSep.mink,sub_eq_add_neg] using hcw
    · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,M,y,FixedSep.mink,sub_eq_add_neg] using hmw
  have hy : y = 0 := calc
    y = M⁻¹ *ᵥ (M *ᵥ y) := by rw [mulVec_mulVec,nonsing_inv_mul _ hunit,one_mulVec]
    _ = 0 := by simp [hMy]
  ext i
  have hi := congrFun hy i
  fin_cases i <;> simp [y,w,reflectedApex] at hi ⊢ <;> linarith

theorem actual_tetrahedral_seam_reflects {N M : Net}
    (hN : N.IsPrimeSixNet) (hM : M.IsPrimeSixNet) (hNV : N.V = 4) (hMV : M.V = 4)
    (L : IdealRealization N) (R : IdealRealization M)
    (hL : FixedSep.StrictlyConvex L) (hR : FixedSep.StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} {g : Fin M.V × Fin M.V × Fin M.V}
    (hf : f ∈ N.faces) (hg : g ∈ M.faces)
    (hA : R.vec g.1 = L.vec f.1) (hB : R.vec g.2.2 = L.vec f.2.1)
    (hC : R.vec g.2.1 = L.vec f.2.2)
    {d : Fin N.V} {e : Fin M.V} (hd : OffFace f d) (he : OffFace g e) :
    R.vec e = reflectedApex (L.vec f.1) (L.vec f.2.1) (L.vec f.2.2) (L.vec d) := by
  obtain ⟨hab,hbc,hca⟩ := face_adj hN.1 hf
  obtain ⟨hm,_,_,_⟩ := ideal_face_normal_data hN.1 L hL hf
  have hE : det4 (L.vec f.1) (L.vec f.2.1) (L.vec f.2.2) (R.vec e) < 0 := by
    have hs := hR g hg e he
    unfold faceDet at hs
    rw [hA,hB,hC] at hs
    have hswap : det4 (L.vec f.1) (L.vec f.2.2) (L.vec f.2.1) (R.vec e) =
        -det4 (L.vec f.1) (L.vec f.2.1) (L.vec f.2.2) (R.vec e) := by
      simp only [det4_eq]
      ring
    rwa [hswap,neg_pos] at hs
  have hae := R.equilateral _ _ (prime_four_vertices_adjacent hM hMV he.1.symm)
  have hbe := R.equilateral _ _ (prime_four_vertices_adjacent hM hMV he.2.2.symm)
  have hce := R.equilateral _ _ (prime_four_vertices_adjacent hM hMV he.2.1.symm)
  rw [hA] at hae
  rw [hB] at hbe
  rw [hC] at hce
  exact regular_tet_reflection _ _ _ _ _ (L.null _) (L.null _) (L.null _) (L.null _) (R.null _)
    (L.equilateral _ _ hab) (L.equilateral _ _ hca.symm) (L.equilateral _ _ hbc)
    (L.equilateral _ _ (prime_four_vertices_adjacent hN hNV hd.1.symm))
    (L.equilateral _ _ (prime_four_vertices_adjacent hN hNV hd.2.1.symm))
    (L.equilateral _ _ (prime_four_vertices_adjacent hN hNV hd.2.2.symm))
    hae hbe hce hm (hL f hf d hd) hE

end IdealPrime.Nonprime
