import IdealPrime.NonprimeFourLink

/-! The oriented seven faces forced around a degree-four face. -/
namespace IdealPrime.Nonprime

open FixedSep

theorem degree_four_face_seven {N : Net} (hN : N.ClosedOriented) {a b c : Fin N.V}
    (hf : (a,b,c) ∈ N.faces)
    (ha : N.linkCycleB a = true) (hb : N.linkCycleB b = true) (hc : N.linkCycleB c = true)
    (da : N.deg a = 4) (db : N.deg b = 4) (dc : N.deg c = 4) :
    ∃ x y z : Fin N.V, [a,b,c,x,y,z].Nodup ∧
      (a,x) ∈ N.linkArcs b ∧ (b,y) ∈ N.linkArcs c ∧ (c,z) ∈ N.linkArcs a ∧
      (z,x) ∈ N.linkArcs a ∧ (x,y) ∈ N.linkArcs b ∧ (y,z) ∈ N.linkArcs c := by
  have rot {v i j : Fin N.V} (h : (i,j) ∈ N.linkArcs v) : (j,v) ∈ N.linkArcs i :=
    (mem_linkArcs_rotate hN).mp h
  have habc : (b,c) ∈ N.linkArcs a := (mem_linkArcs_iff hN).mpr (Or.inl hf)
  obtain ⟨hab,hbc,hca⟩ := dedges_of_mem_linkArcs habc
  have rev {i j : Fin N.V} (h : (i,j) ∈ N.dedges) : (j,i) ∈ N.dedges :=
    (closedOriented_parts hN).2.1 _ h
  obtain ⟨x,hbax⟩ := exists_linkArcs_of_dedge hN (rev hab)
  obtain ⟨y,hcby⟩ := exists_linkArcs_of_dedge hN (rev hbc)
  obtain ⟨z,hacz⟩ := exists_linkArcs_of_dedge hN (rev hca)
  obtain ⟨hazx,hnA⟩ := degree_four_link_close hN ha da (rot hbax) habc hacz
  obtain ⟨hbxy,hnB⟩ := degree_four_link_close hN hb db (rot hcby) (rot habc) hbax
  obtain ⟨hcyz,hnC⟩ := degree_four_link_close hN hc dc (rot hacz) (rot (rot habc)) hcby
  obtain ⟨nab,nbc,nca⟩ := ne_of_mem_linkArcs hN habc
  obtain ⟨_,nax,nxb⟩ := ne_of_mem_linkArcs hN hbax
  obtain ⟨_,nby,nyc⟩ := ne_of_mem_linkArcs hN hcby
  obtain ⟨_,ncz,nza⟩ := ne_of_mem_linkArcs hN hacz
  have hn₁ : x ≠ c ∧ x ≠ z := by
    have h := (List.nodup_cons.mp hnA).1
    simpa [not_or] using (show x ∉ [c,z] from fun hx => h (List.mem_cons_of_mem b hx))
  have hn₂ : y ≠ a ∧ y ≠ x := by
    have h := (List.nodup_cons.mp hnB).1
    simpa [not_or] using (show y ∉ [a,x] from fun hy => h (List.mem_cons_of_mem c hy))
  have hn₃ : z ≠ b ∧ z ≠ y := by
    have h := (List.nodup_cons.mp hnC).1
    simpa [not_or] using (show z ∉ [b,y] from fun hz => h (List.mem_cons_of_mem a hz))
  refine ⟨x,y,z,?_,hbax,hcby,hacz,hazx,hbxy,hcyz⟩
  simp [nab,nca.symm,nbc,nax,nxb.symm,nby,nyc.symm,ncz,nza.symm,
    hn₁.1.symm,hn₁.2,hn₂.1.symm,hn₂.2.symm,hn₃.1.symm,hn₃.2.symm]

end IdealPrime.Nonprime
