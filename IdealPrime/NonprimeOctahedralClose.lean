import FixedSep.FlatMargins
import IdealPrime.NonprimeOctahedralSeven

/-! A prime six-net with a degree-four face has exactly the octahedron's faces. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.FlatMargins

private theorem four_cycle_contains_starts {N : Net} (hN : N.ClosedOriented)
    {v p q r s i j : Fin N.V} (hL : N.linkCycleB v = true)
    (hpq : (p,q) ∈ N.linkArcs v) (hqr : (q,r) ∈ N.linkArcs v)
    (hrs : (r,s) ∈ N.linkArcs v) (hsp : (s,p) ∈ N.linkArcs v) (hij : (i,j) ∈ N.linkArcs v) :
    i = p ∨ i = q ∨ i = r ∨ i = s := by
  have hm := start_mem_of_closed hN hL hpq (A := {p,q,r,s}) (by simp) (by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · rw [linkNext_eq_of_mem hN hpq]; simp
    · rw [linkNext_eq_of_mem hN hqr]; simp
    · rw [linkNext_eq_of_mem hN hrs]; simp
    · rw [linkNext_eq_of_mem hN hsp]; simp) hij
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hm

theorem prime_degree_four_face_octahedron {N : Net} (hP : N.IsPrimeSixNet) {a b c : Fin N.V}
    (hf : (a,b,c) ∈ N.faces) (da : N.deg a = 4) (db : N.deg b = 4) (dc : N.deg c = 4) :
    N.V = 6 ∧ N.faces.length = 8 ∧
      ∃ x y z : Fin N.V, [a,b,c,x,y,z].Nodup ∧
        (b,c) ∈ N.linkArcs a ∧ (a,x) ∈ N.linkArcs b ∧ (b,y) ∈ N.linkArcs c ∧
        (c,z) ∈ N.linkArcs a ∧ (z,x) ∈ N.linkArcs a ∧ (x,y) ∈ N.linkArcs b ∧
        (y,z) ∈ N.linkArcs c ∧ (z,y) ∈ N.linkArcs x := by
  obtain ⟨hN,hC,hL,_,hprime,_⟩ := isPrimeSixNet_parts hP
  obtain ⟨x,y,z,hn,hbax,hcby,hacz,hazx,hbxy,hcyz⟩ :=
    degree_four_face_seven hN hf (hL a) (hL b) (hL c) da db dc
  have rot {v i j : Fin N.V} (h : (i,j) ∈ N.linkArcs v) : (j,v) ∈ N.linkArcs i :=
    (mem_linkArcs_rotate hN).mp h
  have habc : (b,c) ∈ N.linkArcs a := (mem_linkArcs_iff hN).mpr (Or.inl hf)
  have hn' := hn
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn'
  have nxy : x ≠ y := by tauto
  have nyz : y ≠ z := by tauto
  have nxz : x ≠ z := by tauto
  have nbz : b ≠ z := by tauto
  have hxy := (adjB_of_dedge (dedges_of_mem_linkArcs hbxy).2.1).1
  have hyz := (adjB_of_dedge (dedges_of_mem_linkArcs hcyz).2.1).1
  have hxz := (adjB_of_dedge (dedges_of_mem_linkArcs hazx).2.1).2
  obtain ⟨⟨i,j,k⟩,hface,hx,hy,hz⟩ := exists_face_of_triangle hprime nxy nyz nxz hxy hyz hxz
  simp only [exists_corner_iff] at hx hy hz
  have hcycle : (y,z) ∈ N.linkArcs x ∨ (z,y) ∈ N.linkArcs x := by
    rw [mem_linkArcs_iff hN,mem_linkArcs_iff hN]
    rcases hx with he | he | he <;> rcases hy with he' | he' | he' <;>
      rcases hz with he'' | he'' | he''
    all_goals
      subst_vars
      first | exact False.elim (nxy rfl) | exact False.elim (nxz rfl) |
        exact False.elim (nyz rfl) | simp only [hface,true_or,or_true]
  have hxzy : (z,y) ∈ N.linkArcs x := by
    rcases hcycle with hbad | hgood
    · exact (nbz (linkArcs_start_unique hN (rot hbxy) hbad)).elim
    · exact hgood
  let S := [a,b,c,x,y,z].toFinset
  have hclosed (v w : Fin N.V) (hv : v ∈ S) (hvw : N.adjB v w = true) : w ∈ S := by
    obtain ⟨t,ht⟩ := exists_linkArcs_of_adjB hN hvw
    simp only [S,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with h | h | h | h | h | h <;> subst v
    · rcases four_cycle_contains_starts hN (hL a) (rot hbax) habc hacz hazx ht with
        h | h | h | h <;> simp [S,h]
    · rcases four_cycle_contains_starts hN (hL b) (rot hcby) (rot habc) hbax hbxy ht with
        h | h | h | h <;> simp [S,h]
    · rcases four_cycle_contains_starts hN (hL c) (rot hacz) (rot (rot habc)) hcby hcyz ht with
        h | h | h | h <;> simp [S,h]
    · rcases four_cycle_contains_starts hN (hL x) (rot (rot hbax)) (rot (rot hazx)) hxzy
        (rot hbxy) ht with h | h | h | h <;> simp [S,h]
    · rcases four_cycle_contains_starts hN (hL y) (rot (rot hcby)) (rot (rot hbxy))
        (rot (rot hxzy)) (rot hcyz) ht with h | h | h | h <;> simp [S,h]
    · rcases four_cycle_contains_starts hN (hL z) (rot (rot hacz)) (rot (rot hcyz))
        (rot hxzy) (rot hazx) ht with h | h | h | h <;> simp [S,h]
  have hu : S = Finset.univ := eq_univ_of_adj_closed hC ⟨a,by simp [S]⟩ hclosed
  have hcard : S.card = 6 := List.toFinset_card_of_nodup hn
  rw [hu,Finset.card_univ,Fintype.card_fin] at hcard
  have hF := length_faces hP
  exact ⟨hcard,by omega,x,y,z,hn,habc,hbax,hcby,hacz,hazx,hbxy,hcyz,hxzy⟩

end IdealPrime.Nonprime
