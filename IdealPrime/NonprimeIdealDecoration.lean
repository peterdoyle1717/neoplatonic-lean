import IdealPrime.NonprimeCompatiblePlacement
import FixedSep.EvenBound

/-! The compatible prime-leaf decoration induces the original ideal realization. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Topo FixedSep.Nondeg

private theorem original_corner_preimage {M N : Net} (D : Fin M.V → Fin N.V)
    {g : Fin M.V × Fin M.V × Fin M.V} {v : Fin N.V} (hv : IsCornerOf v (mapFace D g)) :
    ∃ u, D u = v ∧ IsCornerOf u g := by
  rcases hv with h | h | h
  · exact ⟨g.1,h,Or.inl rfl⟩
  · exact ⟨g.2.1,h,Or.inr (Or.inl rfl)⟩
  · exact ⟨g.2.2,h,Or.inr (Or.inr rfl)⟩

private theorem adjacent_face_corners {N : Net} (hN : N.ClosedOriented)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    {u v : Fin N.V} (hu : IsCornerOf u f) (hv : IsCornerOf v f) (hne : u ≠ v) :
    N.graph.Adj u v := by
  obtain ⟨hab,hbc,hca⟩ := face_adj hN hf
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact (hne rfl).elim
  · exact hab
  · exact hca.symm
  · exact hab.symm
  · exact (hne rfl).elim
  · exact hbc
  · exact hca
  · exact hbc.symm
  · exact (hne rfl).elim

theorem exists_ideal_realization_with_prime_leaves {N : Net} (hN : N.ClosedOriented)
    (T : PrimeCutTree N) :
    ∃ R : IdealRealization N, ∀ (p : List Bool) (hp : p ∈ primeLeafAddresses T),
      ∃ S : IdealRealization (primeLeafAt T p hp).net, FixedSep.StrictlyConvex S ∧
        ∀ v, S.vec v = R.vec ((primeLeafAt T p hp).decode v) := by
  obtain ⟨Z,hZ⟩ := exists_compatible_prime_leaf_placements T
  have locate (f : Fin N.V × Fin N.V × Fin N.V) (hf : f ∈ N.faces) :
      ∃ p, ∃ hp : p ∈ primeLeafAddresses T, ∃ g ∈ (primeLeafAt T p hp).net.faces,
        mapFace (primeLeafAt T p hp).decode g = f := by
    obtain ⟨p,hp,_⟩ := exists_unique_face_route T f hf
    let haddr := face_route_is_prime_leaf T hp
    exact ⟨p,haddr,prime_leaf_decode_face T p haddr f hp⟩
  have hvertex (v : Fin N.V) : FixedSep.mink (Z v) (Z v) = 0 ∧ 0 < Z v 3 := by
    obtain ⟨f,hf,hv⟩ := exists_face_of_closedOriented hN v
    obtain ⟨p,hp,g,_,hfg⟩ := locate f hf
    have hv' : IsCornerOf v f := by simpa [IsCornerOf,eq_comm] using hv
    obtain ⟨u,hu,_⟩ := original_corner_preimage (primeLeafAt T p hp).decode (hfg.symm ▸ hv')
    obtain ⟨S,_,hS⟩ := hZ p hp
    rw [← hu,← hS u]
    exact ⟨S.null u,S.future u⟩
  have hedge (u v : Fin N.V) (huv : N.graph.Adj u v) : FixedSep.mink (Z u) (Z v) = -1 := by
    obtain ⟨hne,hadj⟩ := (graph_adj_iff_adjB N u v).mp huv
    obtain ⟨f,hf,hu,hv⟩ := exists_face_corner_of_adjB hadj
    obtain ⟨p,hp,g,hg,hfg⟩ := locate f hf
    let D := (primeLeafAt T p hp).decode
    obtain ⟨i,hi,hi'⟩ := original_corner_preimage D (hfg.symm ▸ hu)
    obtain ⟨j,hj,hj'⟩ := original_corner_preimage D (hfg.symm ▸ hv)
    obtain ⟨S,_,hS⟩ := hZ p hp
    have hij : i ≠ j := fun h => hne (hi.symm.trans ((congrArg D h).trans hj))
    rw [← hi,← hj,← hS i,← hS j]
    exact S.equilateral i j (adjacent_face_corners (primeLeafAt T p hp).prime.1 hg hi' hj' hij)
  exact ⟨⟨Z,fun v => (hvertex v).1,fun v => (hvertex v).2,hedge⟩,hZ⟩

theorem ideal_six_net_exists (N : Net) (hN : N.IsSixNet) : Nonempty (IdealRealization N) := by
  obtain ⟨T⟩ := exists_prime_cut_tree N hN
  obtain ⟨R,_⟩ := exists_ideal_realization_with_prime_leaves hN.1 T
  exact ⟨R⟩

end IdealPrime.Nonprime
