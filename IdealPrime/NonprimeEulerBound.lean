import FixedSep.EvenBound

/-! Euler's upper bound for closed oriented nets with connected single links. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Topo Net Module
open scoped Matrix

theorem euler_upper_bound {N : Net} (hN : N.ClosedOriented)
    (hL : ∀ v, N.linkCycleB v = true) (hC : N.connectedB = true) :
    N.V + N.faces.length ≤ N.edges.length + 2 := by
  classical
  have hle : LinearMap.range (bd2 N).mulVecLin ≤ LinearMap.ker (bd1 N).mulVecLin := by
    rintro _ ⟨X,rfl⟩
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,
      bd1_mul_bd2 hN,Matrix.zero_mulVec]
  have hEc : Fintype.card N.edges.toFinset = N.edges.length := by
    rw [Fintype.card_coe,List.toFinset_card_of_nodup (show N.edges.Nodup from List.nodup_dedup _)]
  have hFc : Fintype.card N.faces.toFinset = N.faces.length := by
    rw [Fintype.card_coe,List.toFinset_card_of_nodup (faces_nodup hN)]
  have r1 := LinearMap.finrank_range_add_finrank_ker (bd1 N).mulVecLin
  have r1T := LinearMap.finrank_range_add_finrank_ker (bd1 N)ᵀ.mulVecLin
  have r2 := LinearMap.finrank_range_add_finrank_ker (bd2 N).mulVecLin
  have hT : (bd1 N)ᵀ.rank = (bd1 N).rank := Matrix.rank_transpose _
  unfold Matrix.rank at hT
  rw [Module.finrank_fintype_fun_eq_card,hEc] at r1
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at r1T
  rw [Module.finrank_fintype_fun_eq_card,hFc] at r2
  have hdim := Submodule.finrank_mono hle
  have k1 := finrank_le_one_of_le_span (ker_bd1T_le hN hC)
  have k2 := finrank_le_one_of_le_span (ker_bd2_le hN hL hC)
  omega

end IdealPrime.Nonprime
