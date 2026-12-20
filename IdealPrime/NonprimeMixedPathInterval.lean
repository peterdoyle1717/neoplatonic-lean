import IdealPrime.NonprimeNonTetrahedralPath

/-! The core interval and length of both tetrahedral ends of a simple cut route. -/
namespace IdealPrime.Nonprime

set_option maxHeartbeats 950000 in
theorem prime_block_mixed_path_core_interval {N : Net} (hN : N.IsSixNet)
    (T : PrimeCutTree N) {p q : {a // a ∈ primeLeafAddresses T}}
    (w : (primeBlockGraph T).Walk p q) (hw : w.IsPath)
    (hcore : ∃ k ≤ w.length, 4 < (primeLeafAt T (w.getVert k).val (w.getVert k).property).net.V) :
    ∃ i j : ℕ, i ≤ j ∧ j ≤ w.length ∧ i ≤ 2 ∧ w.length ≤ j+2 ∧
      (∀ k ≤ w.length, 4 < (primeLeafAt T (w.getVert k).val (w.getVert k).property).net.V ↔ i ≤ k ∧ k ≤ j) := by
  classical
  let L (k : ℕ) := primeLeafAt T (w.getVert k).val (w.getVert k).property
  let P (k : ℕ) := 4 < (L k).net.V
  change ∃ k ≤ w.length, P k at hcore
  let i := Nat.find hcore
  let j := Nat.findGreatest P w.length
  have hil : i ≤ w.length := (Nat.find_spec hcore).1
  have hi : P i := (Nat.find_spec hcore).2
  have hjl : j ≤ w.length := Nat.findGreatest_le _
  have hj : P j := Nat.findGreatest_spec (P := P) hil hi
  have hij : i ≤ j := Nat.le_findGreatest (P := P) hil hi
  have below (k : ℕ) (hk : k < i) : (L k).net.V = 4 := by
    have hn : ¬ (k ≤ w.length ∧ P k) := Nat.find_min hcore hk
    have hl := FixedSep.Topo.four_le_V (L k).prime.1
    dsimp only [P] at hn
    omega
  have above (k : ℕ) (hk : j < k) (hl : k ≤ w.length) : (L k).net.V = 4 := by
    have hm : P k → k ≤ j := fun h => Nat.le_findGreatest (P := P) hl h
    have ht := FixedSep.Topo.four_le_V (L k).prime.1
    dsimp only [P] at hm
    omega
  have diff {a b : ℕ} (ha : a ≤ w.length) (hb : b ≤ w.length) (hne : a ≠ b) :
      (w.getVert a).val ≠ (w.getVert b).val := fun he =>
    hne (hw.getVert_injOn ha hb (Subtype.ext he))
  have adj (k : ℕ) (hk : k < w.length) :
      primeBlockAdjacent T (w.getVert k).val (w.getVert (k+1)).val := w.adj_getVert_succ hk
  have step {a b c : ℕ}
      (hab : primeBlockAdjacent T (w.getVert a).val (w.getVert b).val)
      (hbc : primeBlockAdjacent T (w.getVert b).val (w.getVert c).val)
      (hac : (w.getVert a).val ≠ (w.getVert c).val) (ha : P a) (hb : (L b).net.V = 4) :=
    mixed_prime_branch_depth_and_width hN T (w.getVert a).val (w.getVert b).val (w.getVert c).val
      (w.getVert a).property (w.getVert b).property (w.getVert c).property hab hbc hac ha hb
  have int (k : ℕ) (hik : i ≤ k) (hkj : k ≤ j) : P k := by
    by_contra h
    have hex : ∃ t, i ≤ t ∧ t ≤ k ∧ ¬P t := ⟨k,hik,le_rfl,h⟩
    let t := Nat.find hex
    have hit : i ≤ t := (Nat.find_spec hex).1
    have htk : t ≤ k := (Nat.find_spec hex).2.1
    have ht : ¬P t := (Nat.find_spec hex).2.2
    have hti : i < t := by
      by_contra! hn
      apply ht
      rw [le_antisymm hn hit]
      exact hi
    have htj : t < j := by
      by_contra! hn
      apply ht
      rw [le_antisymm (htk.trans hkj) hn]
      exact hj
    let s := t-1
    have hst : s+1 = t := by dsimp [s]; omega
    have hs : P s := by
      by_contra hn
      exact Nat.find_min hex (show s < t by omega) ⟨by omega,by omega,hn⟩
    have ht4 : (L t).net.V = 4 := by
      have hm := FixedSep.Topo.four_le_V (L t).prime.1
      change ¬4 < (L t).net.V at ht
      omega
    have hab : primeBlockAdjacent T (w.getVert s).val (w.getVert t).val :=
      hst ▸ adj s (by omega)
    have hstep := step hab (adj t (by omega)) (diff (a := s) (b := t+1) (by omega) (by omega) (by omega)) hs ht4
    have hlast : j = t+1 := by
      by_contra hn
      have hlt : t+2 ≤ w.length := by omega
      exact hstep.2.1 (w.getVert (t+2)).val
        (diff (a := t+2) (b := s) hlt (by omega) (by omega))
        (diff (a := t+2) (b := t) hlt (by omega) (by omega))
        (diff (a := t+2) (b := t+1) hlt (by omega) (by omega)) (adj (t+1) (by omega))
    have he : (L j).net.V = 4 := hlast ▸ hstep.1
    exact (ne_of_gt hj) he
  have hleft : i ≤ 2 := by
    by_contra! h
    let a := i-1
    let b := i-2
    let c := i-3
    have ha : a+1 = i := by dsimp [a]; omega
    have hb : b+1 = a := by dsimp [a,b]; omega
    have hc : c+1 = b := by dsimp [b,c]; omega
    have hia : primeBlockAdjacent T (w.getVert i).val (w.getVert a).val :=
      prime_block_adjacent_symm T (ha ▸ adj a (by omega))
    have hab : primeBlockAdjacent T (w.getVert a).val (w.getVert b).val :=
      prime_block_adjacent_symm T (hb ▸ adj b (by omega))
    have hbc : primeBlockAdjacent T (w.getVert b).val (w.getVert c).val :=
      prime_block_adjacent_symm T (hc ▸ adj c (by omega))
    have hstep := step hia hab (diff (a := i) (b := b) hil (by omega) (by omega)) hi
      (below a (by omega))
    exact hstep.2.1 (w.getVert c).val
      (diff (a := c) (b := i) (by omega) hil (by omega))
      (diff (a := c) (b := a) (by omega) (by omega) (by omega))
      (diff (a := c) (b := b) (by omega) (by omega) (by omega)) hbc
  have hright : w.length ≤ j+2 := by
    by_contra! h
    have hstep := step (adj j (by omega)) (adj (j+1) (by omega))
      (diff (a := j) (b := j+2) hjl (by omega) (by omega)) hj (above (j+1) (by omega) (by omega))
    exact hstep.2.1 (w.getVert (j+3)).val
      (diff (a := j+3) (b := j) (by omega) hjl (by omega))
      (diff (a := j+3) (b := j+1) (by omega) (by omega) (by omega))
      (diff (a := j+3) (b := j+2) (by omega) (by omega) (by omega)) (adj (j+2) (by omega))
  refine ⟨i,j,hij,hjl,hleft,hright,fun k hk => ?_⟩
  change P k ↔ _
  refine ⟨fun h => ⟨?_,?_⟩,fun ⟨ha,hb⟩ => int k ha hb⟩
  · by_contra! hki
    exact (ne_of_gt h) (below k hki)
  · by_contra! hjk
    exact (ne_of_gt h) (above k hjk hk)

end IdealPrime.Nonprime
