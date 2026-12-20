import IdealPrime.NonprimeTetrahedralMove
import IdealPrime.NonprimeDistinctSeams
import IdealPrime.NonprimePathBudget

/-! The finite tetrahedral move data along an actual simple prime-block path. -/
namespace IdealPrime.Nonprime

open FixedSep BigOperators

noncomputable def primePathCell {N : Net} (T : PrimeCutTree N)
    {p q : {a // a ∈ primeLeafAddresses T}} (w : (primeBlockGraph T).Walk p q)
    (k : ℕ) : Finset (Fin N.V) :=
  Finset.univ.image (primeLeafAt T (w.getVert k).val (w.getVert k).property).decode

theorem mem_primePathCell {N : Net} (T : PrimeCutTree N)
    {p q : {a // a ∈ primeLeafAddresses T}} (w : (primeBlockGraph T).Walk p q)
    (k : ℕ) (v : Fin N.V) :
    v ∈ primePathCell T w k ↔ primeLeafHasVertex T (w.getVert k).val v := by
  simpa only [primePathCell,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using
    prime_leaf_decode_range T (w.getVert k).val (w.getVert k).property v

theorem actual_tetrahedral_path_moves {N : Net} (T : PrimeCutTree N)
    {p q : {a // a ∈ primeLeafAddresses T}} (w : (primeBlockGraph T).Walk p q)
    (hw : w.IsPath) (Z : Fin N.V → Fin 4 → ℝ)
    (ht : ∀ k ≤ w.length, (primeLeafAt T (w.getVert k).val (w.getVert k).property).net.V = 4)
    (hZ : ∀ k ≤ w.length,
      ∃ R : IdealRealization (primeLeafAt T (w.getVert k).val (w.getVert k).property).net,
        FixedSep.StrictlyConvex R ∧
        ∀ i, R.vec i = Z ((primeLeafAt T (w.getVert k).val (w.getVert k).property).decode i)) :
    let C := primePathCell T w
    (∀ k ≤ w.length, (C k).card = 4) ∧
    (∀ v, ((Finset.range (w.length + 1)).filter (fun k => v ∈ C k)).card ≤ 4) ∧
    ∃ drop born : ℕ → Fin N.V,
      (∀ k < w.length, drop k ∈ C k \ C (k+1) ∧ born k ∈ C (k+1) \ C k ∧
        C (k+1) = insert (born k) ((C k).erase (drop k)) ∧
        Z (born k) = (∑ v ∈ (C k).erase (drop k), Z v) - Z (drop k)) ∧
      (∀ k, k + 1 < w.length → born k ≠ drop (k+1)) := by
  classical
  intro C
  have hcard (k : ℕ) (hk : k ≤ w.length) : (C k).card = 4 := by
    rw [show C k = primePathCell T w k from rfl,primePathCell,Finset.card_image_of_injective _
      (primeLeafAt T (w.getVert k).val (w.getVert k).property).injective]
    simp [ht k hk]
  have hbudget (v : Fin N.V) : ((Finset.range (w.length + 1)).filter
      (fun k => v ∈ C k)).card ≤ 4 := by
    simpa only [C,mem_primePathCell] using prime_block_path_vertex_budget T w hw v
  have hstep (k : ℕ) (hk : k < w.length) :
      ∃ d e, d ∈ C k \ C (k+1) ∧ e ∈ C (k+1) \ C k ∧
        (C k).erase d = C k ∩ C (k+1) ∧ (C (k+1)).erase e = C k ∩ C (k+1) ∧
        C (k+1) = insert e ((C k).erase d) ∧
        Z e = (∑ v ∈ (C k).erase d, Z v) - Z d := by
    obtain ⟨L,hL,hLZ⟩ := hZ k hk.le
    obtain ⟨R,hR,hRZ⟩ := hZ (k+1) (by omega)
    obtain ⟨d,hd,e,he,_,_,hleft,hright,hmove,href⟩ := exists_actual_tetrahedral_move T
      (w.getVert k).val (w.getVert (k+1)).val (w.getVert k).property (w.getVert (k+1)).property
      (w.adj_getVert_succ hk) (ht k hk.le) (ht (k+1) (by omega)) Z L R hL hR hLZ hRZ
    exact ⟨d,e,hd,he,hleft,hright,hmove,href⟩
  choose d e step using hstep
  let first := primeLeafAt T (w.getVert 0).val (w.getVert 0).property
  have hfirst : first.net.V = 4 := ht 0 (Nat.zero_le _)
  let fallback := first.decode ⟨0,by omega⟩
  let drop (k : ℕ) := if h : k < w.length then d k h else fallback
  let born (k : ℕ) := if h : k < w.length then e k h else fallback
  refine ⟨hcard,hbudget,drop,born,?_,?_⟩
  · intro k hk
    obtain ⟨hd,he,_,_,hm,hz⟩ := step k hk
    simpa only [drop,born,dif_pos hk] using And.intro hd (And.intro he (And.intro hm hz))
  · intro k hk hbe
    have hk' : k < w.length := by omega
    rw [show born k = e k hk' by simp [born,hk'],show drop (k+1) = d (k+1) hk by simp [drop,hk]] at hbe
    have hseam := (step k hk').2.2.2.1.symm.trans
      ((congrArg (C (k+1)).erase hbe).trans (step (k+1) hk).2.2.1)
    have hadj₁ := (w.adj_getVert_succ hk').symm
    have hadj₂ := w.adj_getVert_succ hk
    have hne : (w.getVert k).val ≠ (w.getVert (k+1+1)).val := by
      intro heq
      have eidx := hw.getVert_injOn hk'.le (show k+1+1 ≤ w.length by omega) (Subtype.ext heq)
      omega
    apply prime_block_distinct_seams T _ _ _ hadj₁ hadj₂ hne
    ext v
    have hseam' := (Finset.inter_comm (C (k+1)) (C k)).trans hseam
    have hmem := Finset.ext_iff.mp hseam' v
    simpa only [Finset.mem_inter,Set.mem_setOf_eq,C,mem_primePathCell] using hmem

end IdealPrime.Nonprime
