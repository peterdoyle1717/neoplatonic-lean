import IdealPrime.NonprimeOrientedCut

/-! A finite record of triangle cuts ending in prime six-nets. -/
namespace IdealPrime.Nonprime

open FixedSep.Topo

inductive PrimeCutTree : Net → Type
  | leaf {N : Net} (hN : N.IsPrimeSixNet) : PrimeCutTree N
  | split {N : Net} (hN : N.IsSixNet) (a b c : Fin N.V)
      (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
      (X : Finset (Fin N.V × Fin N.V × Fin N.V)) (hX : X ⊆ N.faces.toFinset)
      (hB : faceBdry N X = triangleBoundary N a b c)
      (cap₁ cap₂ : Fin N.V × Fin N.V × Fin N.V)
      (hcap₁ : cap₁ = (a,b,c) ∨ cap₁ = (a,c,b))
      (hcap₂ : cap₂ = (cap₁.1,cap₁.2.2,cap₁.2.1))
      (hsmall₁ : (reindexFaces (cap₁ :: N.faces.filter (· ∈ X))).V < N.V)
      (hsmall₂ : (reindexFaces (cap₂ :: N.faces.filter (· ∈ (N.faces.toFinset \ X)))).V < N.V)
      (left : PrimeCutTree (reindexFaces (cap₁ :: N.faces.filter (· ∈ X))))
      (right : PrimeCutTree (reindexFaces (cap₂ :: N.faces.filter (· ∈ (N.faces.toFinset \ X))))) :
      PrimeCutTree N

theorem exists_prime_cut_tree (N : Net) (hN : N.IsSixNet) : Nonempty (PrimeCutTree N) := by
  suffices h : ∀ (n : ℕ) (M : Net), M.V = n → M.IsSixNet → Nonempty (PrimeCutTree M) from h N.V N rfl hN
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M hV hM
    by_cases hP : M.IsPrime
    · exact ⟨.leaf ⟨hM.1,hM.2.1,hP,hM.2.2⟩⟩
    · obtain ⟨a,b,c,X,hab,hbc,hca,hX,hB,cap₁,cap₂,hcap₁,hcap₂,h₁,h₂,hlt₁,hlt₂⟩ :=
        nonprime_oriented_split hM hP
      let M₁ := reindexFaces (cap₁ :: M.faces.filter (· ∈ X))
      let M₂ := reindexFaces (cap₂ :: M.faces.filter (· ∈ (M.faces.toFinset \ X)))
      obtain ⟨left⟩ := ih M₁.V (hV ▸ hlt₁) M₁ rfl h₁
      obtain ⟨right⟩ := ih M₂.V (hV ▸ hlt₂) M₂ rfl h₂
      exact ⟨.split hM a b c hab hbc hca X hX hB cap₁ cap₂ hcap₁ hcap₂ hlt₁ hlt₂ left right⟩

end IdealPrime.Nonprime
