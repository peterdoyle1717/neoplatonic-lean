import FixedSep.Convex

/-!
# Assembly of the fixed-separation theorem from its parts

The theorem splits into one statement that uses the separation and three that hold for every
prime 6-net (G1 spec `notes/g1-specs/2026-10-17-fixedsep-assembly.md`; blueprint
`FixedSep/BLUEPRINT.md`, "Assembly"):

* `SeparatedExistenceTarget`: separated nets have a strictly convex realization (the contraction
  and realization steps of the preformal proof);
* `conjecture_weakToStrict` (`Convex.lean`): convex implies strictly convex (nw95);
* `conjecture_strictUniqueness`: two strictly convex realizations differ by a proper Lorentz map.
  This is Rivin's theorem after the bridges of the blueprint's F5a (the exact marked convex ideal
  hull boundary, the same marked boundary metric from equal edge lambda lengths, the decoration
  multipliers, the determinant sign), accepted and not formalized. Peter, 2026-10-28: "for the
  ideal case we don't need to prove uniqueness, at least not for now, that is an accepted result
  of rivin."
* `StrictNondegTarget`: strictly convex realizations are nondegenerate (litany line 9, after the
  strict-convexity-to-admission-and-star bridge).

`fixedSeparation_of_parts` and `fixedSeparationNondeg_of_parts` prove the theorem from them, as
conditional theorems. The deliverable is the existence part, in its flat form
`SeparatedExistenceFlatTarget` (`Flat.lean`); uniqueness is never one of its hypotheses.
`lorentzInfinitesimal_mem_decoratedKernel` is the automatic half of "kernel exactly so(3,1)".
-/

namespace FixedSep

open Matrix

/-- Existence for separated nets (target): there is an absolute `S` such that every prime 6-net
whose cone points are pairwise at least `S` steps apart has a strictly convex decorated
equilateral ideal realization. -/
def SeparatedExistenceTarget : Prop :=
  ∃ S : ℕ, ∀ N : Net, N.IsPrimeSixNet → N.ConeSeparated S →
    ∃ R : IdealRealization N, StrictlyConvex R

/-- Uniqueness of strictly convex realizations (target; Rivin's theorem, accepted and not
formalized: see the module docstring). -/
def conjecture_strictUniqueness : Prop :=
  ∀ N : Net, N.IsPrimeSixNet → ∀ R R' : IdealRealization N,
    StrictlyConvex R → StrictlyConvex R' → LorentzEquiv R R'

/-- Nondegeneracy of strictly convex realizations (target). -/
def StrictNondegTarget : Prop :=
  ∀ N : Net, N.IsPrimeSixNet → ∀ R : IdealRealization N, StrictlyConvex R → Nondegenerate R

/-- Under weak-to-strict and strict uniqueness, one strictly convex realization is the only
convex one. -/
theorem idealExistence_of_strictlyConvex (hW : conjecture_weakToStrict)
    (hU : conjecture_strictUniqueness) {N : Net} (hN : N.IsPrimeSixNet) {R : IdealRealization N}
    (hR : StrictlyConvex R) : IdealExistence N :=
  ⟨R, hR, fun R' hR' => hU N hN R R' hR (hW N hN R' hR')⟩

/-- **The fixed-separation theorem from its parts.** -/
theorem fixedSeparation_of_parts (hE : SeparatedExistenceTarget) (hW : conjecture_weakToStrict)
    (hU : conjecture_strictUniqueness) : conjecture_fixedSeparation := by
  obtain ⟨S, hS⟩ := hE
  refine ⟨S, fun N hN hsep => ?_⟩
  obtain ⟨R, hR⟩ := hS N hN hsep
  exact idealExistence_of_strictlyConvex hW hU hN hR

/-- The fixed-separation theorem with nondegeneracy from its parts. -/
theorem fixedSeparationNondeg_of_parts (hE : SeparatedExistenceTarget) (hW : conjecture_weakToStrict)
    (hU : conjecture_strictUniqueness) (hD : StrictNondegTarget) : conjecture_fixedSeparationNondeg := by
  obtain ⟨S, hS⟩ := hE
  refine ⟨S, fun N hN hsep => ?_⟩
  obtain ⟨R, hR⟩ := hS N hN hsep
  exact ⟨R, hR, hD N hN R hR, fun R' hR' => hU N hN R R' hR (hW N hN R' hR')⟩

/-- Conversely the theorem gives the existence part. -/
theorem separatedExistence_of_fixedSeparation (h : conjecture_fixedSeparation) :
    SeparatedExistenceTarget := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, fun N hN hsep => by
    obtain ⟨R, hR, -⟩ := hS N hN hsep
    exact ⟨R, hR⟩⟩

/-- Every infinitesimal Lorentz motion lies in the decorated kernel: the automatic inclusion
behind "kernel exactly so(3,1)" (`Nondegenerate` states the other one). -/
theorem lorentzInfinitesimal_mem_decoratedKernel {N : Net} (R : IdealRealization N)
    {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : IsLorentzInfinitesimal X) :
    (fun v => X *ᵥ R.vec v) ∈ DecoratedKernel R := by
  refine ⟨fun v => ?_, fun a b _ => ?_⟩
  · have h := hX (R.vec v) (R.vec v)
    have hs : mink (X *ᵥ R.vec v) (R.vec v) = mink (R.vec v) (X *ᵥ R.vec v) := by
      simp only [mink]; ring
    linarith
  · have h := hX (R.vec a) (R.vec b)
    linarith

end FixedSep
