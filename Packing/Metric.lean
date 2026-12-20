import Lob.Net
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Intrinsic and circle-packing metric domains

This file contains metric-side data only.  An intrinsic metric gives one
positive length per undirected edge and strict Euclidean triangles.  A CP
metric gives positive vertex radii and the additive edge lengths
`ell i j = rho i + rho j`.  The strict CP domain further requires positive
intrinsic defect at every vertex.
-/

namespace Packing

open scoped BigOperators

/-- A symmetric edge-length function, zero off the net, with positive edge
lengths and strict triangle inequalities on every listed face. -/
def IsIntrinsicMetric (N : Net)
    (ell : Fin N.V → Fin N.V → ℝ) : Prop :=
  (∀ i j, ell i j = ell j i) ∧
  (∀ i j, N.adjB i j = false → ell i j = 0) ∧
  (∀ i j, N.adjB i j = true → 0 < ell i j) ∧
  ∀ f ∈ N.faces,
    let i := f.1
    let j := f.2.1
    let k := f.2.2
    ell i j + ell i k > ell j k ∧
    ell i j + ell j k > ell i k ∧
    ell i k + ell j k > ell i j

/-- The space of intrinsic metrics on the fixed literal net. -/
abbrev IntrinsicMetric (N : Net) :=
  {ell : Fin N.V → Fin N.V → ℝ // IsIntrinsicMetric N ell}

/-- Positive vertex-radius data.  Positive defect is imposed only in
`StrictCPMetric`. -/
abbrev CPMetric (N : Net) :=
  {rho : Fin N.V → ℝ // ∀ i, 0 < rho i}

/-- Additive circle-packing lengths on edges, extended by zero off the net. -/
def cpLength (N : Net) (rho : CPMetric N) (i j : Fin N.V) : ℝ :=
  if N.adjB i j then rho.1 i + rho.1 j else 0

theorem adjB_comm (N : Net) (i j : Fin N.V) :
    N.adjB i j = N.adjB j i := by
  simp [Net.adjB, Bool.or_comm]

theorem face_adjB_first_second (N : Net)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    N.adjB f.1 f.2.1 = true := by
  rw [Net.adjB, Bool.or_eq_true]
  left
  rw [List.contains_iff_mem]
  simp only [Net.dedges, List.mem_flatMap]
  exact ⟨f, hf, by simp⟩

theorem face_adjB_second_third (N : Net)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    N.adjB f.2.1 f.2.2 = true := by
  rw [Net.adjB, Bool.or_eq_true]
  left
  rw [List.contains_iff_mem]
  simp only [Net.dedges, List.mem_flatMap]
  exact ⟨f, hf, by simp⟩

theorem face_adjB_first_third (N : Net)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    N.adjB f.1 f.2.2 = true := by
  rw [Net.adjB, Bool.or_eq_true]
  right
  rw [List.contains_iff_mem]
  simp only [Net.dedges, List.mem_flatMap]
  exact ⟨f, hf, by simp⟩

theorem edgeOf_mem_edges_of_adjB (N : Net) (i j : Fin N.V)
    (h : N.adjB i j = true) : N.edgeOf (i, j) ∈ N.edges := by
  simp only [Net.adjB, Bool.or_eq_true, List.contains_iff_mem] at h
  simp only [Net.edges, List.mem_dedup, List.mem_map]
  rcases h with hij | hji
  · exact ⟨(i, j), hij, rfl⟩
  · refine ⟨(j, i), hji, ?_⟩
    by_cases hij : i ≤ j
    · by_cases hji' : j ≤ i
      · have : i = j := le_antisymm hij hji'
        subst j
        simp [Net.edgeOf]
      · simp [Net.edgeOf, hij, hji']
    · have hji' : j ≤ i := le_of_not_ge hij
      simp [Net.edgeOf, hij, hji']

theorem edgeOf_eq_or_eq_swap (N : Net) (i j : Fin N.V) :
    N.edgeOf (i, j) = (i, j) ∨ N.edgeOf (i, j) = (j, i) := by
  by_cases hij : i ≤ j
  · exact Or.inl (by simp [Net.edgeOf, hij])
  · exact Or.inr (by simp [Net.edgeOf, hij])

/-- Equality on the normalized edge list determines an intrinsic metric.
The all-pairs representation therefore adds no off-edge coordinates. -/
@[ext] theorem IntrinsicMetric.ext_edges (N : Net)
    {ell₁ ell₂ : IntrinsicMetric N}
    (h : ∀ e, e ∈ N.edges → ell₁.1 e.1 e.2 = ell₂.1 e.1 e.2) :
    ell₁ = ell₂ := by
  apply Subtype.ext
  funext i j
  by_cases hadj : N.adjB i j = true
  · have hedge := h (N.edgeOf (i, j)) (edgeOf_mem_edges_of_adjB N i j hadj)
    rcases edgeOf_eq_or_eq_swap N i j with he | he
    · simpa [he] using hedge
    · rw [he] at hedge
      calc
        ell₁.1 i j = ell₁.1 j i := ell₁.2.1 i j
        _ = ell₂.1 j i := hedge
        _ = ell₂.1 i j := ell₂.2.1 j i
  · have hadjFalse : N.adjB i j = false := Bool.eq_false_of_not_eq_true hadj
    exact (ell₁.2.2.1 i j hadjFalse).trans
      (ell₂.2.2.1 i j hadjFalse).symm

/-- Every positive radius assignment gives an intrinsic metric.  Face
membership alone supplies the three edge adjacencies; no realized condition
is used. -/
def CPMetric.toIntrinsicMetric {N : Net} (rho : CPMetric N) :
    IntrinsicMetric N := by
  refine ⟨cpLength N rho, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [cpLength, adjB_comm N i j]
    split <;> simp [add_comm]
  · intro i j hij
    simp [cpLength, hij]
  · intro i j hij
    simp only [cpLength, hij, if_true]
    exact add_pos (rho.2 i) (rho.2 j)
  · intro f hf
    have hij := face_adjB_first_second N hf
    have hjk := face_adjB_second_third N hf
    have hik := face_adjB_first_third N hf
    simp only [cpLength, hij, hjk, hik, if_true]
    constructor
    · linarith [rho.2 f.1]
    constructor
    · linarith [rho.2 f.2.1]
    · linarith [rho.2 f.2.2]

/-- The intrinsic angle at corner `c` of one literal face occurrence. -/
noncomputable def cornerAngle (N : Net)
    (ell : Fin N.V → Fin N.V → ℝ)
    (f : Fin N.V × Fin N.V × Fin N.V) (c : Fin 3) : ℝ :=
  let i := N.faceVertex f c
  let j := N.faceVertex f (c + 1)
  let k := N.faceVertex f (c + 2)
  Real.arccos
    (((ell i j) ^ 2 + (ell i k) ^ 2 - (ell j k) ^ 2) /
      (2 * ell i j * ell i k))

/-- Sum of the angles at all literal face occurrences incident to `i`. -/
noncomputable def totalAngle (N : Net)
    (ell : Fin N.V → Fin N.V → ℝ) (i : Fin N.V) : ℝ :=
  (N.faces.map fun f =>
    ∑ c : Fin 3,
      if N.faceVertex f c = i then cornerAngle N ell f c else 0).sum

/-- Intrinsic Euclidean cone defect. -/
noncomputable def defect (N : Net)
    (ell : Fin N.V → Fin N.V → ℝ) (i : Fin N.V) : ℝ :=
  2 * Real.pi - totalAngle N ell i

/-- Positive-radius circle-packing metrics with positive intrinsic defect at
every vertex. -/
noncomputable abbrev StrictCPMetric (N : Net) :=
  {rho : CPMetric N // ∀ i, 0 < defect N (cpLength N rho) i}

/-- Intrinsic metrics with positive defect at every vertex.  This is a
metric-side condition and carries no realization data. -/
noncomputable abbrev StrictIntrinsicMetric (N : Net) :=
  {ell : IntrinsicMetric N // ∀ i, 0 < defect N ell.1 i}

/-- Forget the positive-radius presentation of a strict CP metric and retain
its intrinsic edge metric.  No injectivity claim is made for arbitrary nets. -/
noncomputable def StrictCPMetric.toStrictIntrinsicMetric {N : Net}
    (rho : StrictCPMetric N) : StrictIntrinsicMetric N :=
  ⟨rho.1.toIntrinsicMetric, rho.2⟩

theorem cpLength_recover_first {N : Net} (rho : CPMetric N)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    (cpLength N rho f.1 f.2.1 + cpLength N rho f.1 f.2.2 -
      cpLength N rho f.2.1 f.2.2) / 2 = rho.1 f.1 := by
  have hij := face_adjB_first_second N hf
  have hjk := face_adjB_second_third N hf
  have hik := face_adjB_first_third N hf
  simp [cpLength, hij, hjk, hik]
  ring

theorem cpLength_recover_second {N : Net} (rho : CPMetric N)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    (cpLength N rho f.2.1 f.1 + cpLength N rho f.2.1 f.2.2 -
      cpLength N rho f.1 f.2.2) / 2 = rho.1 f.2.1 := by
  have hij := face_adjB_first_second N hf
  have hjk := face_adjB_second_third N hf
  have hik := face_adjB_first_third N hf
  have hji : N.adjB f.2.1 f.1 = true := by
    rw [adjB_comm N]
    exact hij
  simp [cpLength, hji, hjk, hik]
  ring

theorem cpLength_recover_third {N : Net} (rho : CPMetric N)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    (cpLength N rho f.2.2 f.1 + cpLength N rho f.2.2 f.2.1 -
      cpLength N rho f.1 f.2.1) / 2 = rho.1 f.2.2 := by
  have hij := face_adjB_first_second N hf
  have hjk := face_adjB_second_third N hf
  have hik := face_adjB_first_third N hf
  have hki : N.adjB f.2.2 f.1 = true := by
    rw [adjB_comm N]
    exact hik
  have hkj : N.adjB f.2.2 f.2.1 = true := by
    rw [adjB_comm N]
    exact hjk
  simp [cpLength, hki, hkj, hij]
  ring

end Packing
