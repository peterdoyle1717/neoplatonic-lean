import IdealPrime.NonprimeReindex
import Lob.L1

/-! Degree addition at the exact ordered caps of a cut. -/
namespace IdealPrime.Nonprime

private def faceHasLabel {V : Type*} [DecidableEq V] (v : V) (f : V × V × V) : Bool :=
  f.1 == v || f.2.1 == v || f.2.2 == v

def countAt {V : Type*} [DecidableEq V] (v : V) (L : List (V × V × V)) : ℕ :=
  (L.filter (faceHasLabel v)).length

theorem countAt_eq_zero_of_not_mem_support {V : Type*} [DecidableEq V]
    (v : V) (L : List (V × V × V)) (hv : v ∉ faceListSupport L) : countAt v L = 0 := by
  unfold countAt
  cases hl : L.filter (faceHasLabel v) with
  | nil => rfl
  | cons f fs =>
    exfalso
    apply hv
    have hf : f ∈ L.filter (faceHasLabel v) := hl.symm ▸ List.mem_cons_self
    obtain ⟨hf,hfv⟩ := List.mem_filter.mp hf
    simp only [faceListSupport,List.mem_toFinset,List.mem_flatMap]
    refine ⟨f,hf,?_⟩
    simp only [faceHasLabel,Bool.or_eq_true,beq_iff_eq] at hfv
    simpa only [List.mem_cons,List.mem_nil_iff,or_false,eq_comm,or_assoc] using hfv

theorem reindexed_degree_eq_countAt {V : Type*} [DecidableEq V] (L : List (V × V × V))
    (hM : (reindexFaces L).ClosedOriented) (j : Fin (reindexFaces L).V) :
    (reindexFaces L).deg j = countAt (decodeVertex L j) L := by
  let D : Fin (reindexFaces L).V → V := decodeVertex L
  have hi : Function.Injective D := fun _ _ h =>
    (faceListNumbering L).symm.injective (Subtype.ext h)
  have hc : faceHasLabel (D j) ∘ mapFace D = faceHasLabel j := by
    funext f
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,faceHasLabel,mapFace,Bool.or_eq_true,beq_iff_eq,hi.eq_iff]
  calc
    (reindexFaces L).deg j = countAt j (reindexFaces L).faces :=
      (closed_oriented_faces_at_vertex_eq_deg _ hM j).symm
    _ = countAt (D j) ((reindexFaces L).faces.map (mapFace D)) := by
      simp only [countAt,List.filter_map,List.length_map,hc]
    _ = countAt (D j) L := congrArg (countAt (D j)) (reindexed_faces_decode L)

private theorem countAt_partition {V : Type*} [DecidableEq V] (v : V)
    (L : List (V × V × V)) (p : V × V × V → Bool) :
    countAt v (L.filter p) + countAt v (L.filter fun f => !(p f)) = countAt v L := by
  induction L with
  | nil => rfl
  | cons f L ih =>
    cases hp : p f <;> cases hv : faceHasLabel v f <;>
      simp [countAt,hp,hv] at ih ⊢ <;> omega

private theorem countAt_cons {V : Type*} [DecidableEq V] (v : V) (f : V × V × V)
    (L : List (V × V × V)) :
    countAt v (f :: L) = countAt v L + (if faceHasLabel v f then 1 else 0) := by
  cases h : faceHasLabel v f <;> simp [countAt,h]

theorem split_cap_counts {N : Net} (hN : N.ClosedOriented) (v a b c : Fin N.V)
    (X : Finset (Fin N.V × Fin N.V × Fin N.V))
    (cap₁ cap₂ : Fin N.V × Fin N.V × Fin N.V)
    (hc₁ : cap₁ = (a,b,c) ∨ cap₁ = (a,c,b))
    (hc₂ : cap₂ = (cap₁.1,cap₁.2.2,cap₁.2.1)) :
    countAt v (cap₁ :: N.faces.filter (· ∈ X)) +
      countAt v (cap₂ :: N.faces.filter (· ∈ (N.faces.toFinset \ X))) =
      N.deg v + (if v ∈ ({a,b,c} : Finset (Fin N.V)) then 2 else 0) := by
  have hfilter : N.faces.filter (· ∈ (N.faces.toFinset \ X)) =
      N.faces.filter (fun f => !decide (f ∈ X)) := by
    apply List.filter_congr
    intro f hf
    apply Bool.eq_iff_iff.mpr
    simp [Finset.mem_sdiff,List.mem_toFinset.mpr hf]
  have hp := countAt_partition v N.faces (fun f => decide (f ∈ X))
  rw [← hfilter] at hp
  change _ + _ = (N.faces.filter (fun f => f.1 == v || f.2.1 == v || f.2.2 == v)).length at hp
  rw [closed_oriented_faces_at_vertex_eq_deg N hN v] at hp
  have hcap : faceHasLabel v cap₁ = decide (v ∈ ({a,b,c} : Finset (Fin N.V))) ∧
      faceHasLabel v cap₂ = decide (v ∈ ({a,b,c} : Finset (Fin N.V))) := by
    subst cap₂
    rcases hc₁ with rfl | rfl <;> constructor <;>
      apply Bool.eq_iff_iff.mpr <;>
      simp only [faceHasLabel,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,Finset.mem_insert,
        Finset.mem_singleton] <;>
      simp only [eq_comm,or_left_comm,or_comm]
  rw [countAt_cons,countAt_cons,hcap.1,hcap.2]
  by_cases h : v ∈ ({a,b,c} : Finset (Fin N.V)) <;>
    simp only [decide_eq_true_eq,h,if_true,if_false] <;> omega

theorem reindexed_split_seam_degrees {N : Net} (hN : N.ClosedOriented) {v a b c : Fin N.V}
    (hv : v ∈ ({a,b,c} : Finset (Fin N.V)))
    (X : Finset (Fin N.V × Fin N.V × Fin N.V))
    (cap₁ cap₂ : Fin N.V × Fin N.V × Fin N.V)
    (hc₁ : cap₁ = (a,b,c) ∨ cap₁ = (a,c,b))
    (hc₂ : cap₂ = (cap₁.1,cap₁.2.2,cap₁.2.1)) :
    let L := cap₁ :: N.faces.filter (· ∈ X)
    let U := cap₂ :: N.faces.filter (· ∈ (N.faces.toFinset \ X))
    let M := reindexFaces L
    let P := reindexFaces U
    M.ClosedOriented → P.ClosedOriented → ∀ (i : Fin M.V) (j : Fin P.V),
      decodeVertex L i = v → decodeVertex U j = v → M.deg i + P.deg j = N.deg v + 2 := by
  intro L U M P hM hP i j hi hj
  rw [reindexed_degree_eq_countAt L hM i,reindexed_degree_eq_countAt U hP j,hi,hj]
  simpa only [hv,if_true] using split_cap_counts hN v a b c X cap₁ cap₂ hc₁ hc₂

end IdealPrime.Nonprime
