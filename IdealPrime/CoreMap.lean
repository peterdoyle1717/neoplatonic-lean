import IdealPrime.CoreQuad
import IdealPrime.Placed
import IdealPrime.Farey

/-!
# The variational core, packet C3: internal triangulations

G1 spec `notes/g1-specs/2026-11-06-idealprime-core-c3.md` §1. An internal triangulation of `N`'s surface has
`N.faces.length` faces, each with three primitive counterclockwise Farey lifts; corner labels are the labels of the
lifts. Sides `(f, i)` run from corner `i` to corner `i + 1`; `opp` pairs them, and `deck s` carries the lifts of
`opp s` onto the reversed lifts of `s`, the second with a sign (`deck_fst`, `deck_snd`). Faces are connected through
`opp`, the corner lengths at each vertex add up to its degree, and no face has two corners at `vinf`. The decks of
paired sides are reciprocal: `deck s * deck (opp s) = −1` (`deck_mul_opp`). Vertex orbits are not a field; they
follow from `cusp` and the parabolic period of the Farey labelling (spec §4, packet C3d).
-/

namespace IdealPrime.Core

open IdealPrime Matrix Real

/-- A side, or a corner, of a triangulation with `F` faces. -/
abbrev Side (F : ℕ) := Fin F × Fin 3

/-- An internal triangulation of `N`'s surface by ideal triangles with Farey corners. -/
structure ITri (N : Net) (lab : Z2 → Fin N.V) (vinf : Fin N.V) where
  lift : Fin N.faces.length → Fin 3 → Z2
  prim : ∀ f i, Primitive (lift f i)
  ccw : ∀ f i, 0 < det2 (lift f i) (lift f (i + 1))
  opp : Side N.faces.length → Side N.faces.length
  opp_opp : ∀ s, opp (opp s) = s
  opp_ne : ∀ s, opp s ≠ s
  deck : Side N.faces.length → Matrix (Fin 2) (Fin 2) ℤ
  deck_isDeck : ∀ s, IsDeck lab (deck s)
  deck_fst : ∀ s, deck s *ᵥ lift (opp s).1 (opp s).2 = lift s.1 (s.2 + 1)
  deck_snd : ∀ s, deck s *ᵥ lift (opp s).1 ((opp s).2 + 1) = -lift s.1 s.2
  conn : ∀ f f', Relation.ReflTransGen (fun f f' => ∃ i j, opp (f, i) = (f', j)) f f'
  cusp : ∀ v, ∑ c ∈ Finset.univ.filter (fun c : Side N.faces.length => lab (lift c.1 c.2) = v),
    cornerLen (lift c.1 c.2) (lift c.1 (c.2 + 1)) (lift c.1 (c.2 + 2)) = (N.deg v : ℚ)
  oneInf : ∀ f i j, lab (lift f i) = vinf → lab (lift f j) = vinf → i = j

namespace ITri

variable {N : Net} {lab : Z2 → Fin N.V} {vinf : Fin N.V} (T : ITri N lab vinf)

/-- The label at corner `c`. -/
def vert (c : Side N.faces.length) : Fin N.V := lab (T.lift c.1 c.2)

/-- The lift at the start of side `s`, and at its end. -/
def st (s : Side N.faces.length) : Z2 := T.lift s.1 s.2
def en (s : Side N.faces.length) : Z2 := T.lift s.1 (s.2 + 1)

/-- The lambda length of side `s` for the decoration `u`. -/
noncomputable def len (u : Fin N.V → ℝ) (s : Side N.faces.length) : ℝ :=
  |(det2 (T.st s) (T.en s) : ℝ)| * exp ((u (lab (T.st s)) + u (lab (T.en s))) / 2)

theorem deck_det (s : Side N.faces.length) : (T.deck s).det = 1 := (T.deck_isDeck s).1

/-- The determinant of a side is that of its partner. -/
theorem det2_opp (s : Side N.faces.length) : det2 (T.st (T.opp s)) (T.en (T.opp s)) = det2 (T.st s) (T.en s) := by
  have h := det2_deck (T.deck_det s) (T.st (T.opp s)) (T.en (T.opp s))
  simp only [st, en] at h ⊢
  rw [T.deck_fst, T.deck_snd, det2_neg_right, det2_comm] at h
  linarith

omit T in
/-- A matrix is determined by its values on two independent vectors. -/
theorem mat_ext_of_two {M M' : Matrix (Fin 2) (Fin 2) ℤ} {P Q : Z2} (hPQ : det2 P Q ≠ 0)
    (hP : M *ᵥ P = M' *ᵥ P) (hQ : M *ᵥ Q = M' *ᵥ Q) : M = M' := by
  have h0 : (M - M') *ᵥ P = 0 := by rw [Matrix.sub_mulVec, hP, sub_self]
  have h1 : (M - M') *ᵥ Q = 0 := by rw [Matrix.sub_mulVec, hQ, sub_self]
  have hK : (M - M') * IdealPrime.toMat P Q = 0 := by
    ext a b
    fin_cases b
    · have := congrFun h0 a; simpa [Matrix.mulVec, dotProduct, IdealPrime.toMat, Matrix.mul_apply, Fin.sum_univ_two,
        mul_comm] using this
    · have := congrFun h1 a; simpa [Matrix.mulVec, dotProduct, IdealPrime.toMat, Matrix.mul_apply, Fin.sum_univ_two,
        mul_comm] using this
  have hd : (IdealPrime.toMat P Q).det ≠ 0 := by rw [IdealPrime.det_toMat]; exact hPQ
  have : (IdealPrime.toMat P Q).det • (M - M') = 0 := by
    calc (toMat P Q).det • (M - M') = (M - M') * (toMat P Q * (toMat P Q).adjugate) := by
          rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      _ = 0 := by rw [← Matrix.mul_assoc, hK, Matrix.zero_mul]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hd)

/-- **Reciprocal decks**: `deck s * deck (opp s) = −1`. -/
theorem deck_mul_opp (s : Side N.faces.length) : T.deck s * T.deck (T.opp s) = -1 := by
  have hne : det2 (T.st s) (T.en s) ≠ 0 := (T.ccw s.1 s.2).ne'
  refine mat_ext_of_two hne ?_ ?_
  · rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
    have := T.deck_fst (T.opp s); rw [T.opp_opp] at this
    simp only [st]; rw [this, T.deck_snd]
  · rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
    have := T.deck_snd (T.opp s); rw [T.opp_opp] at this
    simp only [en]; rw [this, Matrix.mulVec_neg, T.deck_fst]

theorem deck_mulVec_opp (s : Side N.faces.length) (v : Z2) : T.deck s *ᵥ (T.deck (T.opp s) *ᵥ v) = -v := by
  rw [Matrix.mulVec_mulVec, T.deck_mul_opp, Matrix.neg_mulVec, Matrix.one_mulVec]

/-- Labels are reversed across a side. -/
theorem lab_opp_st (s : Side N.faces.length) : lab (T.st (T.opp s)) = lab (T.en s) := by
  have := (T.deck_isDeck s).2 _ (T.prim (T.opp s).1 (T.opp s).2)
  simp only [st, en]; rw [← this, T.deck_fst]

variable (hF : FareyLabelling N lab)
include hF

theorem lab_opp_en (s : Side N.faces.length) : lab (T.en (T.opp s)) = lab (T.st s) := by
  have := (T.deck_isDeck s).2 _ (T.prim (T.opp s).1 ((T.opp s).2 + 1))
  simp only [st, en]; rw [← this, T.deck_snd, hF.neg]

theorem len_opp (u : Fin N.V → ℝ) (s : Side N.faces.length) : T.len u (T.opp s) = T.len u s := by
  simp only [len]; rw [T.det2_opp, T.lab_opp_st, T.lab_opp_en hF, add_comm (u (lab (T.en s)))]

end ITri

end IdealPrime.Core
