import IdealPrime.CoreMap

/-!
# The variational core, packet C3: flips

G1 spec `notes/g1-specs/2026-11-06-idealprime-core-c3.md` §3 with its verdict. Flip side `s = (f, i)` of face `f`
against `opp s = (g, j)`, `f ≠ g`. With `γ = deck s`, `δ = deck (opp s)` (`γ δ = −1`, `deck_mul_opp`), the lifts
`A, B, C` of `f` and `B', A', D'` of `g` (`γ B' = B`, `γ A' = −A`), put `D = γ D'` and `X = δ C`. The new faces are
`(D, B, C)` at `f` and `(X, A', D')` at `g`, at the same positions. Sides are relabelled by the involution
`ψ = swap s (g, j+2) * swap (opp s) (f, i+2)`, and the new pairing is `ψ ∘ opp ∘ ψ`; its diagonal pairs `(f, i+2)`
with `(g, j+2)`. Outer decks are conjugated by the chart changes `fM` (`γ` at `s`, `δ` at `opp s`). Every field of
`ITri` is kept (`flip`): the ideal quadrilateral is convex (`flip_ccw`, Plücker), the corner lengths regroup by
label (`corner_flip`), and `oneInf` needs only that the new diagonal does not join `vinf` to itself. Outer sides keep
their lengths through `ψ` (`flip_len_outer`); the diagonal satisfies Ptolemy (`flip_len_diag`).
-/

set_option linter.unusedSectionVars false

namespace IdealPrime.Core

open IdealPrime Matrix Real

/-- Plücker: `det(A,B) det(C,D) = det(A,C) det(B,D) − det(A,D) det(B,C)`. -/
theorem det2_plucker (A B C D : Z2) :
    det2 A B * det2 C D = det2 A C * det2 B D - det2 A D * det2 B C := by
  unfold det2; ring

/-- An ideal quadrilateral is convex: the flipped triangles of `(A, B, C) | (B, -A, D)` are counterclockwise. -/
theorem flip_ccw {A B C D : Z2} (h1 : 0 < det2 A B) (h2 : 0 < det2 B C) (h3 : 0 < det2 C A)
    (k2 : 0 < det2 (-A) D) (k3 : 0 < det2 D B) : 0 < det2 C D := by
  have hp := det2_plucker A B C D
  have e1 : det2 (-A) D = -det2 A D := det2_neg_left _ _
  have e4 : det2 A C = -det2 C A := det2_comm _ _
  have e5 : det2 B D = -det2 D B := det2_comm _ _
  have : 0 < det2 A B * det2 C D := by
    rw [hp, e4, e5]; nlinarith [mul_pos h3 k3, mul_pos (show 0 < -det2 A D by linarith) h2]
  exact pos_of_mul_pos_right this h1.le

theorem cornerLen_deck {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det = 1) (X Y Z : Z2) :
    cornerLen (M *ᵥ X) (M *ᵥ Y) (M *ᵥ Z) = cornerLen X Y Z := by
  simp only [cornerLen, det2_deck hM]

/-- The corner lengths of the flip `(A, B, C) | (B, −A, D) → (D, B, C) | (−C, −A, D)`. -/
theorem corner_flip {A B C D : Z2} (hab : det2 A B ≠ 0) (hbc : det2 B C ≠ 0) (hca : det2 C A ≠ 0)
    (had : det2 A D ≠ 0) (hdb : det2 D B ≠ 0) (hcd : det2 C D ≠ 0) :
    cornerLen A B C + cornerLen (-A) D B = cornerLen (-A) D (-C) ∧
    cornerLen B C A + cornerLen B (-A) D = cornerLen B C D ∧
    cornerLen C A B = cornerLen C D B + cornerLen (-C) (-A) D ∧
    cornerLen D B (-A) = cornerLen D B C + cornerLen D (-C) (-A) := by
  have hp : (det2 A B : ℚ) * det2 C D = det2 C A * det2 D B - det2 A D * det2 B C := by
    have : det2 A B * det2 C D = det2 C A * det2 D B - det2 A D * det2 B C := by unfold det2; ring
    exact_mod_cast this
  have c : ∀ X Y : Z2, (det2 Y X : ℚ) = -det2 X Y := fun X Y => by rw [det2_comm]; push_cast; ring
  simp only [cornerLen, det2_neg_left, det2_neg_right, neg_neg, Int.cast_neg, c A B, c C D, c A D, c B C, c C A,
    c D B]
  have q1 : (det2 A B : ℚ) ≠ 0 := by exact_mod_cast hab
  have q2 : (det2 B C : ℚ) ≠ 0 := by exact_mod_cast hbc
  have q3 : (det2 C A : ℚ) ≠ 0 := by exact_mod_cast hca
  have q4 : (det2 A D : ℚ) ≠ 0 := by exact_mod_cast had
  have q5 : (det2 D B : ℚ) ≠ 0 := by exact_mod_cast hdb
  have q6 : (det2 C D : ℚ) ≠ 0 := by exact_mod_cast hcd
  generalize (det2 A B : ℚ) = ab at *
  generalize (det2 B C : ℚ) = bc at *
  generalize (det2 C A : ℚ) = ca at *
  generalize (det2 A D : ℚ) = ad at *
  generalize (det2 D B : ℚ) = db at *
  generalize (det2 C D : ℚ) = cd at *
  have hcd' : cd = (ca * db - ad * bc) / ab := by field_simp; linarith
  have hN : ca * db - ad * bc ≠ 0 := by rw [← hp]; exact mul_ne_zero q1 q6
  have hN' : ca * db - bc * ad ≠ 0 := by rwa [mul_comm bc]
  have hN'' : db * ca - ad * bc ≠ 0 := by rwa [mul_comm db]
  subst hcd'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

namespace ITri

variable {N : Net} {lab : Z2 → Fin N.V} {vinf : Fin N.V} (T : ITri N lab vinf)

theorem fin3_cases (i k : Fin 3) : k = i ∨ k = i + 1 ∨ k = i + 2 := by
  fin_cases i <;> fin_cases k <;> decide

theorem fin3_ne1 (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide
theorem fin3_ne2 (i : Fin 3) : i + 2 ≠ i := by fin_cases i <;> decide
theorem fin3_ne21 (i : Fin 3) : i + 2 ≠ i + 1 := by fin_cases i <;> decide
theorem fin3_add11 (i : Fin 3) : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
theorem fin3_add21 (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> decide
theorem fin3_add22 (i : Fin 3) : i + 2 + 2 = i + 1 := by fin_cases i <;> decide
theorem fin3_add12 (i : Fin 3) : i + 1 + 2 = i := by fin_cases i <;> decide

/-! ## The flip data -/

section flipdata

variable (s : Side N.faces.length)

/-- The new lift at the first corner of `s`: the far corner of the other face, moved into this chart. -/
def fD : Z2 := T.deck s *ᵥ T.lift (T.opp s).1 ((T.opp s).2 + 2)

/-- The new lift at the first corner of `opp s`: the far corner of this face, moved into the other chart. -/
def fX : Z2 := T.deck (T.opp s) *ᵥ T.lift s.1 (s.2 + 2)

/-- The lifts after the flip. -/
def fLift (h : Fin N.faces.length) (k : Fin 3) : Z2 :=
  if h = s.1 then (if k = s.2 then T.fD s else T.lift h k)
  else if h = (T.opp s).1 then (if k = (T.opp s).2 then T.fX s else T.lift h k)
  else T.lift h k

/-- The relabelling of sides: the old sides `(g, j+2)` and `(f, i+2)` move to `(f, i)` and `(g, j)`. -/
def fPsi : Equiv.Perm (Side N.faces.length) :=
  Equiv.swap s ((T.opp s).1, (T.opp s).2 + 2) * Equiv.swap (T.opp s) (s.1, s.2 + 2)

/-- The pairing after the flip. -/
def fOpp (y : Side N.faces.length) : Side N.faces.length := T.fPsi s (T.opp (T.fPsi s y))

/-- The chart change of an outer side. -/
def fM (y : Side N.faces.length) : Matrix (Fin 2) (Fin 2) ℤ :=
  if y = s then T.deck s else if y = T.opp s then T.deck (T.opp s) else 1

/-- The decks after the flip. -/
def fDeck (y : Side N.faces.length) : Matrix (Fin 2) (Fin 2) ℤ :=
  if y = (s.1, s.2 + 2) then T.deck s
  else if y = ((T.opp s).1, (T.opp s).2 + 2) then T.deck (T.opp s)
  else T.fM s y * T.deck (T.fPsi s y) * (T.fM s (T.fOpp s y)).adjugate

/-- Face adjacency after the flip. -/
def fAdj (x y : Fin N.faces.length) : Prop := ∃ k l, T.fOpp s (x, k) = (y, l)

end flipdata

/-! ## The relabelling -/

section relabel

variable {s : Side N.faces.length} (hfg : (T.opp s).1 ≠ s.1)
include hfg

theorem d1 : s ≠ ((T.opp s).1, (T.opp s).2 + 2) := fun h => hfg (congrArg Prod.fst h).symm
theorem d2 : s ≠ T.opp s := (T.opp_ne s).symm
theorem d3 : s ≠ (s.1, s.2 + 2) := fun h => fin3_ne2 s.2 (congrArg Prod.snd h).symm
theorem d4 : ((T.opp s).1, (T.opp s).2 + 2) ≠ T.opp s := fun h => fin3_ne2 _ (congrArg Prod.snd h)
theorem d5 : ((T.opp s).1, (T.opp s).2 + 2) ≠ (s.1, s.2 + 2) := fun h => by
  have := congrArg Prod.fst h; exact hfg this
theorem d6 : T.opp s ≠ (s.1, s.2 + 2) := fun h => by
  have := congrArg Prod.fst h; exact hfg this

theorem psi_s : T.fPsi s s = ((T.opp s).1, (T.opp s).2 + 2) := by
  simp only [fPsi, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (T.d2 hfg) (T.d3 hfg), Equiv.swap_apply_left]

theorem psi_opp : T.fPsi s (T.opp s) = (s.1, s.2 + 2) := by
  simp only [fPsi, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (T.d3 hfg).symm (T.d5 hfg).symm]

theorem psi_g2 : T.fPsi s ((T.opp s).1, (T.opp s).2 + 2) = s := by
  simp only [fPsi, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (T.d4 hfg) (T.d5 hfg), Equiv.swap_apply_right]

theorem psi_f2 : T.fPsi s (s.1, s.2 + 2) = T.opp s := by
  simp only [fPsi, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (T.d2 hfg).symm (T.d4 hfg).symm]

theorem psi_other {y : Side N.faces.length} (h1 : y ≠ s) (h2 : y ≠ T.opp s)
    (h3 : y ≠ ((T.opp s).1, (T.opp s).2 + 2)) (h4 : y ≠ (s.1, s.2 + 2)) : T.fPsi s y = y := by
  simp only [fPsi, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne h2 h4, Equiv.swap_apply_of_ne_of_ne h1 h3]

theorem psi_psi (y : Side N.faces.length) : T.fPsi s (T.fPsi s y) = y := by
  by_cases h1 : y = s
  · rw [h1, T.psi_s hfg, T.psi_g2 hfg]
  by_cases h2 : y = T.opp s
  · rw [h2, T.psi_opp hfg, T.psi_f2 hfg]
  by_cases h3 : y = ((T.opp s).1, (T.opp s).2 + 2)
  · rw [h3, T.psi_g2 hfg, T.psi_s hfg]
  by_cases h4 : y = (s.1, s.2 + 2)
  · rw [h4, T.psi_f2 hfg, T.psi_opp hfg]
  rw [T.psi_other hfg h1 h2 h3 h4, T.psi_other hfg h1 h2 h3 h4]

theorem fOpp_fOpp (y : Side N.faces.length) : T.fOpp s (T.fOpp s y) = y := by
  simp only [fOpp]; rw [T.psi_psi hfg, T.opp_opp, T.psi_psi hfg]

theorem fOpp_ne (y : Side N.faces.length) : T.fOpp s y ≠ y := by
  intro h; apply T.opp_ne (T.fPsi s y)
  have := congrArg (T.fPsi s) h; simp only [fOpp] at this; rwa [T.psi_psi hfg] at this

theorem psi_fOpp (y : Side N.faces.length) : T.fPsi s (T.fOpp s y) = T.opp (T.fPsi s y) := by
  simp only [fOpp]; rw [T.psi_psi hfg]

/-- The diagonal: `(f, i+2)` and `(g, j+2)` are paired with each other. -/
theorem fOpp_f2 : T.fOpp s (s.1, s.2 + 2) = ((T.opp s).1, (T.opp s).2 + 2) := by
  simp only [fOpp]; rw [T.psi_f2 hfg, T.opp_opp, T.psi_s hfg]

theorem fOpp_g2 : T.fOpp s ((T.opp s).1, (T.opp s).2 + 2) = (s.1, s.2 + 2) := by
  simp only [fOpp]; rw [T.psi_g2 hfg, T.psi_opp hfg]

/-- An outer side is paired with an outer side. -/
theorem fOpp_outer {y : Side N.faces.length} (h3 : y ≠ ((T.opp s).1, (T.opp s).2 + 2)) (h4 : y ≠ (s.1, s.2 + 2)) :
    T.fOpp s y ≠ ((T.opp s).1, (T.opp s).2 + 2) ∧ T.fOpp s y ≠ (s.1, s.2 + 2) := by
  constructor
  · intro h; apply h4; rw [← T.fOpp_fOpp hfg y, h, T.fOpp_g2 hfg]
  · intro h; apply h3; rw [← T.fOpp_fOpp hfg y, h, T.fOpp_f2 hfg]

/-! ## The new lifts -/

theorem fLift_fi : T.fLift s s.1 s.2 = T.fD s := by simp [fLift]

theorem fLift_f {k : Fin 3} (hk : k ≠ s.2) : T.fLift s s.1 k = T.lift s.1 k := by simp [fLift, hk]

theorem fLift_gj : T.fLift s (T.opp s).1 (T.opp s).2 = T.fX s := by simp [fLift, hfg]

theorem fLift_g {k : Fin 3} (hk : k ≠ (T.opp s).2) : T.fLift s (T.opp s).1 k = T.lift (T.opp s).1 k := by
  simp [fLift, hfg, hk]

omit hfg in
theorem fLift_other {h : Fin N.faces.length} (h1 : h ≠ s.1) (h2 : h ≠ (T.opp s).1) (k : Fin 3) :
    T.fLift s h k = T.lift h k := by simp [fLift, h1, h2]

theorem side_eq_iff {y z : Side N.faces.length} : y = z ↔ y.1 = z.1 ∧ y.2 = z.2 := Prod.ext_iff

/-- An outer side keeps its lifts up to the chart change `fM`. -/
theorem transport {y : Side N.faces.length} (h3 : y ≠ ((T.opp s).1, (T.opp s).2 + 2)) (h4 : y ≠ (s.1, s.2 + 2)) :
    T.fLift s y.1 y.2 = T.fM s y *ᵥ T.lift (T.fPsi s y).1 (T.fPsi s y).2 ∧
    T.fLift s y.1 (y.2 + 1) = T.fM s y *ᵥ T.lift (T.fPsi s y).1 ((T.fPsi s y).2 + 1) := by
  by_cases h1 : y = s
  · subst h1
    rw [T.psi_s hfg]; simp only [fM, if_true]
    refine ⟨T.fLift_fi hfg, ?_⟩
    rw [T.fLift_f hfg (fin3_ne1 _), fin3_add21, T.deck_fst]
  by_cases h2 : y = T.opp s
  · rw [h2, T.psi_opp hfg]; simp only [fM, if_neg (T.d2 hfg).symm, if_true]
    refine ⟨by rw [T.fLift_gj hfg, fX], ?_⟩
    have := T.deck_fst (T.opp s); rw [T.opp_opp] at this
    rw [T.fLift_g hfg (fin3_ne1 _), fin3_add21, this]
  rw [T.psi_other hfg h1 h2 h3 h4]; simp only [fM, if_neg h1, if_neg h2, Matrix.one_mulVec]
  simp only [ne_eq, Prod.ext_iff] at h1 h2 h3 h4
  constructor
  · by_cases e1 : y.1 = s.1
    · rw [e1, T.fLift_f hfg (fun e => h1 ⟨e1, e⟩)]
    by_cases e2 : y.1 = (T.opp s).1
    · rw [e2, T.fLift_g hfg (fun e => h2 ⟨e2, e⟩)]
    · rw [T.fLift_other e1 e2]
  · by_cases e1 : y.1 = s.1
    · rw [e1, T.fLift_f hfg (fun e => h4 ⟨e1, by rw [← e, fin3_add12]⟩)]
    by_cases e2 : y.1 = (T.opp s).1
    · rw [e2, T.fLift_g hfg (fun e => h3 ⟨e2, by rw [← e, fin3_add12]⟩)]
    · rw [T.fLift_other e1 e2]

omit hfg in
theorem fM_isDeck (y : Side N.faces.length) : IsDeck lab (T.fM s y) := by
  unfold fM; split_ifs
  exacts [T.deck_isDeck s, T.deck_isDeck _, IsDeck.one lab]

theorem fDeck_isDeck (y : Side N.faces.length) : IsDeck lab (T.fDeck s y) := by
  unfold fDeck; split_ifs
  · exact T.deck_isDeck s
  · exact T.deck_isDeck _
  · exact ((T.fM_isDeck y).mul (T.deck_isDeck _)).mul (T.fM_isDeck _).adj

theorem fDeck_eqs (y : Side N.faces.length) :
    T.fDeck s y *ᵥ T.fLift s (T.fOpp s y).1 (T.fOpp s y).2 = T.fLift s y.1 (y.2 + 1) ∧
    T.fDeck s y *ᵥ T.fLift s (T.fOpp s y).1 ((T.fOpp s y).2 + 1) = -T.fLift s y.1 y.2 := by
  by_cases h4 : y = (s.1, s.2 + 2)
  · subst h4
    simp only [fDeck, if_true]; rw [T.fOpp_f2 hfg]
    simp only [fin3_add21]
    rw [T.fLift_g hfg (fin3_ne2 _), T.fLift_gj hfg, T.fLift_fi hfg, T.fLift_f hfg (fin3_ne2 _)]
    exact ⟨rfl, by rw [fX, T.deck_mulVec_opp]⟩
  by_cases h3 : y = ((T.opp s).1, (T.opp s).2 + 2)
  · subst h3
    simp only [fDeck, if_neg (T.d5 hfg), if_true]; rw [T.fOpp_g2 hfg]
    simp only [fin3_add21]
    rw [T.fLift_f hfg (fin3_ne2 _), T.fLift_gj hfg, T.fLift_fi hfg, T.fLift_g hfg (fin3_ne2 _)]
    refine ⟨rfl, ?_⟩
    have := T.deck_mulVec_opp (T.opp s) (T.lift (T.opp s).1 ((T.opp s).2 + 2))
    rw [T.opp_opp] at this; rw [fD, this]
  simp only [fDeck, if_neg h4, if_neg h3]
  obtain ⟨o3, o4⟩ := T.fOpp_outer hfg h3 h4
  obtain ⟨t1, t2⟩ := T.transport hfg h3 h4
  obtain ⟨u1, u2⟩ := T.transport hfg o3 o4
  have hM := (T.fM_isDeck (s := s) (T.fOpp s y)).1
  rw [T.psi_fOpp hfg] at u1 u2
  rw [u1, u2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    adjugate_mulVec hM, adjugate_mulVec hM, T.deck_fst, T.deck_snd, t1, t2, Matrix.mulVec_neg]
  exact ⟨rfl, rfl⟩

/-! ## The new faces -/

omit hfg in
theorem fD_lab : lab (T.fD s) = lab (T.lift (T.opp s).1 ((T.opp s).2 + 2)) :=
  (T.deck_isDeck s).2 _ (T.prim _ _)

omit hfg in
theorem fX_lab : lab (T.fX s) = lab (T.lift s.1 (s.2 + 2)) := (T.deck_isDeck _).2 _ (T.prim _ _)

/-- The old faces in the chart of `f`: `γ` takes `g`'s lifts to `(B, −A, D)`. -/
theorem g_chart :
    T.deck s *ᵥ T.lift (T.opp s).1 (T.opp s).2 = T.lift s.1 (s.2 + 1) ∧
    T.deck s *ᵥ T.lift (T.opp s).1 ((T.opp s).2 + 1) = -T.lift s.1 s.2 ∧
    T.deck s *ᵥ T.fX s = -T.lift s.1 (s.2 + 2) :=
  ⟨T.deck_fst s, T.deck_snd s, T.deck_mulVec_opp s _⟩

omit hfg in
/-- The new diagonal is counterclockwise: `0 < det2 C D`. -/
theorem diag_ccw : 0 < det2 (T.lift s.1 (s.2 + 2)) (T.fD s) := by
  have hγ := T.deck_det s
  have k2 : 0 < det2 (-T.lift s.1 s.2) (T.fD s) := by
    rw [fD, ← T.deck_snd s, det2_deck hγ]; have := T.ccw (T.opp s).1 ((T.opp s).2 + 1)
    rwa [fin3_add11] at this
  have k3 : 0 < det2 (T.fD s) (T.lift s.1 (s.2 + 1)) := by
    rw [fD, ← T.deck_fst s, det2_deck hγ]; have := T.ccw (T.opp s).1 ((T.opp s).2 + 2)
    rwa [fin3_add21] at this
  have h1 := T.ccw s.1 s.2
  have h2 := T.ccw s.1 (s.2 + 1); rw [fin3_add11] at h2
  have h3 := T.ccw s.1 (s.2 + 2); rw [fin3_add21] at h3
  exact flip_ccw h1 h2 h3 k2 k3

theorem fLift_prim (h : Fin N.faces.length) (k : Fin 3) : Primitive (T.fLift s h k) := by
  unfold fLift; split_ifs
  · exact (T.prim _ _).mulVec (T.deck_det s)
  · exact T.prim _ _
  · exact (T.prim _ _).mulVec (T.deck_det _)
  all_goals exact T.prim _ _

theorem fLift_ccw (h : Fin N.faces.length) (k : Fin 3) : 0 < det2 (T.fLift s h k) (T.fLift s h (k + 1)) := by
  have hγ := T.deck_det s
  have hδ := T.deck_det (T.opp s)
  by_cases e1 : h = s.1
  · subst e1
    rcases fin3_cases s.2 k with rfl | rfl | rfl
    · rw [T.fLift_fi hfg, T.fLift_f hfg (fin3_ne1 _), ← T.deck_fst s, fD, det2_deck hγ]
      have := T.ccw (T.opp s).1 ((T.opp s).2 + 2); rwa [fin3_add21] at this
    · rw [T.fLift_f hfg (fin3_ne1 _), fin3_add11, T.fLift_f hfg (fin3_ne2 _)]
      have := T.ccw s.1 (s.2 + 1); rwa [fin3_add11] at this
    · rw [T.fLift_f hfg (fin3_ne2 _), fin3_add21, T.fLift_fi hfg]; exact T.diag_ccw
  by_cases e2 : h = (T.opp s).1
  · subst e2
    have hA : T.deck (T.opp s) *ᵥ T.lift s.1 s.2 = T.lift (T.opp s).1 ((T.opp s).2 + 1) := by
      have := T.deck_fst (T.opp s); rwa [T.opp_opp] at this
    rcases fin3_cases (T.opp s).2 k with h0 | h0 | h0 <;> rw [h0]
    · rw [T.fLift_gj hfg, T.fLift_g hfg (fin3_ne1 _), ← hA, fX, det2_deck hδ]
      have := T.ccw s.1 (s.2 + 2); rwa [fin3_add21] at this
    · rw [T.fLift_g hfg (fin3_ne1 _), fin3_add11, T.fLift_g hfg (fin3_ne2 _)]
      have := T.ccw (T.opp s).1 ((T.opp s).2 + 1); rwa [fin3_add11] at this
    · rw [T.fLift_g hfg (fin3_ne2 _), fin3_add21, T.fLift_gj hfg]
      -- `D' = −δ D`, `X = δ C`: `det (D', X) = det (C, D)`
      have hD : T.lift (T.opp s).1 ((T.opp s).2 + 2) = -(T.deck (T.opp s) *ᵥ T.fD s) := by
        have := T.deck_mulVec_opp (T.opp s) (T.lift (T.opp s).1 ((T.opp s).2 + 2))
        rw [T.opp_opp] at this; rw [fD, this, neg_neg]
      rw [hD, fX, det2_neg_left, det2_deck hδ, det2_comm, neg_neg]; exact T.diag_ccw
  · rw [T.fLift_other e1 e2, T.fLift_other e1 e2]; exact T.ccw h k

theorem fLift_oneInf (h : Fin N.faces.length) (k k' : Fin 3)
    (hnew : ¬ (lab (T.lift s.1 (s.2 + 2)) = vinf ∧ lab (T.lift (T.opp s).1 ((T.opp s).2 + 2)) = vinf)) :
    lab (T.fLift s h k) = vinf → lab (T.fLift s h k') = vinf → k = k' := by
  have lB : lab (T.lift (T.opp s).1 (T.opp s).2) = lab (T.lift s.1 (s.2 + 1)) := by
    rw [← T.deck_fst s]; exact ((T.deck_isDeck s).2 _ (T.prim _ _)).symm
  have lA : lab (T.lift (T.opp s).1 ((T.opp s).2 + 1)) = lab (T.lift s.1 s.2) := by
    have := T.deck_fst (T.opp s); rw [T.opp_opp] at this
    rw [← this]; exact (T.deck_isDeck _).2 _ (T.prim _ _)
  have oF := T.oneInf s.1
  have oG := T.oneInf (T.opp s).1
  by_cases e1 : h = s.1
  · subst e1
    have l0 : lab (T.fLift s s.1 s.2) = lab (T.lift (T.opp s).1 ((T.opp s).2 + 2)) := by
      rw [T.fLift_fi hfg, T.fD_lab]
    have l1 : lab (T.fLift s s.1 (s.2 + 1)) = lab (T.lift s.1 (s.2 + 1)) := by rw [T.fLift_f hfg (fin3_ne1 _)]
    have l2 : lab (T.fLift s s.1 (s.2 + 2)) = lab (T.lift s.1 (s.2 + 2)) := by rw [T.fLift_f hfg (fin3_ne2 _)]
    rcases fin3_cases s.2 k with rfl | rfl | rfl <;> rcases fin3_cases s.2 k' with rfl | rfl | rfl <;>
      intro hk hk' <;> first | rfl | skip
    · rw [l0] at hk; rw [l1, ← lB] at hk'; exact absurd (oG _ _ hk hk') (fin3_ne2 _)
    · rw [l0] at hk; rw [l2] at hk'; exact absurd ⟨hk', hk⟩ hnew
    · rw [l1, ← lB] at hk; rw [l0] at hk'; exact absurd (oG _ _ hk' hk) (fin3_ne2 _)
    · rw [l1] at hk; rw [l2] at hk'; exact absurd (oF _ _ hk hk') (fin3_ne21 _).symm
    · rw [l2] at hk; rw [l0] at hk'; exact absurd ⟨hk, hk'⟩ hnew
    · rw [l2] at hk; rw [l1] at hk'; exact absurd (oF _ _ hk hk') (fin3_ne21 _)
  by_cases e2 : h = (T.opp s).1
  · subst e2
    have l0 : lab (T.fLift s (T.opp s).1 (T.opp s).2) = lab (T.lift s.1 (s.2 + 2)) := by
      rw [T.fLift_gj hfg, T.fX_lab]
    have l1 : lab (T.fLift s (T.opp s).1 ((T.opp s).2 + 1)) = lab (T.lift (T.opp s).1 ((T.opp s).2 + 1)) := by
      rw [T.fLift_g hfg (fin3_ne1 _)]
    have l2 : lab (T.fLift s (T.opp s).1 ((T.opp s).2 + 2)) = lab (T.lift (T.opp s).1 ((T.opp s).2 + 2)) := by
      rw [T.fLift_g hfg (fin3_ne2 _)]
    rcases fin3_cases (T.opp s).2 k with h0 | h0 | h0 <;> rcases fin3_cases (T.opp s).2 k' with h0' | h0' | h0' <;>
      rw [h0, h0'] <;> intro hk hk' <;> first | rfl | skip
    · rw [l0] at hk; rw [l1, lA] at hk'; exact absurd (oF _ _ hk hk') (fin3_ne2 _)
    · rw [l0] at hk; rw [l2] at hk'; exact absurd ⟨hk, hk'⟩ hnew
    · rw [l1, lA] at hk; rw [l0] at hk'; exact absurd (oF _ _ hk' hk) (fin3_ne2 _)
    · rw [l1] at hk; rw [l2] at hk'; exact absurd (oG _ _ hk hk') (fin3_ne21 _).symm
    · rw [l2] at hk; rw [l0] at hk'; exact absurd ⟨hk', hk⟩ hnew
    · rw [l2] at hk; rw [l1] at hk'; exact absurd (oG _ _ hk hk') (fin3_ne21 _)
  · rw [T.fLift_other e1 e2, T.fLift_other e1 e2]; exact T.oneInf h k k'

/-! ## Connectivity -/


theorem fOpp_psi (z : Side N.faces.length) : T.fOpp s (T.fPsi s z) = T.fPsi s (T.opp z) := by
  simp only [fOpp]; rw [T.psi_psi hfg]

theorem fAdj_fg : T.fAdj s s.1 (T.opp s).1 := ⟨s.2 + 2, (T.opp s).2 + 2, T.fOpp_f2 hfg⟩
theorem fAdj_gf : T.fAdj s (T.opp s).1 s.1 := ⟨(T.opp s).2 + 2, s.2 + 2, T.fOpp_g2 hfg⟩

theorem near (z : Side N.faces.length) :
    Relation.ReflTransGen (T.fAdj s) z.1 (T.fPsi s z).1 ∧ Relation.ReflTransGen (T.fAdj s) (T.fPsi s z).1 z.1 := by
  have fg := Relation.ReflTransGen.single (T.fAdj_fg hfg)
  have gf := Relation.ReflTransGen.single (T.fAdj_gf hfg)
  by_cases h1 : z = s
  · subst h1; rw [T.psi_s hfg]; exact ⟨fg, gf⟩
  by_cases h2 : z = T.opp s
  · rw [h2, T.psi_opp hfg]; exact ⟨gf, fg⟩
  by_cases h3 : z = ((T.opp s).1, (T.opp s).2 + 2)
  · rw [h3, T.psi_g2 hfg]; exact ⟨gf, fg⟩
  by_cases h4 : z = (s.1, s.2 + 2)
  · rw [h4, T.psi_f2 hfg]; exact ⟨fg, gf⟩
  rw [T.psi_other hfg h1 h2 h3 h4]; exact ⟨.refl, .refl⟩

theorem fConn (x y : Fin N.faces.length) : Relation.ReflTransGen (T.fAdj s) x y := by
  refine Relation.ReflTransGen.lift' id (fun a b hab => ?_) (T.conn x y)
  obtain ⟨k, l, hkl⟩ := hab
  have n1 := (T.near hfg (a, k)).1
  have n2 := (T.near hfg (b, l)).2
  have st : T.fAdj s (T.fPsi s (a, k)).1 (T.fPsi s (b, l)).1 :=
    ⟨(T.fPsi s (a, k)).2, (T.fPsi s (b, l)).2, by rw [Prod.mk.eta, T.fOpp_psi hfg, hkl, Prod.mk.eta]⟩
  exact (n1.tail st).trans n2

/-! ## Corner lengths -/

theorem quad_dets : 0 < det2 (-T.lift s.1 s.2) (T.fD s) ∧ 0 < det2 (T.fD s) (T.lift s.1 (s.2 + 1)) := by
  have hγ := T.deck_det s
  constructor
  · rw [fD, ← T.deck_snd s, det2_deck hγ]; have := T.ccw (T.opp s).1 ((T.opp s).2 + 1)
    rwa [fin3_add11] at this
  · rw [fD, ← T.deck_fst s, det2_deck hγ]; have := T.ccw (T.opp s).1 ((T.opp s).2 + 2)
    rwa [fin3_add21] at this

omit hfg in
theorem sum_fin3 (F : Fin 3 → ℚ) (i : Fin 3) : ∑ k, F k = F i + F (i + 1) + F (i + 2) := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- The corner-length sums at every vertex are kept. -/
theorem fCusp (v : Fin N.V) :
    ∑ c ∈ Finset.univ.filter (fun c : Side N.faces.length => lab (T.fLift s c.1 c.2) = v),
      cornerLen (T.fLift s c.1 c.2) (T.fLift s c.1 (c.2 + 1)) (T.fLift s c.1 (c.2 + 2)) = (N.deg v : ℚ) := by
  rw [← T.cusp v, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  set G' : Fin N.faces.length → ℚ := fun h => ∑ k, if lab (T.fLift s h k) = v then
    cornerLen (T.fLift s h k) (T.fLift s h (k + 1)) (T.fLift s h (k + 2)) else 0
  set G : Fin N.faces.length → ℚ := fun h => ∑ k, if lab (T.lift h k) = v then
    cornerLen (T.lift h k) (T.lift h (k + 1)) (T.lift h (k + 2)) else 0
  suffices hs : ∑ h, (G' h - G h) = 0 by
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hs; exact hs
  rw [Fintype.sum_eq_add s.1 (T.opp s).1 hfg.symm (fun h ⟨h1, h2⟩ => by
    simp only [G', G, T.fLift_other h1 h2, sub_self])]
  -- the twelve corners
  have hγ := T.deck_det s
  set A := T.lift s.1 s.2; set B := T.lift s.1 (s.2 + 1); set C := T.lift s.1 (s.2 + 2)
  set D := T.fD s
  have gB : T.deck s *ᵥ T.lift (T.opp s).1 (T.opp s).2 = B := T.deck_fst s
  have gA : T.deck s *ᵥ T.lift (T.opp s).1 ((T.opp s).2 + 1) = -A := T.deck_snd s
  have gD : T.deck s *ᵥ T.lift (T.opp s).1 ((T.opp s).2 + 2) = D := rfl
  have gX : T.deck s *ᵥ T.fX s = -C := T.deck_mulVec_opp s _
  have lB : lab (T.lift (T.opp s).1 (T.opp s).2) = lab B := by
    rw [← gB]; exact ((T.deck_isDeck s).2 _ (T.prim _ _)).symm
  have lA : lab (T.lift (T.opp s).1 ((T.opp s).2 + 1)) = lab A := by
    have := T.deck_fst (T.opp s); rw [T.opp_opp] at this
    rw [← this]; exact (T.deck_isDeck _).2 _ (T.prim _ _)
  have lD : lab D = lab (T.lift (T.opp s).1 ((T.opp s).2 + 2)) := T.fD_lab
  have lX : lab (T.fX s) = lab C := T.fX_lab
  have cg : ∀ X Y Z, cornerLen X Y Z = cornerLen (T.deck s *ᵥ X) (T.deck s *ᵥ Y) (T.deck s *ᵥ Z) :=
    fun X Y Z => (cornerLen_deck hγ X Y Z).symm
  simp only [G', G]
  rw [sum_fin3 _ s.2, sum_fin3 _ s.2, sum_fin3 _ (T.opp s).2, sum_fin3 _ (T.opp s).2]
  simp only [fin3_add11, fin3_add12, fin3_add21, fin3_add22]
  rw [T.fLift_fi hfg, T.fLift_f hfg (fin3_ne1 _), T.fLift_f hfg (fin3_ne2 _), T.fLift_gj hfg,
    T.fLift_g hfg (fin3_ne1 _), T.fLift_g hfg (fin3_ne2 _)]
  set B' := T.lift (T.opp s).1 (T.opp s).2; set A' := T.lift (T.opp s).1 ((T.opp s).2 + 1)
  set D' := T.lift (T.opp s).1 ((T.opp s).2 + 2); set X := T.fX s
  rw [cg X A' D', cg A' D' X, cg D' X A', cg B' A' D', cg A' D' B', cg D' B' A']
  simp only [gB, gA, gD, gX, lB, lA, lX, ← lD]
  -- the identities
  obtain ⟨k2, k3⟩ := T.quad_dets hfg
  have h1 := T.ccw s.1 s.2
  have h2 := T.ccw s.1 (s.2 + 1); rw [fin3_add11] at h2
  have h3 := T.ccw s.1 (s.2 + 2); rw [fin3_add21] at h3
  have hcd := T.diag_ccw (s := s)
  obtain ⟨i1, i2, i3, i4⟩ := corner_flip h1.ne' h2.ne' h3.ne'
    (by rw [det2_neg_left] at k2; linarith) k3.ne' hcd.ne'
  split_ifs <;> linarith

end relabel

/-! ## The flip -/

variable {s : Side N.faces.length}

/-- **The flip** of side `s` between two different faces, unless the new diagonal joins `vinf` to itself. -/
def flip (s : Side N.faces.length) (hfg : (T.opp s).1 ≠ s.1)
    (hnew : ¬ (lab (T.lift s.1 (s.2 + 2)) = vinf ∧ lab (T.lift (T.opp s).1 ((T.opp s).2 + 2)) = vinf)) :
    ITri N lab vinf where
  lift := T.fLift s
  prim := T.fLift_prim hfg
  ccw := T.fLift_ccw hfg
  opp := T.fOpp s
  opp_opp := T.fOpp_fOpp hfg
  opp_ne := T.fOpp_ne hfg
  deck := T.fDeck s
  deck_isDeck := T.fDeck_isDeck hfg
  deck_fst y := (T.fDeck_eqs hfg y).1
  deck_snd y := (T.fDeck_eqs hfg y).2
  conn := T.fConn hfg
  cusp := T.fCusp hfg
  oneInf h k k' := T.fLift_oneInf hfg h k k' hnew

variable (hfg : (T.opp s).1 ≠ s.1)
  (hnew : ¬ (lab (T.lift s.1 (s.2 + 2)) = vinf ∧ lab (T.lift (T.opp s).1 ((T.opp s).2 + 2)) = vinf))

@[simp] theorem flip_lift : (T.flip s hfg hnew).lift = T.fLift s := rfl
@[simp] theorem flip_opp : (T.flip s hfg hnew).opp = T.fOpp s := rfl

/-- An outer side keeps its length, through the relabelling `ψ`. -/
theorem flip_len_outer (u : Fin N.V → ℝ) {y : Side N.faces.length}
    (h3 : y ≠ ((T.opp s).1, (T.opp s).2 + 2)) (h4 : y ≠ (s.1, s.2 + 2)) :
    (T.flip s hfg hnew).len u y = T.len u (T.fPsi s y) := by
  obtain ⟨t1, t2⟩ := T.transport hfg h3 h4
  have hM := T.fM_isDeck (s := s) y
  simp only [len, st, en, flip_lift, t1, t2, det2_deck hM.1, hM.2 _ (T.prim _ _)]

/-- **Ptolemy** for the new diagonal: `λ(AB) λ(CD) = λ(BC) λ(AD) + λ(CA) λ(DB)`. -/
theorem flip_len_diag (u : Fin N.V → ℝ) :
    T.len u s * (T.flip s hfg hnew).len u (s.1, s.2 + 2) =
      T.len u (s.1, s.2 + 1) * T.len u ((T.opp s).1, (T.opp s).2 + 1) +
      T.len u (s.1, s.2 + 2) * T.len u ((T.opp s).1, (T.opp s).2 + 2) := by
  have hγ := T.deck_det s
  obtain ⟨k2, k3⟩ := T.quad_dets hfg
  have h1 := T.ccw s.1 s.2
  have h2 := T.ccw s.1 (s.2 + 1); rw [fin3_add11] at h2
  have h3 := T.ccw s.1 (s.2 + 2); rw [fin3_add21] at h3
  have hcd := T.diag_ccw (s := s)
  -- the sides of `g` in the chart of `f`
  have dA : det2 (T.lift (T.opp s).1 ((T.opp s).2 + 1)) (T.lift (T.opp s).1 ((T.opp s).2 + 1 + 1)) =
      det2 (-T.lift s.1 s.2) (T.fD s) := by
    rw [fin3_add11, fD, ← T.deck_snd s, det2_deck hγ]
  have dB : det2 (T.lift (T.opp s).1 ((T.opp s).2 + 2)) (T.lift (T.opp s).1 ((T.opp s).2 + 2 + 1)) =
      det2 (T.fD s) (T.lift s.1 (s.2 + 1)) := by
    rw [fin3_add21, fD, ← T.deck_fst s, det2_deck hγ]
  have lB : lab (T.lift (T.opp s).1 (T.opp s).2) = lab (T.lift s.1 (s.2 + 1)) := by
    rw [← T.deck_fst s]; exact ((T.deck_isDeck s).2 _ (T.prim _ _)).symm
  have lA : lab (T.lift (T.opp s).1 ((T.opp s).2 + 1)) = lab (T.lift s.1 s.2) := by
    have := T.deck_fst (T.opp s); rw [T.opp_opp] at this
    rw [← this]; exact (T.deck_isDeck _).2 _ (T.prim _ _)
  simp only [len, st, en, flip_lift]
  rw [T.fLift_f hfg (fin3_ne2 _), fin3_add21, T.fLift_fi hfg, dA, dB, fin3_add11, fin3_add21, fin3_add11, lA, lB, T.fD_lab]
  have hp : det2 (T.lift s.1 s.2) (T.lift s.1 (s.2 + 1)) * det2 (T.lift s.1 (s.2 + 2)) (T.fD s) =
      det2 (T.lift s.1 (s.2 + 1)) (T.lift s.1 (s.2 + 2)) * det2 (-T.lift s.1 s.2) (T.fD s) +
      det2 (T.lift s.1 (s.2 + 2)) (T.lift s.1 s.2) * det2 (T.fD s) (T.lift s.1 (s.2 + 1)) := by
    simp only [det2, Pi.neg_apply]; ring
  rw [abs_of_pos (by exact_mod_cast h1 : (0 : ℝ) < _), abs_of_pos (by exact_mod_cast hcd : (0 : ℝ) < _),
    abs_of_pos (by exact_mod_cast h2 : (0 : ℝ) < _), abs_of_pos (by exact_mod_cast k2 : (0 : ℝ) < _),
    abs_of_pos (by exact_mod_cast h3 : (0 : ℝ) < _), abs_of_pos (by exact_mod_cast k3 : (0 : ℝ) < _)]
  have hp' : (det2 (T.lift s.1 s.2) (T.lift s.1 (s.2 + 1)) : ℝ) * det2 (T.lift s.1 (s.2 + 2)) (T.fD s) =
      det2 (T.lift s.1 (s.2 + 1)) (T.lift s.1 (s.2 + 2)) * det2 (-T.lift s.1 s.2) (T.fD s) +
      det2 (T.lift s.1 (s.2 + 2)) (T.lift s.1 s.2) * det2 (T.fD s) (T.lift s.1 (s.2 + 1)) := by exact_mod_cast hp
  set a := u (lab (T.lift s.1 s.2)); set b := u (lab (T.lift s.1 (s.2 + 1)))
  set c := u (lab (T.lift s.1 (s.2 + 2))); set d := u (lab (T.lift (T.opp s).1 ((T.opp s).2 + 2)))
  have q1 : exp ((a + b) / 2) * exp ((c + d) / 2) = exp ((a + b + c + d) / 2) := by
    rw [← exp_add]; congr 1; ring
  have q2 : exp ((b + c) / 2) * exp ((a + d) / 2) = exp ((a + b + c + d) / 2) := by
    rw [← exp_add]; congr 1; ring
  have q3 : exp ((c + a) / 2) * exp ((d + b) / 2) = exp ((a + b + c + d) / 2) := by
    rw [← exp_add]; congr 1; ring
  set P := (det2 (T.lift s.1 s.2) (T.lift s.1 (s.2 + 1)) : ℝ)
  set Q := (det2 (T.lift s.1 (s.2 + 2)) (T.fD s) : ℝ)
  set R := (det2 (T.lift s.1 (s.2 + 1)) (T.lift s.1 (s.2 + 2)) : ℝ)
  set S := (det2 (-T.lift s.1 s.2) (T.fD s) : ℝ)
  set U := (det2 (T.lift s.1 (s.2 + 2)) (T.lift s.1 s.2) : ℝ)
  set W := (det2 (T.fD s) (T.lift s.1 (s.2 + 1)) : ℝ)
  calc P * exp ((a + b) / 2) * (Q * exp ((c + d) / 2)) = P * Q * (exp ((a + b) / 2) * exp ((c + d) / 2)) := by
        ring
    _ = (R * S + U * W) * exp ((a + b + c + d) / 2) := by rw [q1, hp']
    _ = R * S * (exp ((b + c) / 2) * exp ((a + d) / 2)) + U * W * (exp ((c + a) / 2) * exp ((d + b) / 2)) := by
        rw [q2, q3]; ring
    _ = R * exp ((b + c) / 2) * (S * exp ((a + d) / 2)) + U * exp ((c + a) / 2) * (W * exp ((d + b) / 2)) := by
        ring

end ITri

end IdealPrime.Core
