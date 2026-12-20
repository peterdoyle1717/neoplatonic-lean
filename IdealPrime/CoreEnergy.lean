import IdealPrime.CoreMap

/-!
# The variational core, packet C4: the energy

G1 spec `notes/g1-specs/2026-11-06-idealprime-core-c4.md` (audit APPROVE WITH FIXES). For an `ITri` and a
decoration `u`, `x u s = log (len u s)` (`x_eq`), and

  `energy u = 2 Σ_{off faces} triF − π Σ_{off sides} x + 2π Σ_{v ≠ vinf} u v`

(arch2's `−2π Σ_{E°} log λ`, as two sides per edge). Counts: `card_off_add`, `card_offSide_add`, `euler_off`
(`χ(T°) = 1`), `deg₁_eq` (`deg₁ = deg₂ + k`); scaling `energy_shift`; the split `energy_eq` into log determinants
and `Σ c_v u_v`; the gradient `hasDerivAt_energy` (`∂_v E = c_v`, at strict points); `continuous_energy`;
`energy_update_vinf`; `coef_eq_spoke` (`c_v = π (2 − k_v) − Θ_v`); `triF_degenerate` (`triF = π x₃` on a flat face).
-/

namespace IdealPrime.Core

open IdealPrime Real Finset

/-- `u + h` off `vinf`. -/
def shiftOff {V : ℕ} (vinf : Fin V) (u : Fin V → ℝ) (h : ℝ) : Fin V → ℝ :=
  fun v => if v = vinf then u v else u v + h

namespace ITri

variable {N : Net} {lab : Z2 → Fin N.V} {vinf : Fin N.V} (T : ITri N lab vinf)

/-- An off face: no corner at `vinf`. -/
def IsOff (f : Fin N.faces.length) : Prop := ∀ i, T.vert (f, i) ≠ vinf

/-- A side with both ends off `vinf` (an `E°` dart). -/
def IsOffSide (s : Side N.faces.length) : Prop := T.vert s ≠ vinf ∧ T.vert (s.1, s.2 + 1) ≠ vinf

/-- A spoke dart out of an off vertex. -/
def IsSpoke (s : Side N.faces.length) : Prop := T.vert s ≠ vinf ∧ T.vert (s.1, s.2 + 1) = vinf

instance (f) : Decidable (T.IsOff f) := by unfold IsOff; infer_instance
instance (s) : Decidable (T.IsOffSide s) := by unfold IsOffSide; infer_instance
instance (s) : Decidable (T.IsSpoke s) := by unfold IsSpoke; infer_instance

/-- The number of corners at `vinf`. -/
def nInf : ℕ := #{c : Side N.faces.length | T.vert c = vinf}

theorem fin3_ne_add1 (i : Fin 3) : i ≠ i + 1 := by fin_cases i <;> decide
theorem fin3_ne_add2 (i : Fin 3) : i ≠ i + 2 := by fin_cases i <;> decide
theorem fin3_add1_ne_add2 (i : Fin 3) : i + 1 ≠ i + 2 := by fin_cases i <;> decide
theorem f3_add21 (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> decide
theorem f3_add12 (i : Fin 3) : i + 1 + 2 = i := by fin_cases i <;> decide
theorem fin3_cases3 (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> decide

/-- Faces with a `vinf` corner correspond to `vinf` corners. -/
theorem card_off_add : #{f : Fin N.faces.length | T.IsOff f} + T.nInf = N.faces.length := by
  have h : T.nInf = #{f : Fin N.faces.length | ¬T.IsOff f} := by
    unfold nInf
    refine Finset.card_nbij (fun c => c.1) ?_ ?_ ?_
    · intro c hc
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, IsOff, not_forall, not_not] at hc ⊢
      exact ⟨c.2, hc⟩
    · intro c hc c' hc' h
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hc hc' h
      have hc'' : lab (T.lift c.1 c'.2) = vinf := by rw [h]; exact hc'
      exact Prod.ext h (T.oneInf c.1 c.2 c'.2 hc hc'')
    · intro f hf
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, IsOff, not_forall, not_not] at hf
      obtain ⟨i, hi⟩ := hf
      exact ⟨(f, i), by simpa using hi, rfl⟩
  rw [h, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- The sides with a `vinf` end: `2 nInf` of them. -/
theorem card_offSide_add : #{s : Side N.faces.length | T.IsOffSide s} + 2 * T.nInf = 3 * N.faces.length := by
  have hend : #{s : Side N.faces.length | T.vert (s.1, s.2 + 1) = vinf} = T.nInf := by
    unfold nInf
    refine Finset.card_nbij (fun s => (s.1, s.2 + 1)) ?_ ?_ ?_
    · intro s hs; simpa using hs
    · intro s _ s' _ h
      simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2
    · intro c hc
      exact ⟨(c.1, c.2 - 1), by simpa using hc, by simp⟩
  have hdisj : Disjoint (univ.filter fun s : Side N.faces.length => T.vert s = vinf)
      (univ.filter fun s : Side N.faces.length => T.vert (s.1, s.2 + 1) = vinf) := by
    rw [Finset.disjoint_filter]
    intro s _ h1 h2
    exact fin3_ne_add1 s.2 (T.oneInf s.1 s.2 (s.2 + 1) h1 h2)
  have hnot : (univ.filter fun s : Side N.faces.length => ¬T.IsOffSide s) =
      (univ.filter fun s : Side N.faces.length => T.vert s = vinf) ∪
        (univ.filter fun s : Side N.faces.length => T.vert (s.1, s.2 + 1) = vinf) := by
    ext s; simp only [mem_filter, mem_univ, true_and, mem_union, IsOffSide, not_and_or, not_not]
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Side N.faces.length))) T.IsOffSide
  rw [hnot, Finset.card_union_of_disjoint hdisj, hend, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at this
  unfold nInf at this ⊢
  linarith

/-- `χ(T°) = 1`: `F° − E° + V° = 1`, from `F + 4 = 2V`. -/
theorem euler_off (hF : N.faces.length + 4 = 2 * N.V) :
    2 * #{f : Fin N.faces.length | T.IsOff f} + 2 * (N.V - 1) = #{s : Side N.faces.length | T.IsOffSide s} + 2 := by
  have h1 := T.card_off_add
  have h2 := T.card_offSide_add
  omega

/-- `E°` darts out of `v`. -/
def deg₁ (v : Fin N.V) : ℕ := #{s : Side N.faces.length | T.IsOffSide s ∧ T.vert s = v}
/-- Corners at `v` in off faces. -/
def deg₂ (v : Fin N.V) : ℕ := #{c : Side N.faces.length | T.IsOff c.1 ∧ T.vert c = v}
/-- Spokes at `v` (darts from `v` to `vinf`). -/
def nSpoke (v : Fin N.V) : ℕ := #{s : Side N.faces.length | T.IsSpoke s ∧ T.vert s = v}

/-- **(Cnt)** `deg₁ = deg₂ + k` at an off vertex. -/
theorem deg₁_eq (hF : FareyLabelling N lab) {v : Fin N.V} (hv : v ≠ vinf) :
    T.deg₁ v = T.deg₂ v + T.nSpoke v := by
  set C := univ.filter fun c : Side N.faces.length => T.vert c = v
  -- split by the label at the end
  have h1 : T.deg₁ v + T.nSpoke v = #C := by
    have := Finset.card_filter_add_card_filter_not (s := C) fun c => T.vert (c.1, c.2 + 1) = vinf
    rw [← this, add_comm]; unfold deg₁ nSpoke; congr 2
    · ext c; simp only [C, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨-, h⟩, rfl⟩; exact ⟨rfl, h⟩
      · rintro ⟨rfl, h⟩; exact ⟨⟨hv, h⟩, rfl⟩
    · ext c; simp only [C, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨-, h⟩, rfl⟩; exact ⟨rfl, h⟩
      · rintro ⟨rfl, h⟩; exact ⟨⟨hv, h⟩, rfl⟩
  -- split by the face
  have hprev : #{c : Side N.faces.length | T.vert c = v ∧ T.vert (c.1, c.2 + 2) = vinf} = T.nSpoke v := by
    unfold nSpoke
    refine Finset.card_nbij (fun c => T.opp (c.1, c.2 + 2)) ?_ ?_ ?_
    · intro c hc
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, IsSpoke] at hc ⊢
      have e1 := T.lab_opp_st (c.1, c.2 + 2)
      have e2 := T.lab_opp_en hF (c.1, c.2 + 2)
      simp only [st, en, f3_add21] at e1 e2
      simp only [vert] at hc ⊢
      rw [e1, e2]; exact ⟨⟨hc.1 ▸ hv, hc.2⟩, hc.1⟩
    · intro c _ c' _ h
      have h' := congrArg T.opp h; simp only [T.opp_opp, Prod.mk.injEq, add_left_inj] at h'
      exact Prod.ext h'.1 h'.2
    · intro s hs
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, IsSpoke] at hs
      have e1 := T.lab_opp_st s
      have e2 := T.lab_opp_en hF s
      simp only [st, en] at e1 e2
      refine ⟨((T.opp s).1, (T.opp s).2 + 1), ?_, ?_⟩
      · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, vert, f3_add12]
        rw [e2, e1]; exact ⟨hs.2, hs.1.2⟩
      · simp only [f3_add12, Prod.mk.eta, T.opp_opp]
  have hnext : #{c : Side N.faces.length | T.vert c = v ∧ T.vert (c.1, c.2 + 1) = vinf} = T.nSpoke v := by
    unfold nSpoke; congr 1; ext c
    simp only [mem_filter, mem_univ, true_and, IsSpoke]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨⟨hv, h⟩, rfl⟩
    · rintro ⟨⟨-, h⟩, rfl⟩; exact ⟨rfl, h⟩
  have hdisj : Disjoint (univ.filter fun c : Side N.faces.length => T.vert c = v ∧ T.vert (c.1, c.2 + 1) = vinf)
      (univ.filter fun c : Side N.faces.length => T.vert c = v ∧ T.vert (c.1, c.2 + 2) = vinf) := by
    rw [Finset.disjoint_filter]
    intro c _ h1 h2
    exact fin3_add1_ne_add2 c.2 (T.oneInf c.1 _ _ h1.2 h2.2)
  have hsplit : C.filter (fun c => ¬T.IsOff c.1) =
      (univ.filter fun c : Side N.faces.length => T.vert c = v ∧ T.vert (c.1, c.2 + 1) = vinf) ∪
        (univ.filter fun c : Side N.faces.length => T.vert c = v ∧ T.vert (c.1, c.2 + 2) = vinf) := by
    ext c
    simp only [C, mem_filter, mem_univ, true_and, mem_union, IsOff, not_forall, not_not]
    constructor
    · rintro ⟨rfl, j, hj⟩
      rcases fin3_cases3 c.2 j with rfl | rfl | rfl
      · exact absurd hj hv
      · exact Or.inl ⟨rfl, hj⟩
      · exact Or.inr ⟨rfl, hj⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact ⟨rfl, _, h⟩
      · exact ⟨rfl, _, h⟩
  have h2 : T.deg₂ v + 2 * T.nSpoke v = #C := by
    have := Finset.card_filter_add_card_filter_not (s := C) fun c => T.IsOff c.1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hnext, hprev] at this
    have hd : T.deg₂ v = #(C.filter fun c => T.IsOff c.1) := by
      unfold deg₂; congr 1; ext c; simp only [C, mem_filter, mem_univ, true_and]; tauto
    omega
  omega

/-! ## The energy -/

/-- The log lambda length of side `s`. -/
noncomputable def x (u : Fin N.V → ℝ) (s : Side N.faces.length) : ℝ := Real.log (T.len u s)

/-- The log determinant of side `s`. -/
noncomputable def ell (s : Side N.faces.length) : ℝ := Real.log |(det2 (T.st s) (T.en s) : ℝ)|

theorem x_eq (u : Fin N.V → ℝ) (s : Side N.faces.length) :
    T.x u s = T.ell s + (u (lab (T.st s)) + u (lab (T.en s))) / 2 := by
  have hd : (det2 (T.st s) (T.en s) : ℝ) ≠ 0 := by exact_mod_cast (T.ccw s.1 s.2).ne'
  unfold x len ell
  rw [Real.log_mul (abs_ne_zero.2 hd) (Real.exp_pos _).ne', Real.log_exp]

/-- The angle at corner `c`, opposite side `c + 1`. -/
noncomputable def ang (u : Fin N.V → ℝ) (c : Side N.faces.length) : ℝ :=
  triAng (T.x u (c.1, c.2 + 1)) (T.x u (c.1, c.2 + 2)) (T.x u c)

/-- Face `f` satisfies the strict triangle inequalities. -/
def Strict (u : Fin N.V → ℝ) (f : Fin N.faces.length) : Prop :=
  TriIneq (T.x u (f, 0)) (T.x u (f, 1)) (T.x u (f, 2))

noncomputable def faceF (u : Fin N.V → ℝ) (f : Fin N.faces.length) : ℝ :=
  triF (T.x u (f, 0)) (T.x u (f, 1)) (T.x u (f, 2))

/-- The energy `E_T(u) = 2 Σ_{off faces} triF − π Σ_{off sides} x + 2π Σ_{v ≠ vinf} u v`. -/
noncomputable def energy (u : Fin N.V → ℝ) : ℝ :=
  2 * ∑ f ∈ univ.filter T.IsOff, T.faceF u f - π * ∑ s ∈ univ.filter T.IsOffSide, T.x u s +
    2 * π * ∑ v ∈ univ.filter (· ≠ vinf), u v

theorem continuous_x (s : Side N.faces.length) : Continuous fun u : Fin N.V → ℝ => T.x u s := by
  simp only [x_eq]; fun_prop

theorem continuous_faceF (f : Fin N.faces.length) : Continuous fun u : Fin N.V → ℝ => T.faceF u f := by
  have h : Continuous fun u : Fin N.V → ℝ => (T.x u (f, 0), T.x u (f, 1), T.x u (f, 2)) :=
    (T.continuous_x _).prodMk ((T.continuous_x _).prodMk (T.continuous_x _))
  refine (continuous_triF.comp h).congr fun u => ?_
  simp only [Function.comp_apply, faceF]

theorem continuous_energy : Continuous T.energy := by
  unfold energy
  refine ((continuous_const.mul (continuous_finset_sum _ fun f _ => T.continuous_faceF f)).sub
    (continuous_const.mul (continuous_finset_sum _ fun s _ => T.continuous_x s))).add
    (continuous_const.mul (continuous_finset_sum _ fun v _ => continuous_apply v))

theorem x_shift (u : Fin N.V → ℝ) (h : ℝ) {s : Side N.faces.length} (hs : T.IsOffSide s) :
    T.x (shiftOff vinf u h) s = T.x u s + h := by
  rw [T.x_eq, T.x_eq]
  have h1 : lab (T.st s) ≠ vinf := hs.1
  have h2 : lab (T.en s) ≠ vinf := hs.2
  simp only [shiftOff, if_neg h1, if_neg h2]; ring

theorem isOffSide_of_isOff {f : Fin N.faces.length} (hf : T.IsOff f) (i : Fin 3) : T.IsOffSide (f, i) :=
  ⟨hf i, hf (i + 1)⟩

omit T in
theorem card_ne (v₀ : Fin N.V) : #{v : Fin N.V | v ≠ v₀} = N.V - 1 := by
  rw [Finset.filter_ne' univ v₀, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- **(Sc)** Scaling off `vinf`: `E(u + h) = E(u) + 2πh`, when every off face is strict. -/
theorem energy_shift (hF : N.faces.length + 4 = 2 * N.V) {u : Fin N.V → ℝ} (hS : ∀ f, T.IsOff f → T.Strict u f)
    (h : ℝ) : T.energy (shiftOff vinf u h) = T.energy u + 2 * π * h := by
  have hface : ∀ f ∈ univ.filter T.IsOff, T.faceF (shiftOff vinf u h) f = T.faceF u f + π * h := by
    intro f hf
    have hf' := (mem_filter.1 hf).2
    unfold faceF
    rw [T.x_shift u h (T.isOffSide_of_isOff hf' 0), T.x_shift u h (T.isOffSide_of_isOff hf' 1),
      T.x_shift u h (T.isOffSide_of_isOff hf' 2), triF_add (hS f hf') h]
  have hside : ∀ s ∈ univ.filter T.IsOffSide, T.x (shiftOff vinf u h) s = T.x u s + h :=
    fun s hs => T.x_shift u h (mem_filter.1 hs).2
  have hvert : ∀ v ∈ univ.filter (· ≠ vinf), shiftOff vinf u h v = u v + h := by
    intro v hv; simp only [shiftOff, if_neg (mem_filter.1 hv).2]
  have he := T.euler_off hF
  rw [← card_ne vinf] at he
  have he' : (2 * #{f : Fin N.faces.length | T.IsOff f} + 2 * #{v : Fin N.V | v ≠ vinf} : ℝ) =
      #{s : Side N.faces.length | T.IsOffSide s} + 2 := by exact_mod_cast he
  unfold energy
  rw [Finset.sum_congr rfl hface, Finset.sum_congr rfl hside, Finset.sum_congr rfl hvert, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  linear_combination π * h * he'

omit T in
theorem triAng_sum {x₁ x₂ x₃ : ℝ} (h : TriIneq x₁ x₂ x₃) :
    triAng x₁ x₂ x₃ + triAng x₂ x₃ x₁ + triAng x₃ x₁ x₂ = π :=
  ((triIneq_iff _ _ _).1 h).angOpp_sum

theorem ang_0 (u : Fin N.V → ℝ) (f : Fin N.faces.length) :
    T.ang u (f, 0) = triAng (T.x u (f, 1)) (T.x u (f, 2)) (T.x u (f, 0)) := rfl
theorem ang_1 (u : Fin N.V → ℝ) (f : Fin N.faces.length) :
    T.ang u (f, 1) = triAng (T.x u (f, 2)) (T.x u (f, 0)) (T.x u (f, 1)) := rfl
theorem ang_2 (u : Fin N.V → ℝ) (f : Fin N.faces.length) :
    T.ang u (f, 2) = triAng (T.x u (f, 0)) (T.x u (f, 1)) (T.x u (f, 2)) := rfl

/-- Per face: weighting each side's angle by its two ends gives `π − angle` at each corner. -/
theorem face_split {u : Fin N.V → ℝ} {f : Fin N.faces.length} (hS : T.Strict u f) (w : Fin N.V → ℝ) :
    triAng (T.x u (f, 0)) (T.x u (f, 1)) (T.x u (f, 2)) * (w (T.vert (f, 0)) + w (T.vert (f, 1))) +
      triAng (T.x u (f, 1)) (T.x u (f, 2)) (T.x u (f, 0)) * (w (T.vert (f, 1)) + w (T.vert (f, 2))) +
      triAng (T.x u (f, 2)) (T.x u (f, 0)) (T.x u (f, 1)) * (w (T.vert (f, 2)) + w (T.vert (f, 0))) =
    ∑ i, w (T.vert (f, i)) * (π - T.ang u (f, i)) := by
  have hs := triAng_sum hS
  rw [Fin.sum_univ_three, T.ang_0, T.ang_1, T.ang_2]
  linear_combination (w (T.vert (f, 0)) + w (T.vert (f, 1)) + w (T.vert (f, 2))) * hs

/-- The log-determinant part of an off face (the first terms of (Id)). -/
noncomputable def faceL (u : Fin N.V → ℝ) (f : Fin N.faces.length) : ℝ :=
  2 * (triAng (T.x u (f, 0)) (T.x u (f, 1)) (T.x u (f, 2)) * T.ell (f, 0) +
      triAng (T.x u (f, 1)) (T.x u (f, 2)) (T.x u (f, 0)) * T.ell (f, 1) +
      triAng (T.x u (f, 2)) (T.x u (f, 0)) (T.x u (f, 1)) * T.ell (f, 2)) +
    2 * (lob (triAng (T.x u (f, 0)) (T.x u (f, 1)) (T.x u (f, 2))) +
      lob (triAng (T.x u (f, 1)) (T.x u (f, 2)) (T.x u (f, 0))) +
      lob (triAng (T.x u (f, 2)) (T.x u (f, 0)) (T.x u (f, 1))))

theorem faceF_split {u : Fin N.V → ℝ} {f : Fin N.faces.length} (hS : T.Strict u f) :
    2 * T.faceF u f = T.faceL u f + ∑ i, u (T.vert (f, i)) * (π - T.ang u (f, i)) := by
  rw [← T.face_split hS u]
  have e0 := T.x_eq u (f, 0); have e1 := T.x_eq u (f, 1); have e2 := T.x_eq u (f, 2)
  simp only [st, en] at e0 e1 e2
  have h01 : ((0 : Fin 3) + 1) = 1 := rfl
  have h11 : ((1 : Fin 3) + 1) = 2 := rfl
  have h21 : ((2 : Fin 3) + 1) = 0 := rfl
  rw [h01] at e0; rw [h11] at e1; rw [h21] at e2
  unfold faceF faceL triF
  simp only [vert]
  set A := triAng (T.x u (f, 0)) (T.x u (f, 1)) (T.x u (f, 2))
  set B := triAng (T.x u (f, 1)) (T.x u (f, 2)) (T.x u (f, 0))
  set C := triAng (T.x u (f, 2)) (T.x u (f, 0)) (T.x u (f, 1))
  rw [e0, e1, e2]; ring

/-- The total off angle at `v`. -/
noncomputable def Θ (u : Fin N.V → ℝ) (v : Fin N.V) : ℝ :=
  ∑ c ∈ univ.filter (fun c : Side N.faces.length => T.IsOff c.1 ∧ T.vert c = v), T.ang u c

/-- `∂_v E = π (deg₂ − deg₁ + 2) − Θ`. -/
noncomputable def coef (u : Fin N.V → ℝ) (v : Fin N.V) : ℝ :=
  π * ((T.deg₂ v : ℝ) - T.deg₁ v + 2) - T.Θ u v

/-- Corners of off faces, summed by label. -/
theorem sum_corners (u w : Fin N.V → ℝ) :
    ∑ f ∈ univ.filter T.IsOff, ∑ i, w (T.vert (f, i)) * (π - T.ang u (f, i)) =
      ∑ v ∈ univ.filter (· ≠ vinf), w v * (π * T.deg₂ v - T.Θ u v) := by
  have hprod : ∑ f ∈ univ.filter T.IsOff, ∑ i, w (T.vert (f, i)) * (π - T.ang u (f, i)) =
      ∑ c ∈ univ.filter (fun c : Side N.faces.length => T.IsOff c.1), w (T.vert c) * (π - T.ang u c) := by
    rw [← Finset.sum_product']
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext c; simp
  rw [hprod, ← Finset.sum_fiberwise_of_maps_to (g := T.vert) (t := univ.filter (· ≠ vinf))]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.filter_filter]
    have : ∀ c ∈ univ.filter (fun c : Side N.faces.length => T.IsOff c.1 ∧ T.vert c = v),
        w (T.vert c) * (π - T.ang u c) = w v * π - w v * T.ang u c := by
      intro c hc; rw [(mem_filter.1 hc).2.2]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, nsmul_eq_mul]
    unfold Θ deg₂; ring
  · intro c hc; simp only [mem_filter, mem_univ, true_and] at hc ⊢; exact hc c.2

theorem vert_opp (s : Side N.faces.length) : T.vert (T.opp s) = T.vert (s.1, s.2 + 1) := T.lab_opp_st s

theorem vert_opp_next (hF : FareyLabelling N lab) (s : Side N.faces.length) :
    T.vert ((T.opp s).1, (T.opp s).2 + 1) = T.vert s := T.lab_opp_en hF s

theorem isOffSide_opp (hF : FareyLabelling N lab) (s : Side N.faces.length) :
    T.IsOffSide (T.opp s) ↔ T.IsOffSide s := by
  unfold IsOffSide; rw [T.vert_opp, T.vert_opp_next hF]; tauto

theorem x_opp (hF : FareyLabelling N lab) (u : Fin N.V → ℝ) (s : Side N.faces.length) :
    T.x u (T.opp s) = T.x u s := by unfold x; rw [T.len_opp hF]

/-- Ends of off sides: `opp` exchanges starts and ends. -/
theorem sum_offSide_en (hF : FareyLabelling N lab) (w : Fin N.V → ℝ) :
    ∑ s ∈ univ.filter T.IsOffSide, w (T.vert (s.1, s.2 + 1)) = ∑ s ∈ univ.filter T.IsOffSide, w (T.vert s) := by
  refine Finset.sum_nbij' T.opp T.opp ?_ ?_ (fun s _ => T.opp_opp s) (fun s _ => T.opp_opp s) ?_
  · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact (T.isOffSide_opp hF s).2 hs
  · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact (T.isOffSide_opp hF s).2 hs
  · intro s _; rw [T.vert_opp]

theorem sum_offSide_st (w : Fin N.V → ℝ) :
    ∑ s ∈ univ.filter T.IsOffSide, w (T.vert s) = ∑ v ∈ univ.filter (· ≠ vinf), w v * T.deg₁ v := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := T.vert) (t := univ.filter (· ≠ vinf))]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.filter_filter]
    have : ∀ s ∈ univ.filter (fun s : Side N.faces.length => T.IsOffSide s ∧ T.vert s = v),
        w (T.vert s) = w v := fun s hs => by rw [(mem_filter.1 hs).2.2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact hs.1

theorem sum_offSide_half (hF : FareyLabelling N lab) (w : Fin N.V → ℝ) :
    ∑ s ∈ univ.filter T.IsOffSide, (w (T.vert s) + w (T.vert (s.1, s.2 + 1))) / 2 =
      ∑ v ∈ univ.filter (· ≠ vinf), w v * T.deg₁ v := by
  rw [← Finset.sum_div, Finset.sum_add_distrib, T.sum_offSide_en hF, ← T.sum_offSide_st]; ring

theorem x_eq' (u : Fin N.V → ℝ) (s : Side N.faces.length) :
    T.x u s = T.ell s + (u (T.vert s) + u (T.vert (s.1, s.2 + 1))) / 2 := T.x_eq u s

/-- **(Id)** The energy split into log determinants and the linear part `Σ c_v u_v`. -/
theorem energy_eq (hF : FareyLabelling N lab) {u : Fin N.V → ℝ} (hS : ∀ f, T.IsOff f → T.Strict u f) :
    T.energy u = ∑ f ∈ univ.filter T.IsOff, T.faceL u f - π * ∑ s ∈ univ.filter T.IsOffSide, T.ell s +
      ∑ v ∈ univ.filter (· ≠ vinf), T.coef u v * u v := by
  have h1 : 2 * ∑ f ∈ univ.filter T.IsOff, T.faceF u f = ∑ f ∈ univ.filter T.IsOff, T.faceL u f +
      ∑ v ∈ univ.filter (· ≠ vinf), u v * (π * T.deg₂ v - T.Θ u v) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun f hf => T.faceF_split (hS f (mem_filter.1 hf).2),
      Finset.sum_add_distrib, T.sum_corners]
  have h2 : ∑ s ∈ univ.filter T.IsOffSide, T.x u s = ∑ s ∈ univ.filter T.IsOffSide, T.ell s +
      ∑ v ∈ univ.filter (· ≠ vinf), u v * T.deg₁ v := by
    rw [Finset.sum_congr rfl fun s _ => T.x_eq' u s, Finset.sum_add_distrib, T.sum_offSide_half hF]
  have h3 : ∑ v ∈ univ.filter (· ≠ vinf), T.coef u v * u v =
      ∑ v ∈ univ.filter (· ≠ vinf), u v * (π * T.deg₂ v - T.Θ u v) -
        π * ∑ v ∈ univ.filter (· ≠ vinf), u v * T.deg₁ v + 2 * π * ∑ v ∈ univ.filter (· ≠ vinf), u v := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold coef; ring
  unfold energy; rw [h1, h2, h3]; ring

omit T in
theorem sum_single {v : Fin N.V} (hv : v ≠ vinf) (X : Fin N.V → ℝ) :
    ∑ w ∈ univ.filter (· ≠ vinf), (Pi.single v (1 : ℝ) : Fin N.V → ℝ) w * X w = X v := by
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hw; simp [hw]
  · intro h; simp [hv] at h

theorem x_line (u e : Fin N.V → ℝ) (s : Side N.faces.length) (t : ℝ) :
    T.x (u + t • e) s = T.x u s + t * ((e (T.vert s) + e (T.vert (s.1, s.2 + 1))) / 2) := by
  rw [T.x_eq', T.x_eq']; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **(grad)** `∂_v E = c_v` at a point where every off face is strict. -/
theorem hasDerivAt_energy (hF : FareyLabelling N lab) {u : Fin N.V → ℝ} (hS : ∀ f, T.IsOff f → T.Strict u f)
    {v : Fin N.V} (hv : v ≠ vinf) :
    HasDerivAt (fun t : ℝ => T.energy (u + t • (Pi.single v 1 : Fin N.V → ℝ))) (T.coef u v) 0 := by
  set e : Fin N.V → ℝ := Pi.single v 1
  set a : Side N.faces.length → ℝ := fun s => (e (T.vert s) + e (T.vert (s.1, s.2 + 1))) / 2
  have line : ∀ (c k : ℝ), HasDerivAt (fun t : ℝ => c + t * k) k 0 := fun c k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const k).const_add c
  have hface : ∀ f ∈ univ.filter T.IsOff, HasDerivAt (fun t : ℝ => T.faceF (u + t • e) f)
      (triAng (T.x u (f, 0)) (T.x u (f, 1)) (T.x u (f, 2)) * a (f, 0) +
        triAng (T.x u (f, 1)) (T.x u (f, 2)) (T.x u (f, 0)) * a (f, 1) +
        triAng (T.x u (f, 2)) (T.x u (f, 0)) (T.x u (f, 1)) * a (f, 2)) 0 := by
    intro f hf
    have := triF_hasDerivAt_line (a (f, 0)) (a (f, 1)) (a (f, 2)) (hS f (mem_filter.1 hf).2)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [faceF, T.x_line u e, a]
  have hside : ∀ s ∈ univ.filter T.IsOffSide, HasDerivAt (fun t : ℝ => T.x (u + t • e) s) (a s) 0 := by
    intro s _; simp only [T.x_line u e]; exact line _ _
  have hvert : ∀ w ∈ univ.filter (· ≠ vinf), HasDerivAt (fun t : ℝ => (u + t • e) w) (e w) 0 := by
    intro w _; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact line _ _
  have hd := (((HasDerivAt.sum hface).const_mul 2).sub ((HasDerivAt.sum hside).const_mul π)).add
    ((HasDerivAt.sum hvert).const_mul (2 * π))
  convert hd using 1
  · funext t; simp only [energy, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  -- the value
  have h1 : ∀ f ∈ univ.filter T.IsOff,
      triAng (T.x u (f, 0)) (T.x u (f, 1)) (T.x u (f, 2)) * a (f, 0) +
        triAng (T.x u (f, 1)) (T.x u (f, 2)) (T.x u (f, 0)) * a (f, 1) +
        triAng (T.x u (f, 2)) (T.x u (f, 0)) (T.x u (f, 1)) * a (f, 2) =
      (∑ i, e (T.vert (f, i)) * (π - T.ang u (f, i))) / 2 := by
    intro f hf
    rw [← T.face_split (hS f (mem_filter.1 hf).2) e]
    simp only [a]
    have h01 : ((0 : Fin 3) + 1) = 1 := rfl
    have h11 : ((1 : Fin 3) + 1) = 2 := rfl
    have h21 : ((2 : Fin 3) + 1) = 0 := rfl
    rw [h01, h11, h21]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, T.sum_corners, T.sum_offSide_half hF]
  have k1 := sum_single (vinf := vinf) hv (fun w => π * T.deg₂ w - T.Θ u w)
  have k2 := sum_single (vinf := vinf) hv (fun w => (T.deg₁ w : ℝ))
  have k3 := sum_single (vinf := vinf) hv (fun _ => (1 : ℝ))
  simp only [mul_one] at k3
  simp only [e] at k1 k2 k3 ⊢
  rw [k1, k2, k3]; unfold coef; ring

/-- The degenerate value: a flat triangle with long side `x₃` has `triF = π x₃`. -/
theorem _root_.IdealPrime.Core.triF_degenerate {x₁ x₂ x₃ : ℝ} (h : exp x₃ = exp x₁ + exp x₂) :
    triF x₁ x₂ x₃ = π * x₃ := by
  have p1 := exp_pos x₁; have p2 := exp_pos x₂
  have a3 : triAng x₃ x₁ x₂ = π := by
    unfold triAng angOpp; rw [h]
    rw [show ((exp x₁) ^ 2 + (exp x₂) ^ 2 - (exp x₁ + exp x₂) ^ 2) / (2 * exp x₁ * exp x₂) = -1 by
      field_simp; ring, Real.arccos_neg_one]
  have a1 : triAng x₁ x₂ x₃ = 0 := by
    unfold triAng angOpp; rw [h]
    rw [show ((exp x₂) ^ 2 + (exp x₁ + exp x₂) ^ 2 - (exp x₁) ^ 2) / (2 * exp x₂ * (exp x₁ + exp x₂)) = 1 by
      field_simp; ring, Real.arccos_one]
  have a2 : triAng x₂ x₃ x₁ = 0 := by
    unfold triAng angOpp; rw [h]
    rw [show ((exp x₁ + exp x₂) ^ 2 + (exp x₁) ^ 2 - (exp x₂) ^ 2) / (2 * (exp x₁ + exp x₂) * exp x₁) = 1 by
      field_simp; ring, Real.arccos_one]
  unfold triF; rw [a1, a2, a3, lob_zero, lob_pi]; ring

omit T in
theorem update_ne (u : Fin N.V → ℝ) (t : ℝ) {w : Fin N.V} (hw : w ≠ vinf) : Function.update u vinf t w = u w :=
  Function.update_of_ne hw _ _

/-- The energy does not see `u vinf`. -/
theorem energy_update_vinf (u : Fin N.V → ℝ) (t : ℝ) : T.energy (Function.update u vinf t) = T.energy u := by
  have hx : ∀ s, T.IsOffSide s → T.x (Function.update u vinf t) s = T.x u s := by
    intro s hs; rw [T.x_eq', T.x_eq', update_ne u t hs.1, update_ne u t hs.2]
  have hf : ∀ f ∈ univ.filter T.IsOff, T.faceF (Function.update u vinf t) f = T.faceF u f := by
    intro f hf; have hf' := (mem_filter.1 hf).2
    unfold faceF
    rw [hx _ (T.isOffSide_of_isOff hf' 0), hx _ (T.isOffSide_of_isOff hf' 1), hx _ (T.isOffSide_of_isOff hf' 2)]
  unfold energy
  rw [Finset.sum_congr rfl hf, Finset.sum_congr rfl fun s hs => hx s (mem_filter.1 hs).2,
    Finset.sum_congr rfl fun w hw => update_ne u t (mem_filter.1 hw).2]

/-- `c_v = π (2 − k_v) − Θ_v` off `vinf`. -/
theorem coef_eq_spoke (hF : FareyLabelling N lab) (u : Fin N.V → ℝ) {v : Fin N.V} (hv : v ≠ vinf) :
    T.coef u v = π * (2 - (T.nSpoke v : ℝ)) - T.Θ u v := by
  unfold coef; rw [T.deg₁_eq hF hv]; push_cast; ring

end ITri

end IdealPrime.Core
