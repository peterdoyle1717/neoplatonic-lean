import IdealPrime.CoreWalk

/-!
# The variational core, packet C7: the determinant bound

G1 spec `notes/g1-specs/2026-11-06-idealprime-core-c7.md` with its verdict. The labelling is the canonical one,
`lab N d₀`. Rebasing (`lab_lin`): `lab ∘ lin P Q` depends on `(P, Q)` only through the dart `dart N d₀ P Q`, so every
label has a representative of size at most `repB N` in every unimodular basis (`small_rep_lin`). The parabolic
period (`exists_period`): the transvection `tv P h` with `1 ≤ h ≤ V²` fixes all labels. A positive definite form
has a reduced basis, `0 < A ≤ C`, `|E| ≤ A` (`exists_reduced`). Two label-minimal vectors then have
`|det| ≤ 4V²(B+1)²` (`det_le_of_min`: the second coordinates are at most `2B` by `y_bound`, the first ones are
pinned by the period, `s_bound_coord`); a vector minimizing `det(P,·)²` in its label has `|det(P,·)| ≤ B`
(`det_le_of_kernel`). Under C6's support, corners are label-minimal (`corner_min`), so every side of a triangulation
in C6's admissible set has `det ≤ K₀ N` (`det_bound`): off faces by the pair bound, the two spokes of a `vinf` face
by the kernel bound, its third side by one term of the cusp sum at `vinf` (`cusp_term`).
-/

set_option linter.unusedSectionVars false

namespace IdealPrime.Core

open IdealPrime FixedSep Real Finset Matrix

theorem primitive_lin {P Q A : Z2} (hPQ : det2 P Q = 1) (hA : Primitive A) : Primitive (lin P Q A) := by
  rw [← toMat_mulVec]; exact hA.mulVec (by rw [det_toMat, hPQ])

/-- The transvection `W ↦ W + m det(P,W) P`. -/
def tv (P : Z2) (m : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1 - m * P 0 * P 1, m * P 0 ^ 2; -m * P 1 ^ 2, 1 + m * P 0 * P 1]

theorem tv_mulVec (P : Z2) (m : ℤ) (W : Z2) : tv P m *ᵥ W = W + (m * det2 P W) • P := by
  funext i; fin_cases i <;> simp [tv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, det2] <;> ring

theorem tv_det (P : Z2) (m : ℤ) : (tv P m).det = 1 := by
  simp [tv, Matrix.det_fin_two_of]; ring

theorem det2_add_smul (P W : Z2) (c : ℤ) : det2 P (W + c • P) = det2 P W := by
  simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem tv_tv (P : Z2) (m m' : ℤ) (W : Z2) : tv P m *ᵥ (tv P m' *ᵥ W) = tv P (m + m') *ᵥ W := by
  rw [tv_mulVec, tv_mulVec, tv_mulVec, det2_add_smul]
  funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem primitive_tv {P X : Z2} (m : ℤ) (hX : Primitive X) : Primitive (tv P m *ᵥ X) := by
  have e : tv P m *ᵥ X = lin ![1 - m * P 0 * P 1, -m * P 1 ^ 2] ![m * P 0 ^ 2, 1 + m * P 0 * P 1] X := by
    funext i; fin_cases i <;> simp [tv, lin, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [e]; exact primitive_lin (by simp [det2]; ring) hX

theorem tv_lin {P Q : Z2} (hPQ : det2 P Q = 1) (m : ℤ) (W : Z2) :
    tv P m *ᵥ lin P Q W = lin P Q ![W 0 + m * W 1, W 1] := by
  rw [tv_mulVec]
  have : det2 P (lin P Q W) = W 1 := by
    have := det2_lin (P := P) (Q := Q) e1 W; rw [lin_e1, hPQ] at this; rw [this]; simp [det2, e1]
  rw [this]; funext i; simp [lin]; ring

theorem det2_P_lin {P Q : Z2} (hPQ : det2 P Q = 1) (W : Z2) : det2 P (lin P Q W) = W 1 := by
  have := det2_lin (P := P) (Q := Q) e1 W; rw [lin_e1, hPQ] at this; rw [this]; simp [det2, e1]

/-- The period inequality: `0 ≤ k t s + A k² t²` for `k = ±1` forces `|s| ≤ A |t|`. -/
theorem s_bound {A s t : ℝ} (h : ∀ k : ℤ, 0 ≤ k * t * s + A * (k : ℝ) ^ 2 * t ^ 2) (ht : t ≠ 0) :
    |s| ≤ A * |t| := by
  have hpos : 0 < |t| := abs_pos.2 ht
  have key : |t| * |s| ≤ |t| * (A * |t|) := by
    rw [← abs_mul, show |t| * (A * |t|) = A * t ^ 2 by rw [← sq_abs]; ring]
    rcases le_total 0 (t * s) with hts | hts
    · have := h (-1); push_cast at this; rw [abs_of_nonneg hts]; linarith
    · have := h 1; push_cast at this; rw [abs_of_nonpos hts]; linarith
  exact le_of_mul_le_mul_left key hpos

/-! ## Reduction of positive definite forms -/

theorem int_abs_le_sq (n : ℤ) : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  have : |n| ≤ n ^ 2 := by
    rcases eq_or_ne n 0 with h | h
    · simp [h]
    · have h1 : 1 ≤ |n| := Int.one_le_abs h
      calc |n| = |n| * 1 := (mul_one _).symm
        _ ≤ |n| * |n| := by gcongr
        _ = n ^ 2 := by rw [← sq, sq_abs]
  exact_mod_cast this

/-- The form in the basis `(P, Q)`. -/
theorem qf_lin (P Q Z : Z2) : qf a b c (lin P Q Z) = qf a b c P * (Z 0 : ℝ) ^ 2 +
    (qf a b c (P + Q) - qf a b c P - qf a b c Q) * Z 0 * Z 1 + qf a b c Q * (Z 1 : ℝ) ^ 2 := by
  simp only [qf, lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

section red
variable {a b c : ℝ} (ha : 0 < a) (hD : b ^ 2 < 4 * a * c)
include ha hD

theorem qf_c_pos : 0 < c := by nlinarith [sq_nonneg b]

theorem qf_nonneg (Z : Z2) : 0 ≤ qf a b c Z := by
  have e : 4 * a * qf a b c Z = (2 * a * Z 0 + b * Z 1) ^ 2 + (4 * a * c - b ^ 2) * (Z 1 : ℝ) ^ 2 := by
    unfold qf; ring
  have : 0 ≤ 4 * a * qf a b c Z := by rw [e]; have := sq_nonneg (2 * a * Z 0 + b * Z 1); nlinarith [sq_nonneg (Z 1 : ℝ)]
  nlinarith

theorem qf_pos {Z : Z2} (hZ : Z ≠ 0) : 0 < qf a b c Z := by
  have hc := qf_c_pos ha hD
  have e : 4 * a * qf a b c Z = (2 * a * Z 0 + b * Z 1) ^ 2 + (4 * a * c - b ^ 2) * (Z 1 : ℝ) ^ 2 := by
    unfold qf; ring
  by_cases h1 : Z 1 = 0
  · have h0 : Z 0 ≠ 0 := fun h0 => hZ (by funext i; fin_cases i <;> simp [h0, h1])
    have h0' : (Z 0 : ℝ) ≠ 0 := by exact_mod_cast h0
    have : (0 : ℝ) < (Z 0 : ℝ) ^ 2 := by positivity
    unfold qf; rw [show (Z 1 : ℝ) = 0 by exact_mod_cast h1]; nlinarith
  · have h1' : (Z 1 : ℝ) ≠ 0 := by exact_mod_cast h1
    have : (0 : ℝ) < (Z 1 : ℝ) ^ 2 := by positivity
    have : 0 < 4 * a * qf a b c Z := by rw [e]; nlinarith [sq_nonneg (2 * a * Z 0 + b * Z 1)]
    nlinarith

/-- **Coercivity**: coordinates are bounded by the form. -/
theorem qf_coerce (Z : Z2) :
    (4 * a * c - b ^ 2) * |(Z 0 : ℝ)| ≤ 4 * c * qf a b c Z ∧ (4 * a * c - b ^ 2) * |(Z 1 : ℝ)| ≤ 4 * a * qf a b c Z := by
  have hD' : 0 < 4 * a * c - b ^ 2 := by linarith
  have e1 : 4 * a * qf a b c Z = (2 * a * Z 0 + b * Z 1) ^ 2 + (4 * a * c - b ^ 2) * (Z 1 : ℝ) ^ 2 := by
    unfold qf; ring
  have e0 : 4 * c * qf a b c Z = (2 * c * Z 1 + b * Z 0) ^ 2 + (4 * a * c - b ^ 2) * (Z 0 : ℝ) ^ 2 := by
    unfold qf; ring
  constructor
  · have := int_abs_le_sq (Z 0); rw [e0]; nlinarith [sq_nonneg (2 * c * Z 1 + b * Z 0)]
  · have := int_abs_le_sq (Z 1); rw [e1]; nlinarith [sq_nonneg (2 * a * Z 0 + b * Z 1)]

/-- **Minimizers exist** on any nonempty decidable set of vectors. -/
theorem exists_min_qf (p : Z2 → Prop) [DecidablePred p] {Z₀ : Z2} (h₀ : p Z₀) :
    ∃ P, p P ∧ ∀ Z, p Z → qf a b c P ≤ qf a b c Z := by
  have hc := qf_c_pos ha hD
  have hD' : 0 < 4 * a * c - b ^ 2 := by linarith
  set D := 4 * a * c - b ^ 2
  set R := ⌈4 * (a + c) * qf a b c Z₀ / D⌉₊
  have bnd : ∀ Z, qf a b c Z ≤ qf a b c Z₀ → ∀ i, |Z i| ≤ (R : ℤ) := by
    intro Z hZ i
    obtain ⟨c0, c1⟩ := qf_coerce ha hD Z
    have hq := qf_nonneg ha hD Z
    have key : |(Z i : ℝ)| ≤ 4 * (a + c) * qf a b c Z₀ / D := by
      rw [le_div_iff₀ hD']
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]; nlinarith [abs_nonneg (Z 0 : ℝ)]
      · simp only [Fin.mk_one, Fin.isValue]; nlinarith [abs_nonneg (Z 1 : ℝ)]
    have := key.trans (Nat.le_ceil _)
    exact_mod_cast this
  set S := (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(R : ℤ)) R).filter p
  have hS : Z₀ ∈ S := by
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    exact ⟨fun i => abs_le.1 (bnd Z₀ le_rfl i), h₀⟩
  obtain ⟨P, hP, hmin⟩ := Finset.exists_min_image S (qf a b c) ⟨Z₀, hS⟩
  refine ⟨P, (Finset.mem_filter.1 hP).2, fun Z hZ => ?_⟩
  by_cases hZS : Z ∈ S
  · exact hmin Z hZS
  · by_contra hlt
    simp only [not_le] at hlt
    have h1 : qf a b c Z ≤ qf a b c Z₀ := (hlt.trans_le (hmin Z₀ hS)).le
    apply hZS
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    exact ⟨fun i => abs_le.1 (bnd Z h1 i), hZ⟩

/-- **A reduced basis**: `0 < A ≤ C`, `|E| ≤ A`. -/
theorem exists_reduced : ∃ P Q : Z2, det2 P Q = 1 ∧ 0 < qf a b c P ∧ qf a b c P ≤ qf a b c Q ∧
    |qf a b c (P + Q) - qf a b c P - qf a b c Q| ≤ qf a b c P := by
  classical
  have he1 : Primitive ![1, 0] := by simp [Primitive]
  obtain ⟨P, hP, hPm⟩ := exists_min_qf ha hD Primitive he1
  obtain ⟨Q, hQ, hQm⟩ := exists_min_qf ha hD (fun Q => det2 P Q = 1) (det2_partner hP)
  have hQp : Primitive Q := primitive_of_det (Y := -P) (by rw [det2_S]; exact hQ)
  have hP0 : P ≠ 0 := fun h => by rw [h] at hP; simp [Primitive] at hP
  refine ⟨P, Q, hQ, qf_pos ha hD hP0, hPm Q hQp, ?_⟩
  have h1 := hQm (Q + (1 : ℤ) • P) (by rw [det2_add_smul]; exact hQ)
  have h2 := hQm (Q + (-1 : ℤ) • P) (by rw [det2_add_smul]; exact hQ)
  have par : qf a b c (Q + (1 : ℤ) • P) + qf a b c (Q + (-1 : ℤ) • P) = 2 * qf a b c P + 2 * qf a b c Q := by
    simp only [qf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  have e1 : qf a b c (Q + (1 : ℤ) • P) = qf a b c (P + Q) := by rw [one_smul, add_comm]
  rw [abs_le]; constructor <;> linarith

end red

open Classical in
/-- The size of a chosen representative of label `v` for the labelling based at `d` (`0` if there is none). -/
noncomputable def repSize (N : Net) (d : Fin N.V × Fin N.V) (v : Fin N.V) : ℕ :=
  if h : ∃ Z, Primitive Z ∧ lab N d Z = v then max ((Classical.choose h) 0).natAbs ((Classical.choose h) 1).natAbs
  else 0

/-- The largest representative size over all base darts and labels. -/
noncomputable def repB (N : Net) : ℕ := univ.sup fun p : (Fin N.V × Fin N.V) × Fin N.V => repSize N p.1 p.2

theorem small_rep {N : Net} (d : Fin N.V × Fin N.V) (v : Fin N.V) (h : ∃ Z, Primitive Z ∧ lab N d Z = v) :
    ∃ Z, Primitive Z ∧ lab N d Z = v ∧ |Z 0| ≤ repB N ∧ |Z 1| ≤ repB N := by
  classical
  have hs : repSize N d v ≤ repB N :=
    Finset.le_sup (f := fun p : (Fin N.V × Fin N.V) × Fin N.V => repSize N p.1 p.2) (mem_univ (d, v))
  have e : repSize N d v = max ((Classical.choose h) 0).natAbs ((Classical.choose h) 1).natAbs := by
    unfold repSize; rw [dif_pos h]
  obtain ⟨hp, hl⟩ := Classical.choose_spec h
  refine ⟨_, hp, hl, ?_, ?_⟩
  · rw [Int.abs_eq_natAbs]; have := le_max_left ((Classical.choose h) 0).natAbs ((Classical.choose h) 1).natAbs
    exact_mod_cast (this.trans (e ▸ hs))
  · rw [Int.abs_eq_natAbs]; have := le_max_right ((Classical.choose h) 0).natAbs ((Classical.choose h) 1).natAbs
    exact_mod_cast (this.trans (e ▸ hs))

section arith
variable {N : Net} {d₀ : Fin N.V × Fin N.V} (hN : N.ClosedOriented) (hd₀ : d₀ ∈ N.dedges)
include hN hd₀

/-- **Rebasing**: the labelling read through `lin P Q` is the labelling based at the dart `dart N d₀ P Q`. -/
theorem lab_lin {P Q A : Z2} (hPQ : det2 P Q = 1) (hA : Primitive A) :
    lab N d₀ (lin P Q A) = lab N (dart N d₀ P Q) A := by
  have h := det2_partner hA
  have h' : det2 (lin P Q A) (lin P Q (partner A)) = 1 := by rw [det2_lin, hPQ, h, one_mul]
  rw [lab_spec hN hd₀ h', dart_lin hN hd₀ hPQ h, lab_spec hN (dart_mem hN hd₀ P Q) h]

/-- **The parabolic period** at a primitive vector, by pigeonhole on darts. -/
theorem exists_period {P : Z2} (hP : Primitive P) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ N.V * N.V ∧ ∀ W, Primitive W → ∀ k : ℤ, lab N d₀ (tv P (k * h) *ᵥ W) = lab N d₀ W := by
  set Q := partner P
  have hPQ : det2 P Q = 1 := det2_partner hP
  have hj : ∀ j : ℤ, det2 P (Q + j • P) = 1 := fun j => by rw [det2_add_smul, hPQ]
  let F : Fin (N.V * N.V + 1) → Fin N.V × Fin N.V := fun j => dart N d₀ P (Q + ((j : ℕ) : ℤ) • P)
  obtain ⟨x, y, hxy, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by simp)
  -- the deck from the smaller index to the larger
  have key : ∀ j₁ j₂ : Fin (N.V * N.V + 1), (j₁ : ℕ) < j₂ → F j₁ = F j₂ →
      ∃ h : ℕ, 1 ≤ h ∧ h ≤ N.V * N.V ∧ ∀ W, Primitive W → ∀ k : ℤ,
        lab N d₀ (tv P (k * h) *ᵥ W) = lab N d₀ W := by
    intro j₁ j₂ hlt heq
    refine ⟨j₂ - j₁, by omega, by have := j₂.isLt; omega, ?_⟩
    obtain ⟨hg, hgP, hgQ⟩ := isDeck_of_dart_eq hN hd₀ (hj _) (hj _) heq.symm
    set g := toMat P (Q + ((j₂ : ℕ) : ℤ) • P) * toMat (invP P (Q + ((j₁ : ℕ) : ℤ) • P)) (invQ P (Q + ((j₁ : ℕ) : ℤ) • P))
    have hgt : g = tv P (((j₂ : ℕ) - (j₁ : ℕ) : ℕ) : ℤ) := by
      refine ITri.mat_ext_of_two (P := P) (Q := Q + ((j₁ : ℕ) : ℤ) • P) (by rw [hj]; exact one_ne_zero) ?_ ?_
      · rw [hgP, tv_mulVec, show det2 P P = 0 by simp only [det2]; ring]; simp
      · rw [hgQ, tv_mulVec, hj]
        funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast [Nat.cast_sub hlt.le]; ring
    rw [hgt] at hg
    set h := (j₂ : ℕ) - (j₁ : ℕ)
    intro W hW k
    induction k using Int.induction_on with
    | zero => simp [tv_mulVec]
    | succ k ih =>
      rw [show ((k : ℤ) + 1) * (h : ℤ) = h + k * h by ring, ← tv_tv, hg.2 _ ((hW.mulVec (tv_det _ _))), ih]
    | pred k ih =>
      have e := hg.2 _ (hW.mulVec (tv_det P ((-(k : ℤ) - 1) * h)))
      rw [tv_tv, show (h : ℤ) + (-(k : ℤ) - 1) * h = -(k : ℤ) * h by ring, ih] at e
      exact e.symm
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hl | hl
  · exact key x y hl hF
  · exact key y x hl hF.symm

theorem small_rep_lin {P Q X : Z2} (hPQ : det2 P Q = 1) (hX : Primitive X) :
    ∃ Z', Primitive Z' ∧ lab N d₀ (lin P Q Z') = lab N d₀ X ∧ |Z' 0| ≤ repB N ∧ |Z' 1| ≤ repB N := by
  set X' := lin (invP P Q) (invQ P Q) X
  have hX' : Primitive X' := primitive_lin (det2_inv P Q hPQ) hX
  have hXX : lin P Q X' = X := lin_lin_inv P Q hPQ X
  have hl : lab N (dart N d₀ P Q) X' = lab N d₀ X := by rw [← lab_lin hN hd₀ hPQ hX', hXX]
  obtain ⟨Z', hZ', hl', h0, h1⟩ := small_rep (N := N) (dart N d₀ P Q) (lab N d₀ X) ⟨X', hX', hl⟩
  exact ⟨Z', hZ', by rw [lab_lin hN hd₀ hPQ hZ', hl'], h0, h1⟩


section bounds
variable {a b c : ℝ}

/-- **The second coordinate** of a label-minimal vector in a reduced basis is at most `2B`. -/
theorem y_bound {P Q W : Z2} (hPQ : det2 P Q = 1)
    (hAC : qf a b c P ≤ qf a b c Q) (hE : |qf a b c (P + Q) - qf a b c P - qf a b c Q| ≤ qf a b c P)
    (hA : 0 < qf a b c P) (hW : Primitive (lin P Q W))
    (hm : ∀ Z, Primitive Z → lab N d₀ Z = lab N d₀ (lin P Q W) → qf a b c (lin P Q W) ≤ qf a b c Z) :
    |(W 1 : ℝ)| ≤ 2 * repB N := by
  obtain ⟨Z', hZ', hl, h0, h1⟩ := small_rep_lin hN hd₀ hPQ hW
  have hq := hm _ (primitive_lin hPQ hZ') hl
  rw [qf_lin, qf_lin] at hq
  set A := qf a b c P; set C := qf a b c Q; set E := qf a b c (P + Q) - A - C
  set B : ℝ := (repB N : ℝ)
  have hB0 : |(Z' 0 : ℝ)| ≤ B := by simp only [B]; exact_mod_cast h0
  have hB1 : |(Z' 1 : ℝ)| ≤ B := by simp only [B]; exact_mod_cast h1
  have s0 : (Z' 0 : ℝ) ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB0 2
  have s1 : (Z' 1 : ℝ) ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB1 2
  have s01 : E * (Z' 0 * Z' 1) ≤ A * B ^ 2 := by
    calc E * (Z' 0 * Z' 1) ≤ |E| * |(Z' 0 : ℝ) * Z' 1| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ A * (B * B) := by
          rw [abs_mul]; exact mul_le_mul hE (mul_le_mul hB0 hB1 (abs_nonneg _) ((abs_nonneg _).trans hB0))
            (by positivity) hA.le
      _ = A * B ^ 2 := by ring
  have hC : 0 < C := lt_of_lt_of_le hA hAC
  have up : A * (W 0 : ℝ) ^ 2 + E * W 0 * W 1 + C * (W 1 : ℝ) ^ 2 ≤ 3 * C * B ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left s0 hA.le, mul_le_mul_of_nonneg_left s1 hC.le,
      mul_le_mul_of_nonneg_right hAC (sq_nonneg B)]
  have hE2 : E ^ 2 ≤ A * C := by
    have : E ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hE 2
    nlinarith
  have low : 3 * A * C * (W 1 : ℝ) ^ 2 ≤ 4 * A * (A * (W 0 : ℝ) ^ 2 + E * W 0 * W 1 + C * (W 1 : ℝ) ^ 2) := by
    nlinarith [sq_nonneg (2 * A * W 0 + E * W 1), mul_le_mul_of_nonneg_right hE2 (sq_nonneg (W 1 : ℝ))]
  have hy : (W 1 : ℝ) ^ 2 ≤ (2 * B) ^ 2 := by
    have h3 : 3 * A * C * (W 1 : ℝ) ^ 2 ≤ 3 * A * C * (2 * B) ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hB : 0 ≤ 2 * B := by positivity
  rw [← abs_of_nonneg hB]; exact sq_le_sq.1 hy

/-- **The period bound**: for a label-minimal vector with `y ≠ 0`, `|2Ax + Ey| ≤ A h |y|`. -/
theorem s_bound_coord {P Q W : Z2} (hPQ : det2 P Q = 1) {h : ℕ} (h1 : 1 ≤ h)
    (hh : ∀ W, Primitive W → ∀ k : ℤ, lab N d₀ (tv P (k * h) *ᵥ W) = lab N d₀ W)
    (hW : Primitive (lin P Q W))
    (hm : ∀ Z, Primitive Z → lab N d₀ Z = lab N d₀ (lin P Q W) → qf a b c (lin P Q W) ≤ qf a b c Z)
    (hy : W 1 ≠ 0) :
    |2 * qf a b c P * W 0 + (qf a b c (P + Q) - qf a b c P - qf a b c Q) * W 1| ≤
      qf a b c P * |(h : ℝ) * W 1| := by
  have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hy' : (W 1 : ℝ) ≠ 0 := by exact_mod_cast hy
  apply s_bound _ (mul_ne_zero hh0 hy')
  intro k
  have := hm _ (primitive_tv _ hW) (hh _ hW k)
  rw [tv_lin hPQ, qf_lin, qf_lin] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
  push_cast at this
  nlinarith [this]

end bounds


/-- **The pair bound**: two label-minimal primitive vectors of a positive definite form have
`|det| ≤ 4 V² (B + 1)²`. -/
theorem det_le_of_min {a b c : ℝ} (ha : 0 < a) (hD : b ^ 2 < 4 * a * c) {X Y : Z2}
    (hX : Primitive X) (hY : Primitive Y)
    (hXm : ∀ Z, Primitive Z → lab N d₀ Z = lab N d₀ X → qf a b c X ≤ qf a b c Z)
    (hYm : ∀ Z, Primitive Z → lab N d₀ Z = lab N d₀ Y → qf a b c Y ≤ qf a b c Z) :
    |(det2 X Y : ℝ)| ≤ 4 * N.V * N.V * ((repB N : ℝ) + 1) ^ 2 := by
  obtain ⟨P, Q, hPQ, hA, hAC, hE⟩ := exists_reduced ha hD
  obtain ⟨h, h1, hV, hh⟩ := exists_period hN hd₀ (primitive_of_det hPQ)
  obtain ⟨WX, rfl⟩ : ∃ W, lin P Q W = X := ⟨_, lin_lin_inv P Q hPQ X⟩
  obtain ⟨WY, rfl⟩ : ∃ W, lin P Q W = Y := ⟨_, lin_lin_inv P Q hPQ Y⟩
  have hdet : det2 (lin P Q WX) (lin P Q WY) = WX 0 * WY 1 - WX 1 * WY 0 := by
    rw [det2_lin, hPQ, one_mul]; rfl
  have yX := y_bound hN hd₀ hPQ hAC hE hA hX hXm
  have yY := y_bound hN hd₀ hPQ hAC hE hA hY hYm
  set B : ℝ := (repB N : ℝ)
  have hB : 0 ≤ B := by positivity
  have hV1 : (1 : ℝ) ≤ N.V := by have := d₀.1.pos; exact_mod_cast this
  have prim_coord : ∀ W, Primitive (lin P Q W) → W 1 = 0 → |(W 0 : ℝ)| = 1 := by
    intro W hW h0
    have hW' : Primitive W := by have := primitive_lin (det2_inv P Q hPQ) hW; rwa [lin_inv_lin P Q hPQ] at this
    unfold Primitive at hW'; rw [h0, Int.gcd_zero_right] at hW'
    have : |W 0| = 1 := by rw [Int.abs_eq_natAbs, hW']; rfl
    exact_mod_cast this
  have hVV : (1 : ℝ) ≤ N.V * N.V := by nlinarith
  have small : 2 * B ≤ 4 * N.V * N.V * (B + 1) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hVV (sq_nonneg (B + 1))]
  rw [hdet]; push_cast
  by_cases hx : WX 1 = 0
  · rw [show ((WX 1 : ℤ) : ℝ) = 0 by exact_mod_cast hx, zero_mul, sub_zero, abs_mul, prim_coord WX hX hx,
      one_mul]
    exact yY.trans small
  by_cases hy : WY 1 = 0
  · rw [show ((WY 1 : ℤ) : ℝ) = 0 by exact_mod_cast hy, mul_zero, zero_sub, abs_neg, abs_mul,
      prim_coord WY hY hy, mul_one]
    exact yX.trans small
  have sX := s_bound_coord hN hd₀ hPQ h1 hh hX hXm hx
  have sY := s_bound_coord hN hd₀ hPQ h1 hh hY hYm hy
  set A := qf a b c P
  set E := qf a b c (P + Q) - qf a b c P - qf a b c Q
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  rw [abs_mul, abs_of_nonneg hh0] at sX sY
  have key : 2 * A * |(WX 0 : ℝ) * WY 1 - WX 1 * WY 0| ≤ 2 * A * (h * |(WX 1 : ℝ)| * |(WY 1 : ℝ)|) := by
    have hA2 : 0 < 2 * A := by positivity
    rw [← abs_of_pos hA2, ← abs_mul, abs_of_pos hA2,
      show 2 * A * ((WX 0 : ℝ) * WY 1 - WX 1 * WY 0) =
        (2 * A * WX 0 + E * WX 1) * WY 1 - (2 * A * WY 0 + E * WY 1) * WX 1 by ring]
    calc _ ≤ |(2 * A * WX 0 + E * WX 1) * WY 1| + |(2 * A * WY 0 + E * WY 1) * WX 1| := abs_sub _ _
      _ = |2 * A * WX 0 + E * WX 1| * |(WY 1 : ℝ)| + |2 * A * WY 0 + E * WY 1| * |(WX 1 : ℝ)| := by
          rw [abs_mul, abs_mul]
      _ ≤ A * (h * |(WX 1 : ℝ)|) * |(WY 1 : ℝ)| + A * (h * |(WY 1 : ℝ)|) * |(WX 1 : ℝ)| := by
          gcongr
      _ = _ := by ring
  have hd := le_of_mul_le_mul_left key (by positivity)
  have hV' : (h : ℝ) ≤ N.V * N.V := by exact_mod_cast hV
  calc _ ≤ (h : ℝ) * |(WX 1 : ℝ)| * |(WY 1 : ℝ)| := hd
    _ ≤ (N.V * N.V) * (2 * B) * (2 * B) := by gcongr
    _ ≤ _ := by nlinarith

/-- **The kernel bound**: a primitive vector minimizing `det(P, ·)²` in its label has `|det(P, X)| ≤ B`. -/
theorem det_le_of_kernel {P X : Z2} (hP : Primitive P) (hX : Primitive X)
    (hm : ∀ Z, Primitive Z → lab N d₀ Z = lab N d₀ X → det2 P X ^ 2 ≤ det2 P Z ^ 2) :
    |det2 P X| ≤ repB N := by
  have hPQ := det2_partner hP
  obtain ⟨Z', hZ', hl, -, h1⟩ := small_rep_lin hN hd₀ hPQ hX
  have := hm _ (primitive_lin hPQ hZ') hl
  rw [det2_P_lin hPQ] at this
  exact (sq_le_sq.1 this).trans h1

end arith

/-! ## Assembly -/

/-- The determinant bound: a constant of the net alone. -/
noncomputable def K₀ (N : Net) : ℕ := (4 * N.V * N.V + ∑ v, N.deg v) * (repB N + 1) ^ 2

section assembly
variable {N : Net} {d₀ : Fin N.V × Fin N.V} {vinf : Fin N.V} (T : ITri N (lab N d₀) vinf)

/-- **Corners are label-minimal** for the face form, under support. -/
theorem corner_min {u : Fin N.V → ℝ} (hS : T.Supported u) (f : Fin N.faces.length) (k : Fin 3) {Z : Z2}
    (hZ : Primitive Z) (hl : lab N d₀ Z = lab N d₀ (T.lift f k)) : T.faceQ u f (T.lift f k) ≤ T.faceQ u f Z := by
  rw [T.faceQ_corner]; show wt vinf u (lab N d₀ (T.lift f k)) ≤ _; rw [← hl]; exact hS f Z hZ

/-- One term of the cusp sum is at most the degree. -/
theorem cusp_term {f : Fin N.faces.length} {k : Fin 3} (hk : T.vert (f, k) = vinf) :
    cornerLen (T.lift f k) (T.lift f (k + 1)) (T.lift f (k + 2)) ≤ (N.deg vinf : ℚ) := by
  rw [← T.cusp vinf]
  have pos : ∀ c : Side N.faces.length,
      0 ≤ cornerLen (T.lift c.1 c.2) (T.lift c.1 (c.2 + 1)) (T.lift c.1 (c.2 + 2)) := by
    intro c
    have a1 : (0 : ℚ) < det2 (T.lift c.1 c.2) (T.lift c.1 (c.2 + 1)) := by exact_mod_cast T.ccw c.1 c.2
    have a2 : (0 : ℚ) < det2 (T.lift c.1 (c.2 + 1)) (T.lift c.1 (c.2 + 2)) := by exact_mod_cast T.ccw2 c.1 c.2
    have a3 : (0 : ℚ) < det2 (T.lift c.1 (c.2 + 2)) (T.lift c.1 c.2) := by exact_mod_cast T.ccw3 c.1 c.2
    exact (div_pos a2 (mul_pos a1 a3)).le
  have hk' : lab N d₀ (T.lift (f, k).1 (f, k).2) = vinf := hk
  have hmem : (f, k) ∈ Finset.univ.filter (fun c : Side N.faces.length => lab N d₀ (T.lift c.1 c.2) = vinf) := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hk'⟩
  refine (Finset.single_le_sum (fun c _ => pos c) hmem).trans_eq' ?_
  rfl

theorem K₀_ge (N : Net) (hV : 1 ≤ N.V) :
    4 * N.V * N.V * (repB N + 1) ^ 2 ≤ K₀ N ∧ repB N ≤ K₀ N ∧ ∀ v, N.deg v * repB N ^ 2 ≤ K₀ N := by
  have h1 : 4 * N.V * N.V * (repB N + 1) ^ 2 ≤ K₀ N := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  refine ⟨h1, ?_, fun v => ?_⟩
  · have : 1 ≤ 4 * N.V * N.V := by nlinarith
    calc repB N ≤ (repB N + 1) ^ 2 := by nlinarith
      _ ≤ 4 * N.V * N.V * (repB N + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := h1
  · calc N.deg v * repB N ^ 2 ≤ (∑ v, N.deg v) * (repB N + 1) ^ 2 :=
          Nat.mul_le_mul (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
            (Nat.pow_le_pow_left (Nat.le_succ _) 2)
      _ ≤ K₀ N := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

variable (hN : N.ClosedOriented) (hd₀ : d₀ ∈ N.dedges)
include hN hd₀

/-- **The determinant bound** (C7): under C6's hypotheses every side has `det2 (st s) (en s) ≤ K₀ N`. -/
theorem det_bound {u : Fin N.V → ℝ} {r : ℝ} (hu0 : u vinf = 0) (hr : 0 < r) (hA : T.Adm u r) (hLD : T.LD u)
    (hmin : PairMin (lab N d₀) vinf u r) (s : Side N.faces.length) : det2 (T.st s) (T.en s) ≤ K₀ N := by
  have hS := T.supported hu0 hr hA hLD hmin
  obtain ⟨f, i⟩ := s
  obtain ⟨hK1, hK2, hK3⟩ := K₀_ge N d₀.1.pos
  show det2 (T.lift f i) (T.lift f (i + 1)) ≤ K₀ N
  by_cases hf : T.IsOff f
  · obtain ⟨a, b, c, hq, ha, -, hD⟩ := T.faceQ_posdef hf (hA.1 f hf)
    have h := det_le_of_min hN hd₀ ha hD (T.prim f i) (T.prim f (i + 1))
      (fun Z hZ hl => by rw [← hq, ← hq]; exact corner_min T hS f i hZ hl)
      (fun Z hZ hl => by rw [← hq, ← hq]; exact corner_min T hS f (i + 1) hZ hl)
    have h' : |det2 (T.lift f i) (T.lift f (i + 1))| ≤ ((4 * N.V * N.V * (repB N + 1) ^ 2 : ℕ) : ℤ) := by
      have : |((det2 (T.lift f i) (T.lift f (i + 1)) : ℤ) : ℝ)| ≤ ((4 * N.V * N.V * (repB N + 1) ^ 2 : ℕ) : ℝ) := by
        push_cast; exact h
      exact_mod_cast this
    exact (le_abs_self _).trans (h'.trans (by exact_mod_cast hK1))
  simp only [ITri.IsOff, not_forall, not_not] at hf
  obtain ⟨k, hk⟩ := hf
  have ker : ∀ j, |det2 (T.lift f k) (T.lift f j)| ≤ repB N := by
    intro j
    apply det_le_of_kernel hN hd₀ (T.prim f k) (T.prim f j)
    intro Z hZ hl
    have := corner_min T hS f j hZ hl
    rw [T.faceQ_inf hu0 hA hk, T.faceQ_inf hu0 hA hk, div_le_div_iff_of_pos_right (by positivity)] at this
    exact_mod_cast this
  have e11 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have e21 : k + 2 + 1 = k := by fin_cases k <;> rfl
  rcases ITri.fin3_cases k i with rfl | rfl | rfl
  · exact (le_abs_self _).trans ((ker _).trans (by exact_mod_cast hK2))
  · rw [e11]
    have hPX : 0 < det2 (T.lift f k) (T.lift f (k + 1)) := T.ccw f k
    have hYP : 0 < det2 (T.lift f (k + 2)) (T.lift f k) := T.ccw3 f k
    have term := cusp_term T hk
    have kX : det2 (T.lift f k) (T.lift f (k + 1)) ≤ repB N := (le_abs_self _).trans (ker _)
    have kY : det2 (T.lift f (k + 2)) (T.lift f k) ≤ repB N := by
      have h := ker (k + 2); rw [abs_le] at h
      have e : det2 (T.lift f (k + 2)) (T.lift f k) = -det2 (T.lift f k) (T.lift f (k + 2)) := by
        unfold det2; ring
      rw [e]; linarith [h.1]
    have hPXq : (0 : ℚ) < det2 (T.lift f k) (T.lift f (k + 1)) := by exact_mod_cast hPX
    have hYPq : (0 : ℚ) < det2 (T.lift f (k + 2)) (T.lift f k) := by exact_mod_cast hYP
    unfold cornerLen at term
    rw [div_le_iff₀ (mul_pos hPXq hYPq)] at term
    have kXq : (det2 (T.lift f k) (T.lift f (k + 1)) : ℚ) ≤ repB N := by exact_mod_cast kX
    have kYq : (det2 (T.lift f (k + 2)) (T.lift f k) : ℚ) ≤ repB N := by exact_mod_cast kY
    have h4 : (det2 (T.lift f (k + 1)) (T.lift f (k + 2)) : ℚ) ≤ N.deg vinf * repB N ^ 2 := by
      calc _ ≤ _ := term
        _ ≤ N.deg vinf * ((repB N : ℚ) * repB N) := by gcongr
        _ = _ := by ring
    have h3 : ((N.deg vinf * repB N ^ 2 : ℕ) : ℚ) ≤ (K₀ N : ℚ) := by exact_mod_cast hK3 vinf
    push_cast at h3
    exact_mod_cast h4.trans h3
  · rw [e21]
    have := ker (k + 2); rw [abs_le] at this
    have e : det2 (T.lift f (k + 2)) (T.lift f k) = -det2 (T.lift f k) (T.lift f (k + 2)) := by
      simp only [det2]; ring
    rw [e]; linarith [show (repB N : ℤ) ≤ K₀ N by exact_mod_cast hK2]

end assembly

end IdealPrime.Core
