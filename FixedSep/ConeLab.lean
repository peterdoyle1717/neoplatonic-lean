import FixedSep.ConeChart

/-!
# The cone disc embeds (B2, part 2): the labels about a cone point are injective

About a vertex `o` of degree `d`, the triple `(k, a, b)`, `a ≥ 1`, names the lattice point `a` steps
along ray `k` and `b` steps along ray `k + 1` of the developed cone, sheet `k` taken modulo `d`; its
label is `devQuad N o k a b`. Pictured at `secPt 1 a b` in the labelling `k + d − 1`, its six lattice
neighbours lie in the closed upper half-plane, so they are named by triples again (`coneNbr`).
-/

set_option autoImplicit false

namespace FixedSep.ConeLab

noncomputable section

open FixedSep Net Complex Fin.NatCast Seam LatChart LatDev ConeChart
open scoped Real

variable {N : Net}

/-! ## The neighbours of a point of the cone -/

/-- The neighbour of the cone point `(k, a, b)`, `a ≥ 1`, in the direction `ustep j` of its picture
`secPt 1 a b` in the labelling `k + d − 1`; the sheet `k − 1` is written `k + (d − 1)`. -/
def coneNbr (d : ℕ) (j : Fin 6) (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  match (j : ℕ) with
  | 0 => if 1 ≤ P.2.2 then (P.1, P.2.1 + 1, P.2.2 - 1) else (P.1 + (d - 1), 1, P.2.1)
  | 1 => (P.1, P.2.1 + 1, P.2.2)
  | 2 => (P.1, P.2.1, P.2.2 + 1)
  | 3 => if 2 ≤ P.2.1 then (P.1, P.2.1 - 1, P.2.2 + 1) else (P.1 + 1, P.2.2 + 1, 0)
  | 4 => if 2 ≤ P.2.1 then (P.1, P.2.1 - 1, P.2.2) else (P.1 + 1, P.2.2, 0)
  | _ => if 1 ≤ P.2.2 then (P.1, P.2.1, P.2.2 - 1) else (P.1 + (d - 1), 1, P.2.1 - 1)

/-- The neighbour moves the sheet by a shift independent of the sheet. -/
theorem coneNbr_eq (d : ℕ) (j : Fin 6) (k a b : ℕ) :
    coneNbr d j (k, a, b) = (k + (coneNbr d j (0, a, b)).1, (coneNbr d j (0, a, b)).2) := by
  fin_cases j <;> simp only [coneNbr] <;> (try split_ifs) <;> simp

/-- **The picture of a neighbour**: `secPt 1 a b + ustep j` is the point of the neighbour in planar
sector `0`, `1` or `2` of the labelling `k + d − 1`, up to a sheet shift by `d`. -/
theorem coneNbr_plane {d : ℕ} (hd : 1 ≤ d) (j : Fin 6) (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ∃ i : Fin 6, (i : ℕ) ≤ 2 ∧
      secPt 1 a b + ustep j = secPt i (coneNbr d j (k, a, b)).2.1 (coneNbr d j (k, a, b)).2.2 ∧
      (k + (d - 1) + i = (coneNbr d j (k, a, b)).1 ∨
        k + (d - 1) + i = (coneNbr d j (k, a, b)).1 + d) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  fin_cases j
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · refine ⟨0, by simp, ?_, ?_⟩
      · simp only [coneNbr]; ext <;> simp [secPt, ustep]
      · simp [coneNbr]
    · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      refine ⟨1, by simp, ?_, ?_⟩
      · simp only [coneNbr]; ext <;> simp [secPt, ustep]; ring
      · simp [coneNbr]; omega
  · refine ⟨1, by simp, ?_, ?_⟩
    · simp only [coneNbr]; ext <;> simp [secPt, ustep]; ring
    · simp [coneNbr]; omega
  · refine ⟨1, by simp, ?_, ?_⟩
    · simp only [coneNbr]; ext <;> simp [secPt, ustep] <;> ring
    · simp [coneNbr]; omega
  · rcases Nat.eq_zero_or_pos a with rfl | ha'
    · refine ⟨2, by simp, ?_, ?_⟩
      · simp only [coneNbr]; ext <;> simp [secPt, ustep] <;> ring
      · simp [coneNbr]; omega
    · refine ⟨1, by simp, ?_, ?_⟩
      · simp only [coneNbr]; ext <;> simp [secPt, ustep, show 2 ≤ a + 1 by omega] <;> ring
      · simp [coneNbr, show 2 ≤ a + 1 by omega]; omega
  · rcases Nat.eq_zero_or_pos a with rfl | ha'
    · refine ⟨2, by simp, ?_, ?_⟩
      · simp only [coneNbr]; ext <;> simp [secPt, ustep]
      · simp [coneNbr]; omega
    · refine ⟨1, by simp, ?_, ?_⟩
      · simp only [coneNbr]; ext <;> simp [secPt, ustep, show 2 ≤ a + 1 by omega]; ring
      · simp [coneNbr, show 2 ≤ a + 1 by omega]; omega
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · refine ⟨0, by simp, ?_, ?_⟩
      · simp only [coneNbr]; ext <;> simp [secPt, ustep]
      · simp [coneNbr]
    · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      refine ⟨1, by simp, ?_, ?_⟩
      · simp only [coneNbr]; ext <;> simp [secPt, ustep]; ring
      · simp [coneNbr]; omega

theorem coneNbr_level_le (d : ℕ) (j : Fin 6) (P : ℕ × ℕ × ℕ) :
    (coneNbr d j P).2.1 + (coneNbr d j P).2.2 ≤ P.2.1 + P.2.2 + 1 := by
  obtain ⟨k, a, b⟩ := P
  fin_cases j <;> simp only [coneNbr] <;> (try split_ifs) <;> (try simp) <;> omega

/-- The inward neighbour `ustep 4` lowers the level `a + b` by one. -/
theorem coneNbr_four_level (d : ℕ) {P : ℕ × ℕ × ℕ} (ha : 1 ≤ P.2.1) :
    (coneNbr d 4 P).2.1 + (coneNbr d 4 P).2.2 + 1 = P.2.1 + P.2.2 := by
  obtain ⟨k, a, b⟩ := P
  dsimp only at ha
  simp only [coneNbr]
  split_ifs <;> simp <;> omega

/-- Only the inward neighbour of `(k, 1, 0)` is the apex. -/
theorem coneNbr_apex {d : ℕ} {j : Fin 6} {P : ℕ × ℕ × ℕ} (ha : 1 ≤ P.2.1)
    (h0 : (coneNbr d j P).2.1 = 0) : j = 4 ∧ P.2 = (1, 0) ∧ (coneNbr d j P).2.2 = 0 := by
  obtain ⟨k, a, b⟩ := P
  dsimp only at ha
  fin_cases j <;> simp only [coneNbr] at h0 ⊢ <;> (try split_ifs at h0 ⊢) <;> simp at h0 ⊢ <;> omega

/-- The neighbours of two points with one position and congruent sheets have one position and
congruent sheets. -/
theorem coneNbr_congr {d : ℕ} (j : Fin 6) {P P' : ℕ × ℕ × ℕ} (h1 : P.1 % d = P'.1 % d)
    (h2 : P.2 = P'.2) :
    (coneNbr d j P).1 % d = (coneNbr d j P').1 % d ∧ (coneNbr d j P).2 = (coneNbr d j P').2 := by
  obtain ⟨k, a, b⟩ := P
  obtain ⟨k', a', b'⟩ := P'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  rw [coneNbr_eq d j k, coneNbr_eq d j k']
  exact ⟨Nat.ModEq.add_right _ h1, rfl⟩

/-- **The way back**: from a neighbour other than the apex, some neighbour is the point again, up to
a sheet shift by `d`. -/
theorem coneNbr_symm {d : ℕ} (hd : 1 ≤ d) (j : Fin 6) {P : ℕ × ℕ × ℕ} (ha : 1 ≤ P.2.1)
    (hQ : 1 ≤ (coneNbr d j P).2.1) :
    ∃ i : Fin 6, (coneNbr d i (coneNbr d j P)).2 = P.2 ∧
      (coneNbr d i (coneNbr d j P)).1 % d = P.1 % d := by
  obtain ⟨k, a, b⟩ := P
  dsimp only at ha ⊢
  have hkd : (k + d) % d = k % d := Nat.add_mod_right k d
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  fin_cases j
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · refine ⟨4, ?_, ?_⟩ <;> simp [coneNbr]
      rw [show k + (d - 1) + 1 = k + d by omega, hkd]
    · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      refine ⟨3, ?_, ?_⟩ <;> simp [coneNbr]
  · refine ⟨4, ?_, ?_⟩ <;> simp [coneNbr]
  · refine ⟨5, ?_, ?_⟩ <;> simp [coneNbr]
  · rcases Nat.eq_zero_or_pos a with rfl | ha'
    · refine ⟨5, ?_, ?_⟩ <;> simp [coneNbr]
      rw [show k + 1 + (d - 1) = k + d by omega, hkd]
    · refine ⟨0, ?_, ?_⟩ <;> simp [coneNbr, show 2 ≤ a + 1 by omega]
  · rcases Nat.eq_zero_or_pos a with rfl | ha'
    · simp only [coneNbr] at hQ
      simp at hQ
      refine ⟨0, ?_, ?_⟩ <;> simp [coneNbr]
      rw [show k + 1 + (d - 1) = k + d by omega, hkd]
    · refine ⟨1, ?_, ?_⟩ <;> simp [coneNbr, show 2 ≤ a + 1 by omega]
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · refine ⟨3, ?_, ?_⟩ <;> simp [coneNbr]
      rw [show k + (d - 1) + 1 = k + d by omega, hkd]
    · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      refine ⟨2, ?_, ?_⟩ <;> simp [coneNbr]

/-! ## Labels -/

/-- The label of the cone point `(k, a, b)`. -/
def coneLab (N : Net) (o : Fin N.V) (P : ℕ × ℕ × ℕ) : Fin N.V := devQuad N o P.1 P.2.1 P.2.2

theorem devQuad_mod (hN : N.ClosedOriented) {x₀ : Fin N.V} (hL : N.linkCycleB x₀ = true)
    (n : ℕ) : devQuad N x₀ (n % N.deg x₀) = devQuad N x₀ n := by
  conv_rhs => rw [← Nat.mod_add_div n (N.deg x₀)]
  generalize n / N.deg x₀ = q
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, devQuad_add_deg hN hL, ih]

theorem coneLab_congr (hN : N.ClosedOriented) {o : Fin N.V} (hL : N.linkCycleB o = true)
    {P P' : ℕ × ℕ × ℕ} (h1 : P.1 % N.deg o = P'.1 % N.deg o) (h2 : P.2 = P'.2) :
    coneLab N o P = coneLab N o P' := by
  obtain ⟨k, a, b⟩ := P
  obtain ⟨k', a', b'⟩ := P'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  unfold coneLab
  dsimp only at h1 ⊢
  rw [← devQuad_mod hN hL k, h1, devQuad_mod hN hL]

theorem coneLab_apex {o : Fin N.V} (k : ℕ) : coneLab N o (k, 0, 0) = o := by
  simp [coneLab, devQuad, devRay]

theorem coneLab_one_zero {o : Fin N.V} (k : ℕ) : coneLab N o (k, 1, 0) = N.lv o k := by
  simp [coneLab, devQuad, devRay]

/-- The centre of the picture: `secPt 1 a b` in the labelling `k + d − 1`. -/
theorem devLabel_cone_ctr (hN : N.ClosedOriented) {o : Fin N.V} (hL : N.linkCycleB o = true)
    (P : ℕ × ℕ × ℕ) :
    devLabel N o (P.1 + (N.deg o - 1)) (secPt 1 P.2.1 P.2.2) = coneLab N o P := by
  have hd := deg_pos hN hL
  rw [devLabel_secPt_le 1 (by simp), show P.1 + (N.deg o - 1) + ((1 : Fin 6) : ℕ) = P.1 + N.deg o by
    simp; omega, devQuad_add_deg hN hL]
  rfl

/-- The neighbours in the picture carry the labels of the neighbours. -/
theorem devLabel_coneNbr (hN : N.ClosedOriented) {o : Fin N.V} (hL : N.linkCycleB o = true)
    (j : Fin 6) {P : ℕ × ℕ × ℕ} (ha : 1 ≤ P.2.1) :
    devLabel N o (P.1 + (N.deg o - 1)) (secPt 1 P.2.1 P.2.2 + ustep j) =
      coneLab N o (coneNbr (N.deg o) j P) := by
  obtain ⟨k, a, b⟩ := P
  obtain ⟨i, hi, he, hk⟩ := coneNbr_plane (deg_pos hN hL) j k ha b
  dsimp only
  rw [he, devLabel_secPt_le i (by omega)]
  unfold coneLab
  rcases hk with hk | hk
  · rw [hk]
  · rw [hk, devQuad_add_deg hN hL]

theorem norm_latPt_le_add (a b : ℕ) : ‖latPt (a : ℤ) (b : ℤ)‖ ≤ (a : ℝ) + b := by
  rw [latPt_natCast]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_ω, mul_one]
  simp

/-! ## The star of a point of the cone -/

section Cone

variable {o : Fin N.V} {M : ℝ}

/-- **The star of a point of the cone**: its label has degree six, and its link, read from some
`k₀`, is the labels of its six neighbours. -/
theorem exists_lv_coneNbr (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o)
    {P : ℕ × ℕ × ℕ} (ha : 1 ≤ P.2.1) (hM : ((P.2.1 + P.2.2 : ℕ) : ℝ) + 1 < M) :
    N.deg (coneLab N o P) = 6 ∧
      ∃ k₀ : ℕ, ∀ n : Fin 6, N.lv (coneLab N o P) (k₀ + n) = coneLab N o (coneNbr (N.deg o) n P) := by
  have hN := h.1
  have hL := h.2.1 o
  have hn := norm_latPt_le_add P.2.1 P.2.2
  push_cast at hM
  refine ⟨deg_devQuad h hcone hret P.1 P.2.1 P.2.2 ha (by linarith), ?_⟩
  have hφ : IsLatChart N (devLabel N o (P.1 + (N.deg o - 1))) (upDiscFaces M) :=
    isLatChart_mono (isLatChart_up h hcone hret _) (upDiscFaces_subset_upFaces M)
  have hv : secPt 1 P.2.1 P.2.2 ∈ latInt (upDiscFaces M) := by
    apply mem_latInt_upDisc
    · rw [(secPt_vals _ _).2.1]
      push_cast
      omega
    · rw [norm_latZ_secPt]
      linarith
  obtain ⟨k₀, -, hk⟩ := exists_lv_eq hN hφ hv (h.2.1 _)
  rw [devLabel_cone_ctr hN hL] at hk
  refine ⟨k₀, fun n => ?_⟩
  rw [hk n, Fin.cast_val_eq_self, devLabel_coneNbr hN hL n ha]


/-- Six neighbours, six labels. -/
theorem eq_of_lv_eq (h : N.IsTriSurface) {w : Fin N.V} (h6 : N.deg w = 6) {k₀ : ℕ} {i i' : Fin 6}
    (he : N.lv w (k₀ + i) = N.lv w (k₀ + i')) : i = i' := by
  rw [lv_eq_lv_iff h.1 (h.2.1 w), h6] at he
  ext
  omega

/-- **The labels about a cone point are injective**: two points `P`, `P'` of the cone, off the apex,
whose levels `a + b` sum to less than `M`, carry one label only if they are one point. -/
theorem coneLab_inj (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o)
    {P P' : ℕ × ℕ × ℕ} (ha : 1 ≤ P.2.1) (ha' : 1 ≤ P'.2.1)
    (hM : ((P.2.1 + P.2.2 + (P'.2.1 + P'.2.2) : ℕ) : ℝ) < M)
    (he : coneLab N o P = coneLab N o P') : P.1 % N.deg o = P'.1 % N.deg o ∧ P.2 = P'.2 := by
  have hN := h.1
  have hL := h.2.1 o
  have hd := deg_pos hN hL
  suffices key : ∀ s : ℕ, ∀ P P' : ℕ × ℕ × ℕ, P.2.1 + P.2.2 = s → 1 ≤ P.2.1 → 1 ≤ P'.2.1 →
      ((s + (P'.2.1 + P'.2.2) : ℕ) : ℝ) < M → coneLab N o P = coneLab N o P' →
      P.1 % N.deg o = P'.1 % N.deg o ∧ P.2 = P'.2 from key _ P P' rfl ha ha' hM he
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro P P' hs ha ha' hM he
  have hlt : ∀ n : ℕ, n ≤ s + (P'.2.1 + P'.2.2) → (n : ℝ) < M := fun n hn =>
    lt_of_le_of_lt (by exact_mod_cast hn) hM
  have hnorm : ∀ Q : ℕ × ℕ × ℕ, Q.2.1 + Q.2.2 ≤ s + (P'.2.1 + P'.2.2) →
      ‖latPt (Q.2.1 : ℤ) (Q.2.2 : ℤ)‖ < M := fun Q hQ => by
    have := norm_latPt_le_add Q.2.1 Q.2.2
    have := hlt _ hQ
    push_cast at this
    linarith
  have hMP : ((P.2.1 + P.2.2 : ℕ) : ℝ) + 1 < M := by
    have := hlt (P.2.1 + P.2.2 + 1) (by omega)
    push_cast at this ⊢
    linarith
  have hMP' : ((P'.2.1 + P'.2.2 : ℕ) : ℝ) + 1 < M := by
    have := hlt (P'.2.1 + P'.2.2 + 1) (by omega)
    push_cast at this ⊢
    linarith
  obtain ⟨hdeg, k₀, hk₀⟩ := exists_lv_coneNbr h hcone hret ha hMP
  obtain ⟨-, k₀', hk₀'⟩ := exists_lv_coneNbr h hcone hret ha' hMP'
  rw [← he] at hk₀'
  -- the direction at `P'` matching the inward direction at `P`
  obtain ⟨n', hn'⟩ : ∃ n' : Fin 6,
      N.lv (coneLab N o P) (k₀' + n') = N.lv (coneLab N o P) (k₀ + ((4 : Fin 6) : ℕ)) := by
    refine ⟨⟨(k₀ + 4 + 5 * k₀') % 6, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    rw [lv_eq_lv_iff hN (h.2.1 _), hdeg]
    simp only [Fin.isValue]
    norm_num
    omega
  have hQQ' : coneLab N o (coneNbr (N.deg o) n' P') = coneLab N o (coneNbr (N.deg o) 4 P) := by
    rw [← hk₀', hn', hk₀]
  have hlevQ := coneNbr_four_level (N.deg o) ha
  have hlevQ' := coneNbr_level_le (N.deg o) n' P'
  rcases Nat.eq_zero_or_pos (coneNbr (N.deg o) 4 P).2.1 with hQ0 | hQ1
  · -- the inward neighbour of `P` is the apex: `P = (k, 1, 0)`
    obtain ⟨-, hP, hQb⟩ := coneNbr_apex ha hQ0
    have hQo : coneLab N o (coneNbr (N.deg o) 4 P) = o := by
      rw [show coneNbr (N.deg o) 4 P = ((coneNbr (N.deg o) 4 P).1, 0, 0) from
        Prod.ext rfl (Prod.ext hQ0 hQb), coneLab_apex]
    rcases Nat.eq_zero_or_pos (coneNbr (N.deg o) n' P').2.1 with hQ'0 | hQ'1
    · obtain ⟨-, hP', -⟩ := coneNbr_apex ha' hQ'0
      refine ⟨?_, hP.trans hP'.symm⟩
      rw [show P = (P.1, 1, 0) from Prod.ext rfl hP, show P' = (P'.1, 1, 0) from Prod.ext rfl hP',
        coneLab_one_zero, coneLab_one_zero] at he
      exact (lv_eq_lv_iff hN hL _ _).1 he
    · exact absurd (hQQ'.trans hQo) (hret _ _ _ hQ'1 (hnorm _ (by omega)))
  · rcases Nat.eq_zero_or_pos (coneNbr (N.deg o) n' P').2.1 with hQ'0 | hQ'1
    · obtain ⟨-, -, hQ'b⟩ := coneNbr_apex ha' hQ'0
      have hQ'o : coneLab N o (coneNbr (N.deg o) n' P') = o := by
        rw [show coneNbr (N.deg o) n' P' = ((coneNbr (N.deg o) n' P').1, 0, 0) from
          Prod.ext rfl (Prod.ext hQ'0 hQ'b), coneLab_apex]
      exact absurd (hQQ'.symm.trans hQ'o) (hret _ _ _ hQ1 (hnorm _ (by omega)))
    · -- both inward steps stay off the apex: the induction
      set Q := coneNbr (N.deg o) 4 P with hQ
      set Q' := coneNbr (N.deg o) n' P' with hQ'
      obtain ⟨hQk, hQab⟩ := ih (Q.2.1 + Q.2.2) (by omega) Q Q' rfl hQ1 hQ'1
        (lt_of_le_of_lt (by exact_mod_cast (by omega :
          Q.2.1 + Q.2.2 + (Q'.2.1 + Q'.2.2) ≤ s + (P'.2.1 + P'.2.2))) hM) hQQ'.symm
      obtain ⟨i, hi2, hi1⟩ := coneNbr_symm hd 4 ha hQ1
      obtain ⟨i', hi2', hi1'⟩ := coneNbr_symm hd n' ha' hQ'1
      obtain ⟨hc1, hc2⟩ := coneNbr_congr (d := N.deg o) i hQk hQab
      have hMQ' : ((Q'.2.1 + Q'.2.2 : ℕ) : ℝ) + 1 < M := by
        have := hlt (Q'.2.1 + Q'.2.2 + 1) (by omega)
        push_cast at this ⊢
        linarith
      obtain ⟨hdeg', k₀'', hk₀''⟩ := exists_lv_coneNbr h hcone hret hQ'1 hMQ'
      have hii : i = i' := by
        refine eq_of_lv_eq h hdeg' (k₀ := k₀'') ?_
        rw [hk₀'', hk₀'', ← coneLab_congr hN hL hc1 hc2, coneLab_congr hN hL hi1 hi2, he,
          ← coneLab_congr hN hL hi1' hi2']
      subst hii
      exact ⟨hi1.symm.trans (hc1.trans hi1'), hi2.symm.trans (hc2.trans hi2')⟩


/-- **Injectivity on the half-open cone region**: the labelling `k₁` about `o` is injective on the
apex and the points `secPt σ a b`, `σ < d`, `a ≥ 1`, of level `a + b < L`, when `2L ≤ M`. -/
theorem devLabel_injOn_cone (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o) (k₁ : ℕ) {L : ℝ}
    (hLM : 2 * L ≤ M) :
    Set.InjOn (devLabel N o k₁) {u | u = 0 ∨ ∃ σ : Fin 6, (σ : ℕ) < N.deg o ∧
      ∃ a b : ℕ, 1 ≤ a ∧ ((a + b : ℕ) : ℝ) < L ∧ u = secPt σ a b} := by
  have hne : ∀ σ : Fin 6, ∀ a b : ℕ, 1 ≤ a → ((a + b : ℕ) : ℝ) < L →
      devLabel N o k₁ (secPt σ a b) ≠ o := by
    intro σ a b ha hab
    rw [devLabel_secPt_pos σ ha b]
    refine hret _ a b ha ?_
    have := norm_latPt_le_add a b
    have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    push_cast at hab
    linarith [Nat.cast_nonneg (α := ℝ) b]
  rintro u (rfl | ⟨σ, hσ, a, b, ha, hab, rfl⟩) u' (rfl | ⟨σ', hσ', a', b', ha', hab', rfl⟩) he
  · rfl
  · rw [devLabel_zero] at he
    exact absurd he.symm (hne σ' a' b' ha' hab')
  · rw [devLabel_zero] at he
    exact absurd he (hne σ a b ha hab)
  · rw [devLabel_secPt_pos σ ha b, devLabel_secPt_pos σ' ha' b'] at he
    have hM : (((k₁ + (σ : ℕ), a, b).2.1 + (k₁ + (σ : ℕ), a, b).2.2 +
        ((k₁ + (σ' : ℕ), a', b').2.1 + (k₁ + (σ' : ℕ), a', b').2.2) : ℕ) : ℝ) < M := by
      show ((a + b + (a' + b') : ℕ) : ℝ) < M
      push_cast at hab hab' ⊢
      linarith
    obtain ⟨h1, h2⟩ := coneLab_inj h hcone hret (P := (k₁ + (σ : ℕ), a, b))
      (P' := (k₁ + (σ' : ℕ), a', b')) ha ha' hM he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    have h3 := Nat.ModEq.add_left_cancel' k₁ h1
    have hσσ : σ = σ' := by
      ext
      unfold Nat.ModEq at h3
      rwa [Nat.mod_eq_of_lt hσ, Nat.mod_eq_of_lt hσ'] at h3
    rw [hσσ]

end Cone

/-! ## Faces of the closed sector `0` -/

/-- A point of nonnegative lattice coordinates lies in a lattice face whose corners have
nonnegative coordinates of sum at most `crdA w + crdB w + 2`. -/
theorem exists_face_nonneg {w : ℂ} (hA : 0 ≤ crdA w) (hB : 0 ≤ crdB w) :
    ∃ F : LatFace, IsLatFace F ∧ InLatFace F w ∧ ∀ i, 0 ≤ (corner F i).1 ∧ 0 ≤ (corner F i).2 ∧
      (((corner F i).1 + (corner F i).2 : ℤ) : ℝ) ≤ crdA w + crdB w + 2 := by
  obtain ⟨a, ha1, ha2⟩ : ∃ a : ℕ, (a : ℝ) ≤ crdA w ∧ crdA w < a + 1 :=
    ⟨⌊crdA w⌋₊, Nat.floor_le hA, Nat.lt_floor_add_one _⟩
  obtain ⟨b, hb1, hb2⟩ : ∃ b : ℕ, (b : ℝ) ≤ crdB w ∧ crdB w < b + 1 :=
    ⟨⌊crdB w⌋₊, Nat.floor_le hB, Nat.lt_floor_add_one _⟩
  have hw := eq_crd w
  by_cases hst : crdA w - a + (crdB w - b) ≤ 1
  · refine ⟨upFace a b, ⟨a, b, Or.inl rfl⟩,
      ⟨![1 - (crdA w - a) - (crdB w - b), crdA w - a, crdB w - b], ?_, ?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]
      ring
    · conv_lhs => rw [hw]
      simp [Fin.sum_univ_three, upFace, latZ_eq]
      ring
    · intro i
      fin_cases i <;> simp [upFace] <;> (first | refine ⟨by positivity, ?_⟩ | skip) <;> linarith
  · push Not at hst
    refine ⟨downFace a b, ⟨a, b, Or.inr rfl⟩,
      ⟨![1 - (crdB w - b), crdA w - a + (crdB w - b) - 1, 1 - (crdA w - a)], ?_, ?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]
    · conv_lhs => rw [hw]
      simp [Fin.sum_univ_three, downFace, latZ_eq]
      ring
    · intro i
      fin_cases i <;> simp [downFace] <;> (first | refine ⟨by positivity, by positivity, ?_⟩ | refine ⟨by positivity, ?_⟩) <;> linarith

/-- In the closed sector `0`, the level is at most `2/√3` times the norm. -/
theorem crd_add_le {w : ℂ} (hA : 0 ≤ crdA w) (hB : 0 ≤ crdB w) :
    √3 * (crdA w + crdB w) ≤ 2 * ‖w‖ := by
  have hsq : ‖w‖ ^ 2 = crdA w ^ 2 + crdA w * crdB w + crdB w ^ 2 := by
    conv_lhs => rw [eq_crd w]
    exact sq_norm_add_mul_ω _ _
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hsq]
  nlinarith [sq_nonneg (crdA w - crdB w)]

/-! ## The developed position in polar form -/

/-- In chart sector `k`, `ζ e^{-2πik/d} = ‖ζ‖ e^{iα}` with `α ∈ [0, 2π/d]`, and the developed
position is `‖ζ‖^{d/6} e^{iαd/6}`. -/
theorem conePos_polar {o : Fin N.V} (h3 : 3 ≤ N.deg o) {k : ℕ} {ζ : ℂ}
    (hζ : ζ ∈ N.chartSector o k) :
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ 2 * π / N.deg o ∧
      ζ * cexp (-(↑(2 * π * k / N.deg o) * I)) = ↑‖ζ‖ * cexp (↑α * I) ∧
      conePos N o k ζ = ↑(‖ζ‖ ^ ((N.deg o : ℝ) / 6)) * cexp (↑((N.deg o : ℝ) / 6 * α) * I) := by
  have hd0 : (0 : ℝ) < N.deg o := by
    have : (3 : ℝ) ≤ N.deg o := by exact_mod_cast h3
    linarith
  obtain ⟨h0, h1⟩ := arg_mem_of_mem_sec (by positivity) hζ
  have hz : ζ * cexp (-(↑(2 * π * k / N.deg o) * I)) =
      ↑‖ζ‖ * cexp (↑(arg (ζ * cexp (-(↑(2 * π * k / N.deg o) * I)))) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I (ζ * cexp (-(↑(2 * π * k / N.deg o) * I)))]
    rw [norm_mul_cexp_neg]
  exact ⟨_, h0, h1, hz, (sector_polar h3 (norm_nonneg _) h0 h1 hz).2⟩

theorem eq_of_polar {ζ : ℂ} {θ α : ℝ} (h : ζ * cexp (-(↑θ * I)) = ↑‖ζ‖ * cexp (↑α * I)) :
    ζ = ↑‖ζ‖ * cexp (↑(α + θ) * I) := by
  have e : ζ = ζ * cexp (-(↑θ * I)) * cexp (↑θ * I) := by
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  conv_lhs => rw [e, h]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **The analytic step**: if the developed positions of `ζ₁` in chart sector `k₁` and of `ζ₂` in
chart sector `k₂` differ by the rotation `ω^j`, `j ≤ 4`, `k₁ + j ≡ k₂ (mod d)`, then `ζ₁ = ζ₂`. -/
theorem eq_of_conePos_eq_rot {o : Fin N.V} (h3 : 3 ≤ N.deg o) {k₁ k₂ j : ℕ} (hj : j ≤ 4)
    (hk : k₁ + j = k₂ ∨ k₁ + j = k₂ + N.deg o) {ζ₁ ζ₂ : ℂ} (hζ₁ : ζ₁ ∈ N.chartSector o k₁)
    (hζ₂ : ζ₂ ∈ N.chartSector o k₂) (he : conePos N o k₁ ζ₁ = ω ^ j * conePos N o k₂ ζ₂) :
    ζ₁ = ζ₂ := by
  have hd : (3 : ℝ) ≤ N.deg o := by exact_mod_cast h3
  have hd0 : (0 : ℝ) < N.deg o := by linarith
  have hπ := Real.pi_pos
  have hc : (0 : ℝ) < (N.deg o : ℝ) / 6 := by positivity
  obtain ⟨α₁, hα₁0, hα₁1, hz₁, hw₁⟩ := conePos_polar h3 hζ₁
  obtain ⟨α₂, hα₂0, hα₂1, hz₂, hw₂⟩ := conePos_polar h3 hζ₂
  have hr₁ := Real.rpow_nonneg (norm_nonneg ζ₁) ((N.deg o : ℝ) / 6)
  have hr₂ := Real.rpow_nonneg (norm_nonneg ζ₂) ((N.deg o : ℝ) / 6)
  have hn : ‖ζ₁‖ ^ ((N.deg o : ℝ) / 6) = ‖ζ₂‖ ^ ((N.deg o : ℝ) / 6) := by
    have := congrArg norm he
    rwa [hw₁, hw₂, norm_polar hr₁, norm_mul, norm_ω_pow, one_mul, norm_polar hr₂] at this
  have hn' : ‖ζ₁‖ = ‖ζ₂‖ := (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hc.ne').1 hn
  rcases eq_or_ne ‖ζ₁‖ 0 with h0 | h0
  · have h0' : ‖ζ₂‖ = 0 := by rw [← hn']; exact h0
    rw [norm_eq_zero.1 h0, norm_eq_zero.1 h0']
  have hr : 0 < ‖ζ₁‖ ^ ((N.deg o : ℝ) / 6) :=
    Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) _
  have hωj : (ω : ℂ) ^ j = cexp (↑(j * (π / 3)) * I) := by
    rw [show (ω : ℂ) = cexp (↑(π / 3) * I) from ω₆_eq, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hexp : cexp (↑((N.deg o : ℝ) / 6 * α₁) * I) =
      cexp (↑((N.deg o : ℝ) / 6 * α₂ + j * (π / 3)) * I) := by
    rw [hw₁, hw₂, ← hn, hωj] at he
    have e2 : cexp (↑(j * (π / 3)) * I) * (↑(‖ζ₁‖ ^ ((N.deg o : ℝ) / 6)) *
        cexp (↑((N.deg o : ℝ) / 6 * α₂) * I)) = ↑(‖ζ₁‖ ^ ((N.deg o : ℝ) / 6)) *
        cexp (↑((N.deg o : ℝ) / 6 * α₂ + j * (π / 3)) * I) := by
      rw [ofReal_add, add_mul, Complex.exp_add]
      ring
    rw [e2] at he
    exact mul_left_cancel₀ (ofReal_ne_zero.2 hr.ne') he
  obtain ⟨n, hn2⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hn3 : (N.deg o : ℝ) / 6 * α₁ - ((N.deg o : ℝ) / 6 * α₂ + j * (π / 3)) - 2 * π * n = 0 := by
    have h : (((N.deg o : ℝ) / 6 * α₁ - ((N.deg o : ℝ) / 6 * α₂ + j * (π / 3)) - 2 * π * n : ℝ) :
        ℂ) * I = 0 := by
      push_cast at hn2 ⊢
      linear_combination hn2
    exact ofReal_eq_zero.1 ((mul_eq_zero.1 h).resolve_right I_ne_zero)
  have hβ : ∀ α : ℝ, α ≤ 2 * π / N.deg o → (N.deg o : ℝ) / 6 * α ≤ π / 3 := fun α hα => by
    calc (N.deg o : ℝ) / 6 * α ≤ (N.deg o : ℝ) / 6 * (2 * π / N.deg o) :=
          mul_le_mul_of_nonneg_left hα hc.le
      _ = π / 3 := by field_simp; ring
  have hβ₁ := hβ α₁ hα₁1
  have hβ₂ := hβ α₂ hα₂1
  have hβ₁0 : 0 ≤ (N.deg o : ℝ) / 6 * α₁ := by positivity
  have hβ₂0 : 0 ≤ (N.deg o : ℝ) / 6 * α₂ := by positivity
  have hj' : (j : ℝ) ≤ 4 := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hn0 : n = 0 := by
    have h1 : (n : ℝ) < 1 := by nlinarith
    have h2 : (-1 : ℝ) < n := by nlinarith
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  subst hn0
  have hα : α₁ - α₂ = 2 * π * j / N.deg o := by
    rw [eq_div_iff hd0.ne']
    push_cast at hn3
    linear_combination 6 * hn3
  rw [eq_of_polar hz₁, eq_of_polar hz₂, hn']
  congr 1
  rcases hk with hk | hk
  · refine cexp_angle_eq 0 ?_
    have hkr : (k₁ : ℝ) + j = k₂ := by exact_mod_cast hk
    have e : α₁ = α₂ + 2 * π * j / N.deg o := by linarith
    rw [e, ← hkr]
    field_simp
    ring
  · refine cexp_angle_eq 1 ?_
    have hkr : (k₁ : ℝ) + j = k₂ + N.deg o := by exact_mod_cast hk
    have e : α₁ = α₂ + 2 * π * j / N.deg o := by linarith
    have e2 : (k₁ : ℝ) = k₂ + N.deg o - j := by linarith
    rw [e, e2]
    field_simp
    ring

theorem conePos_sec0 {o : Fin N.V} (h3 : 3 ≤ N.deg o) {k : ℕ} {ζ : ℂ}
    (hζ : ζ ∈ N.chartSector o k) :
    0 ≤ crdA (conePos N o k ζ) ∧ 0 ≤ crdB (conePos N o k ζ) ∧
      ‖conePos N o k ζ‖ = ‖ζ‖ ^ ((N.deg o : ℝ) / 6) := by
  have hd0 : (0 : ℝ) < N.deg o := by
    have : (3 : ℝ) ≤ N.deg o := by exact_mod_cast h3
    linarith
  have hπ := Real.pi_pos
  obtain ⟨α, hα0, hα1, -, hw⟩ := conePos_polar h3 hζ
  have hr := Real.rpow_nonneg (norm_nonneg ζ) ((N.deg o : ℝ) / 6)
  have hβ : (N.deg o : ℝ) / 6 * α ≤ π / 3 := by
    calc (N.deg o : ℝ) / 6 * α ≤ (N.deg o : ℝ) / 6 * (2 * π / N.deg o) :=
          mul_le_mul_of_nonneg_left hα1 (by positivity)
      _ = π / 3 := by field_simp; ring
  have hc := crd_nonneg_of_polar hr (by positivity) hβ
  rw [hw]
  exact ⟨hc.1, hc.2, norm_polar hr _⟩

theorem eq_secPt_zero {c : ℤ × ℤ} (h1 : 0 ≤ c.1) (h2 : 0 ≤ c.2) :
    c = secPt 0 c.1.toNat c.2.toNat := by
  rw [(secPt_vals _ _).1, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]

/-- A point of a closed sector `σ`, `σ + 1 < d`, of level below `L` lies in the half-open cone
region. -/
theorem secPt_mem_cone {d : ℕ} (hd6 : d ≤ 6) (σ : Fin 6) (hσ : (σ : ℕ) + 1 < d) {L : ℝ} (p q : ℕ)
    (hpq : ((p + q : ℕ) : ℝ) < L) :
    secPt σ p q ∈ {u : ℤ × ℤ | u = 0 ∨ ∃ σ' : Fin 6, (σ' : ℕ) < d ∧
      ∃ a b : ℕ, 1 ≤ a ∧ ((a + b : ℕ) : ℝ) < L ∧ u = secPt σ' a b} := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact Or.inl (secPt_zero_zero σ)
    · refine Or.inr ⟨σ + 1, ?_, q, 0, hq, by simpa using hpq, secPt_zero_left σ q⟩
      have h5 : (σ : ℕ) < 5 := by omega
      rw [Fin.val_add, show ((1 : Fin 6) : ℕ) = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
  · exact Or.inr ⟨σ, by omega, p, q, hp, hpq, rfl⟩

section Emb

variable {o : Fin N.V} {M : ℝ}

/-- The cone chart at a point of chart sector `k`, through the weights of a face of the closed
sector `0` of the labelling `k` whose corners have level below `L`. -/
theorem coneChart_weights (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o) {R L : ℝ}
    (hRL : 2 * R / √3 + 2 ≤ L) (hRM : R ≤ M) {k : ℕ} {ζ : ℂ} (hζ : ζ ∈ N.chartSector o k)
    (hζR : ‖ζ‖ ^ ((N.deg o : ℝ) / 6) < R) :
    ∃ F : LatFace, ∃ l : Fin 3 → ℝ, (∀ i, 0 ≤ (corner F i).1 ∧ 0 ≤ (corner F i).2 ∧
        (((corner F i).1.toNat + (corner F i).2.toNat : ℕ) : ℝ) < L) ∧
      conePos N o k ζ = ∑ i, (l i : ℂ) * latZ (corner F i) ∧
      (coneChart N h.1 o ζ).pt = ∑ i, l i • N.vtx (devLabel N o k (corner F i)) := by
  obtain ⟨hA, hB, hn⟩ := conePos_sec0 (h.2.2 o) hζ
  obtain ⟨F, hF, ⟨l, hl0, hl1, hw⟩, hc⟩ := exists_face_nonneg hA hB
  have hlev := crd_add_le hA hB
  have hs3 : 0 < √3 := by positivity
  have hAB : crdA (conePos N o k ζ) + crdB (conePos N o k ζ) < 2 * R / √3 := by
    rw [lt_div_iff₀ hs3]
    linarith
  refine ⟨F, l, fun i => ⟨(hc i).1, (hc i).2.1, ?_⟩, hw, ?_⟩
  · have e : (((corner F i).1.toNat + (corner F i).2.toNat : ℕ) : ℝ) =
        (((corner F i).1 + (corner F i).2 : ℤ) : ℝ) := by
      push_cast
      rw [show (((corner F i).1.toNat : ℕ) : ℝ) = (((corner F i).1 : ℤ) : ℝ) by
          exact_mod_cast Int.toNat_of_nonneg (hc i).1,
        show (((corner F i).2.toNat : ℕ) : ℝ) = (((corner F i).2 : ℤ) : ℝ) by
          exact_mod_cast Int.toNat_of_nonneg (hc i).2.1]
    rw [e]
    linarith [(hc i).2.2]
  · rw [coneChart_eq_sector' h hζ]
    have hs : latDev (devLabel N o k) (conePos N o k ζ) ∈ N.surface := by
      apply latDev_mem_surface h.1 (isLatChart_up h hcone hret k)
      exact ⟨F, ⟨hF, fun i => (hc i).2.1, _, ⟨l, hl0, hl1, hw⟩, by rw [hn]; linarith⟩,
        l, hl0, hl1, hw⟩
    rw [latChart_pt h.1 _ hs, hw, latDev_eq_weights _ hF hl0 hl1]

/-- **The cone disc embeds, ordered case**: chart sectors `k₁` and `k₂ ≡ k₁ + j`, `j + 2 ≤ d`. -/
theorem coneChart_eq_ordered (h : N.IsTriSurface) (h6 : N.deg o ≤ 6)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o) {R L : ℝ}
    (hR : 0 ≤ R) (hRL : 2 * R / √3 + 2 ≤ L) (hLM : 2 * L ≤ M) {k₁ k₂ : ℕ} {j : Fin 6}
    (hj : (j : ℕ) + 2 ≤ N.deg o) (hk : k₁ + j = k₂ ∨ k₁ + j = k₂ + N.deg o) {ζ₁ ζ₂ : ℂ}
    (hζ₁ : ζ₁ ∈ N.chartSector o k₁) (hζ₂ : ζ₂ ∈ N.chartSector o k₂)
    (hR₁ : ‖ζ₁‖ ^ ((N.deg o : ℝ) / 6) < R) (hR₂ : ‖ζ₂‖ ^ ((N.deg o : ℝ) / 6) < R)
    (he : coneChart N h.1 o ζ₁ = coneChart N h.1 o ζ₂) : ζ₁ = ζ₂ := by
  have hN := h.1
  have hLo := h.2.1 o
  have h3 := h.2.2 o
  have hs3 : 0 < √3 := by positivity
  have h32 : √3 ≤ 2 := by nlinarith [sqrt3_mul_self, Real.sqrt_nonneg 3]
  have hRM : R ≤ M := by
    have : R ≤ 2 * R / √3 := by
      rw [le_div_iff₀ hs3]
      nlinarith
    linarith
  obtain ⟨F₁, l, hc₁, hw₁, hv₁⟩ := coneChart_weights h hcone hret hRL hRM hζ₁ hR₁
  obtain ⟨F₂, m, hc₂, hw₂, hv₂⟩ := coneChart_weights h hcone hret hRL hRM hζ₂ hR₂
  have hrel : ∀ i, devLabel N o k₂ (corner F₂ i) =
      devLabel N o k₁ (secPt j (corner F₂ i).1.toNat (corner F₂ i).2.toNat) := by
    intro i
    conv_lhs => rw [eq_secPt_zero (hc₂ i).1 (hc₂ i).2.1]
    rw [devLabel_secPt_le 0 (by simp), devLabel_secPt_le j (by omega), Fin.val_zero, add_zero]
    rcases hk with hk | hk
    · rw [hk]
    · rw [hk, devQuad_add_deg hN hLo]
  have hpt : ∑ i, l i • N.vtx (devLabel N o k₁ (corner F₁ i)) =
      ∑ i, m i • N.vtx (devLabel N o k₁ (secPt j (corner F₂ i).1.toNat (corner F₂ i).2.toNat)) := by
    rw [← hv₁, he, hv₂]
    exact Finset.sum_congr rfl fun i _ => by rw [hrel i]
  have hsub : ↑(Finset.image (corner F₁) Finset.univ ∪ Finset.image
      (fun i => secPt j (corner F₂ i).1.toNat (corner F₂ i).2.toNat) Finset.univ) ⊆
      {u : ℤ × ℤ | u = 0 ∨ ∃ σ' : Fin 6, (σ' : ℕ) < N.deg o ∧
        ∃ a b : ℕ, 1 ≤ a ∧ ((a + b : ℕ) : ℝ) < L ∧ u = secPt σ' a b} := by
    intro u hu
    rw [Finset.coe_union, Finset.coe_image, Finset.coe_image] at hu
    rcases hu with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
    · rw [eq_secPt_zero (hc₁ i).1 (hc₁ i).2.1]
      exact secPt_mem_cone h6 0 (by simp; omega) _ _ (hc₁ i).2.2
    · exact secPt_mem_cone h6 j (by omega) _ _ (hc₂ i).2.2
  have key := sum_latZ_eq_of_sum_vtx_eq ((devLabel_injOn_cone h hcone hret k₁ hLM).mono hsub)
    (c := corner F₁) (d := fun i => secPt j (corner F₂ i).1.toNat (corner F₂ i).2.toNat)
    (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hpt
  have hrot : ∀ i, latZ (secPt j (corner F₂ i).1.toNat (corner F₂ i).2.toNat) =
      ω ^ (j : ℕ) * latZ (corner F₂ i) := by
    intro i
    rw [latZ_secPt, Int.toNat_of_nonneg (hc₂ i).1, Int.toNat_of_nonneg (hc₂ i).2.1]
    rfl
  have hfin : conePos N o k₁ ζ₁ = ω ^ (j : ℕ) * conePos N o k₂ ζ₂ := by
    rw [hw₁, key, hw₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hrot i]; ring
  exact eq_of_conePos_eq_rot h3 (by omega) hk hζ₁ hζ₂ hfin

theorem exists_rot {d : ℕ} (hd : 3 ≤ d) {k₁ k₂ : ℕ} (h1 : k₁ < d) (h2 : k₂ < d) :
    (∃ j, j + 2 ≤ d ∧ (k₁ + j = k₂ ∨ k₁ + j = k₂ + d)) ∨
      (∃ j, j + 2 ≤ d ∧ (k₂ + j = k₁ ∨ k₂ + j = k₁ + d)) := by
  rcases le_or_gt k₁ k₂ with h | h
  · by_cases hj : k₂ - k₁ + 2 ≤ d
    · exact Or.inl ⟨k₂ - k₁, hj, Or.inl (by omega)⟩
    · exact Or.inr ⟨1, by omega, Or.inr (by omega)⟩
  · by_cases hj : k₁ - k₂ + 2 ≤ d
    · exact Or.inr ⟨k₁ - k₂, hj, Or.inl (by omega)⟩
    · exact Or.inl ⟨1, by omega, Or.inr (by omega)⟩

/-- **The cone disc embeds** (`hemb`): if every vertex other than `o` within flat distance `M` of
`o` has degree six, no quadrant label of norm below `M` is `o`, and `4R/√3 + 4 ≤ M`, the cone chart
at `o` is injective on `ball 0 (R^p)`. -/
theorem injOn_coneChart_of_label (h : N.IsTriSurface) (h6 : N.deg o ≤ 6)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o) {R : ℝ} (hR : 0 ≤ R)
    (hRM : 2 * (2 * R / √3 + 2) ≤ M) :
    Set.InjOn (coneChart N h.1 o) (Metric.ball 0 (R ^ N.coneExp o)) := by
  have h3 := h.2.2 o
  intro ζ₁ hζ₁ ζ₂ hζ₂ he
  have hR₁ := rpow_deg_lt h hR (mem_ball_zero_iff.1 hζ₁)
  have hR₂ := rpow_deg_lt h hR (mem_ball_zero_iff.1 hζ₂)
  obtain ⟨k₁, hk₁, hs₁⟩ := exists_chartSector h3 ζ₁
  obtain ⟨k₂, hk₂, hs₂⟩ := exists_chartSector h3 ζ₂
  rcases exists_rot h3 hk₁ hk₂ with ⟨j, hj, hk⟩ | ⟨j, hj, hk⟩
  · exact coneChart_eq_ordered h h6 hcone hret hR le_rfl hRM (j := ⟨j, by omega⟩) hj hk hs₁ hs₂
      hR₁ hR₂ he
  · exact (coneChart_eq_ordered h h6 hcone hret hR le_rfl hRM (j := ⟨j, by omega⟩) hj hk hs₂ hs₁
      hR₂ hR₁ he.symm).symm

end Emb

end

end FixedSep.ConeLab
