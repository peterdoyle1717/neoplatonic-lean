import FixedSep.EmptyCircle
import FixedSep.Tests

/-!
# F, packet 7: the lift and the realization

The lift `(L)`: `vec h₀ = (0, 0, 1, 1)/√2` and `vec v = (2 Re z_v, −2 Im z_v, |z_v|² − 1, |z_v|² + 1)/(√2 e^{2 q v})` is
an `IdealRealization` of the developed flat row, `StrictlyConvex` by three determinant identities: `det4_lifts`, whose
sign is `powDet`'s (`EmptyCircle.empty_circle`); `det4_lifts_hub`, whose sign is the disk face's orientation; and
`det4_hub_first` with its two rotations, whose sign is the hexagon edge's (`hex_strict`). `separatedExistenceFlat`, (R),
is the deliverable `SeparatedExistenceFlatTarget`.
-/

set_option autoImplicit false

namespace FixedSep.Lift

open FixedSep FixedSep.TrialExport FixedSep.FlatMargins FixedSep.BlendLoad FixedSep.Develop FixedSep.ConvexTurn
  FixedSep.Embed FixedSep.EmptyCircle Net
open Complex
open scoped Real

noncomputable section

variable {N : Net}

/-- The two equal nonzero coordinates of `vec h₀`, `1/√2`. -/
def hubC : ℝ := 1 / √2

/-- `vec h₀`, the null vector of the point at infinity. -/
def hubVec : Fin 4 → ℝ := ![0, 0, hubC, hubC]

/-- The null vector over `z` with weight `c`. The second coordinate's minus sign makes `det4_lifts_hub` positive. -/
def liftVec (c : ℝ) (z : ℂ) : Fin 4 → ℝ :=
  ![c * (2 * z.re), c * (-2 * z.im), c * (normSq z - 1), c * (normSq z + 1)]

/-- The weight `1/(√2 e^{2q})`. -/
def weight (q : ℝ) : ℝ := 1 / (√2 * Real.exp (2 * q))

/-- The vectors of the lift. -/
def vecOf {N : Net} (h₀ : Fin N.V) (z : Fin N.V → ℂ) (q : Fin N.V → ℝ) (v : Fin N.V) : Fin 4 → ℝ :=
  if v = h₀ then hubVec else liftVec (weight (q v)) (z v)

/-! ## Identities -/

theorem sqrt_two_mul_self : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)

theorem hubC_pos : 0 < hubC := by unfold hubC; positivity

theorem weight_pos (q : ℝ) : 0 < weight q := by unfold weight; positivity

theorem two_hubC_weight_zero : 2 * hubC * weight 0 = 1 := by
  have h := sqrt_two_mul_self
  have h0 : √2 ≠ 0 := by positivity
  simp only [hubC, weight, mul_zero, Real.exp_zero, mul_one]
  field_simp
  nlinarith

theorem weight_mul (a b : ℝ) : 2 * weight a * weight b * (Real.exp (2 * a) * Real.exp (2 * b)) = 1 := by
  have h := sqrt_two_mul_self
  have h0 : √2 ≠ 0 := by positivity
  simp only [weight]
  field_simp
  nlinarith

theorem mink_hub_self : mink hubVec hubVec = 0 := by simp [mink, hubVec]

theorem mink_lift_self (c : ℝ) (z : ℂ) : mink (liftVec c z) (liftVec c z) = 0 := by
  simp only [mink, liftVec, Matrix.cons_val, normSq_apply]
  ring

theorem mink_hub_lift (c : ℝ) (z : ℂ) : mink hubVec (liftVec c z) = -(2 * hubC * c) := by
  simp only [mink, hubVec, liftVec, Matrix.cons_val]
  ring

theorem mink_lift_hub (c : ℝ) (z : ℂ) : mink (liftVec c z) hubVec = -(2 * hubC * c) := by
  simp only [mink, hubVec, liftVec, Matrix.cons_val]
  ring

theorem mink_lift_lift (c d : ℝ) (a b : ℂ) :
    mink (liftVec c a) (liftVec d b) = -(2 * c * d * normSq (a - b)) := by
  simp only [mink, liftVec, Matrix.cons_val, normSq_apply, sub_re, sub_im]
  ring

theorem det4_lifts (ca cb cc cd : ℝ) (a b c d : ℂ) :
    det4 (liftVec ca a) (liftVec cb b) (liftVec cc c) (liftVec cd d) = 8 * ca * cb * cc * cd * powDet a b c d := by
  rw [Tests.det4_eq]
  simp only [liftVec, Matrix.cons_val, powDet, orient, normSq_apply, sub_re, sub_im]
  ring

theorem det4_lifts_hub (ca cb cc : ℝ) (a b c : ℂ) :
    det4 (liftVec ca a) (liftVec cb b) (liftVec cc c) hubVec = 8 * hubC * ca * cb * cc * orient a b c := by
  rw [Tests.det4_eq]
  simp only [liftVec, hubVec, Matrix.cons_val, orient, normSq_apply, sub_re, sub_im]
  ring

theorem det4_hub_first (cp cp' cx : ℝ) (p p' x : ℂ) :
    det4 hubVec (liftVec cp p) (liftVec cp' p') (liftVec cx x) = -(8 * hubC * cp * cp' * cx * orient p p' x) := by
  rw [Tests.det4_eq]
  simp only [liftVec, hubVec, Matrix.cons_val, orient, normSq_apply, sub_re, sub_im]
  ring

theorem det4_hub_second (cp cp' cx : ℝ) (p p' x : ℂ) :
    det4 (liftVec cp' p') hubVec (liftVec cp p) (liftVec cx x) = -(8 * hubC * cp * cp' * cx * orient p p' x) := by
  rw [Tests.det4_eq]
  simp only [liftVec, hubVec, Matrix.cons_val, orient, normSq_apply, sub_re, sub_im]
  ring

theorem det4_hub_third (cp cp' cx : ℝ) (p p' x : ℂ) :
    det4 (liftVec cp p) (liftVec cp' p') hubVec (liftVec cx x) = -(8 * hubC * cp * cp' * cx * orient p p' x) := by
  rw [Tests.det4_eq]
  simp only [liftVec, hubVec, Matrix.cons_val, orient, normSq_apply, sub_re, sub_im]
  ring

/-! ## On the net -/

section

variable {h₀ : Fin N.V} {z : Fin N.V → ℂ} {θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ} {τ : Fin N.V → ℝ}

/-- A vertex `x ≠ h₀` off a hexagon edge `pₖ, pₖ₊₁` lies strictly left of `z(pₖ₊₁) → z(pₖ)`: (CT) for pins, (E) for free
vertices. -/
theorem hex_strict (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hD : Developed N h₀ z θ) (hT : Turning N h₀ z τ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π)
    {x : Fin N.V} (hx : x ≠ h₀) {k : ℕ} (h1 : x ≠ N.lv h₀ k) (h2 : x ≠ N.lv h₀ (k + 1)) :
    0 < orient (z (N.lv h₀ (k + 1))) (z (N.lv h₀ k)) (z x) := by
  have key := lv_eq_iff hN hL h6
  have e1 : N.lv h₀ (5 * (5 * (k + 1))) = N.lv h₀ (k + 1) := (key _ _).2 (by omega)
  have e2 : N.lv h₀ (5 * (5 * (k + 1) + 1)) = N.lv h₀ k := (key _ _).2 (by omega)
  by_cases hadj : N.adjB h₀ x = false
  · have h := hex_all hN hL h6 (free_inside hN hL h6 hD hT hflat hx hadj) (5 * (k + 1))
    rwa [e1, e2] at h
  · obtain ⟨i, -, rfl⟩ := (adjB_hub_iff hN hL h6 x).1 (by simpa using hadj)
    have hi1 : i % 6 ≠ k % 6 := fun e => h1 ((key _ _).2 e)
    have hi2 : i % 6 ≠ (k + 1) % 6 := fun e => h2 ((key _ _).2 e)
    obtain ⟨t, ht2, ht6, hmod⟩ : ∃ t, 2 ≤ t ∧ t < 6 ∧ (5 * (5 * (k + 1) + t)) % 6 = i % 6 := by
      refine ⟨(5 * i + 6 - (5 * (k + 1)) % 6) % 6, ?_, by omega, by omega⟩
      have hk6 : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
      have hi6 : i % 6 = 0 ∨ i % 6 = 1 ∨ i % 6 = 2 ∨ i % 6 = 3 ∨ i % 6 = 4 ∨ i % 6 = 5 := by omega
      rcases hk6 with h | h | h | h | h | h <;> rcases hi6 with h' | h' | h' | h' | h' | h' <;> omega
    have h := hex_convex (k := 5 * (k + 1)) (j := 5 * (k + 1) + t) hN hL h6 hD hT (by omega) (by omega)
    rwa [e1, e2, (key _ i).2 hmod] at h

/-- The length of an edge of the net with neither end `h₀`, from the developed faces. -/
theorem edge_normSq (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6) {q : Fin N.V → ℝ}
    (hlen : ∀ f ∈ N.faces, (¬∃ a, N.faceVertex f a = h₀) → ∀ j : Fin 3,
      ‖z (N.faceVertex f (j + 1)) - z (N.faceVertex f j)‖ =
        Real.exp (q (N.faceVertex f j) + q (N.faceVertex f (j + 1))))
    {a b : Fin N.V} (ha : a ≠ h₀) (hb : b ≠ h₀) (hd : (a, b) ∈ N.dedges) :
    normSq (z a - z b) = Real.exp (2 * q a) * Real.exp (2 * q b) := by
  have hn : ‖z a - z b‖ = Real.exp (q a + q b) := by
    rcases DF_or_hex hN hL hd ha hb with h | ⟨k, rfl, rfl⟩
    · obtain ⟨f, hf, hno, hm⟩ := h
      obtain ⟨j, rfl, rfl⟩ := exists_corner_of_mem_fedges hm
      rw [norm_sub_rev]
      exact hlen f hf hno j
    · obtain ⟨f, hf, hno, hm⟩ := DF_hex_rev hN hL h6 k
      obtain ⟨j, e1, e2⟩ := exists_corner_of_mem_fedges hm
      have := hlen f hf hno j
      rw [e1, e2] at this
      rw [this, add_comm]
  rw [normSq_eq_norm_sq, hn, sq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- `(L)`: the lift is an equilateral ideal realization, strictly convex. -/
theorem exists_realization (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hD : Developed N h₀ z θ) (hT : Turning N h₀ z τ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π) (hgap : DiskGap N h₀ θ)
    {q : Fin N.V → ℝ}
    (hlen : ∀ f ∈ N.faces, (¬∃ a, N.faceVertex f a = h₀) → ∀ j : Fin 3,
      ‖z (N.faceVertex f (j + 1)) - z (N.faceVertex f j)‖ =
        Real.exp (q (N.faceVertex f j) + q (N.faceVertex f (j + 1))))
    (hq : ∀ p, N.adjB h₀ p = true → q p = 0) :
    ∃ R : IdealRealization N, StrictlyConvex R := by
  have hc := hubC_pos
  have hw := weight_pos
  refine ⟨⟨vecOf h₀ z q, fun v => ?_, fun v => ?_, fun a b hab => ?_⟩, fun f hf x hx => ?_⟩
  · unfold vecOf
    split_ifs
    · exact mink_hub_self
    · exact mink_lift_self _ _
  · unfold vecOf
    split_ifs
    · simpa [hubVec] using hc
    · simp only [liftVec, Matrix.cons_val]
      have := normSq_nonneg (z v)
      have := hw (q v)
      positivity
  · obtain ⟨hne, hadj⟩ := (graph_adj_iff_adjB N a b).1 hab
    have hadj' := ((graph_adj_iff_adjB N b a).1 hab.symm).2
    by_cases ha : a = h₀
    · subst ha
      simp only [vecOf, if_true, if_neg hne.symm]
      rw [mink_hub_lift, hq b hadj]
      linarith [two_hubC_weight_zero]
    · by_cases hb : b = h₀
      · subst hb
        simp only [vecOf, if_true, if_neg ha]
        rw [mink_lift_hub, hq a hadj']
        linarith [two_hubC_weight_zero]
      · simp only [vecOf, if_neg ha, if_neg hb]
        rw [mink_lift_lift]
        have hd : (a, b) ∈ N.dedges := by
          simp only [Net.adjB, Bool.or_eq_true, List.contains_iff_mem] at hadj
          rcases hadj with h | h
          · exact h
          · exact (closedOriented_parts hN).2.1 _ h
        rw [edge_normSq hN hL h6 hlen ha hb hd]
        linarith [weight_mul (q a) (q b)]
  · obtain ⟨hx1, hx2, hx3⟩ := hx
    show 0 < det4 (vecOf h₀ z q f.1) (vecOf h₀ z q f.2.1) (vecOf h₀ z q f.2.2) (vecOf h₀ z q x)
    have hpos : ∀ (cp cp' cx : ℝ) (p p' x' : ℂ), 0 < cp → 0 < cp' → 0 < cx → 0 < orient p' p x' →
        0 < -(8 * hubC * cp * cp' * cx * orient p p' x') := by
      intro cp cp' cx p p' x' h1 h2 h3 h4
      rw [orient_swap] at h4
      have : 0 < 8 * hubC * cp * cp' * cx * -orient p p' x' := by positivity
      linarith
    by_cases hno : ∃ a, N.faceVertex f a = h₀
    · obtain ⟨a, ha⟩ := hno
      obtain ⟨k, -, hk1, hk2⟩ := hub_opposite hN hL hf ha
      obtain ⟨hp1, -, hp2⟩ := lv_ne hN hL k
      have hstrict := fun (h1 : x ≠ N.lv h₀ k) (h2 : x ≠ N.lv h₀ (k + 1)) (hxh : x ≠ h₀) =>
        hex_strict hN hL h6 hD hT hflat hxh h1 h2
      have hposk := fun (h1 : x ≠ N.lv h₀ k) (h2 : x ≠ N.lv h₀ (k + 1)) (hxh : x ≠ h₀) =>
        hpos _ _ _ _ _ _ (hw (q (N.lv h₀ k))) (hw (q (N.lv h₀ (k + 1)))) (hw (q x)) (hstrict h1 h2 hxh)
      obtain ⟨a₁, a₂, a₃⟩ := f
      fin_cases a
      · change a₁ = h₀ at ha
        change N.lv h₀ k = a₂ at hk1
        change N.lv h₀ (k + 1) = a₃ at hk2
        subst ha hk1 hk2
        simp only [vecOf, if_true, if_neg hp1.symm, if_neg hp2, if_neg hx1]
        rw [det4_hub_first]
        exact hposk hx2 hx3 hx1
      · change a₂ = h₀ at ha
        change N.lv h₀ k = a₃ at hk1
        change N.lv h₀ (k + 1) = a₁ at hk2
        subst ha hk1 hk2
        simp only [vecOf, if_true, if_neg hp1.symm, if_neg hp2, if_neg hx2]
        rw [det4_hub_second]
        exact hposk hx3 hx1 hx2
      · change a₃ = h₀ at ha
        change N.lv h₀ k = a₁ at hk1
        change N.lv h₀ (k + 1) = a₂ at hk2
        subst ha hk1 hk2
        simp only [vecOf, if_true, if_neg hp1.symm, if_neg hp2, if_neg hx3]
        rw [det4_hub_third]
        exact hposk hx1 hx2 hx3
    · have h1 : f.1 ≠ h₀ := fun e => hno ⟨0, e⟩
      have h2 : f.2.1 ≠ h₀ := fun e => hno ⟨1, e⟩
      have h3 : f.2.2 ≠ h₀ := fun e => hno ⟨2, e⟩
      have ho := orient_face_pos hD hf hno
      by_cases hxh : x = h₀
      · simp only [vecOf, if_neg h1, if_neg h2, if_neg h3, if_pos hxh]
        rw [det4_lifts_hub]
        have := hw (q f.1)
        have := hw (q f.2.1)
        have := hw (q f.2.2)
        positivity
      · simp only [vecOf, if_neg h1, if_neg h2, if_neg h3, if_neg hxh]
        rw [det4_lifts]
        have hoff : ¬∃ j, N.faceVertex f j = x := by
          rintro ⟨j, rfl⟩
          fin_cases j
          · exact hx1 rfl
          · exact hx2 rfl
          · exact hx3 rfl
        have := empty_circle hN hL h6 hD hT hflat hgap hf hno hxh hoff
        have := hw (q f.1)
        have := hw (q f.2.1)
        have := hw (q f.2.2)
        have := hw (q x)
        positivity

end

/-- (R): existence for flat-separated prime 6-nets, the deliverable. -/
theorem separatedExistenceFlat : SeparatedExistenceFlatTarget := by
  obtain ⟨τ, g, hτ, hτ1, hg, hX⟩ := trial_export
  have hr : 0 < min (τ ^ 6 / 384) (g * τ ^ 2 / 32) := lt_min (by positivity) (by positivity)
  obtain ⟨s₀, hs₀⟩ := hX _ (half_pos hr)
  refine ⟨max s₀ 2, fun N hP hsep => ?_⟩
  have hV := five_le_V hP (by linarith [le_max_right s₀ 2]) hsep
  obtain ⟨h₀, hh₀, q, hq0, hPC, hSM, hgap, hsec, hD⟩ := hs₀ N hP hV _ (le_max_left _ _) hsep
  obtain ⟨q', h1, h2, -, h4, h5, -⟩ := exists_flat_near (σ := 0) hτ hτ1 hSM hPC (half_pos hr).le
    (by simpa using hD) ((half_le_self hr.le).trans (min_le_left _ _))
  have hnear : ∀ f ∈ N.faces, ∀ j, |N.angle q' f j - N.angle q f j| ≤ g / 8 := by
    intro f hf j
    refine (h5 f hf j).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have := min_le_right (τ ^ 6 / 384) (g * τ ^ 2 / 32)
    linarith
  have hT := isTriSurface_of_isPrimeSixNet hP
  have hM := (isPrimeSixNet_parts hP).2.2.2.2.2
  obtain ⟨hN, -, hL, -, -, -⟩ := isPrimeSixNet_parts hP
  have hF : ∀ v ∈ Finset.univ.filter (fun v => v ≠ h₀ ∧ N.adjB h₀ v = false), N.angleExcess q' v = 0 :=
    fun v hv => by simpa using h2 v hv
  obtain ⟨z, hDz, hTz⟩ := exists_development hP hh₀ (half_pos hτ) h4 hPC hF
  have hpin : ∀ i : ℕ, N.adjB h₀ (N.lv h₀ i) = true :=
    fun i => (adjB_of_dedge (dedges_of_mem_linkArcs (lv_arc hN (hL h₀) i)).1).1
  have hsec' := fun i => sector_flat hT hM hg.le hnear (hsec _ (hpin i)).1 (hsec _ (hpin i)).2
  have hDv : Developed N h₀ z (N.angle q') := by
    intro f hf hno j
    obtain ⟨hlen, hrot⟩ := hDz f hf hno j
    have hsin : 0 < Real.sin (N.angle q' f j) := lt_of_lt_of_le (half_pos hτ) (h4 f hf j)
    refine ⟨fun e => ?_, lt_of_le_of_ne (triAngle_nonneg _ _ _) fun e => ?_,
      lt_of_le_of_ne (triAngle_le_pi _ _ _) fun e => ?_, _, by positivity, hrot⟩
    · rw [e, sub_self, norm_zero] at hlen
      exact (Real.exp_pos _).ne' hlen.symm
    · rw [← e, Real.sin_zero] at hsin
      exact lt_irrefl 0 hsin
    · rw [e, Real.sin_pi] at hsin
      exact lt_irrefl 0 hsin
  have hTv : Turning N h₀ z (fun v => π - cornerStar N
      (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else N.angle q' F j) v) := by
    unfold Turning
    beta_reduce
    refine ⟨fun i => ⟨by linarith [(hsec' i).2], by linarith [(hsec' i).1], hTz i⟩, ?_⟩
    rw [Finset.sum_sub_distrib, sector_sum hP hh₀ (half_pos hτ) h4 hF, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast
    ring
  have hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → cornerStar N (N.angle q') x = 2 * π := fun x hx hadj => by
    have := hF x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, hadj⟩)
    rw [angleExcess_eq_cornerStar] at this
    linarith
  have hgap' : DiskGap N h₀ (N.angle q') := by
    intro f hf f' hf' j j' hno hno' e1 e2
    have := gap_flat hnear hgap f hf f' hf' j j' e1 e2 (fun e => hno ⟨_, e⟩) (fun e => hno ⟨_, e⟩)
      (interior_of_disks hP hh₀ hf hno hf' hno' e1 e2)
    linarith
  have hq' : ∀ p, N.adjB h₀ p = true → q' p = 0 := fun p hp => by
    rw [h1 p (by simp [hp]), hq0.2 p hp]
  exact exists_realization hN (hL h₀) hh₀ hDv hTv hflat hgap' (fun f hf hno j => (hDz f hf hno j).1) hq'

end

end FixedSep.Lift
