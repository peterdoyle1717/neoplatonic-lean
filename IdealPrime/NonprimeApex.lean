import FixedSep.Statement

/-!
# Decorated ideal tetrahedra attached across a face

Use the outward unit normal of the attaching face and the existing
normalization of its three decorated lifts. The identities here treat
both apexes and projection along that normal.
-/
namespace IdealPrime.Nonprime

open FixedSep

noncomputable section

/-- The first apex in the half-space selected by the outward unit normal. -/
def outwardApex (a b c n : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (1 / 2 : ℝ) • (a + b + c) + Real.sqrt (3 / 2) • n

/-- The mate of an apex across the span of the three attaching lifts. -/
def reflectedApex (a b c x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  a + b + c - x

theorem future_of_negative_pairing {a x : Fin 4 → ℝ}
    (ha : mink a a = 0) (hx : mink x x = 0) (ht : 0 < a 3)
    (hp : mink a x < 0) : 0 < x 3 := by
  have hsum :
      (a 3 * x 0 - x 3 * a 0)^2 + (a 3 * x 1 - x 3 * a 1)^2 +
        (a 3 * x 2 - x 3 * a 2)^2 = -2 * a 3 * x 3 * mink a x := by
    simp only [mink] at ha hx ⊢
    linear_combination (x 3)^2 * ha + (a 3)^2 * hx
  have hnonneg : 0 ≤ (-2 * a 3 * mink a x) * x 3 := by
    rw [mul_right_comm, ← hsum]
    positivity
  have htime : 0 ≤ x 3 :=
    nonneg_of_mul_nonneg_right hnonneg (by
      exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) ht) hp)
  by_contra h
  have hz : x 3 = 0 := le_antisymm (le_of_not_gt h) htime
  simp only [mink,hz,mul_zero,sub_zero] at hx hp
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  simp [h0,h1,h2] at hp

theorem outwardApex_gram (a b c n : Fin 4 → ℝ)
    (ha : mink a a = 0) (hb : mink b b = 0) (hc : mink c c = 0)
    (hab : mink a b = -1) (hac : mink a c = -1) (hbc : mink b c = -1)
    (han : mink a n = 0) (hbn : mink b n = 0) (hcn : mink c n = 0)
    (hn : mink n n = 1) :
    let d := outwardApex a b c n
    mink d d = 0 ∧ mink a d = -1 ∧ mink b d = -1 ∧ mink c d = -1 ∧
      mink d n = Real.sqrt (3 / 2) := by
  let k : ℝ := Real.sqrt (3 / 2)
  have hk : k^2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  change mink ((1/2 : ℝ) • (a+b+c)+k • n) ((1/2 : ℝ) • (a+b+c)+k • n) = 0 ∧ _
  simp only [outwardApex, mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← show Real.sqrt (3/2) = k from rfl] at *
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination ha/4 + hb/4 + hc/4 + hab/2 + hac/2 + hbc/2 +
      k*han + k*hbn + k*hcn + k^2*hn + hk
  · linear_combination (ha+hab+hac)/2 + k*han
  · linear_combination (hab+hb+hbc)/2 + k*hbn
  · linear_combination (hac+hbc+hc)/2 + k*hcn
  · linear_combination (han+hbn+hcn)/2 + k*hn

theorem reflectedApex_gram (a b c x : Fin 4 → ℝ)
    (ha : mink a a = 0) (hb : mink b b = 0) (hc : mink c c = 0) (hx : mink x x = 0)
    (hab : mink a b = -1) (hac : mink a c = -1) (hbc : mink b c = -1)
    (hax : mink a x = -1) (hbx : mink b x = -1) (hcx : mink c x = -1) :
    let y := reflectedApex a b c x
    mink y y = 0 ∧ mink a y = -1 ∧ mink b y = -1 ∧ mink c y = -1 := by
  simp only [reflectedApex, mink, Pi.add_apply, Pi.sub_apply] at *
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination ha+hb+hc+hx+2*hab+2*hac+2*hbc-2*hax-2*hbx-2*hcx
  · linear_combination ha+hab+hac-hax
  · linear_combination hab+hb+hbc-hbx
  · linear_combination hac+hbc+hc-hcx

theorem secondApex_normal (a b c n : Fin 4 → ℝ)
    (han : mink a n = 0) (hbn : mink b n = 0) (hcn : mink c n = 0)
    (hn : mink n n = 1) :
    mink (reflectedApex a b (outwardApex a b c n) c) n = Real.sqrt (3 / 2) := by
  simp only [reflectedApex, outwardApex, mink, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at *
  linear_combination (3/2)*han + (3/2)*hbn - (1/2)*hcn + Real.sqrt (3/2)*hn

theorem secondApex_ne_first (a b c n : Fin 4 → ℝ) (hac : mink a c = -1)
    (hbc : mink b c = -1) (hc : mink c c = 0) :
    reflectedApex a b (outwardApex a b c n) c ≠ outwardApex a b c n := by
  intro he
  have hp := congrArg (fun q => mink q c) he
  simp only [reflectedApex, mink, Pi.add_apply, Pi.sub_apply] at hp hac hbc hc
  linarith

theorem apex_outside_core_ray {x n : Fin 4 → ℝ} {s : ℝ}
    (hx : mink x n ≤ 0) (hs : 0 < s) :
    mink (s • x) n ≤ 0 := by
  have hp : mink (s • x) n = s * mink x n := by
    simp only [mink, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hp]
  exact mul_nonpos_of_nonneg_of_nonpos hs.le hx

theorem branch_projection (a b c n : Fin 4 → ℝ) (ra rb rd re : ℝ)
    (han : mink a n = 0) (hbn : mink b n = 0) (hcn : mink c n = 0)
    (hn : mink n n = 1) :
    let d := outwardApex a b c n
    let e := reflectedApex a b d c
    let x := ra • a + rb • b + rd • d + re • e
    x - mink x n • n =
      (ra+rd/2+3*re/2) • a + (rb+rd/2+3*re/2) • b + ((rd-re)/2) • c := by
  have hp : mink (ra • a + rb • b + rd • outwardApex a b c n +
      re • reflectedApex a b (outwardApex a b c n) c) n = (rd+re)*Real.sqrt (3/2) := by
    simp only [reflectedApex, outwardApex, mink, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at *
    linear_combination (ra+rd/2+3*re/2)*han + (rb+rd/2+3*re/2)*hbn +
      ((rd-re)/2)*hcn + ((rd+re)*Real.sqrt (3/2))*hn
  dsimp only
  rw [hp]
  funext i
  simp only [reflectedApex, outwardApex, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end

end IdealPrime.Nonprime
