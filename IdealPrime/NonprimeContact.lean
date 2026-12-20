import FixedSep.UnitCauchy
import IdealPrime.NonprimeApex

/-! The face and edge contacts for horospheres centered at branch apexes. -/
namespace IdealPrime.Nonprime

open FixedSep
noncomputable section

private theorem height_smul_add (q w x : Fin 4 → ℝ) (a : ℝ) :
    -FixedSep.mink (a • q+w) x = a * (-FixedSep.mink q x) - FixedSep.mink w x := by
  simp only [FixedSep.mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A positive timelike component plus an outward support direction gives a
unique contact for the height function of the indicated lift. -/
theorem support_height_contact (K : Set (Fin 4 → ℝ)) (q w : Fin 4 → ℝ) {a : ℝ}
    (ha : 0 < a) (hK : ∀ x ∈ K, FutureUnitTimelike x) (hq : q ∈ K)
    (hwq : FixedSep.mink w q = 0) (hw : ∀ x ∈ K, FixedSep.mink w x ≤ 0) :
    ∀ x ∈ K, a ≤ -FixedSep.mink (a • q+w) x ∧
      (-FixedSep.mink (a • q+w) x = a ↔ x = q) := by
  intro x hx
  have hp := FixedSep.neg_mink_ge_one_of_future_unit q x (hK q hq) (hK x hx)
  have hs := hw x hx
  rw [height_smul_add]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hp ha.le]
  · constructor
    · intro he
      have h1 : -FixedSep.mink q x = 1 := by
        apply le_antisymm _ hp
        by_contra! ht
        linarith [mul_lt_mul_of_pos_left ht ha]
      exact (FixedSep.eq_of_neg_mink_eq_one (hK q hq) (hK x hx) h1).symm
    · rintro rfl
      have hqq : FixedSep.mink x x = -1 := (hK x hq).1
      rw [hqq, hwq]
      ring

/-- Distinct unique contact points on the same core distinguish positive rays. -/
theorem distinct_contacts_exclude_same_ray (K : Set (Fin 4 → ℝ))
    (u v q r : Fin 4 → ℝ) (hq : q ∈ K) (hr : r ∈ K) (hne : q ≠ r)
    (hu : ∀ x ∈ K, -FixedSep.mink u q ≤ -FixedSep.mink u x ∧
      (-FixedSep.mink u x = -FixedSep.mink u q → x = q))
    (hv : ∀ x ∈ K, -FixedSep.mink v r ≤ -FixedSep.mink v x) :
    ∀ s : ℝ, 0 < s → u ≠ s • v := by
  intro s hs he
  have hscale (x : Fin 4 → ℝ) : -FixedSep.mink u x = s * (-FixedSep.mink v x) := by
    rw [he]
    simp only [FixedSep.mink, Pi.smul_apply, smul_eq_mul]
    ring
  have hqr := (hu r hr).1
  have hrq := mul_le_mul_of_nonneg_left (hv q hq) hs.le
  rw [← hscale r, ← hscale q] at hrq
  exact hne ((hu r hr).2 (le_antisymm hrq hqr)).symm

theorem outward_apex_contact (K : Set (Fin 4 → ℝ)) (a b c n : Fin 4 → ℝ)
    (han : FixedSep.mink a n = 0) (hbn : FixedSep.mink b n = 0)
    (hcn : FixedSep.mink c n = 0) (hK : ∀ x ∈ K, FutureUnitTimelike x)
    (hq : (Real.sqrt 6)⁻¹ • (a+b+c) ∈ K)
    (hn : ∀ x ∈ K, FixedSep.mink n x ≤ 0) :
    let q := (Real.sqrt 6)⁻¹ • (a+b+c)
    let k := Real.sqrt (3/2)
    ∀ x ∈ K, k ≤ -FixedSep.mink (outwardApex a b c n) x ∧
      (-FixedSep.mink (outwardApex a b c n) x = k ↔ x = q) := by
  let q : Fin 4 → ℝ := (Real.sqrt 6)⁻¹ • (a+b+c)
  let k : ℝ := Real.sqrt (3/2)
  have hk : 0 < k := Real.sqrt_pos.2 (by norm_num)
  have h6 : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have hrel : Real.sqrt 6 = 2*k := by
    have hs1 : (Real.sqrt 6)^2 = 6 := Real.sq_sqrt (by norm_num)
    have hs2 : k^2 = 3/2 := Real.sq_sqrt (by norm_num)
    have hprod : (Real.sqrt 6-2*k)*(Real.sqrt 6+2*k) = 0 := by
      nlinarith only [hs1,hs2]
    have hz := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt (by positivity))
    linarith
  have hdecomp : outwardApex a b c n = k • q + k • n := by
    have hcoef : k*(Real.sqrt 6)⁻¹ = 1/2 := by rw [hrel]; field_simp
    change (1/2 : ℝ) • (a+b+c)+k • n = k • q+k • n
    simp only [q, smul_smul, hcoef]
  have hnormal : FixedSep.mink (k • n) q = 0 := by
    simp only [q, FixedSep.mink, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at han hbn hcn ⊢
    linear_combination (k*(Real.sqrt 6)⁻¹)*han+(k*(Real.sqrt 6)⁻¹)*hbn+
      (k*(Real.sqrt 6)⁻¹)*hcn
  have hsup (x : Fin 4 → ℝ) (hx : x ∈ K) : FixedSep.mink (k • n) x ≤ 0 := by
    have he : FixedSep.mink (k • n) x = k*FixedSep.mink n x := by
      simp only [FixedSep.mink, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos hk.le (hn x hx)
  rw [hdecomp]
  exact support_height_contact K q (k • n) hk hK hq hnormal hsup

private theorem second_contact_coeff_pos (s t r k : ℝ)
    (hs : 0 < s) (hst : s^2+t^2 = 1) (ht : -(1/2 : ℝ) ≤ t)
    (hr : 0 < r) (hk : 0 < k) (hrk : (k*r)^2 = 3) :
    0 < k + (r*s)⁻¹*t := by
  have hrs : 0 < r*s := mul_pos hr hs
  have hprod : 0 < k*r*s := by positivity
  have hnum : 0 < k*r*s+t := by
    by_cases ht0 : 0 ≤ t
    · linarith
    · have ht2 : t^2 ≤ 1/4 := by
        nlinarith only [mul_nonneg (show 0 ≤ t+1/2 by linarith)
          (show 0 ≤ 1/2-t by linarith)]
      have hsq : (k*r*s)^2 = 3*s^2 := by rw [mul_pow,hrk]
      by_contra! hneg
      have hh := mul_nonneg (show 0 ≤ -t-k*r*s by linarith)
        (show 0 ≤ -t+k*r*s by linarith)
      nlinarith only [hh,hsq,ht2,hst]
  have he : k+(r*s)⁻¹*t = (k*r*s+t)/(r*s) := by
    field_simp
  rw [he]
  exact div_pos hnum hrs

theorem reflected_apex_contact (K : Set (Fin 4 → ℝ)) (a b c n : Fin 4 → ℝ) (s t : ℝ)
    (ha : FixedSep.mink a a = 0) (hb : FixedSep.mink b b = 0)
    (hab : FixedSep.mink a b = -1) (hac : FixedSep.mink a c = -1)
    (hbc : FixedSep.mink b c = -1) (han : FixedSep.mink a n = 0)
    (hbn : FixedSep.mink b n = 0) (hs : 0 < s) (hst : s^2+t^2 = 1)
    (ht : -(1/2 : ℝ) ≤ t) (hK : ∀ x ∈ K, FutureUnitTimelike x)
    (hq : (Real.sqrt 2)⁻¹ • (a+b) ∈ K) (hn : ∀ x ∈ K, FixedSep.mink n x ≤ 0)
    (hn2 : ∀ x ∈ K, FixedSep.mink ((-s) • ((Real.sqrt 2)⁻¹ • (c-a-b)) + (-t) • n) x ≤ 0) :
    let q := (Real.sqrt 2)⁻¹ • (a+b)
    let e := reflectedApex a b (outwardApex a b c n) c
    ∀ x ∈ K, Real.sqrt 2 ≤ -FixedSep.mink e x ∧
      (-FixedSep.mink e x = Real.sqrt 2 ↔ x = q) := by
  let r := Real.sqrt 2
  let k := Real.sqrt (3/2)
  let q : Fin 4 → ℝ := r⁻¹ • (a+b)
  let m : Fin 4 → ℝ := r⁻¹ • (c-a-b)
  let n2 : Fin 4 → ℝ := (-s) • m + (-t) • n
  let beta : ℝ := (r*s)⁻¹
  let gamma : ℝ := k+beta*t
  let w : Fin 4 → ℝ := beta • n2+gamma • n
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hk : 0 < k := Real.sqrt_pos.2 (by norm_num)
  have hrs : 0 < r*s := mul_pos hr hs
  have hr2 : r^2 = 2 := Real.sq_sqrt (by norm_num)
  have hk2 : k^2 = 3/2 := Real.sq_sqrt (by norm_num)
  have hrk : (k*r)^2 = 3 := by rw [mul_pow,hk2,hr2]; norm_num
  have hbeta : 0 < beta := inv_pos.mpr hrs
  have hgamma : 0 < gamma := second_contact_coeff_pos s t r k hs hst ht hr hk hrk
  have hmcoef : beta*s*r⁻¹ = 1/2 := by
    have hbr : beta*s = r⁻¹ := by dsimp only [beta]; field_simp
    rw [hbr, ← pow_two, inv_pow, hr2]
    norm_num
  have hdecomp : reflectedApex a b (outwardApex a b c n) c = r • q+w := by
    funext i
    simp only [reflectedApex, outwardApex, q, w, m, n2, gamma, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, ← show Real.sqrt (3/2) = k from rfl]
    have hrr : r*r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    linear_combination (-(a i)-b i+c i)*hmcoef + (-(a i)-b i)*hrr
  have hnq : FixedSep.mink n q = 0 := by
    simp only [q, FixedSep.mink, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at han hbn ⊢
    linear_combination r⁻¹*(han+hbn)
  have hmq : FixedSep.mink m q = 0 := by
    simp only [m, q, FixedSep.mink, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      at ha hb hab hac hbc ⊢
    linear_combination r⁻¹*r⁻¹*(hac+hbc-ha-hb-2*hab)
  have hn2q : FixedSep.mink n2 q = 0 := by
    simp only [n2, FixedSep.mink, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hnq hmq ⊢
    linear_combination -s*hmq-t*hnq
  have hnormal : FixedSep.mink w q = 0 := by
    simp only [w, FixedSep.mink, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hn2q hnq ⊢
    linear_combination beta*hn2q+gamma*hnq
  have hsup (x : Fin 4 → ℝ) (hx : x ∈ K) : FixedSep.mink w x ≤ 0 := by
    have h2 : FixedSep.mink n2 x ≤ 0 := hn2 x hx
    have hlin : FixedSep.mink w x = beta*FixedSep.mink n2 x+gamma*FixedSep.mink n x := by
      simp only [w, FixedSep.mink, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hlin]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hbeta.le h2)
      (mul_nonpos_of_nonneg_of_nonpos hgamma.le (hn x hx))
  rw [hdecomp]
  exact support_height_contact K q w hr hK hq hnormal hsup

end
end IdealPrime.Nonprime
