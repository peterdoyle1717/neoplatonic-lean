import FixedSep.LatGrad
import FixedSep.LatMass

/-!
# E1b part 4, packet 16: the expansion

Step 6's (25′), (27) and (26), as `notes/e1-trial/E1B4-PLAN.md` §1 states them and §2 proves them, for a kernel `g`
as packet 15's (K) gives it: `L₀g = −πδ₀` and `0 ≤ g(z) ≤ (π/w₀)(10 + 8 log(1 + N(z)))`. The declarations take `g`
with these two properties as hypotheses; `latD e v` is the difference `v(· + e_e) − v` and `latU g` is
`u = Σ_y K(· − y) ρ(y)`, `K = −g/π`.

The route. A path of `N(y)` unit steps bounds `f(x + y) − f(x)` by the steps of `f`, and twice over bounds the
symmetric second difference by the second differences. (G) on the half ball `2N(y − x) ≤ N(x)`, of radius
`⌊N(x)/2⌋`, turns an oscillation `W/(1 + N(x))^k` of a harmonic function there into a step `C/(1 + N(x))^(k+1)`.
With (K)'s bound, (G) gives `M₁ = sup |D_e g| < ∞`. Then `u` converges, `u(x) = Σ_y (K(x − y) − K(x)) ρ(y)` since
`Σρ = 0`, `|u| ≤ U = (M₁/π) Σ N(y)|ρ(y)|`, and `L₀u = ρ`; so `ℓ − u − g` is harmonic with logarithmic growth, and
by (L) a constant `c`: (25′). On a half ball with `N(x) ≥ 2`, `ℓ` is within `1` of `¼ log N(x)`, so `g` oscillates
there by at most `2 + 2U`, and the half-ball (G) applied to `g`, `D_e g` and `D_f D_e g` gives (27). Last,
`2π D_e u` is minus the sum of the symmetric second differences of `D_e g` against `ρ`, which (27) and the tail of
`ρ` bound: (26).
-/

set_option autoImplicit false

namespace FixedSep.LatExpand

noncomputable section

open FixedSep Seam LatDev LatChart LatLift AvgOp LatGreen LatDisc LatDefect LatGrad LatMass Fin.NatCast
open scoped Real

/-- The difference `D_e v(z) = v(z + e_e) − v(z)`. -/
def latD (e : Fin 6) (v : ℤ × ℤ → ℝ) (z : ℤ × ℤ) : ℝ := v (z + ustep e) - v z

/-- `u = Σ_y K(· − y) ρ(y)` with `K = −g/π`. -/
def latU (g : ℤ × ℤ → ℝ) (x : ℤ × ℤ) : ℝ := ∑' y, -g (x - y) / π * rho y

/-! ## Paths and differences -/

/-- A point `y ≠ 0` is one step beyond a point one nearer `0`. -/
theorem exists_eq_add_ustep {y : ℤ × ℤ} (hy : y ≠ 0) :
    ∃ (j : Fin 6) (y' : ℤ × ℤ), y = y' + ustep j ∧ latNorm y' + 1 = latNorm y := by
  obtain ⟨s, a, b, ha, rfl⟩ := exists_secPt_of_ne_zero hy
  have h := latNorm_secPt s ha b
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    refine ⟨s, secPt s a' 0, (secPt_succ_left s a' 0).symm, ?_⟩
    rcases Nat.eq_zero_or_pos a' with rfl | ha'
    · rw [secPt_zero_zero, latNorm_zero]; omega
    · have h' := latNorm_secPt s ha' 0; omega
  · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    refine ⟨s + 1, secPt s a b', (secPt_succ_right s a b').symm, ?_⟩
    have h' := latNorm_secPt s ha b'; omega

theorem latNorm_le_add_sub_left (x y : ℤ × ℤ) : latNorm x ≤ latNorm y + latNorm (y - x) := by
  have h := latNorm_add_le y (-(y - x))
  rwa [latNorm_neg, show y + -(y - x) = x by abel] at h

theorem latNorm_le_add_sub_right (x y : ℤ × ℤ) : latNorm y ≤ latNorm x + latNorm (y - x) := by
  have h := latNorm_add_le x (y - x)
  rwa [show x + (y - x) = y by abel] at h

/-- Steps of `f` at most `M` where `N(z − x) < n` give `|f(x + y) − f(x)| ≤ M N(y)` for `N(y) ≤ n`, along a path of
`N(y)` steps. -/
theorem abs_sub_le_of_step {f : ℤ × ℤ → ℝ} {M : ℝ} {x : ℤ × ℤ} {n : ℕ}
    (hf : ∀ z, latNorm (z - x) < n → ∀ j, |f (z + ustep j) - f z| ≤ M) {y : ℤ × ℤ} (hy : latNorm y ≤ n) :
    |f (x + y) - f x| ≤ M * latNorm y := by
  suffices h : ∀ k : ℕ, ∀ y, latNorm y = k → k ≤ n → |f (x + y) - f x| ≤ M * k from h _ y rfl hy
  intro k
  induction k with
  | zero =>
    intro y hy _
    rw [latNorm_eq_zero_iff.1 hy, add_zero, sub_self, abs_zero, Nat.cast_zero, mul_zero]
  | succ k ih =>
    intro y hy hkn
    have hy0 : y ≠ 0 := fun h => by rw [h, latNorm_zero] at hy; omega
    obtain ⟨j, y', rfl, hy'⟩ := exists_eq_add_ustep hy0
    have h1 := hf (x + y') (by rw [add_sub_cancel_left]; omega) j
    have h2 := ih y' (by omega) (by omega)
    rw [← add_assoc]
    calc |f (x + y' + ustep j) - f x| = |(f (x + y' + ustep j) - f (x + y')) + (f (x + y') - f x)| := by
          rw [sub_add_sub_cancel]
      _ ≤ |f (x + y' + ustep j) - f (x + y')| + |f (x + y') - f x| := abs_add_le _ _
      _ ≤ M + M * k := add_le_add h1 h2
      _ = M * ((k + 1 : ℕ) : ℝ) := by push_cast; ring

theorem abs_sub_le_mul_latNorm {f : ℤ × ℤ → ℝ} {M : ℝ} (hf : ∀ z j, |f (z + ustep j) - f z| ≤ M)
    (x y : ℤ × ℤ) : |f (x + y) - f x| ≤ M * latNorm y :=
  abs_sub_le_of_step (n := latNorm y) (fun z _ j => hf z j) le_rfl

/-- `|F(x + y) + F(x − y) − 2F(x)| ≤ M N(y)²` when `|D_i D_j F| ≤ M` where `N(w − x) < 3N(y)`: the bound for
`F(· + y) − F` along a path from `x − y` to `x`, each of whose steps is a difference of `D_j F` along a path. -/
theorem abs_second_diff_le {F : ℤ × ℤ → ℝ} {M : ℝ} {x y : ℤ × ℤ}
    (hF : ∀ w, latNorm (w - x) < 3 * latNorm y → ∀ i j, |latD i (latD j F) w| ≤ M) :
    |F (x + y) + F (x - y) - 2 * F x| ≤ M * latNorm y ^ 2 := by
  have hG : ∀ z, latNorm (z - (x - y)) < latNorm y → ∀ j,
      |(F (z + ustep j + y) - F (z + ustep j)) - (F (z + y) - F z)| ≤ M * latNorm y := by
    intro z hz j
    have hstep : ∀ w, latNorm (w - z) < latNorm y → ∀ i, |latD j F (w + ustep i) - latD j F w| ≤ M := by
      intro w hw i
      refine hF w ?_ i j
      have h1 := latNorm_add_le (w - z) (z - (x - y))
      have h2 := latNorm_add_le (w - z + (z - (x - y))) (-y)
      rw [latNorm_neg, show w - z + (z - (x - y)) + -y = w - x by abel] at h2
      omega
    have h := abs_sub_le_of_step hstep (le_refl (latNorm y))
    simp only [latD] at h
    rw [add_right_comm z (ustep j) y]
    calc _ = |F (z + y + ustep j) - F (z + y) - (F (z + ustep j) - F z)| := by congr 1; ring
      _ ≤ _ := h
  have h := abs_sub_le_of_step (f := fun z => F (z + y) - F z) (M := M * latNorm y) (x := x - y)
    (n := latNorm y) (fun z hz j => hG z hz j) (le_refl (latNorm y))
  simp only [sub_add_cancel] at h
  calc |F (x + y) + F (x - y) - 2 * F x| = |F (x + y) - F x - (F x - F (x - y))| := by congr 1; ring
    _ ≤ M * latNorm y * latNorm y := h
    _ = M * latNorm y ^ 2 := by ring

/-- On `2N(y − x) ≤ N(x)`, `1 + N(x) ≤ 2(1 + N(y))`. -/
theorem one_add_latNorm_le {x y : ℤ × ℤ} (h : 2 * latNorm (y - x) ≤ latNorm x) :
    (1 + latNorm x : ℝ) ≤ 2 * (1 + latNorm y) := by
  have h1 := latNorm_le_add_sub_left x y
  have h2 : 1 + latNorm x ≤ 2 * (1 + latNorm y) := by omega
  exact_mod_cast h2

theorem div_pow_le_of_half {x y : ℤ × ℤ} (h : 2 * latNorm (y - x) ≤ latNorm x) {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    C / (1 + latNorm y) ^ k ≤ 2 ^ k * C / (1 + latNorm x) ^ k := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc C * (1 + latNorm x : ℝ) ^ k ≤ C * (2 * (1 + latNorm y)) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (one_add_latNorm_le h) k) hC
    _ = 2 ^ k * C * (1 + latNorm y) ^ k := by rw [mul_pow]; ring

/-- `L₀` commutes with the differences. -/
theorem latLap_latD (c : ℝ) (e : Fin 6) (v : ℤ × ℤ → ℝ) (z : ℤ × ℤ) :
    latLap (fun _ _ => c) (latD e v) z = latD e (latLap (fun _ _ => c) v) z :=
  latLap_const_sub c v (ustep e) z

theorem abs_latD_le_of_abs_le {v : ℤ × ℤ → ℝ} {B : ℝ} (hv : ∀ z, |v z| ≤ B) (x : ℤ × ℤ) (e : Fin 6) :
    |latD e v x| ≤ 2 * B := by
  have h1 := abs_sub (v (x + ustep e)) (v x)
  have h2 := hv (x + ustep e)
  have h3 := hv x
  unfold latD; linarith

/-- (G) on half balls. If `v` is harmonic at `N > m`, its steps are at most `B`, and on `2N(y − x) ≤ N(x)` its values
lie in an interval of length `W/(1 + N(x))^k` once `N(x) ≥ 2m + 2`, then `|D_e v(x)| ≤ C/(1 + N(x))^(k+1)` for
`C ≥ 93200 W + B (2m + 2)^(k+1)`: (G) with `R = ⌊N(x)/2⌋ ≥ (1 + N(x))/4` far out, `B` near `0`. -/
theorem abs_latD_le_of_osc {v : ℤ × ℤ → ℝ} {m k : ℕ} {W B C : ℝ} (hW : 0 ≤ W)
    (hv : ∀ y, m < latNorm y → latLap (fun _ _ => latW₀) v y = 0)
    (hosc : ∀ x, 2 * m + 2 ≤ latNorm x → ∃ a, ∀ y, 2 * latNorm (y - x) ≤ latNorm x →
      a ≤ v y ∧ v y ≤ a + W / (1 + latNorm x) ^ k)
    (hB : ∀ x e, |latD e v x| ≤ B) (hC : 93200 * W + B * (2 * m + 2) ^ (k + 1) ≤ C) (x : ℤ × ℤ) (e : Fin 6) :
    |latD e v x| ≤ C / (1 + latNorm x) ^ (k + 1) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x e)
  have hN : (0 : ℝ) < 1 + latNorm x := by positivity
  have hN0 : (1 + latNorm x : ℝ) ≠ 0 := hN.ne'
  rw [le_div_iff₀ (by positivity)]
  have hBm : 0 ≤ B * (2 * (m : ℝ) + 2) ^ (k + 1) := mul_nonneg hB0 (by positivity)
  by_cases hx : 2 * m + 2 ≤ latNorm x
  · obtain ⟨a, ha⟩ := hosc x hx
    have hR1 : 1 ≤ latNorm x / 2 := by omega
    have hRpos : (0 : ℝ) < (latNorm x / 2 : ℕ) := by exact_mod_cast hR1
    have hR0 : ((latNorm x / 2 : ℕ) : ℝ) ≠ 0 := hRpos.ne'
    have hR4 : (1 + latNorm x : ℝ) ≤ 4 * (latNorm x / 2 : ℕ) := by
      have : 1 + latNorm x ≤ 4 * (latNorm x / 2) := by omega
      exact_mod_cast this
    have h := abs_sub_le_osc latW₀_pos hR1 (v := v) (x := x)
      (fun y hy => hv y (by have := latNorm_le_add_sub_left x y; omega)) (a := a)
      (b := a + W / (1 + latNorm x) ^ k) (fun y hy => ha y (by omega)) e
    rw [add_sub_cancel_left] at h
    have key : 23300 * (W / (1 + latNorm x) ^ k) / (latNorm x / 2 : ℕ) * (1 + latNorm x) ^ (k + 1) =
        23300 * W * ((1 + latNorm x) / (latNorm x / 2 : ℕ)) := by
      rw [pow_succ]; field_simp
    have hq : (1 + latNorm x : ℝ) / (latNorm x / 2 : ℕ) ≤ 4 := by rw [div_le_iff₀ hRpos]; linarith
    calc |latD e v x| * (1 + latNorm x) ^ (k + 1)
        ≤ 23300 * (W / (1 + latNorm x) ^ k) / (latNorm x / 2 : ℕ) * (1 + latNorm x) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = 23300 * W * ((1 + latNorm x) / (latNorm x / 2 : ℕ)) := key
      _ ≤ 23300 * W * 4 := mul_le_mul_of_nonneg_left hq (by linarith)
      _ ≤ C := by linarith
  · have hx' : (1 + latNorm x : ℝ) ≤ 2 * m + 2 := by
      have : 1 + latNorm x ≤ 2 * m + 2 := by omega
      exact_mod_cast this
    calc |latD e v x| * (1 + latNorm x) ^ (k + 1) ≤ B * (2 * m + 2) ^ (k + 1) :=
          mul_le_mul (hB x e) (pow_le_pow_left₀ hN.le hx' _) (by positivity) hB0
      _ ≤ C := by linarith

/-! ## The first differences of `g` are bounded -/

/-- `M₁ = sup |D_e g|` is finite: (G) on `D(z, ⌊N(z)/2⌋)` with (K)'s bound, `log(1 + N) ≤ N`. -/
theorem exists_abs_latD_le {g : ℤ × ℤ → ℝ}
    (hL : ∀ z, latLap (fun _ _ => latW₀) g z = if z = 0 then -π else 0)
    (hb : ∀ z, 0 ≤ g z ∧ g z ≤ π / latW₀ * (10 + 8 * Real.log (1 + latNorm z))) :
    ∃ M₁, ∀ z e, |latD e g z| ≤ M₁ := by
  have hP : 0 < π / latW₀ := div_pos Real.pi_pos latW₀_pos
  have hb' : ∀ z, 0 ≤ g z ∧ g z ≤ π / latW₀ * (10 + 8 * latNorm z) := by
    intro z
    refine ⟨(hb z).1, (hb z).2.trans (mul_le_mul_of_nonneg_left ?_ hP.le)⟩
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + latNorm z)
    linarith
  refine ⟨23300 * 42 * (π / latW₀), fun z e => ?_⟩
  show |g (z + ustep e) - g z| ≤ _
  by_cases hz : 2 ≤ latNorm z
  · have hR1 : 1 ≤ latNorm z / 2 := by omega
    have hharm : ∀ y, latNorm (y - z) < latNorm z / 2 → latLap (fun _ _ => latW₀) g y = 0 := by
      intro y hy
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [zero_sub, latNorm_neg] at hy
        omega
      rw [hL y, if_neg hy0]
    have hbd : ∀ y, latNorm (y - z) ≤ latNorm z / 2 →
        0 ≤ g y ∧ g y ≤ π / latW₀ * (10 + 8 * (latNorm z + (latNorm z / 2 : ℕ))) := by
      intro y hy
      have h2 := latNorm_le_add_sub_right z y
      refine ⟨(hb' y).1, (hb' y).2.trans (mul_le_mul_of_nonneg_left ?_ hP.le)⟩
      have : (latNorm y : ℝ) ≤ latNorm z + (latNorm z / 2 : ℕ) := by
        have : latNorm y ≤ latNorm z + latNorm z / 2 := by omega
        exact_mod_cast this
      linarith
    have h := abs_sub_le_osc latW₀_pos hR1 hharm hbd e
    have hRr : (1 : ℝ) ≤ (latNorm z / 2 : ℕ) := by exact_mod_cast hR1
    have h3 : (latNorm z : ℝ) ≤ 2 * (latNorm z / 2 : ℕ) + 1 := by
      have : latNorm z ≤ 2 * (latNorm z / 2) + 1 := by omega
      exact_mod_cast this
    rw [sub_zero] at h
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have h4 : (10 + 8 * (latNorm z + (latNorm z / 2 : ℕ)) : ℝ) ≤ 42 * (latNorm z / 2 : ℕ) := by linarith
    calc 23300 * (π / latW₀ * (10 + 8 * (latNorm z + (latNorm z / 2 : ℕ)))) =
          23300 * (π / latW₀) * (10 + 8 * (latNorm z + (latNorm z / 2 : ℕ))) := by ring
      _ ≤ 23300 * (π / latW₀) * (42 * (latNorm z / 2 : ℕ)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 23300 * 42 * (π / latW₀) * (latNorm z / 2 : ℕ) := by ring
  · have hn1 : (latNorm z : ℝ) ≤ 1 := by exact_mod_cast (by omega : latNorm z ≤ 1)
    have hn2 : (latNorm (z + ustep e) : ℝ) ≤ 2 := by
      have := latNorm_add_ustep_le z e
      exact_mod_cast (by omega : latNorm (z + ustep e) ≤ 2)
    have h1 := hb' z
    have h2 := hb' (z + ustep e)
    have h3 : π / latW₀ * (10 + 8 * latNorm z) ≤ π / latW₀ * 18 :=
      mul_le_mul_of_nonneg_left (by linarith) hP.le
    have h4 : π / latW₀ * (10 + 8 * latNorm (z + ustep e)) ≤ π / latW₀ * 26 :=
      mul_le_mul_of_nonneg_left (by linarith) hP.le
    rw [abs_le]; constructor <;> linarith

/-! ## The potential `u` -/

/-- The terms of `u(x)` are summable: `|K(x − y)| ≤ (10 + 8N(x) + 8N(y))/w₀`. -/
theorem summable_latU {g : ℤ × ℤ → ℝ}
    (hb : ∀ z, 0 ≤ g z ∧ g z ≤ π / latW₀ * (10 + 8 * Real.log (1 + latNorm z))) (x : ℤ × ℤ) :
    Summable fun y => -g (x - y) / π * rho y := by
  have hw := latW₀_pos
  have h0 := summable_rho_mul (k := 0) (by norm_num)
  have h1 := summable_rho_mul (k := 1) (by norm_num)
  refine Summable.of_norm_bounded ((h0.mul_left ((10 + 8 * latNorm x) / latW₀)).add (h1.mul_left (8 / latW₀)))
    fun y => ?_
  simp only [Real.norm_eq_abs, pow_zero, one_mul, pow_one]
  rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (hb _).1, abs_of_pos Real.pi_pos]
  have hxy : (latNorm (x - y) : ℝ) ≤ latNorm x + latNorm y := by
    have h := latNorm_add_le x (-y)
    rw [latNorm_neg, ← sub_eq_add_neg] at h
    exact_mod_cast h
  have hlog := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + latNorm (x - y))
  have h3 : g (x - y) / π ≤ (10 + 8 * latNorm x) / latW₀ + 8 / latW₀ * latNorm y := by
    rw [div_le_iff₀ Real.pi_pos]
    calc g (x - y) ≤ π / latW₀ * (10 + 8 * Real.log (1 + latNorm (x - y))) := (hb _).2
      _ ≤ π / latW₀ * (10 + 8 * (latNorm x + latNorm y)) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_pos Real.pi_pos hw).le
      _ = ((10 + 8 * latNorm x) / latW₀ + 8 / latW₀ * latNorm y) * π := by ring
  calc g (x - y) / π * |rho y| ≤ ((10 + 8 * latNorm x) / latW₀ + 8 / latW₀ * latNorm y) * |rho y| :=
        mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    _ = _ := by ring

/-- With `Σρ = 0`, `u(x) = Σ_y (K(x − y) − K(x)) ρ(y)`. -/
theorem latU_eq_tsum_sub {g : ℤ × ℤ → ℝ}
    (hb : ∀ z, 0 ≤ g z ∧ g z ≤ π / latW₀ * (10 + 8 * Real.log (1 + latNorm z))) (x : ℤ × ℤ) :
    latU g x = ∑' y, (-g (x - y) / π - -g x / π) * rho y := by
  simp only [sub_mul]
  rw [(summable_latU hb x).tsum_sub (summable_rho.mul_left _), tsum_mul_left, tsum_rho, mul_zero, sub_zero]
  rfl

/-- `|u| ≤ U = (M₁/π) Σ N(y)|ρ(y)|`, since `|K(x − y) − K(x)| ≤ (M₁/π) N(y)`. -/
theorem exists_abs_latU_le {g : ℤ × ℤ → ℝ}
    (hL : ∀ z, latLap (fun _ _ => latW₀) g z = if z = 0 then -π else 0)
    (hb : ∀ z, 0 ≤ g z ∧ g z ≤ π / latW₀ * (10 + 8 * Real.log (1 + latNorm z))) :
    ∃ U, ∀ x, |latU g x| ≤ U := by
  obtain ⟨M₁, hM⟩ := exists_abs_latD_le hL hb
  have hS := summable_rho_mul (k := 1) (by norm_num)
  refine ⟨M₁ / π * ∑' y, (latNorm y : ℝ) ^ 1 * |rho y|, fun x => ?_⟩
  rw [latU_eq_tsum_sub hb x]
  have hterm : ∀ y, |(-g (x - y) / π - -g x / π) * rho y| ≤ M₁ / π * ((latNorm y : ℝ) ^ 1 * |rho y|) := by
    intro y
    have hlip := abs_sub_le_mul_latNorm (f := g) (M := M₁) (fun z j => hM z j) x (-y)
    rw [latNorm_neg, ← sub_eq_add_neg] at hlip
    rw [abs_mul, pow_one, show -g (x - y) / π - -g x / π = -(g (x - y) - g x) / π by ring, abs_div, abs_neg,
      abs_of_pos Real.pi_pos]
    calc |g (x - y) - g x| / π * |rho y| ≤ M₁ * latNorm y / π * |rho y| := by gcongr
      _ = M₁ / π * (latNorm y * |rho y|) := by ring
  have hA : Summable fun y => |(-g (x - y) / π - -g x / π) * rho y| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm (hS.mul_left _)
  have hn := norm_tsum_le_tsum_norm (f := fun y => (-g (x - y) / π - -g x / π) * rho y)
    (by simpa only [Real.norm_eq_abs] using hA)
  simp only [Real.norm_eq_abs] at hn
  calc |∑' y, (-g (x - y) / π - -g x / π) * rho y| ≤ ∑' y, |(-g (x - y) / π - -g x / π) * rho y| := hn
    _ ≤ ∑' y, M₁ / π * ((latNorm y : ℝ) ^ 1 * |rho y|) := Summable.tsum_le_tsum hterm hA (hS.mul_left _)
    _ = M₁ / π * ∑' y, (latNorm y : ℝ) ^ 1 * |rho y| := tsum_mul_left

/-- `L₀u = ρ`: `L₀` applies termwise, and `L₀K = δ₀`. -/
theorem latLap_latU {g : ℤ × ℤ → ℝ}
    (hL : ∀ z, latLap (fun _ _ => latW₀) g z = if z = 0 then -π else 0)
    (hb : ∀ z, 0 ≤ g z ∧ g z ≤ π / latW₀ * (10 + 8 * Real.log (1 + latNorm z))) (x : ℤ × ℤ) :
    latLap (fun _ _ => latW₀) (latU g) x = rho x := by
  have hK : ∀ z, ∑ j : Fin 6, latW₀ * (-g z / π - -g (z + ustep j) / π) = if z = 0 then 1 else 0 := by
    intro z
    have h := hL z
    simp only [latLap] at h
    have e1 : ∀ j : Fin 6, latW₀ * (-g z / π - -g (z + ustep j) / π) = -(latW₀ * (g z - g (z + ustep j))) / π :=
      fun j => by ring
    have e : ∑ j : Fin 6, latW₀ * (-g z / π - -g (z + ustep j) / π) =
        -(∑ j : Fin 6, latW₀ * (g z - g (z + ustep j))) / π := by
      simp only [e1]
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
    rw [e, h]
    split_ifs
    · rw [neg_neg, div_self Real.pi_ne_zero]
    · rw [neg_zero, zero_div]
  have hs := summable_latU hb
  have hf : ∀ j : Fin 6, Summable fun y => latW₀ * (-g (x - y) / π - -g (x - y + ustep j) / π) * rho y := by
    intro j
    refine (((hs x).sub (hs (x + ustep j))).mul_left latW₀).congr fun y => ?_
    rw [show x + ustep j - y = x - y + ustep j by abel]; ring
  have step : ∀ j : Fin 6, latW₀ * (latU g x - latU g (x + ustep j)) =
      ∑' y, latW₀ * (-g (x - y) / π - -g (x - y + ustep j) / π) * rho y := by
    intro j
    unfold latU
    rw [← (hs x).tsum_sub (hs (x + ustep j)), ← tsum_mul_left]
    refine tsum_congr fun y => ?_
    rw [show x + ustep j - y = x - y + ustep j by abel]; ring
  simp only [latLap, step]
  rw [← Summable.tsum_finsetSum fun j _ => hf j]
  have e2 : ∀ y, ∑ j : Fin 6, latW₀ * (-g (x - y) / π - -g (x - y + ustep j) / π) * rho y =
      if y = x then rho y else 0 := by
    intro y
    rw [← Finset.sum_mul, hK]
    by_cases h : y = x
    · subst h; simp
    · have h' : x - y ≠ 0 := fun h' => h (sub_eq_zero.1 h').symm
      simp [h, h']
  simp only [e2, tsum_ite_eq]

/-! ## (25′): `g − ℓ` is bounded -/

/-- `|ℓ(y)| ≤ 1 + log(2 + N(y))`. -/
theorem abs_ell_le (y : ℤ × ℤ) : |ell y| ≤ 1 + Real.log (2 + latNorm y) := by
  have hl0 : 0 ≤ Real.log (2 + latNorm y) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (latNorm y); linarith)
  unfold ell
  by_cases hy : y = 0
  · have h0 : ‖latZ y‖ = 0 :=
      le_antisymm (by simpa [hy, latNorm_zero] using norm_latZ_le y) (norm_nonneg _)
    rw [h0, Real.log_zero, zero_div, abs_zero]; linarith
  · have hN : (1 : ℝ) ≤ latNorm y := by
      have : latNorm y ≠ 0 := fun h => hy (latNorm_eq_zero_iff.1 h)
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    have h1 := norm_latZ_le y
    have h2 := latNorm_le_norm_latZ y
    have h3 : (1 : ℝ) ≤ √3 := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 by norm_num); rwa [Real.sqrt_one] at this
    have ht : 1 / 2 ≤ ‖latZ y‖ := by nlinarith
    have htpos : 0 < ‖latZ y‖ := by linarith
    have hup : Real.log ‖latZ y‖ ≤ Real.log (2 + latNorm y) := Real.log_le_log htpos (by linarith)
    have hlo := Real.one_sub_inv_le_log_of_pos htpos
    have hinv : (‖latZ y‖)⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) ht
      norm_num at this; exact this
    rw [abs_le]; constructor <;> linarith

/-- (25′): `ℓ − u − g` is harmonic with logarithmic growth, so a constant `c` by (L): `g = ℓ − u − c`. -/
theorem exists_eq_ell_sub_latU {g : ℤ × ℤ → ℝ}
    (hL : ∀ z, latLap (fun _ _ => latW₀) g z = if z = 0 then -π else 0)
    (hb : ∀ z, 0 ≤ g z ∧ g z ≤ π / latW₀ * (10 + 8 * Real.log (1 + latNorm z))) :
    ∃ c, ∀ x, g x = ell x - latU g x - c := by
  obtain ⟨U, hU⟩ := exists_abs_latU_le hL hb
  have hP : 0 < π / latW₀ := div_pos Real.pi_pos latW₀_pos
  have hh : ∀ y, latLap (fun _ _ => latW₀) (ell - latU g - g) y = 0 := by
    intro y
    rw [latLap_sub, latLap_sub, latLap_latU hL hb, hL]
    have h1 : latLap (fun _ _ => latW₀) ell y = rho y - if y = 0 then π else 0 := by
      unfold rho; ring
    rw [h1]; split_ifs <;> ring
  have hbd : ∀ y, |(ell - latU g - g) y| ≤
      (1 + U + 10 * (π / latW₀)) + (1 + 8 * (π / latW₀)) * Real.log (2 + latNorm y) := by
    intro y
    simp only [Pi.sub_apply]
    have h1 := abs_ell_le y
    have h2 := hU y
    have h3 := hb y
    have h4 : Real.log (1 + latNorm y) ≤ Real.log (2 + latNorm y) :=
      Real.log_le_log (by positivity) (by linarith)
    have h5 : |g y| ≤ π / latW₀ * (10 + 8 * Real.log (2 + latNorm y)) := by
      rw [abs_of_nonneg h3.1]
      exact h3.2.trans (mul_le_mul_of_nonneg_left (by linarith) hP.le)
    have h6 := abs_sub (ell y - latU g y) (g y)
    have h7 := abs_sub (ell y) (latU g y)
    calc |ell y - latU g y - g y| ≤
          (1 + Real.log (2 + latNorm y)) + U + π / latW₀ * (10 + 8 * Real.log (2 + latNorm y)) := by linarith
      _ = _ := by ring
  refine ⟨(ell - latU g - g) 0, fun x => ?_⟩
  have := eq_of_harmonic_le_log latW₀_pos hh (by linarith) hbd x
  simp only [Pi.sub_apply] at this ⊢
  linarith

/-- On `2N(y − x) ≤ N(x)`, `N(x) ≥ 2`: `|ℓ(y) − ¼ log N(x)| ≤ 1`, since `‖y‖/N(x)` lies in `[1/4, 3/2]`. -/
theorem abs_ell_sub_le {x y : ℤ × ℤ} (hx : 2 ≤ latNorm x) (hy : 2 * latNorm (y - x) ≤ latNorm x) :
    |ell y - Real.log (latNorm x) / 4| ≤ 1 := by
  have t1 := latNorm_le_add_sub_left x y
  have t2 := latNorm_le_add_sub_right x y
  have hr : (2 : ℝ) ≤ latNorm x := by exact_mod_cast hx
  have hlo : (latNorm x : ℝ) ≤ 2 * latNorm y := by exact_mod_cast (by omega : latNorm x ≤ 2 * latNorm y)
  have hhi : 2 * (latNorm y : ℝ) ≤ 3 * latNorm x := by
    exact_mod_cast (by omega : 2 * latNorm y ≤ 3 * latNorm x)
  have h1 := norm_latZ_le y
  have h2 := latNorm_le_norm_latZ y
  have h3 : (1 : ℝ) ≤ √3 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 by norm_num); rwa [Real.sqrt_one] at this
  have hNy : (0 : ℝ) ≤ latNorm y := Nat.cast_nonneg _
  have htlo : (latNorm x : ℝ) / 4 ≤ ‖latZ y‖ := by nlinarith
  have hthi : ‖latZ y‖ ≤ 3 / 2 * latNorm x := by linarith
  have hrpos : (0 : ℝ) < latNorm x := by linarith
  have htpos : 0 < ‖latZ y‖ := by linarith
  have e1 := Real.log_div htpos.ne' hrpos.ne'
  have e2 := Real.log_div hrpos.ne' htpos.ne'
  have q1 := Real.log_le_sub_one_of_pos (div_pos htpos hrpos)
  have q2 := Real.log_le_sub_one_of_pos (div_pos hrpos htpos)
  have b1 : ‖latZ y‖ / latNorm x ≤ 3 / 2 := by rw [div_le_iff₀ hrpos]; linarith
  have b2 : (latNorm x : ℝ) / ‖latZ y‖ ≤ 4 := by rw [div_le_iff₀ htpos]; linarith
  unfold ell
  rw [abs_le]; constructor <;> linarith

/-- The oscillation of `g` on `2N(y − x) ≤ N(x)`, `N(x) ≥ 2`, is at most `W`: there `g = ℓ − u − c` with
`|ℓ − ¼ log N(x)| ≤ 1` and `|u| ≤ U`, so `W = 2 + 2U` will do. -/
theorem exists_osc {g : ℤ × ℤ → ℝ}
    (hL : ∀ z, latLap (fun _ _ => latW₀) g z = if z = 0 then -π else 0)
    (hb : ∀ z, 0 ≤ g z ∧ g z ≤ π / latW₀ * (10 + 8 * Real.log (1 + latNorm z))) :
    ∃ W, 0 ≤ W ∧ ∀ x, 2 ≤ latNorm x → ∃ a, ∀ y, 2 * latNorm (y - x) ≤ latNorm x → a ≤ g y ∧ g y ≤ a + W := by
  obtain ⟨U, hU⟩ := exists_abs_latU_le hL hb
  obtain ⟨c, hc⟩ := exists_eq_ell_sub_latU hL hb
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU 0)
  refine ⟨2 + 2 * U, by linarith, fun x hx => ⟨Real.log (latNorm x) / 4 - 1 - U - c, fun y hy => ?_⟩⟩
  have h1 := abs_ell_sub_le hx hy
  have h2 := hU y
  rw [abs_le] at h1 h2
  rw [hc y]
  constructor <;> linarith

/-! ## (27) -/

/-- (27): `|D_e g| ≤ C₁/(1 + N)`, `|D_f D_e g| ≤ C₂/(1 + N)²` and `|D_h D_f D_e g| ≤ C₃/(1 + N)³`, by (G) on half
balls, where `g`, `D_e g` and `D_f D_e g` are harmonic at `N > 0`, `N > 1` and `N > 2`. -/
theorem exists_abs_latD_le_pow {g : ℤ × ℤ → ℝ}
    (hL : ∀ z, latLap (fun _ _ => latW₀) g z = if z = 0 then -π else 0)
    (hb : ∀ z, 0 ≤ g z ∧ g z ≤ π / latW₀ * (10 + 8 * Real.log (1 + latNorm z))) :
    ∃ C₁ C₂ C₃ : ℝ, ∀ z (e f h : Fin 6), |latD e g z| ≤ C₁ / (1 + latNorm z) ∧
      |latD f (latD e g) z| ≤ C₂ / (1 + latNorm z) ^ 2 ∧
      |latD h (latD f (latD e g)) z| ≤ C₃ / (1 + latNorm z) ^ 3 := by
  obtain ⟨M₁, hM⟩ := exists_abs_latD_le hL hb
  obtain ⟨W, hW, hosc⟩ := exists_osc hL hb
  have hM0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM 0 0)
  have hL0 : ∀ y, 0 < latNorm y → latLap (fun _ _ => latW₀) g y = 0 := fun y hy => by
    rw [hL y, if_neg (fun h => by rw [h, latNorm_zero] at hy; omega)]
  have hL1 : ∀ e y, 1 < latNorm y → latLap (fun _ _ => latW₀) (latD e g) y = 0 := fun e y hy => by
    have := latNorm_le_add_ustep y e
    rw [latLap_latD]; unfold latD; rw [hL0 _ (by omega), hL0 _ (by omega), sub_zero]
  have hL2 : ∀ e f y, 2 < latNorm y → latLap (fun _ _ => latW₀) (latD f (latD e g)) y = 0 :=
    fun e f y hy => by
      have := latNorm_le_add_ustep y f
      rw [latLap_latD]
      show latLap (fun _ _ => latW₀) (latD e g) (y + ustep f) - latLap (fun _ _ => latW₀) (latD e g) y = 0
      rw [hL1 _ _ (by omega), hL1 _ _ (by omega), sub_zero]
  have h1 : ∀ z e, |latD e g z| ≤ (93200 * W + 2 * M₁) / (1 + latNorm z) ^ 1 := fun z e =>
    abs_latD_le_of_osc (m := 0) (k := 0) hW (fun y hy => hL0 y hy)
      (fun x hx => by
        obtain ⟨a, ha⟩ := hosc x (by omega)
        exact ⟨a, fun y hy => by rw [pow_zero, div_one]; exact ha y hy⟩)
      hM (le_of_eq (by push_cast; ring)) z e
  have hC₁0 : 0 ≤ 93200 * W + 2 * M₁ := by linarith
  have h2 : ∀ z e f, |latD f (latD e g) z| ≤
      (372800 * (93200 * W + 2 * M₁) + 32 * M₁) / (1 + latNorm z) ^ 2 := fun z e f =>
    abs_latD_le_of_osc (m := 1) (k := 1) (W := 4 * (93200 * W + 2 * M₁)) (by linarith) (hL1 e)
      (fun x hx => ⟨-(2 * (93200 * W + 2 * M₁) / (1 + latNorm x)), fun y hy => by
        have hh := (h1 y e).trans (div_pow_le_of_half hy hC₁0 1)
        rw [abs_le] at hh
        have e1 : -(2 * (93200 * W + 2 * M₁) / (1 + latNorm x)) =
            -(2 ^ 1 * (93200 * W + 2 * M₁) / (1 + latNorm x) ^ 1) := by ring
        have e2 : -(2 * (93200 * W + 2 * M₁) / (1 + latNorm x)) + 4 * (93200 * W + 2 * M₁) / (1 + latNorm x) ^ 1 =
            2 ^ 1 * (93200 * W + 2 * M₁) / (1 + latNorm x) ^ 1 := by ring
        constructor <;> linarith⟩)
      (abs_latD_le_of_abs_le fun w => hM w e) (le_of_eq (by push_cast; ring)) z f
  have hC₂0 : 0 ≤ 372800 * (93200 * W + 2 * M₁) + 32 * M₁ := by linarith
  have h3 : ∀ z e f h, |latD h (latD f (latD e g)) z| ≤
      (745600 * (372800 * (93200 * W + 2 * M₁) + 32 * M₁) + 864 * M₁) / (1 + latNorm z) ^ 3 :=
    fun z e f h =>
    abs_latD_le_of_osc (m := 2) (k := 2) (W := 8 * (372800 * (93200 * W + 2 * M₁) + 32 * M₁)) (by linarith)
      (hL2 e f)
      (fun x hx => ⟨-(4 * (372800 * (93200 * W + 2 * M₁) + 32 * M₁) / (1 + latNorm x) ^ 2), fun y hy => by
        have hh := (h2 y e f).trans (div_pow_le_of_half hy hC₂0 2)
        rw [abs_le] at hh
        have e1 : -(4 * (372800 * (93200 * W + 2 * M₁) + 32 * M₁) / (1 + latNorm x) ^ 2) =
            -(2 ^ 2 * (372800 * (93200 * W + 2 * M₁) + 32 * M₁) / (1 + latNorm x) ^ 2) := by ring
        have e2 : -(4 * (372800 * (93200 * W + 2 * M₁) + 32 * M₁) / (1 + latNorm x) ^ 2) +
            8 * (372800 * (93200 * W + 2 * M₁) + 32 * M₁) / (1 + latNorm x) ^ 2 =
            2 ^ 2 * (372800 * (93200 * W + 2 * M₁) + 32 * M₁) / (1 + latNorm x) ^ 2 := by ring
        constructor <;> linarith⟩)
      (abs_latD_le_of_abs_le fun w => abs_latD_le_of_abs_le (fun u => hM u e) w f)
      (le_of_eq (by push_cast; ring)) z h
  exact ⟨_, _, _, fun z e f h => ⟨by simpa only [pow_one] using h1 z e, h2 z e f, h3 z e f h⟩⟩

/-! ## (26) -/

/-- `2π D_e u(x) = −Σ_y [D_e g(x + y) + D_e g(x − y) − 2 D_e g(x)] ρ(y)`, by `Σρ = 0` and `ρ(−y) = ρ(y)`. -/
theorem two_pi_mul_latD_latU {g : ℤ × ℤ → ℝ}
    (hb : ∀ z, 0 ≤ g z ∧ g z ≤ π / latW₀ * (10 + 8 * Real.log (1 + latNorm z))) {M₁ : ℝ}
    (hM : ∀ z e, |latD e g z| ≤ M₁) (x : ℤ × ℤ) (e : Fin 6) :
    2 * π * latD e (latU g) x = -∑' y, (latD e g (x + y) + latD e g (x - y) - 2 * latD e g x) * rho y := by
  have hs := summable_latU hb
  have hsG : ∀ f : ℤ × ℤ → ℤ × ℤ, Summable fun y => latD e g (f y) * rho y := fun f =>
    Summable.of_norm_bounded (summable_rho.abs.mul_left M₁) fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM _ e) (abs_nonneg _)
  have hsG1 : Summable fun y => latD e g (x + y) * rho y := hsG _
  have hsG2 : Summable fun y => latD e g (x - y) * rho y := hsG _
  have hT : latD e (latU g) x = -(1 / π) * ∑' y, latD e g (x - y) * rho y := by
    rw [← tsum_mul_left]
    unfold latD latU
    rw [← (hs (x + ustep e)).tsum_sub (hs x)]
    refine tsum_congr fun y => ?_
    rw [show x + ustep e - y = x - y + ustep e by abel]; ring
  have hrefl : ∑' y, latD e g (x - y) * rho y = ∑' y, latD e g (x + y) * rho y := by
    rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
    refine tsum_congr fun y => ?_
    rw [Equiv.neg_apply, sub_neg_eq_add, rho_neg]
  have hsym : ∑' y, (latD e g (x + y) + latD e g (x - y) - 2 * latD e g x) * rho y =
      2 * ∑' y, latD e g (x - y) * rho y := by
    have e1 : ∀ y, (latD e g (x + y) + latD e g (x - y) - 2 * latD e g x) * rho y =
        latD e g (x + y) * rho y + latD e g (x - y) * rho y - 2 * latD e g x * rho y := fun y => by ring
    simp only [e1]
    rw [(hsG1.add hsG2).tsum_sub (summable_rho.mul_left _), hsG1.tsum_add hsG2, tsum_mul_left, tsum_rho, mul_zero,
      sub_zero, ← hrefl]
    ring
  have hπ : π ≠ 0 := Real.pi_ne_zero
  rw [hsym, hT]
  field_simp

/-- (26): `|D_e(g − ℓ)(z)| ≤ C₄/(1 + N(z))³`. Since `g − ℓ = −u − c`, `D_e(g − ℓ) = −D_e u`, and
`2π D_e u(x) = −Σ_y b(y) ρ(y)` with `b(y) = D_e g(x + y) + D_e g(x − y) − 2 D_e g(x)`. For `r = N(x) ≥ 16` and
`s = ⌊r/8⌋`: `|b(y)| ≤ 8C₃ N(y)²/(1 + r)³` for `N(y) ≤ s`, by (27), and `|b(y)| ≤ 4M₁` beyond, against
`Σ_{N(y) > s} |ρ(y)| ≤ w₀/s⁴`; nearer `0`, `|D_e u| ≤ 2U`. -/
theorem exists_abs_latD_sub_ell_le {g : ℤ × ℤ → ℝ}
    (hL : ∀ z, latLap (fun _ _ => latW₀) g z = if z = 0 then -π else 0)
    (hb : ∀ z, 0 ≤ g z ∧ g z ≤ π / latW₀ * (10 + 8 * Real.log (1 + latNorm z))) :
    ∃ C₄ : ℝ, ∀ z (e : Fin 6), |latD e (fun y => g y - ell y) z| ≤ C₄ / (1 + latNorm z) ^ 3 := by
  obtain ⟨M₁, hM⟩ := exists_abs_latD_le hL hb
  obtain ⟨U, hU⟩ := exists_abs_latU_le hL hb
  obtain ⟨c, hc⟩ := exists_eq_ell_sub_latU hL hb
  obtain ⟨C₁, C₂, C₃, h27⟩ := exists_abs_latD_le_pow hL hb
  have hM0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM 0 0)
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU 0)
  have hC₃ : 0 ≤ C₃ := by
    have := (h27 0 0 0 0).2.2
    rw [latNorm_zero, Nat.cast_zero, add_zero, one_pow, div_one] at this
    exact (abs_nonneg _).trans this
  have hS₂ : 0 ≤ ∑' y, (latNorm y : ℝ) ^ 2 * |rho y| := tsum_nonneg fun y => by positivity
  have hw := latW₀_pos
  have hπ := Real.pi_pos
  have hπ0 : π ≠ 0 := Real.pi_ne_zero
  refine ⟨4 * C₃ * (∑' y, (latNorm y : ℝ) ^ 2 * |rho y|) / π + 2 * M₁ / π * latW₀ * 32 ^ 4 + 2 * U * 16 ^ 3,
    fun x e => ?_⟩
  have hA : 0 ≤ 4 * C₃ * (∑' y, (latNorm y : ℝ) ^ 2 * |rho y|) / π :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₃) hS₂) hπ.le
  have hB : 0 ≤ 2 * M₁ / π * latW₀ := mul_nonneg (div_nonneg (by linarith) hπ.le) hw.le
  have hC : 0 ≤ 2 * U * 16 ^ 3 := mul_nonneg (by linarith) (by norm_num)
  have h1 : latD e (fun y => g y - ell y) x = -latD e (latU g) x := by
    simp only [latD]; rw [hc x, hc (x + ustep e)]; ring
  rw [h1, abs_neg, le_div_iff₀ (by positivity)]
  by_cases hr : 16 ≤ latNorm x
  · have hs1 : 1 ≤ latNorm x / 8 := by omega
    have hspos : (0 : ℝ) < (latNorm x / 8 : ℕ) := by exact_mod_cast hs1
    have hs0 : ((latNorm x / 8 : ℕ) : ℝ) ≠ 0 := hspos.ne'
    have hrs : (1 + latNorm x : ℝ) ≤ 32 * (latNorm x / 8 : ℕ) := by
      exact_mod_cast (by omega : 1 + latNorm x ≤ 32 * (latNorm x / 8))
    have hN : (0 : ℝ) < 1 + latNorm x := by positivity
    have hN0 : (1 + latNorm x : ℝ) ≠ 0 := hN.ne'
    have hMn0 : 0 ≤ 8 * C₃ / (1 + latNorm x) ^ 3 := div_nonneg (mul_nonneg (by norm_num) hC₃) (by positivity)
    have hterm : ∀ y, |(latD e g (x + y) + latD e g (x - y) - 2 * latD e g x) * rho y| ≤
        8 * C₃ / (1 + latNorm x) ^ 3 * ((latNorm y : ℝ) ^ 2 * |rho y|) +
          4 * M₁ * (if latNorm x / 8 < latNorm y then |rho y| else 0) := by
      intro y
      rw [abs_mul]
      by_cases hy : latNorm x / 8 < latNorm y
      · rw [if_pos hy]
        have hb4 : |latD e g (x + y) + latD e g (x - y) - 2 * latD e g x| ≤ 4 * M₁ := by
          have h1 := hM (x + y) e
          have h2 := hM (x - y) e
          have h3 := hM x e
          rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
        have h4 := mul_le_mul_of_nonneg_right hb4 (abs_nonneg (rho y))
        have h5 := mul_nonneg hMn0 (by positivity : (0 : ℝ) ≤ (latNorm y : ℝ) ^ 2 * |rho y|)
        linarith
      · rw [if_neg hy, mul_zero, add_zero]
        have hsd : |latD e g (x + y) + latD e g (x - y) - 2 * latD e g x| ≤
            8 * C₃ / (1 + latNorm x) ^ 3 * latNorm y ^ 2 := by
          refine abs_second_diff_le fun w hw i j => ?_
          have hw2 : 2 * latNorm (w - x) ≤ latNorm x := by omega
          calc |latD i (latD j (latD e g)) w| ≤ C₃ / (1 + latNorm w) ^ 3 := (h27 w e j i).2.2
            _ ≤ 2 ^ 3 * C₃ / (1 + latNorm x) ^ 3 := div_pow_le_of_half hw2 hC₃ 3
            _ = 8 * C₃ / (1 + latNorm x) ^ 3 := by norm_num
        calc |latD e g (x + y) + latD e g (x - y) - 2 * latD e g x| * |rho y| ≤
              8 * C₃ / (1 + latNorm x) ^ 3 * latNorm y ^ 2 * |rho y| :=
              mul_le_mul_of_nonneg_right hsd (abs_nonneg _)
          _ = 8 * C₃ / (1 + latNorm x) ^ 3 * ((latNorm y : ℝ) ^ 2 * |rho y|) := by ring
    have hsum1 : Summable fun y => 8 * C₃ / (1 + latNorm x) ^ 3 * ((latNorm y : ℝ) ^ 2 * |rho y|) :=
      (summable_rho_mul (k := 2) le_rfl).mul_left _
    have htail : Summable fun y => if latNorm x / 8 < latNorm y then |rho y| else 0 :=
      Summable.of_nonneg_of_le (fun y => by split_ifs <;> simp) (fun y => by split_ifs <;> simp) summable_rho.abs
    have hsum2 := htail.mul_left (4 * M₁)
    have habs : Summable fun y => |(latD e g (x + y) + latD e g (x - y) - 2 * latD e g x) * rho y| :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm (hsum1.add hsum2)
    have hn := norm_tsum_le_tsum_norm
      (f := fun y => (latD e g (x + y) + latD e g (x - y) - 2 * latD e g x) * rho y)
      (by simpa only [Real.norm_eq_abs] using habs)
    simp only [Real.norm_eq_abs] at hn
    have hbound : |∑' y, (latD e g (x + y) + latD e g (x - y) - 2 * latD e g x) * rho y| ≤
        8 * C₃ / (1 + latNorm x) ^ 3 * ∑' y, (latNorm y : ℝ) ^ 2 * |rho y| +
          4 * M₁ * (latW₀ / ((latNorm x / 8 : ℕ) : ℝ) ^ 4) := by
      calc _ ≤ _ := hn
        _ ≤ ∑' y, (8 * C₃ / (1 + latNorm x) ^ 3 * ((latNorm y : ℝ) ^ 2 * |rho y|) +
              4 * M₁ * (if latNorm x / 8 < latNorm y then |rho y| else 0)) :=
            Summable.tsum_le_tsum hterm habs (hsum1.add hsum2)
        _ = 8 * C₃ / (1 + latNorm x) ^ 3 * ∑' y, (latNorm y : ℝ) ^ 2 * |rho y| +
              4 * M₁ * ∑' y, (if latNorm x / 8 < latNorm y then |rho y| else 0) := by
            rw [hsum1.tsum_add hsum2, tsum_mul_left, tsum_mul_left]
        _ ≤ _ := by
            have h6 := mul_le_mul_of_nonneg_left (tsum_tail_le hs1) (by linarith : (0 : ℝ) ≤ 4 * M₁)
            linarith
    have hD : 2 * π * |latD e (latU g) x| =
        |∑' y, (latD e g (x + y) + latD e g (x - y) - 2 * latD e g x) * rho y| := by
      rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 * π), ← abs_mul, two_pi_mul_latD_latU hb hM x e, abs_neg]
    have hq : (1 + latNorm x : ℝ) ^ 3 / ((latNorm x / 8 : ℕ) : ℝ) ^ 4 ≤ 32 ^ 4 := by
      rw [div_le_iff₀ (pow_pos hspos 4)]
      calc (1 + latNorm x : ℝ) ^ 3 ≤ (1 + latNorm x) ^ 4 :=
            pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg (latNorm x) : (0 : ℝ) ≤ latNorm x)]) (by norm_num)
        _ ≤ (32 * (latNorm x / 8 : ℕ)) ^ 4 := pow_le_pow_left₀ hN.le hrs 4
        _ = 32 ^ 4 * ((latNorm x / 8 : ℕ) : ℝ) ^ 4 := by ring
    have e1 : |latD e (latU g) x| =
        |∑' y, (latD e g (x + y) + latD e g (x - y) - 2 * latD e g x) * rho y| / (2 * π) :=
      eq_div_of_mul_eq (by positivity) (by rw [mul_comm]; exact hD)
    have key : |latD e (latU g) x| * (1 + latNorm x) ^ 3 ≤
        4 * C₃ * (∑' y, (latNorm y : ℝ) ^ 2 * |rho y|) / π +
          2 * M₁ / π * latW₀ * ((1 + latNorm x) ^ 3 / ((latNorm x / 8 : ℕ) : ℝ) ^ 4) := by
      rw [e1]
      calc |∑' y, (latD e g (x + y) + latD e g (x - y) - 2 * latD e g x) * rho y| / (2 * π) *
            (1 + latNorm x) ^ 3 ≤
            (8 * C₃ / (1 + latNorm x) ^ 3 * ∑' y, (latNorm y : ℝ) ^ 2 * |rho y| +
              4 * M₁ * (latW₀ / ((latNorm x / 8 : ℕ) : ℝ) ^ 4)) / (2 * π) * (1 + latNorm x) ^ 3 := by gcongr
        _ = _ := by field_simp; ring
    have h7 := mul_le_mul_of_nonneg_left hq hB
    linarith
  · have hD2 : |latD e (latU g) x| ≤ 2 * U := by
      have h1 := abs_sub (latU g (x + ustep e)) (latU g x)
      have h2 := hU (x + ustep e)
      have h3 := hU x
      unfold latD; linarith
    have hx' : (1 + latNorm x : ℝ) ≤ 16 := by exact_mod_cast (by omega : 1 + latNorm x ≤ 16)
    calc |latD e (latU g) x| * (1 + latNorm x) ^ 3 ≤ 2 * U * 16 ^ 3 :=
          mul_le_mul hD2 (pow_le_pow_left₀ (by positivity) hx' 3) (by positivity) (by linarith)
      _ ≤ _ := by linarith

end

end FixedSep.LatExpand
