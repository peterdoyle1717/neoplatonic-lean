import IdealPrime.CoreDet

/-!
# The variational core, packet C8: coercivity

G1 spec `notes/g1-specs/2026-11-06-idealprime-core-c8.md` with its verdict. For a fixed `T` the energy grows like
`2π Σ_{v ≠ vinf} u v` on the normalized admissible set (`u vinf = 0`, `Adm u 1`): `coercive`, with a constant of `T`
(C9 minimizes over finitely many types, so this suffices). Real lemmas: across a strict side the smaller end exceeds
the third corner by less than `2 log 2K` (`tri_min_lt`); `4bcα² ≤ π²a²` (`ang_sq_le`); at each corner of a strict face
`α_i (u_i − min u) ≤ π (2 log 2K + 2K)` (`corner_le`). On `T`, with `Kt = 1 + Σ det` and `κ = 2 log 2Kt`: the face
bound `Σ α_i u_i ≤ π min u + 3π (κ + 2Kt)` (`face_sum_le`); spoke vertices have `u = −2 ell ≤ 0` (`spoke_u`); the face
minimum is `≤ 0` next to a non-off face and rises by `< κ` across a side (`fmin_le_zero`, `fmin_le_step`), so it is
`≤ κ n_f` with `n_f` independent of `u` (`exists_chain`, along `conn`).
-/

set_option linter.unusedSectionVars false

namespace IdealPrime.Core

open IdealPrime Real Finset

/-- **The triangle lemma**: across a strict side, the smaller end exceeds the third corner by less than
`2 log (2K)`. -/
theorem tri_min_lt {u₀ u₁ u₂ d₀₁ d₁₂ d₂₀ K : ℝ} (h01 : 1 ≤ d₀₁) (h12 : d₁₂ ≤ K) (h20 : d₂₀ ≤ K) (hK : 0 < K)
    (h : d₀₁ * exp ((u₀ + u₁) / 2) < d₁₂ * exp ((u₁ + u₂) / 2) + d₂₀ * exp ((u₂ + u₀) / 2)) :
    min u₀ u₁ - u₂ < 2 * log (2 * K) := by
  have e01 : exp ((u₀ + u₁) / 2) = exp (u₀ / 2) * exp (u₁ / 2) := by rw [← exp_add]; ring_nf
  have e12 : exp ((u₁ + u₂) / 2) = exp (u₁ / 2) * exp (u₂ / 2) := by rw [← exp_add]; ring_nf
  have e20 : exp ((u₂ + u₀) / 2) = exp (u₂ / 2) * exp (u₀ / 2) := by rw [← exp_add]; ring_nf
  rw [e01, e12, e20] at h
  set A := exp (u₀ / 2); set B := exp (u₁ / 2); set C := exp (u₂ / 2)
  have hA : 0 < A := exp_pos _; have hB : 0 < B := exp_pos _; have hC : 0 < C := exp_pos _
  have hup : d₀₁ * (A * B) < K * C * (A + B) := by
    have h1 : d₁₂ * (B * C) ≤ K * (B * C) := mul_le_mul_of_nonneg_right h12 (by positivity)
    have h2 : d₂₀ * (C * A) ≤ K * (C * A) := mul_le_mul_of_nonneg_right h20 (by positivity)
    nlinarith
  have hlo : A * B ≤ d₀₁ * (A * B) := le_mul_of_one_le_left (by positivity) h01
  have key : ∀ {x y X Y : ℝ}, 0 < X → X ≤ Y → X * Y < K * C * (X + Y) → exp (x / 2) = X → exp (y / 2) = C →
      x - y < 2 * log (2 * K) := by
    intro x y X Y hX hXY hlt ex ey
    have hX2 : X < 2 * K * C := by
      by_contra hc; push Not at hc
      have : 2 * K * C * Y ≤ X * Y := mul_le_mul_of_nonneg_right hc (by linarith)
      nlinarith
    have : exp ((x - y) / 2) < 2 * K := by
      rw [sub_div, exp_sub, ex, ey, div_lt_iff₀ hC]; linarith
    have := (lt_log_iff_exp_lt (by positivity)).2 this
    linarith
  rcases le_total u₀ u₁ with h' | h'
  · rw [min_eq_left h']
    exact key (x := u₀) (y := u₂) (X := A) (Y := B) hA (exp_le_exp.2 (by linarith)) (by linarith) rfl rfl
  · rw [min_eq_right h']
    exact key (x := u₁) (y := u₂) (X := B) (Y := A) hB (exp_le_exp.2 (by linarith)) (by linarith) rfl rfl

/-- **The angle bound**: `4 b c α² ≤ π² a²` for the angle `α` opposite `a`. -/
theorem ang_sq_le {a b c : ℝ} (h : Tri3 a b c) : 4 * b * c * angOpp a b c ^ 2 ≤ π ^ 2 * a ^ 2 := by
  obtain ⟨h1, h2⟩ := h.arg_mem
  obtain ⟨ha, hb, hc, -, -, -⟩ := h
  set y := (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)
  set α := angOpp a b c
  have hα0 : 0 ≤ α := arccos_nonneg _
  have hαπ : α ≤ π := arccos_le_pi _
  have hcos : cos α = y := cos_arccos h1.le h2.le
  set θ := α / 2
  have hθ : cos α = 1 - 2 * sin θ ^ 2 := by
    rw [show α = 2 * θ by ring, cos_two_mul, cos_sq']; ring
  have hs : 4 * b * c * sin θ ^ 2 ≤ a ^ 2 := by
    have hbc : 0 < 2 * b * c := by positivity
    have : 2 * sin θ ^ 2 = (a ^ 2 - (b - c) ^ 2) / (2 * b * c) := by
      have : 2 * sin θ ^ 2 = 1 - y := by linarith
      rw [this]; simp only [y]; field_simp; ring
    have h3 : 2 * sin θ ^ 2 * (2 * b * c) = a ^ 2 - (b - c) ^ 2 := by rw [this]; field_simp
    nlinarith [sq_nonneg (b - c)]
  have hj : 2 / π * θ ≤ sin θ := mul_le_sin (by positivity) (by simp only [θ]; linarith)
  have hj2 : (2 / π * θ) ^ 2 ≤ sin θ ^ 2 := pow_le_pow_left₀ (by positivity) hj 2
  have hπ : 0 < π := pi_pos
  have : α ^ 2 ≤ π ^ 2 * sin θ ^ 2 := by
    have e : (2 / π * θ) ^ 2 = α ^ 2 / π ^ 2 := by simp only [θ]; field_simp
    rw [e, div_le_iff₀ (by positivity)] at hj2; linarith
  have hbc : 0 ≤ 4 * b * c := by positivity
  calc 4 * b * c * α ^ 2 ≤ 4 * b * c * (π ^ 2 * sin θ ^ 2) := mul_le_mul_of_nonneg_left this hbc
    _ = π ^ 2 * (4 * b * c * sin θ ^ 2) := by ring
    _ ≤ π ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left hs (by positivity)

/-- `t² ≤ 16 e^{t/2}` for `t ≥ 0`. -/
theorem sq_le_exp (t : ℝ) (ht : 0 ≤ t) : t ^ 2 ≤ 16 * exp (t / 2) := by
  have h1 : t / 4 ≤ exp (t / 4) := by linarith [add_one_le_exp (t / 4)]
  have h2 : (t / 4) ^ 2 ≤ exp (t / 4) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have e : exp (t / 4) ^ 2 = exp (t / 2) := by rw [sq, ← exp_add]; ring_nf
  rw [e] at h2; nlinarith

/-- **The corner bound**: `α_i (u_i − min u) ≤ π (2 log 2K + 2K)` at every corner of a strict face. -/
theorem corner_le {ui uj uk da db dc K : ℝ} (hda : 1 ≤ da) (hda' : da ≤ K) (hdb : 1 ≤ db) (hdb' : db ≤ K)
    (hdc : 1 ≤ dc) (hdc' : dc ≤ K)
    (h : Tri3 (da * exp ((uj + uk) / 2)) (db * exp ((uk + ui) / 2)) (dc * exp ((ui + uj) / 2))) :
    angOpp (da * exp ((uj + uk) / 2)) (db * exp ((uk + ui) / 2)) (dc * exp ((ui + uj) / 2)) *
      (ui - min ui (min uj uk)) ≤ π * (2 * log (2 * K) + 2 * K) := by
  have hK : 1 ≤ K := hda.trans hda'
  have hκ : 0 < 2 * log (2 * K) := by have := log_pos (show (1 : ℝ) < 2 * K by linarith); linarith
  set α := angOpp (da * exp ((uj + uk) / 2)) (db * exp ((uk + ui) / 2)) (dc * exp ((ui + uj) / 2))
  have hα0 : 0 ≤ α := arccos_nonneg _
  have hαπ : α ≤ π := arccos_le_pi _
  have ht0 : 0 ≤ ui - min ui (min uj uk) := by have := min_le_left ui (min uj uk); linarith
  obtain ⟨-, -, -, h1, h2, h3⟩ := h
  have small : ui - min ui (min uj uk) < 2 * log (2 * K) → α * (ui - min ui (min uj uk)) ≤
      π * (2 * log (2 * K) + 2 * K) := by
    intro hlt
    calc α * (ui - min ui (min uj uk)) ≤ π * (2 * log (2 * K)) :=
          mul_le_mul hαπ hlt.le ht0 pi_pos.le
      _ ≤ _ := by have := pi_pos; nlinarith
  by_cases hij : ui ≤ uj
  · -- the pair (i, j) against k
    have := tri_min_lt (u₀ := ui) (u₁ := uj) (u₂ := uk) hdc hda' hdb' (by linarith) (by linarith)
    rw [min_eq_left hij] at this
    apply small
    rcases le_total uj uk with h' | h'
    · rw [min_eq_left h', min_eq_left hij, sub_self]; linarith
    · rw [min_eq_right h']; rcases le_total ui uk with h'' | h''
      · rw [min_eq_left h'', sub_self]; linarith
      · rw [min_eq_right h'']; linarith
  by_cases hik : ui ≤ uk
  · have := tri_min_lt (u₀ := uk) (u₁ := ui) (u₂ := uj) hdb hdc' hda' (by linarith) (by linarith)
    rw [min_eq_right hik] at this
    apply small
    rcases le_total uj uk with h' | h'
    · rw [min_eq_left h']; rcases le_total ui uj with h'' | h''
      · rw [min_eq_left h'', sub_self]; linarith
      · rw [min_eq_right h'']; linarith
    · rw [min_eq_right h', min_eq_left hik, sub_self]; linarith
  -- `u_i` is the strict maximum
  push Not at hij hik
  set m := min uj uk
  have hm : min ui m = m := min_eq_right (le_of_lt (lt_of_le_of_lt (min_le_left _ _) hij))
  rw [hm]
  set t := ui - m
  have ht : 0 ≤ t := by simp only [t]; linarith [min_le_left uj uk]
  have hsum : (uj + uk) / 2 - ui ≤ -t / 2 := by
    simp only [t, m]; rcases le_total uj uk with h' | h'
    · rw [min_eq_left h']; linarith
    · rw [min_eq_right h']; linarith
  have hang := ang_sq_le ⟨by positivity, by positivity, by positivity, h1, h2, h3⟩
  -- lower bounds for b, c and the upper bound for a
  have hb : exp ((uk + ui) / 2) ≤ db * exp ((uk + ui) / 2) := le_mul_of_one_le_left (exp_pos _).le hdb
  have hc : exp ((ui + uj) / 2) ≤ dc * exp ((ui + uj) / 2) := le_mul_of_one_le_left (exp_pos _).le hdc
  have ha : (da * exp ((uj + uk) / 2)) ^ 2 ≤ K ^ 2 * exp (uj + uk) := by
    rw [mul_pow, show exp ((uj + uk) / 2) ^ 2 = exp (uj + uk) by rw [sq, ← exp_add]; ring_nf]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hda' 2) (exp_pos _).le
  have hbc : 4 * exp (ui + (uj + uk) / 2) * α ^ 2 ≤ π ^ 2 * (K ^ 2 * exp (uj + uk)) := by
    have e : exp (ui + (uj + uk) / 2) = exp ((uk + ui) / 2) * exp ((ui + uj) / 2) := by
      rw [← exp_add]; ring_nf
    rw [e]
    calc 4 * (exp ((uk + ui) / 2) * exp ((ui + uj) / 2)) * α ^ 2 ≤
        4 * (db * exp ((uk + ui) / 2)) * (dc * exp ((ui + uj) / 2)) * α ^ 2 := by
          have := mul_le_mul hb hc (exp_pos _).le (by positivity)
          nlinarith [sq_nonneg α]
      _ ≤ π ^ 2 * (da * exp ((uj + uk) / 2)) ^ 2 := hang
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
  have hα2 : α ^ 2 ≤ π ^ 2 * K ^ 2 / 4 * exp (-t / 2) := by
    have hpos : 0 < exp (ui + (uj + uk) / 2) := exp_pos _
    have e : exp (uj + uk) = exp (ui + (uj + uk) / 2) * exp ((uj + uk) / 2 - ui) := by
      rw [← exp_add]; ring_nf
    rw [e] at hbc
    have h4 : α ^ 2 ≤ π ^ 2 * K ^ 2 / 4 * exp ((uj + uk) / 2 - ui) := by
      have : exp (ui + (uj + uk) / 2) * (4 * α ^ 2) ≤
          exp (ui + (uj + uk) / 2) * (π ^ 2 * K ^ 2 * exp ((uj + uk) / 2 - ui)) := by nlinarith
      have := le_of_mul_le_mul_left this hpos
      linarith
    exact h4.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 hsum) (by positivity))
  have hsq : (α * t) ^ 2 ≤ (2 * π * K) ^ 2 := by
    have e1 := sq_le_exp t ht
    have e2 : exp (-t / 2) * exp (t / 2) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
    calc (α * t) ^ 2 = α ^ 2 * t ^ 2 := by ring
      _ ≤ (π ^ 2 * K ^ 2 / 4 * exp (-t / 2)) * (16 * exp (t / 2)) :=
          mul_le_mul hα2 e1 (sq_nonneg _) (by positivity)
      _ = 4 * π ^ 2 * K ^ 2 * (exp (-t / 2) * exp (t / 2)) := by ring
      _ = (2 * π * K) ^ 2 := by rw [e2]; ring
  have hαt : α * t ≤ 2 * π * K := by
    have h5 := (sq_le_sq₀ (by positivity) (by positivity)).1 hsq
    exact h5
  have := mul_pos pi_pos hκ
  linarith

namespace ITri

variable {N : Net} {lab : Z2 → Fin N.V} {vinf : Fin N.V} (T : ITri N lab vinf)

/-- A bound for every side determinant of `T`. -/
noncomputable def Kt : ℝ := 1 + ∑ s, (det2 (T.st s) (T.en s) : ℝ)

/-- The constant of the triangle lemma. -/
noncomputable def κ : ℝ := 2 * Real.log (2 * T.Kt)

/-- The smallest decoration value at a corner of face `f`. -/
noncomputable def fmin (u : Fin N.V → ℝ) (f : Fin N.faces.length) : ℝ :=
  min (u (T.vert (f, 0))) (min (u (T.vert (f, 1))) (u (T.vert (f, 2))))

theorem det_le_Kt (s : Side N.faces.length) : |(det2 (T.st s) (T.en s) : ℝ)| ≤ T.Kt := by
  have h0 : ∀ y ∈ (univ : Finset (Side N.faces.length)), (0 : ℝ) ≤ det2 (T.st y) (T.en y) :=
    fun y _ => by have := T.ccw y.1 y.2; exact_mod_cast this.le
  rw [abs_of_nonneg (h0 s (mem_univ _))]
  have := Finset.single_le_sum h0 (mem_univ s)
  unfold Kt; linarith

theorem one_le_absdet (s : Side N.faces.length) : 1 ≤ |(det2 (T.st s) (T.en s) : ℝ)| :=
  (T.one_le_det s).trans (le_abs_self _)

theorem one_le_Kt : 1 ≤ T.Kt := by
  unfold Kt
  have : 0 ≤ ∑ s, (det2 (T.st s) (T.en s) : ℝ) :=
    Finset.sum_nonneg fun y _ => by have := T.ccw y.1 y.2; exact_mod_cast this.le
  linarith

theorem κ_pos : 0 < T.κ := by
  unfold κ; have := Real.log_pos (show (1 : ℝ) < 2 * T.Kt by linarith [T.one_le_Kt]); linarith

theorem fmin_rot (u : Fin N.V → ℝ) (f : Fin N.faces.length) (i : Fin 3) :
    T.fmin u f = min (u (T.vert (f, i))) (min (u (T.vert (f, i + 1))) (u (T.vert (f, i + 2)))) := by
  unfold fmin
  fin_cases i
  · rfl
  · show _ = min (u (T.vert (f, 1))) (min (u (T.vert (f, 2))) (u (T.vert (f, 0))))
    rw [min_comm (u (T.vert (f, 2))), ← min_assoc, min_comm (u (T.vert (f, 0))), min_assoc]
  · show _ = min (u (T.vert (f, 2))) (min (u (T.vert (f, 0))) (u (T.vert (f, 1))))
    rw [← min_assoc, min_comm _ (u (T.vert (f, 1))), min_comm (u (T.vert (f, 2))), min_assoc]

theorem len_eq (u : Fin N.V → ℝ) (f : Fin N.faces.length) (i : Fin 3) :
    T.len u (f, i) = |(det2 (T.st (f, i)) (T.en (f, i)) : ℝ)| *
      exp ((u (T.vert (f, i)) + u (T.vert (f, i + 1))) / 2) := rfl

theorem vert_add3 (f : Fin N.faces.length) (i : Fin 3) : T.vert (f, i + 2 + 1) = T.vert (f, i) := by
  congr 2; fin_cases i <;> rfl

/-- **The corner bound** on a strict face. -/
theorem ang_mul_le {u : Fin N.V → ℝ} {f : Fin N.faces.length} (hS : T.Strict u f) (i : Fin 3) :
    T.ang u (f, i) * (u (T.vert (f, i)) - T.fmin u f) ≤ π * (T.κ + 2 * T.Kt) := by
  have ht := T.tri3_rot hS (i + 1)
  have e1 : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
  have e2 : i + 1 + 2 = i := by fin_cases i <;> rfl
  rw [e1, e2] at ht
  have hang : T.ang u (f, i) = angOpp (T.len u (f, i + 1)) (T.len u (f, i + 2)) (T.len u (f, i)) := by
    simp only [ang, triAng, exp_x]
  have l1 := T.len_eq u f (i + 1); rw [e1] at l1
  have l2 := T.len_eq u f (i + 2); rw [T.vert_add3] at l2
  have l0 := T.len_eq u f i
  rw [hang, T.fmin_rot u f i]
  rw [l1, l2, l0] at ht ⊢
  have := corner_le (ui := u (T.vert (f, i))) (uj := u (T.vert (f, i + 1))) (uk := u (T.vert (f, i + 2)))
    (T.one_le_absdet _) (T.det_le_Kt _) (T.one_le_absdet _) (T.det_le_Kt _) (T.one_le_absdet _) (T.det_le_Kt _)
    (by convert ht using 2)
  unfold κ
  convert this using 3 <;> ring_nf

theorem ang_sum {u : Fin N.V → ℝ} {f : Fin N.faces.length} (hS : T.Strict u f) :
    ∑ i, T.ang u (f, i) = π := by
  rw [Fin.sum_univ_three, T.ang_0, T.ang_1, T.ang_2]
  have := triAng_sum hS; linarith

theorem ang_nonneg (u : Fin N.V → ℝ) (c : Side N.faces.length) : 0 ≤ T.ang u c := arccos_nonneg _

/-- **The face bound**: `Σ α_i u_i ≤ π min u + 3π (κ + 2 Kt)` on a strict face. -/
theorem face_sum_le {u : Fin N.V → ℝ} {f : Fin N.faces.length} (hS : T.Strict u f) :
    ∑ i, T.ang u (f, i) * u (T.vert (f, i)) ≤ π * T.fmin u f + 3 * π * (T.κ + 2 * T.Kt) := by
  have e : ∑ i, T.ang u (f, i) * u (T.vert (f, i)) =
      ∑ i, T.ang u (f, i) * (u (T.vert (f, i)) - T.fmin u f) + (∑ i, T.ang u (f, i)) * T.fmin u f := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, T.ang_sum hS]
  have := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 3))) => T.ang_mul_le hS i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this; linarith

/-- **The pair bound**: the smaller end of a side is within `κ` of the face minimum. -/
theorem pair_le {u : Fin N.V → ℝ} {f : Fin N.faces.length} (hS : T.Strict u f) (i : Fin 3) :
    min (u (T.vert (f, i))) (u (T.vert (f, i + 1))) ≤ T.fmin u f + T.κ := by
  have ht := (T.tri3_rot hS i).2.2.2.1
  have l1 := T.len_eq u f (i + 1)
  have e1 : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
  rw [e1] at l1
  have l2 := T.len_eq u f (i + 2); rw [T.vert_add3] at l2
  rw [T.len_eq, l1, l2] at ht
  have h := tri_min_lt (T.one_le_absdet _) (T.det_le_Kt _) (T.det_le_Kt _) (by linarith [T.one_le_Kt]) ht
  have hκ := T.κ_pos
  rw [T.fmin_rot u f i, ← min_assoc]
  unfold κ
  rcases le_total (min (u (T.vert (f, i))) (u (T.vert (f, i + 1)))) (u (T.vert (f, i + 2))) with h' | h'
  · rw [min_eq_left h']; unfold κ at hκ; linarith
  · rw [min_eq_right h']; linarith

theorem ell_nonneg (s : Side N.faces.length) : 0 ≤ T.ell s := Real.log_nonneg (T.one_le_absdet s)

/-- **Spoke vertices**: a spoke of length `1` gives `u v = −2 ell ≤ 0`. -/
theorem spoke_u {u : Fin N.V → ℝ} (hu0 : u vinf = 0) (hA : T.Adm u 1) {s : Side N.faces.length}
    (hs : T.IsSpoke s) : u (T.vert s) = -2 * T.ell s := by
  have h1 : T.x u s = 0 := by unfold x; rw [hA.2 s hs, Real.log_one]
  have := T.x_eq' u s
  rw [hs.2, hu0, h1] at this; linarith

theorem spoke_u_nonpos {u : Fin N.V → ℝ} (hu0 : u vinf = 0) (hA : T.Adm u 1) {s : Side N.faces.length}
    (hs : T.IsSpoke s) : u (T.vert s) ≤ 0 := by
  rw [T.spoke_u hu0 hA hs]; linarith [T.ell_nonneg s]

/-- **The chain base**: an off face next to a non-off face has a corner with `u ≤ 0`. -/
theorem fmin_le_zero (hF : FareyLabelling N lab) {u : Fin N.V → ℝ} (hu0 : u vinf = 0) (hA : T.Adm u 1)
    {f g : Fin N.faces.length} {i j : Fin 3} (hop : T.opp (f, i) = (g, j)) (hf : T.IsOff f) (hg : ¬ T.IsOff g) :
    T.fmin u f ≤ 0 := by
  have a1 : T.vert (g, j) = T.vert (f, i + 1) := by rw [← hop]; exact T.vert_opp (f, i)
  have a2 : T.vert (g, j + 1) = T.vert (f, i) := by
    have := T.vert_opp_next hF (f, i); rw [hop] at this; exact this
  obtain ⟨k, hk⟩ : ∃ k, T.vert (g, k) = vinf := by simpa [IsOff] using hg
  rcases fin3_cases3 j k with rfl | rfl | rfl
  · exact absurd (a1 ▸ hk) (hf _)
  · exact absurd (a2 ▸ hk) (hf _)
  · have hs : T.IsSpoke (g, j + 1) := ⟨by rw [a2]; exact hf i, by
      show T.vert (g, j + 1 + 1) = vinf; rw [show j + 1 + 1 = j + 2 by fin_cases j <;> rfl]; exact hk⟩
    have := T.spoke_u_nonpos hu0 hA hs
    rw [a2] at this
    rw [T.fmin_rot u f i]; exact (min_le_left _ _).trans this

/-- **The chain step**: across a side, the next face's minimum is at most `κ` above. -/
theorem fmin_le_step (hF : FareyLabelling N lab) {u : Fin N.V → ℝ} {f g : Fin N.faces.length} {i j : Fin 3}
    (hS : T.Strict u f) (hop : T.opp (f, i) = (g, j)) : T.fmin u g ≤ T.fmin u f + T.κ := by
  have a1 : T.vert (g, j) = T.vert (f, i + 1) := by rw [← hop]; exact T.vert_opp (f, i)
  have a2 : T.vert (g, j + 1) = T.vert (f, i) := by
    have := T.vert_opp_next hF (f, i); rw [hop] at this; exact this
  have h1 : T.fmin u g ≤ min (u (T.vert (g, j))) (u (T.vert (g, j + 1))) := by
    rw [T.fmin_rot u g j]; exact min_le_min le_rfl (min_le_left _ _)
  rw [a1, a2, min_comm] at h1
  exact h1.trans (T.pair_le hS i)

/-- **The chain**: every off face has a minimum at most `κ n`, with `n` independent of `u`. -/
theorem exists_chain (hF : FareyLabelling N lab) (hdeg : 0 < N.deg vinf) (f : Fin N.faces.length)
    (hf : T.IsOff f) : ∃ n : ℕ, ∀ u : Fin N.V → ℝ, u vinf = 0 → T.Adm u 1 → T.fmin u f ≤ T.κ * n := by
  obtain ⟨c, hc⟩ : ∃ c : Side N.faces.length, T.vert c = vinf := by
    by_contra h
    push Not at h
    have h0 := T.cusp vinf
    rw [Finset.filter_false_of_mem (p := fun c : Side N.faces.length => lab (T.lift c.1 c.2) = vinf)
      (fun c _ => h c), Finset.sum_empty] at h0
    have : (0 : ℚ) < N.deg vinf := by exact_mod_cast hdeg
    linarith
  have hg₀ : ¬ T.IsOff c.1 := fun h => h c.2 hc
  refine Relation.ReflTransGen.head_induction_on (T.conn f c.1)
    (motive := fun a _ => T.IsOff a → ∃ n : ℕ, ∀ u : Fin N.V → ℝ, u vinf = 0 → T.Adm u 1 → T.fmin u a ≤ T.κ * n)
    (fun h => absurd h hg₀) ?_ hf
  intro a b hab _ ih ha
  obtain ⟨i, j, hop⟩ := hab
  by_cases hb : T.IsOff b
  · obtain ⟨n, hn⟩ := ih hb
    refine ⟨n + 1, fun u hu0 hA => ?_⟩
    have hop' : T.opp (b, j) = (a, i) := by rw [← hop, T.opp_opp]
    have h1 := T.fmin_le_step hF (hA.1 b hb) hop'
    have h2 := hn u hu0 hA
    push_cast; linarith
  · exact ⟨0, fun u hu0 hA => by simpa using T.fmin_le_zero hF hu0 hA hop ha hb⟩

/-- **Regrouping**: the total off angles weighted by `u`, as a sum over off faces. -/
theorem sum_Θ (u : Fin N.V → ℝ) :
    ∑ v ∈ univ.filter (· ≠ vinf), T.Θ u v * u v =
      ∑ f ∈ univ.filter T.IsOff, ∑ i, T.ang u (f, i) * u (T.vert (f, i)) := by
  have hprod : ∑ f ∈ univ.filter T.IsOff, ∑ i, T.ang u (f, i) * u (T.vert (f, i)) =
      ∑ c ∈ univ.filter (fun c : Side N.faces.length => T.IsOff c.1), T.ang u c * u (T.vert c) := by
    rw [← Finset.sum_product']
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext c; simp
  rw [hprod, ← Finset.sum_fiberwise_of_maps_to (g := T.vert) (t := univ.filter (· ≠ vinf))]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.filter_filter]
    have : ∀ c ∈ univ.filter (fun c : Side N.faces.length => T.IsOff c.1 ∧ T.vert c = v),
        T.ang u c * u (T.vert c) = T.ang u c * u v := by
      intro c hc; rw [(mem_filter.1 hc).2.2]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    rfl
  · intro c hc; simp only [mem_filter, mem_univ, true_and] at hc ⊢; exact hc c.2

theorem faceL_ge {C : ℝ} (hC : ∀ a ∈ Set.Icc 0 π, |lob a| ≤ C) (u : Fin N.V → ℝ) (f : Fin N.faces.length) :
    -(6 * C) ≤ T.faceL u f := by
  unfold faceL
  have hA : ∀ x₁ x₂ x₃ : ℝ, triAng x₁ x₂ x₃ ∈ Set.Icc 0 π := fun _ _ _ => ⟨arccos_nonneg _, arccos_le_pi _⟩
  have hl : ∀ x₁ x₂ x₃ : ℝ, -C ≤ lob (triAng x₁ x₂ x₃) := fun x₁ x₂ x₃ => (abs_le.1 (hC _ (hA x₁ x₂ x₃))).1
  have hp : ∀ x₁ x₂ x₃ : ℝ, ∀ s, 0 ≤ triAng x₁ x₂ x₃ * T.ell s := fun x₁ x₂ x₃ s =>
    mul_nonneg (hA x₁ x₂ x₃).1 (T.ell_nonneg s)
  have := hp (T.x u (f, 0)) (T.x u (f, 1)) (T.x u (f, 2)) (f, 0)
  have := hp (T.x u (f, 1)) (T.x u (f, 2)) (T.x u (f, 0)) (f, 1)
  have := hp (T.x u (f, 2)) (T.x u (f, 0)) (T.x u (f, 1)) (f, 2)
  have := hl (T.x u (f, 0)) (T.x u (f, 1)) (T.x u (f, 2))
  have := hl (T.x u (f, 1)) (T.x u (f, 2)) (T.x u (f, 0))
  have := hl (T.x u (f, 2)) (T.x u (f, 0)) (T.x u (f, 1))
  linarith

/-- **Coercivity** (C8): for fixed `T`, `E(u) ≥ 2π Σ_{v ≠ vinf} u v − C` on the normalized admissible set. -/
theorem coercive (hF : FareyLabelling N lab) (hdeg : 0 < N.deg vinf) :
    ∃ C : ℝ, ∀ u : Fin N.V → ℝ, u vinf = 0 → T.Adm u 1 →
      2 * π * ∑ v ∈ univ.filter (· ≠ vinf), u v - C ≤ T.energy u := by
  classical
  obtain ⟨Cl, -, hCl⟩ := lob_bound
  have hch := T.exists_chain hF hdeg
  let nf : Fin N.faces.length → ℕ := fun f => if h : T.IsOff f then Classical.choose (hch f h) else 0
  have hnf : ∀ f, T.IsOff f → ∀ u : Fin N.V → ℝ, u vinf = 0 → T.Adm u 1 → T.fmin u f ≤ T.κ * nf f := by
    intro f hf u hu0 hA
    simp only [nf, dif_pos hf]
    exact Classical.choose_spec (hch f hf) u hu0 hA
  refine ⟨6 * Cl * #(univ.filter T.IsOff) + π * ∑ s ∈ univ.filter T.IsOffSide, T.ell s +
    ∑ f ∈ univ.filter T.IsOff, (π * (T.κ * nf f) + 3 * π * (T.κ + 2 * T.Kt)), fun u hu0 hA => ?_⟩
  rw [T.energy_eq hF hA.1]
  have h1 : -(6 * Cl) * #(univ.filter T.IsOff) ≤ ∑ f ∈ univ.filter T.IsOff, T.faceL u f := by
    have := Finset.sum_le_sum fun f (_ : f ∈ univ.filter T.IsOff) => T.faceL_ge hCl u f
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using this
  have h2 : 2 * π * ∑ v ∈ univ.filter (· ≠ vinf), u v - ∑ v ∈ univ.filter (· ≠ vinf), T.Θ u v * u v ≤
      ∑ v ∈ univ.filter (· ≠ vinf), T.coef u v * u v := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    have hv' : v ≠ vinf := (mem_filter.1 hv).2
    rw [T.coef_eq_spoke hF u hv']
    have hk : (T.nSpoke v : ℝ) * u v ≤ 0 := by
      rcases Nat.eq_zero_or_pos (T.nSpoke v) with h0 | h0
      · rw [h0]; simp
      · obtain ⟨s, hs⟩ := Finset.card_pos.1 h0
        simp only [mem_filter, mem_univ, true_and] at hs
        have := T.spoke_u_nonpos hu0 hA hs.1
        rw [hs.2] at this
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) this
    have := mul_nonpos_of_nonneg_of_nonpos pi_pos.le hk
    linarith
  have h3 : ∑ v ∈ univ.filter (· ≠ vinf), T.Θ u v * u v ≤
      ∑ f ∈ univ.filter T.IsOff, (π * (T.κ * nf f) + 3 * π * (T.κ + 2 * T.Kt)) := by
    rw [T.sum_Θ]
    refine Finset.sum_le_sum fun f hf => ?_
    have hf' := (mem_filter.1 hf).2
    have := T.face_sum_le (hA.1 f hf')
    have := hnf f hf' u hu0 hA
    have := pi_pos
    nlinarith
  linarith

end ITri

end IdealPrime.Core
