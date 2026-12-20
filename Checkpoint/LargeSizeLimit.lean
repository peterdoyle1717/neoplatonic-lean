import Checkpoint.LargeSizeSphere

namespace Checkpoint.LargeSize
open Filter

theorem coshPair_smul (s : ℝ) (x y : Fin 4 → ℝ) :
    coshPair (s • x) (s • y) = s^2*coshPair x y := by
  simp only [coshPair,mink_smul_left,mink_smul_right]
  ring

theorem decorated_scale_sq (L : ℝ) :
    (Real.sqrt 2*Real.exp (-L/2))^2 = 2*Real.exp (-L) := by
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [← Real.exp_nat_mul]
  congr 2
  ring

theorem normalized_denominator (L : ℝ) :
    2*Real.exp (-L)*(Real.cosh L-1) = (1-Real.exp (-L))^2 := by
  rw [Real.cosh_eq]
  have he : Real.exp (-L)*Real.exp L = 1 := by rw [← Real.exp_add]; simp
  nlinarith only [he]

theorem normalized_pairing_identity (L : ℝ) (x y : Fin 4 → ℝ) (hL : 0 < L) :
    (coshPair x y-1)/(Real.cosh L-1) =
      (coshPair ((Real.sqrt 2*Real.exp (-L/2)) • x)
        ((Real.sqrt 2*Real.exp (-L/2)) • y)-2*Real.exp (-L))/(1-Real.exp (-L))^2 := by
  rw [coshPair_smul,decorated_scale_sq]
  have hc : Real.cosh L-1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.one_lt_cosh.mpr (ne_of_gt hL)))
  have he : Real.exp (-L) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hd := normalized_denominator L
  have hdne : (1-Real.exp (-L))^2 ≠ 0 := by rw [← hd]; exact mul_ne_zero (mul_ne_zero (by norm_num) he) hc
  rw [← hd]
  field_simp [hc,he]

theorem coshPair_tendsto {ι : Type*} {f : Filter ι} {x y : ι → Fin 4 → ℝ}
    {X Y : Fin 4 → ℝ} (hx : Tendsto x f (nhds X)) (hy : Tendsto y f (nhds Y)) :
    Tendsto (fun n => coshPair (x n) (y n)) f (nhds (coshPair X Y)) := by
  have hcont : Continuous (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => coshPair p.1 p.2) := by
    unfold coshPair FixedSep.mink
    fun_prop
  exact hcont.continuousAt.tendsto.comp (hx.prodMk_nhds hy)

theorem normalized_pairing_tendsto (L : ℕ → ℝ) (x y : ℕ → Fin 4 → ℝ)
    (X Y : Fin 4 → ℝ) (hL : Tendsto L atTop atTop)
    (hx : Tendsto (fun n => (Real.sqrt 2*Real.exp (-L n/2)) • x n) atTop (nhds X))
    (hy : Tendsto (fun n => (Real.sqrt 2*Real.exp (-L n/2)) • y n) atTop (nhds Y)) :
    Tendsto (fun n => (coshPair (x n) (y n)-1)/(Real.cosh (L n)-1))
      atTop (nhds (coshPair X Y)) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp hL
  have hp := coshPair_tendsto hx hy
  have h := (hp.sub ((tendsto_const_nhds (x := (2:ℝ))).mul he)).div
    ((tendsto_const_nhds.sub he).pow 2) (by norm_num : (1-(0:ℝ))^2 ≠ 0)
  have h' : Tendsto (fun n =>
      (coshPair ((Real.sqrt 2*Real.exp (-L n/2)) • x n)
        ((Real.sqrt 2*Real.exp (-L n/2)) • y n)-2*Real.exp (-L n))/(1-Real.exp (-L n))^2)
      atTop (nhds (coshPair X Y)) := by simpa using h
  apply h'.congr'
  filter_upwards [(tendsto_atTop.1 hL) 1] with n hn
  exact (normalized_pairing_identity (L n) (x n) (y n) (by linarith)).symm

theorem three_pairings_eventually {ι : Type*} {f : Filter ι}
    (a b c : ι → ℝ) (A B C : ℝ)
    (ha : Tendsto a f (nhds A)) (hb : Tendsto b f (nhds B)) (hc : Tendsto c f (nhds C))
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) :
    ∀ᶠ n in f, 2 < a n+b n+c n := by
  exact (tendsto_order.1 ((ha.add hb).add hc)).1 2 (by linarith)

/-- The normalized threshold in the desk's face-sphere criterion. -/
theorem normalized_face_sphere_test (a b c x : Fin 4 → ℝ) (C : ℝ)
    (ha : FixedSep.mink a a = -1) (hC : 1 < C)
    (hab : coshPair a b = C) (hac : coshPair a c = C) :
    coshPair a (faceCenter a b c C) < coshPair x (faceCenter a b c C) ↔
      2 < (coshPair x a-1)/(C-1)+(coshPair x b-1)/(C-1)+(coshPair x c-1)/(C-1) := by
  rw [face_sphere_test a b c x C ha hC hab hac,← add_div,← add_div,
    lt_div_iff₀ (sub_pos.mpr hC)]

theorem face_sphere_eventually {ι : Type*} {f : Filter ι}
    (a b c x : ι → Fin 4 → ℝ) (C : ι → ℝ) (A B D : ℝ)
    (ha : Tendsto (fun n => (coshPair (x n) (a n)-1)/(C n-1)) f (nhds A))
    (hb : Tendsto (fun n => (coshPair (x n) (b n)-1)/(C n-1)) f (nhds B))
    (hc : Tendsto (fun n => (coshPair (x n) (c n)-1)/(C n-1)) f (nhds D))
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hD : 1 ≤ D)
    (hgeom : ∀ᶠ n in f, FutureUnitTimelike (a n) ∧ FutureUnitTimelike (b n) ∧
      FutureUnitTimelike (c n) ∧ FutureUnitTimelike (x n) ∧ 1 < C n ∧
      coshPair (a n) (b n) = C n ∧ coshPair (a n) (c n) = C n ∧ coshPair (b n) (c n) = C n) :
    ∀ᶠ n in f, coshPair (a n) (faceCenter (a n) (b n) (c n) (C n)) <
      coshPair (x n) (faceCenter (a n) (b n) (c n) (C n)) := by
  filter_upwards [three_pairings_eventually _ _ _ A B D ha hb hc hA hB hD,hgeom] with n hn hg
  exact (normalized_face_sphere_test _ _ _ _ _ hg.1.1 hg.2.2.2.2.1
    hg.2.2.2.2.2.1 hg.2.2.2.2.2.2.1).2 hn


/-- Decorated convergence and limiting separation give strict face exclusion. -/
theorem decorated_face_sphere_eventually
    (L : ℕ → ℝ) (a b c x : ℕ → Fin 4 → ℝ) (A B C X : Fin 4 → ℝ)
    (hL : Tendsto L atTop atTop)
    (ha : Tendsto (fun n => (Real.sqrt 2*Real.exp (-L n/2)) • a n) atTop (nhds A))
    (hb : Tendsto (fun n => (Real.sqrt 2*Real.exp (-L n/2)) • b n) atTop (nhds B))
    (hc : Tendsto (fun n => (Real.sqrt 2*Real.exp (-L n/2)) • c n) atTop (nhds C))
    (hx : Tendsto (fun n => (Real.sqrt 2*Real.exp (-L n/2)) • x n) atTop (nhds X))
    (hA : 1 ≤ coshPair X A) (hB : 1 ≤ coshPair X B) (hC : 1 ≤ coshPair X C)
    (hgeom : ∀ᶠ n in atTop, FutureUnitTimelike (a n) ∧ FutureUnitTimelike (b n) ∧
      FutureUnitTimelike (c n) ∧ FutureUnitTimelike (x n) ∧ 1 < Real.cosh (L n) ∧
      coshPair (a n) (b n) = Real.cosh (L n) ∧
      coshPair (a n) (c n) = Real.cosh (L n) ∧ coshPair (b n) (c n) = Real.cosh (L n)) :
    ∀ᶠ n in atTop, coshPair (a n) (faceCenter (a n) (b n) (c n) (Real.cosh (L n))) <
      coshPair (x n) (faceCenter (a n) (b n) (c n) (Real.cosh (L n))) := by
  exact face_sphere_eventually a b c x (fun n => Real.cosh (L n)) _ _ _
    (normalized_pairing_tendsto L x a X A hL hx ha)
    (normalized_pairing_tendsto L x b X B hL hx hb)
    (normalized_pairing_tendsto L x c X C hL hx hc) hA hB hC hgeom

end Checkpoint.LargeSize
