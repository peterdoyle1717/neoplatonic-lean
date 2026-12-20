import FixedSep.Lift
import IdealPrime.AsmEmpty

/-!
# The assembly, packet A6: the witness

Spec `notes/g1-specs/2026-11-06-idealprime-assembly.md`, §1 (`vec`) and A6 (G1 16:41, fix 7: coefficients and signs).
From `R : Realizable N` and A5's development `z`: `vec vinf = e^{−u vinf} • hubVec`, `vec v = liftVec (e^{−u v}/√2) (z v)`
(F's lift, rescaled by the decoration). Then `−mink` along an edge of `T` is `e^{−u a − u b} |z a − z b|²`, or
`e^{−u a − u b}` at `vinf`, which `elen = |det2| e^{(u a + u b)/2}` (and `unitInf`) turn into `det2²`; and the faces
of `T` support (`PolyhedronFaces`): `det4` is a positive multiple of `powDet` (A5) on a disk face and a vertex off it,
of `orient` (positive) on a disk face and `vinf`, and of `−orient (z pₖ) (z pₖ₊₁) (z x)` (A4's last clause) on a hub
face.

* `mink_hubW_lift`, `det4_lifts_hubW`, `det4_hubW_first/second/third`: F's identities with the hub vector scaled;
* `Realizable.vec`, `Realizable.lambda_edge`, `Realizable.rivinData`;
* `realizableAssembly : RealizableAssembly`.
-/

set_option autoImplicit false

namespace IdealPrime.AsmWit

open FixedSep FixedSep.Lift FixedSep.ConvexTurn FixedSep.EmptyCircle
open Complex

/-! ## Identities with the hub vector scaled by `e` -/

theorem mink_hubW_self (e : ℝ) : mink (fun i => e * hubVec i) (fun i => e * hubVec i) = 0 := by
  simp only [mink, hubVec, Matrix.cons_val]
  ring

theorem mink_hubW_lift (e c : ℝ) (w : ℂ) : mink (fun i => e * hubVec i) (liftVec c w) = -(2 * hubC * c * e) := by
  simp only [mink, hubVec, liftVec, Matrix.cons_val]
  ring

theorem mink_lift_hubW (e c : ℝ) (w : ℂ) : mink (liftVec c w) (fun i => e * hubVec i) = -(2 * hubC * c * e) := by
  simp only [mink, hubVec, liftVec, Matrix.cons_val]
  ring

theorem det4_lifts_hubW (e ca cb cc : ℝ) (a b c : ℂ) :
    det4 (liftVec ca a) (liftVec cb b) (liftVec cc c) (fun i => e * hubVec i) =
      e * (8 * hubC * ca * cb * cc * orient a b c) := by
  rw [Tests.det4_eq]
  simp only [liftVec, hubVec, Matrix.cons_val, orient, normSq_apply, sub_re, sub_im]
  ring

theorem det4_hubW_first (e cp cp' cx : ℝ) (p p' x : ℂ) :
    det4 (fun i => e * hubVec i) (liftVec cp p) (liftVec cp' p') (liftVec cx x) =
      e * -(8 * hubC * cp * cp' * cx * orient p p' x) := by
  rw [Tests.det4_eq]
  simp only [liftVec, hubVec, Matrix.cons_val, orient, normSq_apply, sub_re, sub_im]
  ring

theorem det4_hubW_second (e cp cp' cx : ℝ) (p p' x : ℂ) :
    det4 (liftVec cp' p') (fun i => e * hubVec i) (liftVec cp p) (liftVec cx x) =
      e * -(8 * hubC * cp * cp' * cx * orient p p' x) := by
  rw [Tests.det4_eq]
  simp only [liftVec, hubVec, Matrix.cons_val, orient, normSq_apply, sub_re, sub_im]
  ring

theorem det4_hubW_third (e cp cp' cx : ℝ) (p p' x : ℂ) :
    det4 (liftVec cp p) (liftVec cp' p') (fun i => e * hubVec i) (liftVec cx x) =
      e * -(8 * hubC * cp * cp' * cx * orient p p' x) := by
  rw [Tests.det4_eq]
  simp only [liftVec, hubVec, Matrix.cons_val, orient, normSq_apply, sub_re, sub_im]
  ring

/-- `e^{−a} e^{−b} (|d| e^{(a + b)/2})² = d²`. -/
theorem exp_lambda (a b d : ℝ) :
    Real.exp (-a) * Real.exp (-b) * (|d| * Real.exp ((a + b) / 2)) ^ 2 = d ^ 2 := by
  have e : Real.exp ((a + b) / 2) ^ 2 = Real.exp a * Real.exp b := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [mul_pow, sq_abs, e, Real.exp_neg, Real.exp_neg]
  field_simp

theorem two_weights (a b : ℝ) : 2 * (Real.exp (-a) / √2) * (Real.exp (-b) / √2) = Real.exp (-a) * Real.exp (-b) := by
  have h := sqrt_two_mul_self
  have h0 : √2 ≠ 0 := by positivity
  field_simp
  linarith

theorem two_hub_weight (a b : ℝ) : 2 * hubC * (Real.exp (-b) / √2) * Real.exp (-a) = Real.exp (-a) * Real.exp (-b) := by
  have h := sqrt_two_mul_self
  have h0 : √2 ≠ 0 := by positivity
  simp only [hubC]
  field_simp
  linarith

end IdealPrime.AsmWit

namespace IdealPrime.Realizable

open FixedSep FixedSep.Lift FixedSep.ConvexTurn FixedSep.EmptyCircle FixedSep.Develop FixedSep.Embed AsmDev AsmEmb AsmEmpty AsmWit
open Complex
open scoped Real

variable {N : Net} (R : Realizable N)

/-- The witness's vectors (spec §1): F's lift rescaled by the decoration, `vinf` at `∞`. -/
noncomputable def vec (z : Fin N.V → ℂ) (v : Fin N.V) : Fin 4 → ℝ :=
  if v = R.vinf then fun i => Real.exp (-R.u v) * hubVec i else liftVec (Real.exp (-R.u v) / √2) (z v)

/-- The edge `fv t j → fv t (j + 1)` of `T` has length `elen` in the development. -/
theorem edge_norm {z : Fin N.V → ℂ}
    (hlen : ∀ t ∈ R.T, OffInf R.vinf t → ∀ j : Fin 3,
      ‖z (R.M.faceVertex t (j + 1)) - z (R.M.faceVertex t j)‖ = R.len (R.M.faceVertex t j) (R.M.faceVertex t (j + 1)))
    {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T) (j : Fin 3) (ha : R.M.faceVertex t j ≠ R.vinf)
    (hb : R.M.faceVertex t (j + 1) ≠ R.vinf) :
    ‖z (R.M.faceVertex t (j + 1)) - z (R.M.faceVertex t j)‖ = elen R.u R.lift t j.val := by
  rw [← R.len_face ht j]
  by_cases hoff : OffInf R.vinf t
  · exact hlen t ht hoff j
  have hc : R.M.faceVertex t (j + 2) = R.vinf := by
    by_contra hc
    apply hoff
    obtain ⟨a, b, c⟩ := t
    fin_cases j
    · exact ⟨ha, hb, hc⟩
    · exact ⟨hc, ha, hb⟩
    · exact ⟨hb, hc, ha⟩
  obtain ⟨k, -, hk1, hk2⟩ := hub_opposite R.closed (R.linkCycleM R.vinf) ht hc
  rw [fin3_add_two_add_one] at hk1
  rw [fin3_add_two_add_two] at hk2
  have h3 := three_le_deg (N := R.M) R.closed R.connectedM R.linkCycleM R.vinf
  have hDF := DF_rev_arc R.closed (R.linkCycleM R.vinf) h3 k
  rw [hk1, hk2] at hDF
  obtain ⟨f', hf', hno', hm⟩ := hDF
  obtain ⟨i, hi1, hi2⟩ := exists_corner_of_mem_fedges hm
  have e := hlen f' hf' (R.offInf_of_not hno') i
  rw [hi1, hi2] at e
  rw [norm_sub_rev, e, R.len_symm (mem_dedges_of_DF ⟨f', hf', hno', hm⟩)]

/-- `lambda` at a corner: `−mink` along the edge `fv t j → fv t (j + 1)` is `det2²`. -/
theorem lambda_edge {z : Fin N.V → ℂ}
    (hlen : ∀ t ∈ R.T, OffInf R.vinf t → ∀ j : Fin 3,
      ‖z (R.M.faceVertex t (j + 1)) - z (R.M.faceVertex t j)‖ = R.len (R.M.faceVertex t j) (R.M.faceVertex t (j + 1)))
    {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T) (j : Fin 3) :
    -mink (R.vec z (R.M.faceVertex t j)) (R.vec z (R.M.faceVertex t (j + 1))) =
      ((det2 (rot3^[j.val] (R.lift t)).1 (rot3^[j.val] (R.lift t)).2.1 : ℤ) : ℝ) ^ 2 := by
  have hel : elen R.u R.lift t j.val =
      |((det2 (rot3^[j.val] (R.lift t)).1 (rot3^[j.val] (R.lift t)).2.1 : ℤ) : ℝ)| *
        Real.exp ((R.u (R.M.faceVertex t j) + R.u (R.M.faceVertex t (j + 1))) / 2) := by
    unfold elen
    rw [R.rot3_iter_eq t j]
  have hL := exp_lambda (R.u (R.M.faceVertex t j)) (R.u (R.M.faceVertex t (j + 1)))
    ((det2 (rot3^[j.val] (R.lift t)).1 (rot3^[j.val] (R.lift t)).2.1 : ℤ) : ℝ)
  rw [← hel] at hL
  have hL1 : ∀ v, (R.M.faceVertex t j = v ∨ R.M.faceVertex t (j + 1) = v) → v = R.vinf →
      elen R.u R.lift t j.val = 1 := by
    rintro v h rfl
    exact R.unitInf t ht j.val (by rw [R.rot3_iter_eq t j]; exact h)
  by_cases ha : R.M.faceVertex t j = R.vinf
  · obtain ⟨k, -, hk1, -⟩ := hub_opposite R.closed (R.linkCycleM R.vinf) ht ha
    have hb : R.M.faceVertex t (j + 1) ≠ R.vinf := hk1 ▸ ((lv_ne R.closed (R.linkCycleM R.vinf) k).1).symm
    rw [hL1 _ (Or.inl rfl) ha, one_pow, mul_one] at hL
    simp only [vec, if_pos ha, if_neg hb]
    rw [mink_hubW_lift, ← hL, ha, two_hub_weight]
    ring
  by_cases hb : R.M.faceVertex t (j + 1) = R.vinf
  · rw [hL1 _ (Or.inr rfl) hb, one_pow, mul_one] at hL
    simp only [vec, if_neg ha, if_pos hb]
    rw [mink_lift_hubW, ← hL, hb, mul_comm (Real.exp (-R.u _)) (Real.exp (-R.u R.vinf)), ← two_hub_weight]
    ring
  · simp only [vec, if_neg ha, if_neg hb]
    rw [mink_lift_lift, ← hL, ← R.edge_norm hlen ht j ha hb, normSq_eq_norm_sq, norm_sub_rev, ← two_weights]
    ring

theorem weight_pos' (v : Fin N.V) : 0 < Real.exp (-R.u v) / √2 := by positivity

/-- **A6, the witness**: realizable coordinates give Rivin's data, a convex ideal polyhedron (`PolyhedronFaces`). -/
theorem rivinData (R : Realizable N) : RivinData N := by
  obtain ⟨z, hD, hlen, -, -, hinj, -, hcl, hemp⟩ := R.exists_empty
  have hc := hubC_pos
  have hw := R.weight_pos'
  have he : ∀ v, 0 < Real.exp (-R.u v) := fun v => Real.exp_pos _
  have hL := R.linkCycleM R.vinf
  -- a hub face `(vinf, lv k, lv (k + 1))` and a vertex `x ≠ vinf`
  have hsign : ∀ (e cp cp' cx : ℝ) (p p' x : ℂ), 0 < e → 0 < cp → 0 < cp' → 0 < cx → 0 ≤ orient p' p x →
      0 ≤ e * -(8 * hubC * cp * cp' * cx * orient p p' x) := by
    intro e cp cp' cx p p' x h0 h1 h2 h3 h4
    rw [orient_swap] at h4
    have : 0 ≤ 8 * hubC * cp * cp' * cx * -orient p p' x := mul_nonneg (by positivity) h4
    exact mul_nonneg h0.le (by linarith)
  refine ⟨⟨R.lab, R.farey, R.vec z, fun v => ?_, fun v => ?_, fun a b hab => ?_, R.T, R.closed, R.sphere, R.lift,
    R.isLift, fun t ht i => ?_, R.glue, R.cusp, Or.inl ⟨?_, ?_⟩⟩⟩
  · unfold vec
    split_ifs
    · exact mink_hubW_self _
    · exact mink_lift_self _ _
  · unfold vec
    split_ifs
    · simpa [hubVec] using mul_pos (he v) hc
    · simp only [liftVec, Matrix.cons_val]
      have := normSq_nonneg (z v)
      have := hw v
      positivity
  · by_cases ha : a = R.vinf
    · have hb : b ≠ R.vinf := fun hb => hab (ha.trans hb.symm)
      simp only [vec, if_pos ha, if_neg hb]
      rw [mink_hubW_lift]
      have := mul_pos (mul_pos (mul_pos two_pos hc) (hw b)) (he a)
      linarith
    · by_cases hb : b = R.vinf
      · simp only [vec, if_neg ha, if_pos hb]
        rw [mink_lift_hubW]
        have := mul_pos (mul_pos (mul_pos two_pos hc) (hw a)) (he b)
        linarith
      · simp only [vec, if_neg ha, if_neg hb]
        rw [mink_lift_lift]
        have := normSq_pos.2 (sub_ne_zero.2 fun h => hab (hinj a b ha hb h))
        have := mul_pos (mul_pos (mul_pos two_pos (hw a)) (hw b)) this
        linarith
  · have hj : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have := R.lambda_edge hlen ht ⟨i % 3, hj⟩
    rw [rot3_iter_mod t i, rot3_iter_mod (R.lift t) i]
    rw [R.rot3_iter_eq t ⟨i % 3, hj⟩]
    exact this
  · intro t ht x hx1 hx2 hx3
    by_cases hno : ∃ a, R.M.faceVertex t a = R.vinf
    · obtain ⟨a, ha⟩ := hno
      obtain ⟨k, -, hk1, hk2⟩ := hub_opposite R.closed hL ht ha
      obtain ⟨hp1, -, hp2⟩ := lv_ne R.closed hL k
      have hstep := fun (hxv : x ≠ R.vinf) => hsign _ _ _ _ _ _ _ (he R.vinf) (hw (R.M.lv R.vinf k))
        (hw (R.M.lv R.vinf (k + 1))) (hw x) (hcl x hxv k)
      obtain ⟨a₁, a₂, a₃⟩ := t
      fin_cases a
      · change a₁ = R.vinf at ha
        change R.M.lv R.vinf k = a₂ at hk1
        change R.M.lv R.vinf (k + 1) = a₃ at hk2
        subst hk1 hk2
        have hxv : x ≠ R.vinf := ha ▸ hx1
        simp only [vec, ha, if_true, if_neg hp1.symm, if_neg hp2, if_neg hxv]
        rw [det4_hubW_first]
        exact hstep hxv
      · change a₂ = R.vinf at ha
        change R.M.lv R.vinf k = a₃ at hk1
        change R.M.lv R.vinf (k + 1) = a₁ at hk2
        subst hk1 hk2
        have hxv : x ≠ R.vinf := ha ▸ hx2
        simp only [vec, ha, if_true, if_neg hp1.symm, if_neg hp2, if_neg hxv]
        rw [det4_hubW_second]
        exact hstep hxv
      · change a₃ = R.vinf at ha
        change R.M.lv R.vinf k = a₁ at hk1
        change R.M.lv R.vinf (k + 1) = a₂ at hk2
        subst hk1 hk2
        have hxv : x ≠ R.vinf := ha ▸ hx3
        simp only [vec, ha, if_true, if_neg hp1.symm, if_neg hp2, if_neg hxv]
        rw [det4_hubW_third]
        exact hstep hxv
    · have h1 : t.1 ≠ R.vinf := fun e => hno ⟨0, e⟩
      have h2 : t.2.1 ≠ R.vinf := fun e => hno ⟨1, e⟩
      have h3 : t.2.2 ≠ R.vinf := fun e => hno ⟨2, e⟩
      have ho := orient_face_pos hD ht hno
      by_cases hxv : x = R.vinf
      · simp only [vec, if_neg h1, if_neg h2, if_neg h3, if_pos hxv]
        rw [det4_lifts_hubW]
        have := hw t.1
        have := hw t.2.1
        have := hw t.2.2
        have := he x
        positivity
      · simp only [vec, if_neg h1, if_neg h2, if_neg h3, if_neg hxv]
        rw [det4_lifts]
        have hoff : ¬∃ j, R.M.faceVertex t j = x := by
          rintro ⟨j, rfl⟩
          fin_cases j
          · exact hx1 rfl
          · exact hx2 rfl
          · exact hx3 rfl
        have := hemp t ht hno x hxv hoff
        have := hw t.1
        have := hw t.2.1
        have := hw t.2.2
        have := hw x
        positivity
  · obtain ⟨t, ht, hoff⟩ := R.disk_face_exists
    have hno : ¬∃ a, R.M.faceVertex t a = R.vinf := by
      rintro ⟨a, ha⟩
      fin_cases a
      · exact hoff.1 ha
      · exact hoff.2.1 ha
      · exact hoff.2.2 ha
    refine ⟨t, ht, R.vinf, ?_⟩
    simp only [vec, if_neg hoff.1, if_neg hoff.2.1, if_neg hoff.2.2, if_true]
    rw [det4_lifts_hubW]
    have := orient_face_pos hD ht hno
    have := hw t.1
    have := hw t.2.1
    have := hw t.2.2
    have := he R.vinf
    positivity

end IdealPrime.Realizable

namespace IdealPrime

/-- **The assembly** (Springborn, Proposition 6.3(i)): realizable coordinates give Rivin's data. -/
theorem realizableAssembly : RealizableAssembly := fun _ _ R => R.rivinData

end IdealPrime
