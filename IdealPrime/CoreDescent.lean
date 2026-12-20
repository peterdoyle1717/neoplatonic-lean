import IdealPrime.CoreEnergy
import IdealPrime.CoreFlip

/-!
# The variational core, packet C5: descent at fixed decoration

G1 spec `notes/g1-specs/2026-11-06-idealprime-core-c5.md` with its verdict. At a fixed `u`, a side between two
different off faces whose opposite angles add up to more than `π` is flipped (`offFlip`, C3's `flip`). The new faces
are strict (`offFlip_strict_new`, C2's `flip_tri3`), admissibility `Adm` (off faces strict, spokes of a given
length) is kept (`offFlip_adm`), the energy does not increase (`offFlip_energy`, C2's `quadQ_flip_le`; the off faces
and off sides change only at the quadrilateral, `offFlip_sum_faces`, `offFlip_sum_sides`) and the product
potential `prodM` drops strictly (`offFlip_prodM`, C2's `quadM_sub`). A self-glued off side is never violating
(`selfGlued_lt`). Determinants are bounded by `prodM` (`abs_det_le`), so below the starting `prodM` only finitely
many types (corner labels, determinants) occur; counting the types below `prodM` terminates the descent
(`descent`) in a locally Delaunay (`LD`) admissible triangulation.
-/

set_option linter.unusedSectionVars false

namespace IdealPrime.Core

open IdealPrime Real Finset

theorem triF_rot (a b c : ℝ) : triF a b c = triF b c a := by unfold triF; ring

theorem triIneq_rot {a b c : ℝ} (h : TriIneq a b c) : TriIneq b c a := ⟨h.2.1, h.2.2, h.1⟩

namespace ITri

variable {N : Net} {lab : Z2 → Fin N.V} {vinf : Fin N.V} (T : ITri N lab vinf)

/-- The end label of `opp s` is the start label of `s`, for every `ITri`. -/
theorem lab_opp_en' (s : Side N.faces.length) : lab (T.en (T.opp s)) = lab (T.st s) := by
  simpa only [T.opp_opp] using (T.lab_opp_st (T.opp s)).symm

/-- Paired sides have equal lengths, for every `ITri`. -/
theorem len_opp' (u : Fin N.V → ℝ) (s : Side N.faces.length) : T.len u (T.opp s) = T.len u s := by
  simp only [len]; rw [T.det2_opp, T.lab_opp_st, T.lab_opp_en', add_comm (u (lab (T.en s)))]

theorem strict_rot {u : Fin N.V → ℝ} {f : Fin N.faces.length} (h : T.Strict u f) (i : Fin 3) :
    TriIneq (T.x u (f, i)) (T.x u (f, i + 1)) (T.x u (f, i + 2)) := by
  unfold Strict at h
  fin_cases i
  · exact h
  · exact triIneq_rot h
  · exact triIneq_rot (triIneq_rot h)

theorem strict_of_rot {u : Fin N.V → ℝ} {f : Fin N.faces.length} (i : Fin 3)
    (h : TriIneq (T.x u (f, i)) (T.x u (f, i + 1)) (T.x u (f, i + 2))) : T.Strict u f := by
  unfold Strict
  fin_cases i
  · exact h
  · exact triIneq_rot (triIneq_rot h)
  · exact triIneq_rot h

theorem faceF_rot (u : Fin N.V → ℝ) (f : Fin N.faces.length) (i : Fin 3) :
    T.faceF u f = triF (T.x u (f, i)) (T.x u (f, i + 1)) (T.x u (f, i + 2)) := by
  unfold faceF
  fin_cases i
  · rfl
  · exact triF_rot _ _ _
  · exact (triF_rot _ _ _).trans (triF_rot _ _ _)

theorem ang_rot (u : Fin N.V → ℝ) (f : Fin N.faces.length) (i : Fin 3) :
    T.ang u (f, i + 2) = triAng (T.x u (f, i)) (T.x u (f, i + 1)) (T.x u (f, i + 2)) := by
  unfold ang; simp only [f3_add21, fin3_add22]

/-- **A self-glued off side is strictly Delaunay**: its face is isosceles and the two angles are its base
angles. -/
theorem selfGlued_lt {u : Fin N.V → ℝ} {s : Side N.faces.length}
    (hS : T.Strict u s.1) (h : (T.opp s).1 = s.1) :
    T.ang u (s.1, s.2 + 2) + T.ang u ((T.opp s).1, (T.opp s).2 + 2) < π := by
  obtain ⟨f, i⟩ := s
  have hs : T.opp (f, i) = (f, (T.opp (f, i)).2) := Prod.ext h rfl
  have hl : T.x u (f, (T.opp (f, i)).2) = T.x u (f, i) := by
    unfold x; rw [← hs, T.len_opp']
  have hne : (T.opp (f, i)).2 ≠ i := fun e => T.opp_ne (f, i) (by rw [hs, e])
  have hT := (triIneq_iff _ _ _).1 (T.strict_rot hS i)
  have h1 := hT.angOpp_sum
  rw [T.ang_rot]
  rcases fin3_cases3 i (T.opp (f, i)).2 with e | e | e
  · exact absurd e hne
  · rw [e] at hl hs
    rw [hs]; simp only [f3_add12]
    unfold ang triAng at *; simp only [fin3_add11, f3_add12] at *
    rw [hl] at *
    have h2 := hT.rot.rot.angOpp_pos
    linarith
  · rw [e] at hl hs
    rw [hs]; simp only [fin3_add22]
    unfold ang triAng at *; simp only [fin3_add11, f3_add12, fin3_add22, f3_add21] at *
    rw [hl] at *
    have h2 := hT.rot.angOpp_pos
    linarith

theorem len_pos (u : Fin N.V → ℝ) (y : Side N.faces.length) : 0 < T.len u y := by
  unfold len
  have := T.ccw y.1 y.2
  have : (0 : ℝ) < det2 (T.st y) (T.en y) := by exact_mod_cast this
  positivity

theorem exp_x (u : Fin N.V → ℝ) (y : Side N.faces.length) : exp (T.x u y) = T.len u y :=
  exp_log (T.len_pos u y)

theorem tri3_rot {u : Fin N.V → ℝ} {f : Fin N.faces.length} (h : T.Strict u f) (i : Fin 3) :
    Tri3 (T.len u (f, i)) (T.len u (f, i + 1)) (T.len u (f, i + 2)) := by
  have := (triIneq_iff _ _ _).1 (T.strict_rot h i); simpa only [exp_x] using this

theorem strict_of_tri3 {u : Fin N.V → ℝ} {f : Fin N.faces.length} (i : Fin 3)
    (h : Tri3 (T.len u (f, i)) (T.len u (f, i + 1)) (T.len u (f, i + 2))) : T.Strict u f :=
  T.strict_of_rot i ((triIneq_iff _ _ _).2 (by simpa only [exp_x] using h))

theorem ang_rot' (u : Fin N.V → ℝ) (f : Fin N.faces.length) (i : Fin 3) :
    T.ang u (f, i + 2) = angOpp (T.len u (f, i)) (T.len u (f, i + 1)) (T.len u (f, i + 2)) := by
  rw [ang_rot]; unfold triAng; simp only [exp_x]

theorem prod_rot (F : Fin 3 → ℝ) (i : Fin 3) : ∏ k, F k = F i * F (i + 1) * F (i + 2) := by
  rw [Fin.prod_univ_three]; fin_cases i <;> simp <;> ring

/-! ## Delaunay and admissibility -/

/-- Locally Delaunay at fixed `u`: at every side with both faces off, the angles opposite it add up to at most
`π` (self-glued sides included). -/
def LD (u : Fin N.V → ℝ) : Prop :=
  ∀ s : Side N.faces.length, T.IsOff s.1 → T.IsOff (T.opp s).1 →
    T.ang u (s.1, s.2 + 2) + T.ang u ((T.opp s).1, (T.opp s).2 + 2) ≤ π

/-- The fixed-`u` part of the admissible set: off faces strict, spokes of length `r`. -/
def Adm (u : Fin N.V → ℝ) (r : ℝ) : Prop :=
  (∀ f, T.IsOff f → T.Strict u f) ∧ ∀ s, T.IsSpoke s → T.len u s = r

/-- The product potential: the products of the three lengths, summed over all faces. -/
noncomputable def prodM (u : Fin N.V → ℝ) : ℝ := ∑ f, ∏ k, T.len u (f, k)

/-! ## The off–off flip -/

theorem hnew_of_off {s : Side N.faces.length} (hf : T.IsOff s.1) :
    ¬ (lab (T.lift s.1 (s.2 + 2)) = vinf ∧ lab (T.lift (T.opp s).1 ((T.opp s).2 + 2)) = vinf) :=
  fun h => hf (s.2 + 2) h.1

/-- C3's flip of a side whose first face is off. -/
def offFlip (s : Side N.faces.length) (hfg : (T.opp s).1 ≠ s.1) (hf : T.IsOff s.1) : ITri N lab vinf :=
  T.flip s hfg (T.hnew_of_off hf)

section offflip

variable {s : Side N.faces.length} (hfg : (T.opp s).1 ≠ s.1) (hf : T.IsOff s.1)
include hfg

theorem offFlip_lift : (T.offFlip s hfg hf).lift = T.fLift s := rfl
theorem offFlip_opp : (T.offFlip s hfg hf).opp = T.fOpp s := rfl

/-- Outer sides keep their two labels, through `ψ`. -/
theorem offFlip_vert {y : Side N.faces.length} (h3 : y ≠ ((T.opp s).1, (T.opp s).2 + 2)) (h4 : y ≠ (s.1, s.2 + 2)) :
    (T.offFlip s hfg hf).vert y = T.vert (T.fPsi s y) ∧
      (T.offFlip s hfg hf).vert (y.1, y.2 + 1) = T.vert ((T.fPsi s y).1, (T.fPsi s y).2 + 1) := by
  obtain ⟨t1, t2⟩ := T.transport hfg h3 h4
  have hM := T.fM_isDeck (s := s) y
  simp only [vert, offFlip_lift, t1, t2, hM.2 _ (T.prim _ _)]
  trivial

theorem offFlip_x {u : Fin N.V → ℝ} {y : Side N.faces.length} (h3 : y ≠ ((T.opp s).1, (T.opp s).2 + 2))
    (h4 : y ≠ (s.1, s.2 + 2)) : (T.offFlip s hfg hf).x u y = T.x u (T.fPsi s y) := by
  unfold x; rw [offFlip, T.flip_len_outer hfg _ u h3 h4]

theorem offFlip_vert_other {h : Fin N.faces.length} (h1 : h ≠ s.1) (h2 : h ≠ (T.opp s).1) (k : Fin 3) :
    (T.offFlip s hfg hf).vert (h, k) = T.vert (h, k) := by
  simp only [vert, offFlip_lift, T.fLift_other h1 h2]

theorem offFlip_len_other (u : Fin N.V → ℝ) {h : Fin N.faces.length} (h1 : h ≠ s.1) (h2 : h ≠ (T.opp s).1)
    (k : Fin 3) : (T.offFlip s hfg hf).len u (h, k) = T.len u (h, k) := by
  simp only [len, st, en, offFlip_lift, T.fLift_other h1 h2]

theorem offFlip_x_other (u : Fin N.V → ℝ) {h : Fin N.faces.length} (h1 : h ≠ s.1) (h2 : h ≠ (T.opp s).1)
    (k : Fin 3) : (T.offFlip s hfg hf).x u (h, k) = T.x u (h, k) := by
  unfold x; rw [T.offFlip_len_other hfg hf u h1 h2]

/-- The new corner labels: `D` at corner `i` of `f`, `C` at corner `j` of `g`. -/
theorem offFlip_vert_fi : (T.offFlip s hfg hf).vert s = T.vert ((T.opp s).1, (T.opp s).2 + 2) := by
  simp only [vert, offFlip_lift, T.fLift_fi hfg, T.fD_lab]

theorem offFlip_vert_f {k : Fin 3} (hk : k ≠ s.2) : (T.offFlip s hfg hf).vert (s.1, k) = T.vert (s.1, k) := by
  simp only [vert, offFlip_lift, T.fLift_f hfg hk]

theorem offFlip_vert_gj : (T.offFlip s hfg hf).vert (T.opp s) = T.vert (s.1, s.2 + 2) := by
  simp only [vert, offFlip_lift, T.fLift_gj hfg, T.fX_lab]

theorem offFlip_vert_g {k : Fin 3} (hk : k ≠ (T.opp s).2) :
    (T.offFlip s hfg hf).vert ((T.opp s).1, k) = T.vert ((T.opp s).1, k) := by
  simp only [vert, offFlip_lift, T.fLift_g hfg hk]

variable (hg : T.IsOff (T.opp s).1)
include hf hg

theorem offFlip_isOff (h : Fin N.faces.length) : (T.offFlip s hfg hf).IsOff h ↔ T.IsOff h := by
  by_cases h1 : h = s.1
  · subst h1
    refine ⟨fun _ => hf, fun _ k => ?_⟩
    by_cases hk : k = s.2
    · subst hk; rw [T.offFlip_vert_fi hfg hf]; exact hg _
    · rw [T.offFlip_vert_f hfg hf hk]; exact hf k
  by_cases h2 : h = (T.opp s).1
  · subst h2
    refine ⟨fun _ => hg, fun _ k => ?_⟩
    by_cases hk : k = (T.opp s).2
    · subst hk; rw [T.offFlip_vert_gj hfg hf]; exact hf _
    · rw [T.offFlip_vert_g hfg hf hk]; exact hg k
  simp only [IsOff, T.offFlip_vert_other hfg hf h1 h2]

omit hg in
theorem offFlip_len_fi (u : Fin N.V → ℝ) :
    (T.offFlip s hfg hf).len u s = T.len u ((T.opp s).1, (T.opp s).2 + 2) := by
  rw [offFlip, T.flip_len_outer hfg _ u (T.d1 hfg) (T.d3 hfg), T.psi_s hfg]

omit hf hg in
theorem f1_ne3 : (s.1, s.2 + 1) ≠ ((T.opp s).1, (T.opp s).2 + 2) := fun h => hfg (congrArg Prod.fst h).symm
omit hf hg in
theorem f1_ne4 : (s.1, s.2 + 1) ≠ (s.1, s.2 + 2) := fun h => fin3_add1_ne_add2 _ (congrArg Prod.snd h)
omit hf hg in
theorem g1_ne3 : ((T.opp s).1, (T.opp s).2 + 1) ≠ ((T.opp s).1, (T.opp s).2 + 2) :=
  fun h => fin3_add1_ne_add2 _ (congrArg Prod.snd h)
omit hf hg in
theorem g1_ne4 : ((T.opp s).1, (T.opp s).2 + 1) ≠ (s.1, s.2 + 2) := fun h => hfg (Prod.ext_iff.1 h).1

omit hf hg in
theorem psi_f1 : T.fPsi s (s.1, s.2 + 1) = (s.1, s.2 + 1) :=
  T.psi_other hfg (fun h => fin3_ne1 _ (Prod.ext_iff.1 h).2) (fun h => hfg (Prod.ext_iff.1 h).1.symm)
    (T.f1_ne3 hfg) (T.f1_ne4 hfg)

omit hf hg in
theorem psi_g1 : T.fPsi s ((T.opp s).1, (T.opp s).2 + 1) = ((T.opp s).1, (T.opp s).2 + 1) :=
  T.psi_other hfg (fun h => hfg (Prod.ext_iff.1 h).1) (fun h => fin3_ne1 _ (Prod.ext_iff.1 h).2)
    (T.g1_ne3 hfg) (T.g1_ne4 hfg)

omit hg in
theorem offFlip_len_f1 (u : Fin N.V → ℝ) :
    (T.offFlip s hfg hf).len u (s.1, s.2 + 1) = T.len u (s.1, s.2 + 1) := by
  rw [offFlip, T.flip_len_outer hfg _ u (T.f1_ne3 hfg) (T.f1_ne4 hfg), T.psi_f1 hfg]

omit hg in
theorem offFlip_len_gj (u : Fin N.V → ℝ) : (T.offFlip s hfg hf).len u (T.opp s) = T.len u (s.1, s.2 + 2) := by
  rw [offFlip, T.flip_len_outer hfg _ u (T.d4 hfg).symm (T.d6 hfg), T.psi_opp hfg]

omit hg in
theorem offFlip_len_g1 (u : Fin N.V → ℝ) :
    (T.offFlip s hfg hf).len u ((T.opp s).1, (T.opp s).2 + 1) = T.len u ((T.opp s).1, (T.opp s).2 + 1) := by
  rw [offFlip, T.flip_len_outer hfg _ u (T.g1_ne3 hfg) (T.g1_ne4 hfg), T.psi_g1 hfg]

omit hg in
theorem offFlip_len_g2 (u : Fin N.V → ℝ) :
    (T.offFlip s hfg hf).len u ((T.opp s).1, (T.opp s).2 + 2) = (T.offFlip s hfg hf).len u (s.1, s.2 + 2) := by
  rw [← (T.offFlip s hfg hf).len_opp' u (s.1, s.2 + 2), offFlip_opp, T.fOpp_f2 hfg]

omit hg in
theorem offFlip_ptolemy (u : Fin N.V → ℝ) :
    T.len u s * (T.offFlip s hfg hf).len u (s.1, s.2 + 2) =
      T.len u (s.1, s.2 + 1) * T.len u ((T.opp s).1, (T.opp s).2 + 1) +
      T.len u (s.1, s.2 + 2) * T.len u ((T.opp s).1, (T.opp s).2 + 2) :=
  T.flip_len_diag hfg _ u

omit hf hg in
/-- The two old faces as C2's triangles `(p, q, e)`, `(r, s', e)`, and the angles opposite the diagonal. -/
theorem old_quad {u : Fin N.V → ℝ} (hSf : T.Strict u s.1) (hSg : T.Strict u (T.opp s).1) :
    Tri3 (T.len u (s.1, s.2 + 1)) (T.len u (s.1, s.2 + 2)) (T.len u s) ∧
    Tri3 (T.len u ((T.opp s).1, (T.opp s).2 + 1)) (T.len u ((T.opp s).1, (T.opp s).2 + 2)) (T.len u s) ∧
    T.ang u (s.1, s.2 + 2) + T.ang u ((T.opp s).1, (T.opp s).2 + 2) =
      angOpp (T.len u s) (T.len u (s.1, s.2 + 1)) (T.len u (s.1, s.2 + 2)) +
      angOpp (T.len u s) (T.len u ((T.opp s).1, (T.opp s).2 + 1)) (T.len u ((T.opp s).1, (T.opp s).2 + 2)) := by
  have t1 := T.tri3_rot hSf s.2
  have t2 := T.tri3_rot hSg (T.opp s).2
  simp only [Prod.mk.eta, T.len_opp'] at t1 t2
  refine ⟨t1.rot, t2.rot, ?_⟩
  rw [T.ang_rot', T.ang_rot']; simp only [Prod.mk.eta, T.len_opp']

omit hg in
/-- **The new faces are strict** (C2's `flip_tri3`). -/
theorem offFlip_strict_new {u : Fin N.V → ℝ} (hSf : T.Strict u s.1) (hSg : T.Strict u (T.opp s).1)
    (hv : π ≤ T.ang u (s.1, s.2 + 2) + T.ang u ((T.opp s).1, (T.opp s).2 + 2)) :
    (T.offFlip s hfg hf).Strict u s.1 ∧ (T.offFlip s hfg hf).Strict u (T.opp s).1 := by
  obtain ⟨t1, t2, ha⟩ := T.old_quad hfg hSf hSg
  rw [ha] at hv
  obtain ⟨n1, n2⟩ := flip_tri3 t1 t2 hv (T.offFlip_ptolemy hfg hf u)
  constructor
  · apply (T.offFlip s hfg hf).strict_of_tri3 s.2
    simp only [Prod.mk.eta, T.offFlip_len_fi hfg hf, T.offFlip_len_f1 hfg hf]
    exact n2
  · apply (T.offFlip s hfg hf).strict_of_tri3 (T.opp s).2
    simp only [Prod.mk.eta, T.offFlip_len_gj hfg hf, T.offFlip_len_g1 hfg hf, T.offFlip_len_g2 hfg hf]
    exact n1

/-- **Admissibility is kept** by flipping a non-Delaunay side between two different off faces. -/
theorem offFlip_adm {u : Fin N.V → ℝ} {r : ℝ} (hA : T.Adm u r)
    (hv : π ≤ T.ang u (s.1, s.2 + 2) + T.ang u ((T.opp s).1, (T.opp s).2 + 2)) :
    (T.offFlip s hfg hf).Adm u r := by
  obtain ⟨hS, hR⟩ := hA
  obtain ⟨n1, n2⟩ := T.offFlip_strict_new hfg hf (hS _ hf) (hS _ hg) hv
  refine ⟨fun h hh => ?_, fun y hy => ?_⟩
  · by_cases h1 : h = s.1
    · subst h1; exact n1
    by_cases h2 : h = (T.opp s).1
    · subst h2; exact n2
    have := hS h ((T.offFlip_isOff hfg hf hg h).1 hh)
    unfold Strict at this ⊢
    simp only [T.offFlip_x_other hfg hf u h1 h2]; exact this
  · by_cases h3 : y = ((T.opp s).1, (T.opp s).2 + 2)
    · exfalso; subst h3
      have := hy.2; simp only at this
      rw [f3_add21, Prod.mk.eta, T.offFlip_vert_gj hfg hf] at this; exact hf _ this
    by_cases h4 : y = (s.1, s.2 + 2)
    · exfalso; subst h4
      have := hy.2; simp only at this
      rw [f3_add21, Prod.mk.eta, T.offFlip_vert_fi hfg hf] at this; exact hg _ this
    obtain ⟨v1, v2⟩ := T.offFlip_vert hfg hf h3 h4
    have : T.IsSpoke (T.fPsi s y) := by
      unfold IsSpoke at hy ⊢; rw [v1, v2] at hy; exact hy
    rw [offFlip, T.flip_len_outer hfg _ u h3 h4]; exact hR _ this

omit hg in
theorem offFlip_x_g2 (u : Fin N.V → ℝ) :
    (T.offFlip s hfg hf).x u ((T.opp s).1, (T.opp s).2 + 2) = (T.offFlip s hfg hf).x u (s.1, s.2 + 2) := by
  unfold x; rw [T.offFlip_len_g2 hfg hf]

omit hg in
theorem offFlip_faceF_other (u : Fin N.V → ℝ) {h : Fin N.faces.length} (h1 : h ≠ s.1) (h2 : h ≠ (T.opp s).1) :
    (T.offFlip s hfg hf).faceF u h = T.faceF u h := by
  unfold faceF; simp only [T.offFlip_x_other hfg hf u h1 h2]

/-- The off faces: only the two flipped faces change. -/
theorem offFlip_sum_faces (u : Fin N.V → ℝ) :
    ∑ h ∈ univ.filter (T.offFlip s hfg hf).IsOff, (T.offFlip s hfg hf).faceF u h =
      ∑ h ∈ univ.filter T.IsOff, T.faceF u h +
      ((T.offFlip s hfg hf).faceF u s.1 - T.faceF u s.1) +
      ((T.offFlip s hfg hf).faceF u (T.opp s).1 - T.faceF u (T.opp s).1) := by
  have hfil : univ.filter (T.offFlip s hfg hf).IsOff = univ.filter T.IsOff :=
    Finset.filter_congr fun h _ => T.offFlip_isOff hfg hf hg h
  rw [hfil]
  have hsum := Finset.sum_eq_add_of_mem (s := univ.filter T.IsOff)
    (f := fun h => (T.offFlip s hfg hf).faceF u h - T.faceF u h)
    s.1 (T.opp s).1 (by simpa using hf) (by simpa using hg)
    (Ne.symm hfg) (fun h _ hh => by simp only; rw [T.offFlip_faceF_other hfg hf u hh.1 hh.2, sub_self])
  rw [Finset.sum_sub_distrib] at hsum
  linarith

/-- The off sides: the two old diagonal sides leave, the two new ones enter. -/
theorem offFlip_sum_sides (u : Fin N.V → ℝ) :
    ∑ y ∈ univ.filter (T.offFlip s hfg hf).IsOffSide, (T.offFlip s hfg hf).x u y =
      ∑ y ∈ univ.filter T.IsOffSide, T.x u y + 2 * (T.offFlip s hfg hf).x u (s.1, s.2 + 2) - 2 * T.x u s := by
  set T' := T.offFlip s hfg hf
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (T.fPsi s)]
  have key : ∑ z, ((if T'.IsOffSide (T.fPsi s z) then T'.x u (T.fPsi s z) else 0) -
      (if T.IsOffSide z then T.x u z else 0)) = 2 * T'.x u (s.1, s.2 + 2) - 2 * T.x u s := by
    rw [Finset.sum_eq_add_of_mem s (T.opp s) (mem_univ _) (mem_univ _) (T.d2 hfg)]
    · have o1 : T'.IsOffSide ((T.opp s).1, (T.opp s).2 + 2) := by
        refine ⟨?_, ?_⟩
        · rw [T.offFlip_vert_g hfg hf (fin3_ne2 _)]; exact hg _
        · simp only; rw [f3_add21, Prod.mk.eta, T.offFlip_vert_gj hfg hf]; exact hf _
      have o2 : T'.IsOffSide (s.1, s.2 + 2) := by
        refine ⟨?_, ?_⟩
        · rw [T.offFlip_vert_f hfg hf (fin3_ne2 _)]; exact hf _
        · simp only; rw [f3_add21, Prod.mk.eta, T.offFlip_vert_fi hfg hf]; exact hg _
      have o3 : T.IsOffSide s := T.isOffSide_of_isOff hf s.2
      have o4 : T.IsOffSide (T.opp s) := T.isOffSide_of_isOff hg (T.opp s).2
      rw [T.psi_s hfg, T.psi_opp hfg, if_pos o1, if_pos o2, if_pos o3, if_pos o4, T.offFlip_x_g2 hfg hf]
      have : T.x u (T.opp s) = T.x u s := by unfold x; rw [T.len_opp']
      rw [this]; ring
    · intro z _ hz
      have h3 : T.fPsi s z ≠ ((T.opp s).1, (T.opp s).2 + 2) := fun e => hz.1 (by
        rw [← T.psi_psi hfg z, e, T.psi_g2 hfg])
      have h4 : T.fPsi s z ≠ (s.1, s.2 + 2) := fun e => hz.2 (by
        rw [← T.psi_psi hfg z, e, T.psi_f2 hfg])
      obtain ⟨v1, v2⟩ := T.offFlip_vert hfg hf h3 h4
      rw [T.psi_psi hfg] at v1 v2
      have hx := T.offFlip_x hfg hf (u := u) h3 h4
      rw [T.psi_psi hfg] at hx
      have : T'.IsOffSide (T.fPsi s z) ↔ T.IsOffSide z := by unfold IsOffSide; rw [v1, v2]
      by_cases hz' : T.IsOffSide z
      · rw [if_pos (this.2 hz'), if_pos hz', hx, sub_self]
      · rw [if_neg (fun h => hz' (this.1 h)), if_neg hz', sub_self]
  rw [Finset.sum_sub_distrib] at key; linarith

omit hg in
theorem offFlip_faceF_f (u : Fin N.V → ℝ) :
    (T.offFlip s hfg hf).faceF u s.1 = triF (log (T.len u ((T.opp s).1, (T.opp s).2 + 2)))
      (log (T.len u (s.1, s.2 + 1))) (log ((T.offFlip s hfg hf).len u (s.1, s.2 + 2))) := by
  rw [faceF_rot _ _ _ s.2]; simp only [x, Prod.mk.eta, T.offFlip_len_fi hfg hf, T.offFlip_len_f1 hfg hf]

omit hg in
theorem offFlip_faceF_g (u : Fin N.V → ℝ) :
    (T.offFlip s hfg hf).faceF u (T.opp s).1 = triF (log (T.len u (s.1, s.2 + 2)))
      (log (T.len u ((T.opp s).1, (T.opp s).2 + 1))) (log ((T.offFlip s hfg hf).len u (s.1, s.2 + 2))) := by
  rw [faceF_rot _ _ _ (T.opp s).2]
  simp only [x, Prod.mk.eta, T.offFlip_len_gj hfg hf, T.offFlip_len_g1 hfg hf, T.offFlip_len_g2 hfg hf]

omit hf hg in
theorem faceF_f (u : Fin N.V → ℝ) :
    T.faceF u s.1 = triF (log (T.len u (s.1, s.2 + 1))) (log (T.len u (s.1, s.2 + 2))) (log (T.len u s)) := by
  rw [faceF_rot _ _ _ s.2, triF_rot]; simp only [x, Prod.mk.eta]

omit hf hg in
theorem faceF_g (u : Fin N.V → ℝ) :
    T.faceF u (T.opp s).1 = triF (log (T.len u ((T.opp s).1, (T.opp s).2 + 1)))
      (log (T.len u ((T.opp s).1, (T.opp s).2 + 2))) (log (T.len u s)) := by
  rw [faceF_rot _ _ _ (T.opp s).2, triF_rot]; simp only [x, Prod.mk.eta, T.len_opp']

/-- **The energy does not increase** under the flip of a non-Delaunay side between two different off faces
(C2's `quadQ_flip_le`). -/
theorem offFlip_energy {u : Fin N.V → ℝ} (hS : ∀ f, T.IsOff f → T.Strict u f)
    (hv : π ≤ T.ang u (s.1, s.2 + 2) + T.ang u ((T.opp s).1, (T.opp s).2 + 2)) :
    (T.offFlip s hfg hf).energy u ≤ T.energy u := by
  obtain ⟨t1, t2, ha⟩ := T.old_quad hfg (hS _ hf) (hS _ hg)
  rw [ha] at hv
  have Q := quadQ_flip_le t1 t2 hv (T.offFlip_ptolemy hfg hf u)
  unfold quadQ at Q
  unfold energy
  rw [T.offFlip_sum_faces hfg hf hg, T.offFlip_sum_sides hfg hf hg, T.offFlip_faceF_f hfg hf,
    T.offFlip_faceF_g hfg hf, T.faceF_f hfg, T.faceF_g hfg]
  simp only [x]
  linarith

/-- **The product potential drops strictly** under the flip of a strictly non-Delaunay side (C2's `quadM_sub`,
`tilt_iff`). -/
theorem offFlip_prodM {u : Fin N.V → ℝ} (hS : ∀ f, T.IsOff f → T.Strict u f)
    (hv : π < T.ang u (s.1, s.2 + 2) + T.ang u ((T.opp s).1, (T.opp s).2 + 2)) :
    (T.offFlip s hfg hf).prodM u < T.prodM u := by
  obtain ⟨t1, t2, ha⟩ := T.old_quad hfg (hS _ hf) (hS _ hg)
  rw [ha] at hv
  have hK := (tilt_iff t1 t2).1 hv
  have he := T.len_pos u s
  have hM := quadM_sub he.ne' (T.offFlip_ptolemy hfg hf u)
  have hpos : 0 < (T.len u s ^ 2 * (T.len u (s.1, s.2 + 1) * T.len u (s.1, s.2 + 2) +
      T.len u ((T.opp s).1, (T.opp s).2 + 1) * T.len u ((T.opp s).1, (T.opp s).2 + 2)) -
      (T.len u (s.1, s.2 + 1) * T.len u ((T.opp s).1, (T.opp s).2 + 1) +
        T.len u (s.1, s.2 + 2) * T.len u ((T.opp s).1, (T.opp s).2 + 2)) *
      (T.len u (s.1, s.2 + 1) * T.len u ((T.opp s).1, (T.opp s).2 + 2) +
        T.len u (s.1, s.2 + 2) * T.len u ((T.opp s).1, (T.opp s).2 + 1))) / T.len u s :=
    div_pos (by linarith) he
  have hsum := Finset.sum_eq_add_of_mem (s := univ)
    (f := fun h => ∏ k, (T.offFlip s hfg hf).len u (h, k) - ∏ k, T.len u (h, k))
    s.1 (T.opp s).1 (mem_univ _) (mem_univ _) (Ne.symm hfg)
    (fun h _ hh => by simp only [T.offFlip_len_other hfg hf u hh.1 hh.2, sub_self])
  rw [Finset.sum_sub_distrib] at hsum
  simp only at hsum
  rw [prod_rot _ s.2, prod_rot _ s.2, prod_rot _ (T.opp s).2, prod_rot _ (T.opp s).2] at hsum
  simp only [Prod.mk.eta, T.offFlip_len_fi hfg hf, T.offFlip_len_f1 hfg hf, T.offFlip_len_gj hfg hf,
    T.offFlip_len_g1 hfg hf, T.offFlip_len_g2 hfg hf, T.len_opp'] at hsum
  unfold prodM
  nlinarith

end offflip

/-! ## Termination -/

theorem one_le_det (y : Side N.faces.length) : (1 : ℝ) ≤ det2 (T.st y) (T.en y) := by
  have := T.ccw y.1 y.2
  exact_mod_cast this

theorem det_exp_le_len {u : Fin N.V → ℝ} {a : ℝ} (ha : ∀ v, a ≤ u v) (y : Side N.faces.length) :
    (det2 (T.st y) (T.en y) : ℝ) * exp a ≤ T.len u y := by
  unfold len
  rw [abs_of_pos (by linarith [T.one_le_det y])]
  have := ha (lab (T.st y)); have := ha (lab (T.en y))
  gcongr
  · linarith [T.one_le_det y]
  · linarith

/-- **Determinants are bounded by the product potential**: `|det| ≤ M e^{−3a}` for a lower bound `a` of `u`. -/
theorem abs_det_le {u : Fin N.V → ℝ} {a : ℝ} (ha : ∀ v, a ≤ u v) (y : Side N.faces.length) :
    |(det2 (T.st y) (T.en y) : ℝ)| ≤ T.prodM u * exp (-3 * a) := by
  have d1 := T.one_le_det y
  rw [abs_of_pos (by linarith)]
  have l0 := T.det_exp_le_len ha y
  have l1 := T.det_exp_le_len ha (y.1, y.2 + 1)
  have l2 := T.det_exp_le_len ha (y.1, y.2 + 2)
  have m1 := T.one_le_det (y.1, y.2 + 1)
  have m2 := T.one_le_det (y.1, y.2 + 2)
  have ea := exp_pos a
  have hprod : ∏ k, T.len u (y.1, k) ≤ T.prodM u :=
    Finset.single_le_sum (f := fun f => ∏ k, T.len u (f, k))
      (fun f _ => Finset.prod_nonneg fun k _ => (T.len_pos u _).le) (mem_univ y.1)
  rw [prod_rot _ y.2, Prod.mk.eta] at hprod
  have e3 : exp a * exp a * exp a * exp (-3 * a) = 1 := by
    rw [← exp_add, ← exp_add, ← exp_add, show a + a + a + -3 * a = 0 by ring, exp_zero]
  have h1 : exp a ≤ T.len u (y.1, y.2 + 1) := by nlinarith
  have h2 : exp a ≤ T.len u (y.1, y.2 + 2) := by nlinarith
  have hl0 : 0 ≤ (det2 (T.st y) (T.en y) : ℝ) * exp a := by positivity
  have : (det2 (T.st y) (T.en y) : ℝ) * exp a * exp a * exp a ≤ T.prodM u := by
    calc (det2 (T.st y) (T.en y) : ℝ) * exp a * exp a * exp a
        ≤ T.len u y * T.len u (y.1, y.2 + 1) * T.len u (y.1, y.2 + 2) := by
          have := (T.len_pos u y).le; have := (T.len_pos u (y.1, y.2 + 1)).le
          gcongr
      _ ≤ T.prodM u := hprod
  have hE := (exp_pos (-3 * a)).le
  calc (det2 (T.st y) (T.en y) : ℝ) = (det2 (T.st y) (T.en y) : ℝ) * (exp a * exp a * exp a * exp (-3 * a)) := by
        rw [e3, mul_one]
    _ = (det2 (T.st y) (T.en y) : ℝ) * exp a * exp a * exp a * exp (-3 * a) := by ring
    _ ≤ T.prodM u * exp (-3 * a) := mul_le_mul_of_nonneg_right this hE

theorem toNat_det (y : Side N.faces.length) :
    ((det2 (T.st y) (T.en y)).toNat : ℝ) = |(det2 (T.st y) (T.en y) : ℝ)| := by
  have h : (0 : ℤ) < det2 (T.st y) (T.en y) := T.ccw y.1 y.2
  rw [abs_of_pos (by exact_mod_cast h)]
  exact_mod_cast Int.toNat_of_nonneg h.le

/-- The product potential evaluated on a type: corner labels and side determinants. -/
noncomputable def typeM {F V K : ℕ} (u : Fin V → ℝ) (σ : (Fin F × Fin 3 → Fin V) × (Fin F × Fin 3 → Fin (K + 1))) :
    ℝ :=
  ∑ f, ∏ k, ((σ.2 (f, k) : ℕ) : ℝ) * exp ((u (σ.1 (f, k)) + u (σ.1 (f, k + 1))) / 2)

/-- A triangulation with determinants at most `K` has a type whose `typeM` is its `prodM`. -/
theorem exists_type (u : Fin N.V → ℝ) {K : ℕ} (hK : ∀ y, |(det2 (T.st y) (T.en y) : ℝ)| ≤ K) :
    ∃ σ : (Side N.faces.length → Fin N.V) × (Side N.faces.length → Fin (K + 1)), typeM u σ = T.prodM u := by
  have hd := T.toNat_det
  refine ⟨(T.vert, fun y => ⟨(det2 (T.st y) (T.en y)).toNat, ?_⟩), ?_⟩
  · have := hK y; rw [← hd] at this; exact Nat.lt_succ_of_le (by exact_mod_cast this)
  · unfold typeM prodM len; simp only [hd]; rfl

/-- **Descent at fixed `u`**: flipping non-Delaunay sides between off faces reaches a locally Delaunay
admissible triangulation without raising the energy or the product potential. -/
theorem descent {u : Fin N.V → ℝ} {r : ℝ} (hA : T.Adm u r) :
    ∃ T' : ITri N lab vinf, T'.Adm u r ∧ T'.LD u ∧ T'.energy u ≤ T.energy u ∧ T'.prodM u ≤ T.prodM u := by
  classical
  set a := -∑ v, |u v|
  have ha : ∀ v, a ≤ u v := fun v => by
    have := Finset.single_le_sum (f := fun v => |u v|) (fun v _ => abs_nonneg (u v)) (mem_univ v)
    simp only at this; linarith [neg_abs_le (u v)]
  set M₀ := T.prodM u
  set K := ⌊M₀ * exp (-3 * a)⌋₊
  have hK : ∀ U : ITri N lab vinf, U.prodM u ≤ M₀ → ∀ y, |(det2 (U.st y) (U.en y) : ℝ)| ≤ K := by
    intro U hU y
    have := U.abs_det_le ha y
    have h2 : U.prodM u * exp (-3 * a) ≤ M₀ * exp (-3 * a) := mul_le_mul_of_nonneg_right hU (exp_pos _).le
    rw [← U.toNat_det] at this ⊢
    exact_mod_cast Nat.le_floor (by linarith)
  let cnt : ITri N lab vinf → ℕ := fun U =>
    #(univ.filter fun σ : (Side N.faces.length → Fin N.V) × (Side N.faces.length → Fin (K + 1)) =>
      typeM u σ < U.prodM u)
  suffices H : ∀ n, ∀ U : ITri N lab vinf, cnt U = n → U.Adm u r → U.prodM u ≤ M₀ →
      ∃ T' : ITri N lab vinf, T'.Adm u r ∧ T'.LD u ∧ T'.energy u ≤ U.energy u ∧ T'.prodM u ≤ U.prodM u from
    H _ T rfl hA le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hn hU hM
  by_cases hLD : U.LD u
  · exact ⟨U, hU, hLD, le_rfl, le_rfl⟩
  unfold LD at hLD; simp only [not_forall, not_le] at hLD
  obtain ⟨s, hf, hg, hv⟩ := hLD
  have hfg : (U.opp s).1 ≠ s.1 := fun h => by
    have := U.selfGlued_lt (hU.1 _ hf) h; linarith
  set V := U.offFlip s hfg hf
  have hVA := U.offFlip_adm hfg hf hg hU hv.le
  have hVM := U.offFlip_prodM hfg hf hg hU.1 hv
  have hVE := U.offFlip_energy hfg hf hg hU.1 hv.le
  obtain ⟨σ, hσ⟩ := V.exists_type u (hK V (by linarith))
  have hlt : cnt V < n := by
    rw [← hn]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨σ, by simp only [Finset.mem_filter, mem_univ, true_and, hσ]; exact hVM, by simp [hσ]⟩
    · intro τ; simp only [Finset.mem_filter, mem_univ, true_and]; intro h; linarith
  obtain ⟨T', h1, h2, h3, h4⟩ := ih _ hlt V rfl hVA (by linarith)
  exact ⟨T', h1, h2, h3.trans hVE, h4.trans hVM.le⟩

end ITri
end IdealPrime.Core
