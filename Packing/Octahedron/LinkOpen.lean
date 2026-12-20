import Packing.Octahedron.PhysicalOpen
import Mathlib

/-!
# Link turns as raw formulas; positive link turns persist along the locus

`LinkBridge` defines the link turn areas on a `Realization`.  Here the same formulas are stated as
raw functions of the vectors, the radii and `x` (`turnAreaRaw`), proved equal to `turnArea`
(definitionally, with `theta0` rewritten through `x`), shown continuous in the pair (Lorentz factor,
parameter) where `det P ≠ 0` and `x > 1`, and fed to the open-predicate persistence lemma: an
upper-sheet Lorentz Gram whose realization has positive link turns at every vertex persists along
the locus.  `physicalOpens₂ e` adds the link predicate to `physicalOpens₁ e`.  `PositiveLinkTurns`
is `LinkBridge`'s repository-local, mirror-invariant projected-turn predicate (the orientation of
each link is set by its own first two directions; for a general rank-four realization the later
directions need not lie in that plane); its equivalence with the paper's simple, fold-free, supplied-
positive links is not established.  `n2_ne_zero_of_mem_physicalOpens₂` derives `LinkBridge.n2_ne_zero`
on the region for a chosen two-tie kernel basis.
-/

namespace Packing.Octahedron

open Topology Filter Matrix

noncomputable section

/-! ## Link turns as raw formulas, their continuity, and persistence -/


/-! ## Link turns as raw formulas, their continuity, and persistence -/

section linkRaw

/-- `LinkBridge.tangentDir` without the realization structure. -/
def tangentDirRaw (X : OctVertex → Fin 4 → ℝ) (r : OctVertex → ℝ) (v w : OctVertex) : Fin 4 → ℝ :=
  (Real.sinh (r v + r w))⁻¹ • (X w - Real.cosh (r v + r w) • X v)

def linkDirRaw (X : OctVertex → Fin 4 → ℝ) (r : OctVertex → ℝ) (v₀ : OctVertex) (j : Fin 4) :
    Fin 4 → ℝ :=
  tangentDirRaw X r (OctVertex.opposite v₀) (octLink (OctVertex.opposite v₀) j)

/-- `theta0` as a function of `x` directly. -/
def theta0Raw (x : OctVertex → ℝ) (v₀ : OctVertex) : ℝ := cornerAngle x (OctVertex.opposite v₀) 0

def frame1Raw (X : OctVertex → Fin 4 → ℝ) (r : OctVertex → ℝ) (v₀ : OctVertex) : Fin 4 → ℝ :=
  linkDirRaw X r v₀ 0

def frame2Raw (X : OctVertex → Fin 4 → ℝ) (r x : OctVertex → ℝ) (v₀ : OctVertex) : Fin 4 → ℝ :=
  (Real.sin (theta0Raw x v₀))⁻¹ •
    (linkDirRaw X r v₀ 1 - Real.cos (theta0Raw x v₀) • linkDirRaw X r v₀ 0)

def turnAreaRaw (X : OctVertex → Fin 4 → ℝ) (r x : OctVertex → ℝ) (v₀ : OctVertex) (j : Fin 4) :
    ℝ :=
  lorentzForm (linkDirRaw X r v₀ j) (frame1Raw X r v₀) *
      lorentzForm (linkDirRaw X r v₀ (j + 1)) (frame2Raw X r x v₀) -
    lorentzForm (linkDirRaw X r v₀ j) (frame2Raw X r x v₀) *
      lorentzForm (linkDirRaw X r v₀ (j + 1)) (frame1Raw X r v₀)

theorem turnArea_eq_raw {r : OctVertex → ℝ} {A : OppositeParams} (R : Realization r A)
    (v₀ : OctVertex) (j : Fin 4) :
    turnArea R v₀ j = turnAreaRaw R.X r (xOfRadius r) v₀ j := rfl

theorem turnArea_ofLorentzGram {x : OctVertex → ℝ} {A : OppositeParams} (h : LorentzGram x A)
    (hx : ∀ v, 1 < x v) (v₀ : OctVertex) (j : Fin 4) :
    turnArea (Realization.ofLorentzGram h hx) v₀ j =
      turnAreaRaw (fun v a => Real.sinh (radiusOfX (x v)) * h.Λ a v) (fun v => radiusOfX (x v)) x
        v₀ j := by
  rw [turnArea_eq_raw]
  have : xOfRadius (fun v => radiusOfX (x v)) = x := funext fun v => xOfRadius_radiusOfX x hx v
  rw [this]
  rfl

end linkRaw

section linkContinuity

variable (e : BlockSplit)

/-- The parameter functions: `x`, the radii `radiusOfX ∘ x`, and the vectors `sinh r_v Λ_v` of the
factor `factorOf e M p`. -/
def xq (q : Mat4 × JointParams) : OctVertex → ℝ := q.2.1
def rq (q : Mat4 × JointParams) : OctVertex → ℝ := fun v => radiusOfX (q.2.1 v)
def Xq (q : Mat4 × JointParams) : OctVertex → Fin 4 → ℝ :=
  fun v a => Real.sinh (rq q v) * factorOf e q.1 q.2 a v
def turnQ (q : Mat4 × JointParams) (v₀ : OctVertex) (j : Fin 4) : ℝ :=
  turnAreaRaw (Xq e q) (rq q) (xq q) v₀ j

theorem continuousAt_radiusOfX {y₀ : ℝ} (hy : 1 < y₀) : ContinuousAt radiusOfX y₀ := by
  unfold radiusOfX
  apply ContinuousAt.div_const
  have hden : y₀ - 1 ≠ 0 := by linarith
  have hq : ContinuousAt (fun y : ℝ => (y + 1) / (y - 1)) y₀ :=
    (continuousAt_id.add continuousAt_const).div (continuousAt_id.sub continuousAt_const) hden
  have hpos : (y₀ + 1) / (y₀ - 1) ≠ 0 := by positivity
  exact hq.log hpos

variable {e}

theorem continuousAt_xq (q₀ : Mat4 × JointParams) (v : OctVertex) :
    ContinuousAt (fun q => xq q v) q₀ :=
  ((continuous_apply v).comp (continuous_fst.comp continuous_snd)).continuousAt

theorem continuousAt_rq (q₀ : Mat4 × JointParams) (hx : ∀ v, 1 < q₀.2.1 v) (v : OctVertex) :
    ContinuousAt (fun q => rq q v) q₀ :=
  ContinuousAt.comp (g := radiusOfX) (f := fun q => xq q v) (continuousAt_radiusOfX (hx v))
    (continuousAt_xq q₀ v)

theorem continuousAt_Xq (q₀ : Mat4 × JointParams) (hP : (blockP e q₀.2.1 q₀.2.2).det ≠ 0)
    (hx : ∀ v, 1 < q₀.2.1 v) (v : OctVertex) (a : Fin 4) :
    ContinuousAt (fun q => Xq e q v a) q₀ :=
  (Real.continuous_sinh.continuousAt.comp (continuousAt_rq q₀ hx v)).mul
    (continuousAt_factorOf_entry e q₀ hP a v)

theorem rq_pos (q : Mat4 × JointParams) (hx : ∀ v, 1 < q.2.1 v) (v : OctVertex) : 0 < rq q v :=
  radiusOfX_pos (hx v)

/-- Continuity of the raw tangent direction in the parameters. -/
theorem continuousAt_tangentDirRaw (q₀ : Mat4 × JointParams)
    (hP : (blockP e q₀.2.1 q₀.2.2).det ≠ 0) (hx : ∀ v, 1 < q₀.2.1 v) (v w : OctVertex) (a : Fin 4) :
    ContinuousAt (fun q => tangentDirRaw (Xq e q) (rq q) v w a) q₀ := by
  simp only [tangentDirRaw, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hs : ContinuousAt (fun q => Real.sinh (rq q v + rq q w)) q₀ :=
    Real.continuous_sinh.continuousAt.comp ((continuousAt_rq q₀ hx v).add (continuousAt_rq q₀ hx w))
  have hsne : Real.sinh (rq q₀ v + rq q₀ w) ≠ 0 :=
    (sinh_pos_of_pos (add_pos (rq_pos q₀ hx v) (rq_pos q₀ hx w))).ne'
  have hc : ContinuousAt (fun q => Real.cosh (rq q v + rq q w)) q₀ :=
    Real.continuous_cosh.continuousAt.comp ((continuousAt_rq q₀ hx v).add (continuousAt_rq q₀ hx w))
  exact (hs.inv₀ hsne).mul ((continuousAt_Xq q₀ hP hx w a).sub (hc.mul (continuousAt_Xq q₀ hP hx v a)))

theorem continuousAt_linkDirRaw (q₀ : Mat4 × JointParams)
    (hP : (blockP e q₀.2.1 q₀.2.2).det ≠ 0) (hx : ∀ v, 1 < q₀.2.1 v) (v₀ : OctVertex) (j : Fin 4)
    (a : Fin 4) : ContinuousAt (fun q => linkDirRaw (Xq e q) (rq q) v₀ j a) q₀ :=
  continuousAt_tangentDirRaw q₀ hP hx _ _ a

theorem continuousAt_theta0Raw (q₀ : Mat4 × JointParams) (hx : ∀ v, 1 < q₀.2.1 v)
    (v₀ : OctVertex) : ContinuousAt (fun q => theta0Raw (xq q) v₀) q₀ := by
  have h := continuousAt_cornerAngle q₀.2.1 hx (OctVertex.opposite v₀) 0
  have hxc : ContinuousAt (xq : Mat4 × JointParams → OctVertex → ℝ) q₀ :=
    (continuous_fst.comp continuous_snd).continuousAt
  exact ContinuousAt.comp (g := fun x : OctVertex → ℝ => cornerAngle x (OctVertex.opposite v₀) 0)
    (f := xq) h hxc

theorem sin_theta0Raw_pos (x : OctVertex → ℝ) (hx : ∀ v, 1 < x v) (v₀ : OctVertex) :
    0 < Real.sin (theta0Raw x v₀) :=
  Real.sin_pos_of_pos_of_lt_pi (faceAngle_pos (hx _) (hx _) (hx _)) (faceAngle_lt_pi (hx _) (hx _) (hx _))

theorem continuousAt_frame2Raw (q₀ : Mat4 × JointParams)
    (hP : (blockP e q₀.2.1 q₀.2.2).det ≠ 0) (hx : ∀ v, 1 < q₀.2.1 v) (v₀ : OctVertex) (a : Fin 4) :
    ContinuousAt (fun q => frame2Raw (Xq e q) (rq q) (xq q) v₀ a) q₀ := by
  simp only [frame2Raw, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hθ := continuousAt_theta0Raw q₀ hx v₀
  have hsin : ContinuousAt (fun q => Real.sin (theta0Raw (xq q) v₀)) q₀ :=
    Real.continuous_sin.continuousAt.comp hθ
  have hcos : ContinuousAt (fun q => Real.cos (theta0Raw (xq q) v₀)) q₀ :=
    Real.continuous_cos.continuousAt.comp hθ
  have hne : Real.sin (theta0Raw (xq q₀) v₀) ≠ 0 := (sin_theta0Raw_pos _ hx v₀).ne'
  exact (hsin.inv₀ hne).mul ((continuousAt_linkDirRaw q₀ hP hx v₀ 1 a).sub
    (hcos.mul (continuousAt_linkDirRaw q₀ hP hx v₀ 0 a)))

theorem continuousAt_lorentzForm_of {α : Type*} [TopologicalSpace α] {F G : α → Fin 4 → ℝ} {a₀ : α}
    (hF : ∀ i, ContinuousAt (fun a => F a i) a₀) (hG : ∀ i, ContinuousAt (fun a => G a i) a₀) :
    ContinuousAt (fun a => lorentzForm (F a) (G a)) a₀ := by
  simp only [lorentzForm]
  exact ((((hF 0).mul (hG 0)).add ((hF 1).mul (hG 1))).add ((hF 2).mul (hG 2))).sub
    ((hF 3).mul (hG 3))

theorem continuousAt_turnQ (q₀ : Mat4 × JointParams)
    (hP : (blockP e q₀.2.1 q₀.2.2).det ≠ 0) (hx : ∀ v, 1 < q₀.2.1 v) (v₀ : OctVertex) (j : Fin 4) :
    ContinuousAt (fun q => turnQ e q v₀ j) q₀ := by
  simp only [turnQ, turnAreaRaw]
  have hd : ∀ j, ∀ i, ContinuousAt (fun q => linkDirRaw (Xq e q) (rq q) v₀ j i) q₀ :=
    fun j i => continuousAt_linkDirRaw q₀ hP hx v₀ j i
  have hf1 : ∀ i, ContinuousAt (fun q => frame1Raw (Xq e q) (rq q) v₀ i) q₀ := fun i => hd 0 i
  have hf2 : ∀ i, ContinuousAt (fun q => frame2Raw (Xq e q) (rq q) (xq q) v₀ i) q₀ :=
    fun i => continuousAt_frame2Raw q₀ hP hx v₀ i
  exact ((continuousAt_lorentzForm_of (hd j) hf1).mul (continuousAt_lorentzForm_of (hd (j + 1)) hf2)).sub
    ((continuousAt_lorentzForm_of (hd j) hf2).mul (continuousAt_lorentzForm_of (hd (j + 1)) hf1))

end linkContinuity

section linkPersistence

variable (e : BlockSplit)

/-- The open set of pairs `(M, p)`: `det P ≠ 0`, `x > 1`, the factor on the upper sheet, and all
link turns positive. -/
def linkSet : Set (Mat4 × JointParams) :=
  {q | (blockP e q.2.1 q.2.2).det ≠ 0 ∧ (∀ v, 1 < q.2.1 v) ∧ UpperSheet (factorOf e q.1 q.2) ∧
    ∀ v₀ j, 0 < turnQ e q v₀ j}

theorem isOpen_linkSet : IsOpen (linkSet e) := by
  rw [isOpen_iff_eventually]
  rintro q₀ ⟨hP, hx, hup, hturn⟩
  have h1 : ∀ᶠ q : Mat4 × JointParams in 𝓝 q₀, (blockP e q.2.1 q.2.2).det ≠ 0 :=
    continuous_snd.continuousAt.eventually (eventually_det_blockP_ne e q₀.2 hP)
  have h2 : ∀ᶠ q : Mat4 × JointParams in 𝓝 q₀, ∀ v, 1 < q.2.1 v := by
    rw [Filter.eventually_all]; intro v
    exact continuousAt_const.eventually_lt (continuousAt_xq q₀ v) (hx v)
  have h3 : ∀ᶠ q : Mat4 × JointParams in 𝓝 q₀, UpperSheet (factorOf e q.1 q.2) := by
    unfold UpperSheet
    rw [Filter.eventually_all]; intro v
    exact continuousAt_const.eventually_lt (continuousAt_factorOf_entry e q₀ hP 3 v) (hup v)
  have h4 : ∀ᶠ q : Mat4 × JointParams in 𝓝 q₀, ∀ v₀ j, 0 < turnQ e q v₀ j := by
    rw [Filter.eventually_all]; intro v₀
    rw [Filter.eventually_all]; intro j
    exact continuousAt_const.eventually_lt (continuousAt_turnQ q₀ hP hx v₀ j) (hturn v₀ j)
  filter_upwards [h1, h2, h3, h4] with q a b c d
  exact ⟨a, b, c, d⟩

/-- The link turns of the realization of a Lorentz Gram are the raw turns of the factor. -/
theorem turnQ_eq (p : JointParams) (hx : ∀ v, 1 < p.1 v) (M : Mat4) (hdet : (blockP e p.1 p.2).det ≠ 0)
    (hS : schurMap e p.1 p.2 = 0) (hM : blockP e p.1 p.2 = congrJ M) (v₀ : OctVertex) (j : Fin 4) :
    turnArea (Realization.ofLorentzGram (lorentzGram_of_blockP_lorentz e p.1 p.2 hdet hS hM) hx) v₀ j =
      turnQ e (M, p) v₀ j := by
  rw [turnArea_ofLorentzGram]
  rfl

/-- Upper-sheet Lorentz Grams with positive link turns persist along the locus. -/
theorem eventually_lorentzGram_links (p₀ : JointParams) (hP : (blockP e p₀.1 p₀.2).det ≠ 0)
    (hx : ∀ v, 1 < p₀.1 v) (h : LorentzGram p₀.1 p₀.2) (hup : UpperSheet h.Λ)
    (hlink : ∀ v₀, PositiveLinkTurns (Realization.ofLorentzGram h hx) v₀) :
    ∀ᶠ p : JointParams in 𝓝 p₀, schurVec e p.1 p.2 = 0 →
      ∃ (h' : LorentzGram p.1 p.2) (hx' : ∀ v, 1 < p.1 v), UpperSheet h'.Λ ∧
        ∀ v₀, PositiveLinkTurns (Realization.ofLorentzGram h' hx') v₀ := by
  set M₀ := h.Λ.submatrix id (e ∘ Sum.inl) with hM₀
  have hO₀ : (M₀, p₀) ∈ linkSet e := by
    refine ⟨hP, hx, ?_, ?_⟩
    · show UpperSheet (factorOf e M₀ p₀)
      rw [factorOf, hM₀, lam_eq_reconstruct e p₀.1 p₀.2 hP h]; exact hup
    · intro v₀ j
      have hrec : factorOf e M₀ p₀ = h.Λ := by
        rw [factorOf, hM₀, lam_eq_reconstruct e p₀.1 p₀.2 hP h]
      have := hlink v₀ j
      rw [turnArea_ofLorentzGram] at this
      have hX : Xq e (M₀, p₀) = fun v a => Real.sinh (radiusOfX (p₀.1 v)) * h.Λ a v := by
        funext v a; simp [Xq, rq, hrec]
      show 0 < turnAreaRaw (Xq e (M₀, p₀)) (rq (M₀, p₀)) (xq (M₀, p₀)) v₀ j
      rw [hX]; exact this
  have hev := eventually_exists_congrJ_of_open (det_lam_ne e p₀.1 p₀.2 hP h)
    (X := fun p : JointParams => blockP e p.1 p.2) (continuousAt_blockPJ e p₀)
    (fun p => blockP_symm e p.1 p.2) (blockP_eq_congrJ_lam e p₀.1 p₀.2 h) (isOpen_linkSet e) hO₀
  filter_upwards [hev] with p hp hz
  obtain ⟨M, -, hM, hdet, hx', hupM, hturn⟩ := hp
  refine ⟨lorentzGram_of_blockP_lorentz e p.1 p.2 hdet (schurMap_eq_zero_of_schurVec e p.1 p.2 hz) hM,
    hx', hupM, fun v₀ j => ?_⟩
  rw [turnQ_eq e p hx' M hdet _ hM v₀ j]
  exact hturn v₀ j

/-- The physical set with the link predicates. -/
def physicalSet₂ : Set JointParams :=
  {p | p ∈ regularSet e ∧ StrictVGP p.1 ∧ FacesNondegenerate p.1 p.2 ∧
    ∃ (h : LorentzGram p.1 p.2) (hx : ∀ v, 1 < p.1 v),
      UpperSheet h.Λ ∧ ∀ v₀, PositiveLinkTurns (Realization.ofLorentzGram h hx) v₀}

theorem isOpen_physicalLocus₂ : IsOpen {q : schurZeroLocus e | q.1 ∈ physicalSet₂ e} := by
  rw [isOpen_iff_eventually]
  rintro q ⟨hreg, hvgp, hfaces, ⟨h, hx, hup, hlink⟩⟩
  have h1 : ∀ᶠ p : JointParams in 𝓝 q.1, p ∈ regularSet e := (isOpen_regularSet e).mem_nhds hreg
  have h2 : ∀ᶠ p : JointParams in 𝓝 q.1, (∀ v, 1 < p.1 v) ∧ StrictVGP p.1 :=
    continuous_fst.continuousAt.eventually (isOpen_strictVGP_of_one_lt.mem_nhds ⟨hx, hvgp⟩)
  have h3 : ∀ᶠ p : JointParams in 𝓝 q.1, FacesNondegenerate p.1 p.2 :=
    isOpen_facesNondegenerate.mem_nhds hfaces
  have h4 := eventually_lorentzGram_links e q.1 hreg.1 hx h hup hlink
  have hall := continuous_subtype_val.continuousAt.eventually (((h1.and h2).and h3).and h4)
  filter_upwards [hall] with q' hq'
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hq'
  exact ⟨a, b.2, c, d q'.2⟩

def physicalOpens₂ : TopologicalSpace.Opens (schurZeroLocus e) :=
  ⟨{q | q.1 ∈ physicalSet₂ e}, isOpen_physicalLocus₂ e⟩

theorem physicalOpens₂_le_regularOpens : physicalOpens₂ e ≤ regularOpens e := fun _ hq => hq.1

theorem physicalOpens₂_le_physicalOpens₁ : physicalOpens₂ e ≤ physicalOpens₁ e := by
  rintro q ⟨hreg, hvgp, hfaces, ⟨h, hx, hup, -⟩⟩
  exact ⟨hreg, ⟨hx, hvgp⟩, hfaces, ⟨h, hup⟩⟩

/-- The principal-block columns of a Lorentz factor are invertible when `det P ≠ 0`, so the factor's
`mulVec` is surjective. -/
theorem lam_mulVec_surjective (x : OctVertex → ℝ) (A : OppositeParams)
    (hP : (blockP e x A).det ≠ 0) (h : LorentzGram x A) : Function.Surjective h.Λ.mulVec := by
  intro y
  set M₀ := h.Λ.submatrix id (e ∘ Sum.inl) with hM₀
  have hunit : IsUnit M₀.det := isUnit_iff_ne_zero.2 (det_lam_ne e x A hP h)
  refine ⟨(Sum.elim (M₀⁻¹ *ᵥ y) (0 : Fin 2 → ℝ)) ∘ e.symm, ?_⟩
  have hsub : h.Λ.submatrix id e = fromCols M₀ (h.Λ.submatrix id (e ∘ Sum.inr)) := by
    ext a s; rcases s with s | s <;> simp [fromCols_apply_inl, fromCols_apply_inr, hM₀]
  have key : h.Λ *ᵥ ((Sum.elim (M₀⁻¹ *ᵥ y) (0 : Fin 2 → ℝ)) ∘ e.symm) =
      h.Λ.submatrix id e *ᵥ Sum.elim (M₀⁻¹ *ᵥ y) (0 : Fin 2 → ℝ) := by
    rw [Matrix.submatrix_mulVec_equiv]; rfl
  rw [key, hsub, fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Lemma `n₂ ≠ 0` of `LinkBridge`, derived on the physical region for a chosen two-tie kernel
basis `p, p'`: every hypothesis except the span is supplied by membership (positive radii, strict
VGP, positive link turns, the locus equation with `det P ≠ 0` for the kernel rank, and the
invertible principal columns for surjectivity). -/
theorem n2_ne_zero_of_mem_physicalOpens₂ (q : physicalOpens₂ e) (p p' : Fin 3 → ℝ)
    (hspan : kerSpace q.1.1.1 q.1.1.2 = Submodule.span ℝ (Set.range ![tiedDiff, pairVector p p'])) :
    (p 2 + p' 2) * (p 2 - p' 2) ≠ 0 := by
  obtain ⟨hreg, hvgp, -, hex⟩ := q.2
  obtain ⟨h, hx, -, hlink⟩ := hex
  have hr : ∀ v, 0 < radiusOfX (q.1.1.1 v) := fun v => radiusOfX_pos (hx v)
  have hxr : xOfRadius (fun v => radiusOfX (q.1.1.1 v)) = q.1.1.1 :=
    funext fun v => xOfRadius_radiusOfX q.1.1.1 hx v
  have hS : schurMap e q.1.1.1 q.1.1.2 = 0 := schurMap_eq_zero_of_schurVec e q.1.1.1 q.1.1.2 q.1.2
  have hsurj : Function.Surjective ((Realization.ofLorentzGram h hx).lorentzGram hr).Λ.mulVec := by
    show Function.Surjective (Realization.ofLorentzGram h hx).lam.mulVec
    rw [Realization.lam_ofLorentzGram]
    exact lam_mulVec_surjective e q.1.1.1 q.1.1.2 hreg.1 h
  refine n2_ne_zero (Realization.ofLorentzGram h hx) hr hsurj p p' ?_ ?_ ?_ (fun v₀ _ => hlink v₀)
  · rw [hxr]; exact hspan
  · rw [hxr]; exact finrank_kerSpace_eq_two_of_schur e q.1.1.1 q.1.1.2 hreg.1 hS
  · rw [hxr]; exact hvgp

end linkPersistence

end

end Packing.Octahedron
