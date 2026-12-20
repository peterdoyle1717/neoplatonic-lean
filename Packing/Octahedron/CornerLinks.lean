import Packing.Octahedron.LinkOpen
import Mathlib

/-!
# Corner-sign link predicates and their persistence

The corner determinant of a link is `det [X_v̄, d_j, d_{j+1}, d_{j+2}]` (rows: the vertex vector and
three consecutive link directions, in the coordinates of `ℝ^{3,1}`, time last); it is a positive
multiple of the realization minor `det [X_v̄, X_{w_j}, X_{w_{j+1}}, X_{w_{j+2}}]` (by row operations;
that identity is deferred to the anchor packet, where it is needed).  A vanishing corner determinant occurs both at a complete reversal and
at a zero-bend continuation, so the sign predicates below are strict local convexity conditions,
not the paper's fold-free or supplied-positive-rotation conditions (the paper allows a simple
positively oriented link to have one reflex corner).  Three variants: `PositiveCorners` (every
corner determinant positive; depends on the orientation of the coordinates and the cyclic order),
`ConsistentCornerSigns` (per link, all four of one nonzero sign), `CommonCornerSign` (all
twenty-four of one nonzero sign, the mirror-invariant saturation of `PositiveCorners`).  The spatial
mirror negates every corner determinant.  `LinkBridge`'s `PositiveLinkTurns` projects the link onto
the plane of the first two directions (a rank-3 proxy used under a rank-drop hypothesis) and fails at
the regular octahedron, where all corner determinants are positive.  Each variant is continuous in
the Lorentz factor and the parameters and persists along the locus by the open-predicate
mechanism; `physicalOpens₃ e` (with `CommonCornerSign`) and `physicalOpensO e` (with
`PositiveCorners`) are anchor-containing strict corner-sign candidate regions, not typed forms of
the paper's physical locus; no handoff to C7 or to the paper's orientation is made from them.
-/

namespace Packing.Octahedron

open Topology Filter Matrix

noncomputable section

section cornerRaw

/-- The corner determinant of a link: the rows `X_v̄`, `d_j`, `d_{j+1}`, `d_{j+2}`. -/
def cornerDetRaw (X : OctVertex → Fin 4 → ℝ) (r : OctVertex → ℝ) (v₀ : OctVertex) (j : Fin 4) :
    ℝ :=
  Matrix.det (Matrix.of ![X (OctVertex.opposite v₀), linkDirRaw X r v₀ j,
    linkDirRaw X r v₀ (j + 1), linkDirRaw X r v₀ (j + 2)])

variable {r : OctVertex → ℝ} {A : OppositeParams}

def cornerDet (R : Realization r A) (v₀ : OctVertex) (j : Fin 4) : ℝ := cornerDetRaw R.X r v₀ j

/-- Variant O (oriented): every corner determinant positive. -/
def PositiveCorners (R : Realization r A) (v₀ : OctVertex) : Prop := ∀ j, 0 < cornerDet R v₀ j

/-- Per-link consistent nonzero corner signs (mirror-invariant). -/
def ConsistentCornerSigns (R : Realization r A) (v₀ : OctVertex) : Prop :=
  ∀ j j', 0 < cornerDet R v₀ j * cornerDet R v₀ j'

/-- One common nonzero sign for all twenty-four corner determinants (the mirror-invariant
saturation of `∀ v₀, PositiveCorners R v₀`). -/
def CommonCornerSign (R : Realization r A) : Prop :=
  ∀ v₀ j v₁ j', 0 < cornerDet R v₀ j * cornerDet R v₁ j'

theorem consistentCornerSigns_of_positive {R : Realization r A} {v₀ : OctVertex}
    (h : PositiveCorners R v₀) : ConsistentCornerSigns R v₀ :=
  fun j j' => mul_pos (h j) (h j')

theorem commonCornerSign_of_positive {R : Realization r A} (h : ∀ v₀, PositiveCorners R v₀) :
    CommonCornerSign R :=
  fun v₀ j v₁ j' => mul_pos (h v₀ j) (h v₁ j')

theorem consistentCornerSigns_of_common {R : Realization r A} (h : CommonCornerSign R)
    (v₀ : OctVertex) : ConsistentCornerSigns R v₀ :=
  fun j j' => h v₀ j v₀ j'

/-- The mirror `diag(-1, 1, 1, 1)`. -/
def mirrorMat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]

theorem det_mirrorMat : mirrorMat.det = -1 := by
  rw [mirrorMat, det_diagonal, Fin.prod_univ_four]; simp

theorem tangentDirRaw_mirror (X : OctVertex → Fin 4 → ℝ) (r : OctVertex → ℝ) (v w : OctVertex) :
    tangentDirRaw (fun u => X u ᵥ* mirrorMat) r v w = tangentDirRaw X r v w ᵥ* mirrorMat := by
  simp only [tangentDirRaw]
  rw [Matrix.smul_vecMul, Matrix.sub_vecMul, Matrix.smul_vecMul]

theorem linkDirRaw_mirror (X : OctVertex → Fin 4 → ℝ) (r : OctVertex → ℝ) (v₀ : OctVertex)
    (j : Fin 4) : linkDirRaw (fun u => X u ᵥ* mirrorMat) r v₀ j = linkDirRaw X r v₀ j ᵥ* mirrorMat :=
  tangentDirRaw_mirror X r _ _

/-- The mirror negates every corner determinant (the mirror-invariant predicates are invariant,
`PositiveCorners` flips). -/
theorem cornerDetRaw_mirror (X : OctVertex → Fin 4 → ℝ) (r : OctVertex → ℝ) (v₀ : OctVertex)
    (j : Fin 4) : cornerDetRaw (fun u => X u ᵥ* mirrorMat) r v₀ j = -cornerDetRaw X r v₀ j := by
  simp only [cornerDetRaw, linkDirRaw_mirror]
  have : Matrix.of ![X (OctVertex.opposite v₀) ᵥ* mirrorMat, linkDirRaw X r v₀ j ᵥ* mirrorMat,
      linkDirRaw X r v₀ (j + 1) ᵥ* mirrorMat, linkDirRaw X r v₀ (j + 2) ᵥ* mirrorMat] =
      Matrix.of ![X (OctVertex.opposite v₀), linkDirRaw X r v₀ j, linkDirRaw X r v₀ (j + 1),
        linkDirRaw X r v₀ (j + 2)] * mirrorMat := by
    ext i k
    fin_cases i <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  rw [this, det_mul, det_mirrorMat, mul_neg_one]

end cornerRaw

section cornerContinuity

variable {e : BlockSplit}

def cornerQ (e : BlockSplit) (q : Mat4 × JointParams) (v₀ : OctVertex) (j : Fin 4) : ℝ :=
  cornerDetRaw (Xq e q) (rq q) v₀ j

theorem continuousAt_finset_prod'' {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (x : X) (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The determinant of a `4 × 4` matrix with entries continuous at a point is continuous there. -/
theorem continuousAt_det_of_entries' {α : Type*} [TopologicalSpace α]
    (M : α → Matrix (Fin 4) (Fin 4) ℝ) (a₀ : α) (h : ∀ i j, ContinuousAt (fun a => M a i j) a₀) :
    ContinuousAt (fun a => (M a).det) a₀ := by
  simp only [Matrix.det_apply']
  refine continuousAt_finset_sum'' _ _ _ fun σ _ => ?_
  refine continuousAt_const.mul ?_
  exact continuousAt_finset_prod'' _ _ _ fun i _ => h (σ i) i

theorem continuousAt_cornerQ (q₀ : Mat4 × JointParams)
    (hP : (blockP e q₀.2.1 q₀.2.2).det ≠ 0) (hx : ∀ v, 1 < q₀.2.1 v) (v₀ : OctVertex) (j : Fin 4) :
    ContinuousAt (fun q => cornerQ e q v₀ j) q₀ := by
  simp only [cornerQ, cornerDetRaw]
  refine continuousAt_det_of_entries' _ q₀ fun i a => ?_
  fin_cases i
  · exact continuousAt_Xq q₀ hP hx _ a
  · exact continuousAt_linkDirRaw q₀ hP hx v₀ j a
  · exact continuousAt_linkDirRaw q₀ hP hx v₀ (j + 1) a
  · exact continuousAt_linkDirRaw q₀ hP hx v₀ (j + 2) a

end cornerContinuity

section cornerPersistence

variable (e : BlockSplit)

/-- The per-link consistent-sign open set of pairs `(M, p)`. -/
def cornerSetM : Set (Mat4 × JointParams) :=
  {q | (blockP e q.2.1 q.2.2).det ≠ 0 ∧ (∀ v, 1 < q.2.1 v) ∧ UpperSheet (factorOf e q.1 q.2) ∧
    ∀ v₀ j j', 0 < cornerQ e q v₀ j * cornerQ e q v₀ j'}

/-- The oriented open set of pairs `(M, p)`. -/
def cornerSetO : Set (Mat4 × JointParams) :=
  {q | (blockP e q.2.1 q.2.2).det ≠ 0 ∧ (∀ v, 1 < q.2.1 v) ∧ UpperSheet (factorOf e q.1 q.2) ∧
    ∀ v₀ j, 0 < cornerQ e q v₀ j}

theorem eventually_base (q₀ : Mat4 × JointParams) (hP : (blockP e q₀.2.1 q₀.2.2).det ≠ 0)
    (hx : ∀ v, 1 < q₀.2.1 v) (hup : UpperSheet (factorOf e q₀.1 q₀.2)) :
    ∀ᶠ q : Mat4 × JointParams in 𝓝 q₀, (blockP e q.2.1 q.2.2).det ≠ 0 ∧ (∀ v, 1 < q.2.1 v) ∧
      UpperSheet (factorOf e q.1 q.2) := by
  have h1 : ∀ᶠ q : Mat4 × JointParams in 𝓝 q₀, (blockP e q.2.1 q.2.2).det ≠ 0 :=
    continuous_snd.continuousAt.eventually (eventually_det_blockP_ne e q₀.2 hP)
  have h2 : ∀ᶠ q : Mat4 × JointParams in 𝓝 q₀, ∀ v, 1 < q.2.1 v := by
    rw [Filter.eventually_all]; intro v
    exact continuousAt_const.eventually_lt (continuousAt_xq q₀ v) (hx v)
  have h3 : ∀ᶠ q : Mat4 × JointParams in 𝓝 q₀, UpperSheet (factorOf e q.1 q.2) := by
    unfold UpperSheet
    rw [Filter.eventually_all]; intro v
    exact continuousAt_const.eventually_lt (continuousAt_factorOf_entry e q₀ hP 3 v) (hup v)
  filter_upwards [h1, h2, h3] with q a b c
  exact ⟨a, b, c⟩

theorem isOpen_cornerSetM : IsOpen (cornerSetM e) := by
  rw [isOpen_iff_eventually]
  rintro q₀ ⟨hP, hx, hup, hc⟩
  have h4 : ∀ᶠ q : Mat4 × JointParams in 𝓝 q₀, ∀ v₀ j j', 0 < cornerQ e q v₀ j * cornerQ e q v₀ j' := by
    rw [Filter.eventually_all]; intro v₀
    rw [Filter.eventually_all]; intro j
    rw [Filter.eventually_all]; intro j'
    exact continuousAt_const.eventually_lt
      ((continuousAt_cornerQ q₀ hP hx v₀ j).mul (continuousAt_cornerQ q₀ hP hx v₀ j')) (hc v₀ j j')
  filter_upwards [eventually_base e q₀ hP hx hup, h4] with q ⟨a, b, c⟩ d
  exact ⟨a, b, c, d⟩

theorem isOpen_cornerSetO : IsOpen (cornerSetO e) := by
  rw [isOpen_iff_eventually]
  rintro q₀ ⟨hP, hx, hup, hc⟩
  have h4 : ∀ᶠ q : Mat4 × JointParams in 𝓝 q₀, ∀ v₀ j, 0 < cornerQ e q v₀ j := by
    rw [Filter.eventually_all]; intro v₀
    rw [Filter.eventually_all]; intro j
    exact continuousAt_const.eventually_lt (continuousAt_cornerQ q₀ hP hx v₀ j) (hc v₀ j)
  filter_upwards [eventually_base e q₀ hP hx hup, h4] with q ⟨a, b, c⟩ d
  exact ⟨a, b, c, d⟩

/-- The corner determinants of the realization of a Lorentz Gram are the raw corner determinants
of `sinh r_v Λ_v`. -/
theorem cornerDet_ofLorentzGram {x : OctVertex → ℝ} {A : OppositeParams} (h : LorentzGram x A)
    (hx : ∀ v, 1 < x v) (v₀ : OctVertex) (j : Fin 4) :
    cornerDet (Realization.ofLorentzGram h hx) v₀ j =
      cornerDetRaw (fun v a => Real.sinh (radiusOfX (x v)) * h.Λ a v) (fun v => radiusOfX (x v))
        v₀ j := rfl

theorem cornerQ_eq (p : JointParams) (hx : ∀ v, 1 < p.1 v) (M : Mat4)
    (hdet : (blockP e p.1 p.2).det ≠ 0) (hS : schurMap e p.1 p.2 = 0)
    (hM : blockP e p.1 p.2 = congrJ M) (v₀ : OctVertex) (j : Fin 4) :
    cornerDet (Realization.ofLorentzGram (lorentzGram_of_blockP_lorentz e p.1 p.2 hdet hS hM) hx)
      v₀ j = cornerQ e (M, p) v₀ j := rfl

theorem factorOf_lam (p : JointParams) (hP : (blockP e p.1 p.2).det ≠ 0)
    (h : LorentzGram p.1 p.2) : factorOf e (h.Λ.submatrix id (e ∘ Sum.inl)) p = h.Λ := by
  rw [factorOf, lam_eq_reconstruct e p.1 p.2 hP h]

theorem Xq_lam (p : JointParams) (hP : (blockP e p.1 p.2).det ≠ 0) (h : LorentzGram p.1 p.2) :
    Xq e (h.Λ.submatrix id (e ∘ Sum.inl), p) =
      fun v a => Real.sinh (radiusOfX (p.1 v)) * h.Λ a v := by
  funext v a; simp [Xq, rq, factorOf_lam e p hP h]

/-- Per-link consistent corner signs persist along the locus. -/
theorem eventually_lorentzGram_cornersM (p₀ : JointParams) (hP : (blockP e p₀.1 p₀.2).det ≠ 0)
    (hx : ∀ v, 1 < p₀.1 v) (h : LorentzGram p₀.1 p₀.2) (hup : UpperSheet h.Λ)
    (hc : ∀ v₀, ConsistentCornerSigns (Realization.ofLorentzGram h hx) v₀) :
    ∀ᶠ p : JointParams in 𝓝 p₀, schurVec e p.1 p.2 = 0 →
      ∃ (h' : LorentzGram p.1 p.2) (hx' : ∀ v, 1 < p.1 v), UpperSheet h'.Λ ∧
        ∀ v₀, ConsistentCornerSigns (Realization.ofLorentzGram h' hx') v₀ := by
  have hO₀ : (h.Λ.submatrix id (e ∘ Sum.inl), p₀) ∈ cornerSetM e := by
    refine ⟨hP, hx, ?_, ?_⟩
    · show UpperSheet (factorOf e _ p₀); rw [factorOf_lam e p₀ hP h]; exact hup
    · intro v₀ j j'
      have := hc v₀ j j'
      rw [cornerDet_ofLorentzGram, cornerDet_ofLorentzGram] at this
      show 0 < cornerDetRaw (Xq e _) (rq _) v₀ j * cornerDetRaw (Xq e _) (rq _) v₀ j'
      rw [Xq_lam e p₀ hP h]; exact this
  have hev := eventually_exists_congrJ_of_open (det_lam_ne e p₀.1 p₀.2 hP h)
    (X := fun p : JointParams => blockP e p.1 p.2) (continuousAt_blockPJ e p₀)
    (fun p => blockP_symm e p.1 p.2) (blockP_eq_congrJ_lam e p₀.1 p₀.2 h) (isOpen_cornerSetM e) hO₀
  filter_upwards [hev] with p hp hz
  obtain ⟨M, -, hM, hdet, hx', hupM, hcorner⟩ := hp
  refine ⟨lorentzGram_of_blockP_lorentz e p.1 p.2 hdet (schurMap_eq_zero_of_schurVec e p.1 p.2 hz) hM,
    hx', hupM, fun v₀ j j' => ?_⟩
  rw [cornerQ_eq, cornerQ_eq]; exact hcorner v₀ j j'

/-- Positive corners persist along the locus. -/
theorem eventually_lorentzGram_cornersO (p₀ : JointParams) (hP : (blockP e p₀.1 p₀.2).det ≠ 0)
    (hx : ∀ v, 1 < p₀.1 v) (h : LorentzGram p₀.1 p₀.2) (hup : UpperSheet h.Λ)
    (hc : ∀ v₀, PositiveCorners (Realization.ofLorentzGram h hx) v₀) :
    ∀ᶠ p : JointParams in 𝓝 p₀, schurVec e p.1 p.2 = 0 →
      ∃ (h' : LorentzGram p.1 p.2) (hx' : ∀ v, 1 < p.1 v), UpperSheet h'.Λ ∧
        ∀ v₀, PositiveCorners (Realization.ofLorentzGram h' hx') v₀ := by
  have hO₀ : (h.Λ.submatrix id (e ∘ Sum.inl), p₀) ∈ cornerSetO e := by
    refine ⟨hP, hx, ?_, ?_⟩
    · show UpperSheet (factorOf e _ p₀); rw [factorOf_lam e p₀ hP h]; exact hup
    · intro v₀ j
      have := hc v₀ j
      rw [cornerDet_ofLorentzGram] at this
      show 0 < cornerDetRaw (Xq e _) (rq _) v₀ j
      rw [Xq_lam e p₀ hP h]; exact this
  have hev := eventually_exists_congrJ_of_open (det_lam_ne e p₀.1 p₀.2 hP h)
    (X := fun p : JointParams => blockP e p.1 p.2) (continuousAt_blockPJ e p₀)
    (fun p => blockP_symm e p.1 p.2) (blockP_eq_congrJ_lam e p₀.1 p₀.2 h) (isOpen_cornerSetO e) hO₀
  filter_upwards [hev] with p hp hz
  obtain ⟨M, -, hM, hdet, hx', hupM, hcorner⟩ := hp
  refine ⟨lorentzGram_of_blockP_lorentz e p.1 p.2 hdet (schurMap_eq_zero_of_schurVec e p.1 p.2 hz) hM,
    hx', hupM, fun v₀ j => ?_⟩
  rw [cornerQ_eq]; exact hcorner v₀ j

/-- The global common-sign open set of pairs `(M, p)`. -/
def cornerSetG : Set (Mat4 × JointParams) :=
  {q | (blockP e q.2.1 q.2.2).det ≠ 0 ∧ (∀ v, 1 < q.2.1 v) ∧ UpperSheet (factorOf e q.1 q.2) ∧
    ∀ v₀ j v₁ j', 0 < cornerQ e q v₀ j * cornerQ e q v₁ j'}

theorem isOpen_cornerSetG : IsOpen (cornerSetG e) := by
  rw [isOpen_iff_eventually]
  rintro q₀ ⟨hP, hx, hup, hc⟩
  have h4 : ∀ᶠ q : Mat4 × JointParams in 𝓝 q₀, ∀ v₀ j v₁ j', 0 < cornerQ e q v₀ j * cornerQ e q v₁ j' := by
    rw [Filter.eventually_all]; intro v₀
    rw [Filter.eventually_all]; intro j
    rw [Filter.eventually_all]; intro v₁
    rw [Filter.eventually_all]; intro j'
    exact continuousAt_const.eventually_lt
      ((continuousAt_cornerQ q₀ hP hx v₀ j).mul (continuousAt_cornerQ q₀ hP hx v₁ j')) (hc v₀ j v₁ j')
  filter_upwards [eventually_base e q₀ hP hx hup, h4] with q ⟨a, b, c⟩ d
  exact ⟨a, b, c, d⟩

/-- The global common corner sign persists along the locus. -/
theorem eventually_lorentzGram_cornersG (p₀ : JointParams) (hP : (blockP e p₀.1 p₀.2).det ≠ 0)
    (hx : ∀ v, 1 < p₀.1 v) (h : LorentzGram p₀.1 p₀.2) (hup : UpperSheet h.Λ)
    (hc : CommonCornerSign (Realization.ofLorentzGram h hx)) :
    ∀ᶠ p : JointParams in 𝓝 p₀, schurVec e p.1 p.2 = 0 →
      ∃ (h' : LorentzGram p.1 p.2) (hx' : ∀ v, 1 < p.1 v), UpperSheet h'.Λ ∧
        CommonCornerSign (Realization.ofLorentzGram h' hx') := by
  have hO₀ : (h.Λ.submatrix id (e ∘ Sum.inl), p₀) ∈ cornerSetG e := by
    refine ⟨hP, hx, ?_, ?_⟩
    · show UpperSheet (factorOf e _ p₀); rw [factorOf_lam e p₀ hP h]; exact hup
    · intro v₀ j v₁ j'
      have := hc v₀ j v₁ j'
      rw [cornerDet_ofLorentzGram, cornerDet_ofLorentzGram] at this
      show 0 < cornerDetRaw (Xq e _) (rq _) v₀ j * cornerDetRaw (Xq e _) (rq _) v₁ j'
      rw [Xq_lam e p₀ hP h]; exact this
  have hev := eventually_exists_congrJ_of_open (det_lam_ne e p₀.1 p₀.2 hP h)
    (X := fun p : JointParams => blockP e p.1 p.2) (continuousAt_blockPJ e p₀)
    (fun p => blockP_symm e p.1 p.2) (blockP_eq_congrJ_lam e p₀.1 p₀.2 h) (isOpen_cornerSetG e) hO₀
  filter_upwards [hev] with p hp hz
  obtain ⟨M, -, hM, hdet, hx', hupM, hcorner⟩ := hp
  refine ⟨lorentzGram_of_blockP_lorentz e p.1 p.2 hdet (schurMap_eq_zero_of_schurVec e p.1 p.2 hz) hM,
    hx', hupM, fun v₀ j v₁ j' => ?_⟩
  rw [cornerQ_eq, cornerQ_eq]; exact hcorner v₀ j v₁ j'

/-- The anchor-containing strict corner-sign candidate region (global common sign): not a typed
form of the paper's physical locus. -/
def physicalSet₃ : Set JointParams :=
  {p | p ∈ regularSet e ∧ StrictVGP p.1 ∧ FacesNondegenerate p.1 p.2 ∧
    ∃ (h : LorentzGram p.1 p.2) (hx : ∀ v, 1 < p.1 v),
      UpperSheet h.Λ ∧ CommonCornerSign (Realization.ofLorentzGram h hx)}

/-- The oriented candidate region. -/
def physicalSetO : Set JointParams :=
  {p | p ∈ regularSet e ∧ StrictVGP p.1 ∧ FacesNondegenerate p.1 p.2 ∧
    ∃ (h : LorentzGram p.1 p.2) (hx : ∀ v, 1 < p.1 v),
      UpperSheet h.Λ ∧ ∀ v₀, PositiveCorners (Realization.ofLorentzGram h hx) v₀}

theorem isOpen_physicalLocus₃ : IsOpen {q : schurZeroLocus e | q.1 ∈ physicalSet₃ e} := by
  rw [isOpen_iff_eventually]
  rintro q ⟨hreg, hvgp, hfaces, ⟨h, hx, hup, hc⟩⟩
  have h1 : ∀ᶠ p : JointParams in 𝓝 q.1, p ∈ regularSet e := (isOpen_regularSet e).mem_nhds hreg
  have h2 : ∀ᶠ p : JointParams in 𝓝 q.1, (∀ v, 1 < p.1 v) ∧ StrictVGP p.1 :=
    continuous_fst.continuousAt.eventually (isOpen_strictVGP_of_one_lt.mem_nhds ⟨hx, hvgp⟩)
  have h3 : ∀ᶠ p : JointParams in 𝓝 q.1, FacesNondegenerate p.1 p.2 :=
    isOpen_facesNondegenerate.mem_nhds hfaces
  have h4 := eventually_lorentzGram_cornersG e q.1 hreg.1 hx h hup hc
  have hall := continuous_subtype_val.continuousAt.eventually (((h1.and h2).and h3).and h4)
  filter_upwards [hall] with q' hq'
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hq'
  exact ⟨a, b.2, c, d q'.2⟩

theorem isOpen_physicalLocusO : IsOpen {q : schurZeroLocus e | q.1 ∈ physicalSetO e} := by
  rw [isOpen_iff_eventually]
  rintro q ⟨hreg, hvgp, hfaces, ⟨h, hx, hup, hc⟩⟩
  have h1 : ∀ᶠ p : JointParams in 𝓝 q.1, p ∈ regularSet e := (isOpen_regularSet e).mem_nhds hreg
  have h2 : ∀ᶠ p : JointParams in 𝓝 q.1, (∀ v, 1 < p.1 v) ∧ StrictVGP p.1 :=
    continuous_fst.continuousAt.eventually (isOpen_strictVGP_of_one_lt.mem_nhds ⟨hx, hvgp⟩)
  have h3 : ∀ᶠ p : JointParams in 𝓝 q.1, FacesNondegenerate p.1 p.2 :=
    isOpen_facesNondegenerate.mem_nhds hfaces
  have h4 := eventually_lorentzGram_cornersO e q.1 hreg.1 hx h hup hc
  have hall := continuous_subtype_val.continuousAt.eventually (((h1.and h2).and h3).and h4)
  filter_upwards [hall] with q' hq'
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hq'
  exact ⟨a, b.2, c, d q'.2⟩

def physicalOpens₃ : TopologicalSpace.Opens (schurZeroLocus e) :=
  ⟨{q | q.1 ∈ physicalSet₃ e}, isOpen_physicalLocus₃ e⟩

def physicalOpensO : TopologicalSpace.Opens (schurZeroLocus e) :=
  ⟨{q | q.1 ∈ physicalSetO e}, isOpen_physicalLocusO e⟩

theorem physicalOpens₃_le_physicalOpens₁ : physicalOpens₃ e ≤ physicalOpens₁ e := by
  rintro q ⟨hreg, hvgp, hfaces, ⟨h, hx, hup, -⟩⟩
  exact ⟨hreg, ⟨hx, hvgp⟩, hfaces, ⟨h, hup⟩⟩

theorem physicalOpensO_le_physicalOpens₃ : physicalOpensO e ≤ physicalOpens₃ e := by
  rintro q ⟨hreg, hvgp, hfaces, ⟨h, hx, hup, hc⟩⟩
  exact ⟨hreg, hvgp, hfaces, ⟨h, hx, hup, commonCornerSign_of_positive hc⟩⟩

end cornerPersistence

end

end Packing.Octahedron
