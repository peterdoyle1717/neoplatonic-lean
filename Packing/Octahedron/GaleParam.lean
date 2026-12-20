import Packing.Octahedron.GaleDuality
import Packing.Octahedron.GaleMidpoint
import Mathlib

/-!
# The Gale rows (3.2c) and the link orientation of C3a

With the natural block split (labels `0..3` against `4, 5` in the `octFinEquiv` numbering) the
relabeling sign of every corner split is minus the checker's parity table `parityEps` (decided
over the 24 corners).  For a kernel matrix in the (3.2c) form `γ_v = y_{pair v} (1, λ_v)`, Gale
duality gives every corner determinant as a positive multiple of
`(-c) · parityEps k (j+1) · y_i y_j (λ_m - λ_{v₀})`, which is the (3.2d) formula; hence the typed
minor sign `minorSign (-c) y λ k (j+1)` of `GaleMidpoint` is the sign of `cornerDet R v₀ j`, the
link sums are sums of corner signs, and a common nonzero corner sign gives C3a's
`CommonOrientation (-c) y λ`.  The existence of the (3.2c) kernel basis (that the kernel of the
factor is spanned by the two Gale rows) is a hypothesis here, as in `n2_ne_zero`.
-/

namespace Packing.Octahedron

open Matrix

noncomputable section

/-! ## The natural split and the parity table -/

section parity

/-- The natural block split: block `A 0, A 1, A 2, B 1` (labels `0..3`), complement `B 2, B 0`
(labels `4, 5`), in the `octFinEquiv` numbering. -/
def natSplitFun : Fin 4 ⊕ Fin 2 → OctVertex :=
  Sum.elim (fun k => octFinEquiv.symm ⟨k.1, by omega⟩) (fun k => octFinEquiv.symm ⟨4 + k.1, by omega⟩)

def natSplitInv (v : OctVertex) : Fin 4 ⊕ Fin 2 :=
  if h : (octFinEquiv v).1 < 4 then Sum.inl ⟨(octFinEquiv v).1, h⟩
  else Sum.inr ⟨(octFinEquiv v).1 - 4, by omega⟩

theorem natSplit_left_inv : Function.LeftInverse natSplitInv natSplitFun := by decide
theorem natSplit_right_inv : Function.RightInverse natSplitInv natSplitFun := by decide

def natSplit : BlockSplit := ⟨natSplitFun, natSplitInv, natSplit_left_inv, natSplit_right_inv⟩

/-- The relabeling sign of the corner split against the natural split is the checker's
complementary-minor parity: `-parityEps k (j + 1)` at the link vertex `k = opposite v₀`. -/
theorem sign_cornerSplit_natSplit (v₀ : OctVertex) (j : Fin 4) :
    (Equiv.Perm.sign ((cornerSplit v₀ j).trans natSplit.symm) : ℤ) =
      - parityEps (octFinEquiv (OctVertex.opposite v₀)) (j + 1) := by
  revert v₀ j; decide

end parity


/-! ## The (3.2c) Gale rows and C3a's link orientation -/

section galeRows

variable {r : OctVertex → ℝ} {A : OppositeParams}

/-- The kernel matrix of the (3.2c) Gale rows `γ_v = y_{pair v} · (1, λ_v)` (labels through
`octFinEquiv`). -/
def galeK (y : Fin 3 → ℝ) (lam : Fin 6 → ℝ) : Matrix OctVertex (Fin 2) ℝ :=
  Matrix.of fun v k => y v.1 * (![1, lam (octFinEquiv v)] : Fin 2 → ℝ) k

theorem octFinEquiv_octLink (v : OctVertex) (j : Fin 4) :
    octFinEquiv (octLink v j) = octLinkFin (octFinEquiv v) j := by
  unfold octLink; exact Equiv.apply_symm_apply _ _

/-- The complementary Gale minor at a corner: `y_i y_j (λ_m - λ_{v₀})` with `m` the omitted
corner. -/
theorem compRows_galeK (y : Fin 3 → ℝ) (lam : Fin 6 → ℝ) (v₀ : OctVertex) (j : Fin 4) :
    (compRows (galeK y lam) (cornerSplit v₀ j)).det =
      y v₀.1 * y (octLink (OctVertex.opposite v₀) (j + 3)).1 *
        (lam (octFinEquiv (octLink (OctVertex.opposite v₀) (j + 3))) - lam (octFinEquiv v₀)) := by
  simp only [compRows, cornerSplit, Equiv.coe_fn_mk, cornerSplitFun]
  rw [Matrix.det_fin_two]
  simp [galeK]
  ring

/-- With the Gale rows as kernel matrix, every corner determinant has the sign of the (3.2d)
formula: `cornerDet R v₀ j = κ · (-c) · parityEps k (j+1) · y_i y_j (λ_m - λ_{v̄})` with
`k = octFinEquiv (opposite v₀)`, `κ > 0`.  The paper's global factor is `c_paper := -c`, where `c`
is the Gale-duality constant at the natural split. -/
theorem cornerDet_eq_galeRows (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsurj : Function.Surjective R.lam.mulVec) (y : Fin 3 → ℝ) (lam : Fin 6 → ℝ)
    (hΛK : R.lam * galeK y lam = 0) (hK : Function.Injective (galeK y lam).mulVec) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ v₀ j, ∃ κ : ℝ, 0 < κ ∧
      cornerDet R v₀ j = κ * ((-c) * parityEps (octFinEquiv (OctVertex.opposite v₀)) (j + 1) *
        y (pairFin (octFinEquiv (OctVertex.opposite v₀))) *
        y (pairFin (octLinkFin (octFinEquiv (OctVertex.opposite v₀)) (j + 1 + 2))) *
        (lam (octLinkFin (octFinEquiv (OctVertex.opposite v₀)) (j + 1 + 2)) -
          lam (oppFin (octFinEquiv (OctVertex.opposite v₀))))) := by
  obtain ⟨c, hc, hgale⟩ := cornerDet_eq_gale R hr hsurj (galeK y lam) hΛK hK natSplit
  refine ⟨c, hc, fun v₀ j => ?_⟩
  obtain ⟨κ, hκ, h⟩ := hgale v₀ j
  refine ⟨κ, hκ, ?_⟩
  rw [h, sign_cornerSplit_natSplit, compRows_galeK]
  have h3 : j + 1 + 2 = j + 3 := by fin_cases j <;> rfl
  have hpair : pairFin (octFinEquiv (OctVertex.opposite v₀)) = v₀.1 := by
    simp [pairFin, OctVertex.opposite]
  have hopp : oppFin (octFinEquiv (OctVertex.opposite v₀)) = octFinEquiv v₀ := by
    simp [oppFin, OctVertex.opposite]
  have hlink : octLinkFin (octFinEquiv (OctVertex.opposite v₀)) (j + 3) =
      octFinEquiv (octLink (OctVertex.opposite v₀) (j + 3)) := (octFinEquiv_octLink _ _).symm
  have hpair2 : pairFin (octFinEquiv (octLink (OctVertex.opposite v₀) (j + 3))) =
      (octLink (OctVertex.opposite v₀) (j + 3)).1 := by simp [pairFin]
  rw [h3, hpair, hopp, hlink, hpair2, Int.cast_neg]
  ring

/-- The (3.2d) minor sign of the typed C3a module is the sign of the corner determinant, with the
global factor `-c`. -/
theorem minorSign_eq_sign_cornerDet (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsurj : Function.Surjective R.lam.mulVec) (y : Fin 3 → ℝ) (lam : Fin 6 → ℝ)
    (hΛK : R.lam * galeK y lam = 0) (hK : Function.Injective (galeK y lam).mulVec) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ v₀ j,
      minorSign (-c) y lam (octFinEquiv (OctVertex.opposite v₀)) (j + 1) =
        signReal (cornerDet R v₀ j) := by
  obtain ⟨c, hc, h⟩ := cornerDet_eq_galeRows R hr hsurj y lam hΛK hK
  refine ⟨c, hc, fun v₀ j => ?_⟩
  obtain ⟨κ, hκ, hcd⟩ := h v₀ j
  rw [hcd]
  unfold minorSign signReal
  conv_rhs => rw [sign_mul, sign_pos hκ, one_mul]

end galeRows


/-! ## From a common corner sign to C3a's common orientation -/

section orientation

variable {r : OctVertex → ℝ} {A : OppositeParams}

theorem opposite_octFinEquiv_symm (k : Fin 6) :
    octFinEquiv (OctVertex.opposite (OctVertex.opposite (octFinEquiv.symm k))) = k := by
  rw [OctVertex.opposite_opposite, Equiv.apply_symm_apply]

/-- The link sum at label `k` is the sum of the four corner signs at `v₀ = opposite (label k)`. -/
theorem realLinkSum_eq_sum_signs (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsurj : Function.Surjective R.lam.mulVec) (y : Fin 3 → ℝ) (lam : Fin 6 → ℝ)
    (hΛK : R.lam * galeK y lam = 0) (hK : Function.Injective (galeK y lam).mulVec) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ k : Fin 6,
      realLinkSum (-c) y lam k =
        ∑ j : Fin 4, signReal (cornerDet R (OctVertex.opposite (octFinEquiv.symm k)) j) := by
  obtain ⟨c, hc, h⟩ := minorSign_eq_sign_cornerDet R hr hsurj y lam hΛK hK
  refine ⟨c, hc, fun k => ?_⟩
  set v₀ := OctVertex.opposite (octFinEquiv.symm k) with hv₀
  have hk : octFinEquiv (OctVertex.opposite v₀) = k := opposite_octFinEquiv_symm k
  have h' : ∀ j : Fin 4, minorSign (-c) y lam k (j + 1) = signReal (cornerDet R v₀ j) := by
    intro j; rw [← hk]; exact h v₀ j
  unfold realLinkSum
  rw [Fin.sum_univ_four]
  have e0 := h' 3
  have e1 := h' 0
  have e2 := h' 1
  have e3 := h' 2
  rw [show (3 : Fin 4) + 1 = 0 from rfl] at e0
  rw [show (0 : Fin 4) + 1 = 1 from rfl] at e1
  rw [show (1 : Fin 4) + 1 = 2 from rfl] at e2
  rw [show (2 : Fin 4) + 1 = 3 from rfl] at e3
  rw [e0, e1, e2, e3]
  ring

/-- A common nonzero corner sign gives C3a's common orientation of the six links, with the global
factor `-c`. -/
theorem commonOrientation_of_commonCornerSign (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsurj : Function.Surjective R.lam.mulVec) (y : Fin 3 → ℝ) (lam : Fin 6 → ℝ)
    (hΛK : R.lam * galeK y lam = 0) (hK : Function.Injective (galeK y lam).mulVec)
    (hcorner : CommonCornerSign R) :
    ∃ c : ℝ, c ≠ 0 ∧ CommonOrientation (-c) y lam := by
  obtain ⟨c, hc, h⟩ := realLinkSum_eq_sum_signs R hr hsurj y lam hΛK hK
  refine ⟨c, hc, ?_⟩
  -- all corner determinants share the sign of the first one
  have hsame : ∀ v₀ j, signReal (cornerDet R v₀ j) = signReal (cornerDet R (OctVertex.A 0) 0) := by
    intro v₀ j
    have hp := hcorner v₀ j (OctVertex.A 0) 0
    rcases lt_trichotomy (cornerDet R (OctVertex.A 0) 0) 0 with h0 | h0 | h0
    · have : cornerDet R v₀ j < 0 := by
        by_contra hge
        have hge' := not_lt.mp hge
        nlinarith
      rw [signReal_of_neg this, signReal_of_neg h0]
    · rw [h0, mul_zero] at hp; exact absurd hp (lt_irrefl 0)
    · have : 0 < cornerDet R v₀ j := by
        by_contra hle
        have hle' := not_lt.mp hle
        nlinarith
      rw [signReal_of_pos this, signReal_of_pos h0]
  have hsum : ∀ k, realLinkSum (-c) y lam k = 4 * signReal (cornerDet R (OctVertex.A 0) 0) := by
    intro k
    rw [h k, Fin.sum_univ_four, hsame _ 0, hsame _ 1, hsame _ 2, hsame _ 3]
    ring
  unfold CommonOrientation
  rcases lt_trichotomy (cornerDet R (OctVertex.A 0) 0) 0 with h0 | h0 | h0
  · right; intro k; rw [hsum k, signReal_of_neg h0]; norm_num
  · exfalso
    have hp := hcorner (OctVertex.A 0) 0 (OctVertex.A 0) 0
    rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
  · left; intro k; rw [hsum k, signReal_of_pos h0]; norm_num

end orientation

end

end Packing.Octahedron
