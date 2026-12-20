import FixedSep.CornerRow
import FixedSep.TriPot

/-!
# E1b, packet 2: the finite rows

For `3 ≤ d ≤ 5` and `R ≥ 1`, the lattice cone `C_d` has a finite row of radius `R` (`exists_isFiniteRow`): the same on
every sheet, symmetric under the reflection `(a, b) ↦ (b, a)`, `0` at graph distance at least `R` from the apex, flat
at every label nearer, the apex included, and at most `0`, so `h = e^{−q} ≥ 1` (`IsFiniteRow`).

The row is `q (k, a, b) = u (a, b)` for a minimizer `u` of one sector's share of nw102's energy (`secEnergy`): the
positions `(a, b)` of a sector, `(0, 0)` the apex, `secNbr` the neighbours with the sheet forgotten (`coneNbr_snd`),
the faces `secFace (a, 0) 0` along the ray and `secFace P 1`, `secFace P 2` off it (`R²` faces), and the face energy
`TriPot.potE`. Along `v` its derivative is `2π (v (0, 0)/d + Σ v) − Σ_T α_T(u) · v` (`hasDerivAt_secEnergy`); along
one position's direction it is the angle defect there (`secDeriv_dirAt`, `secDeriv_dirAt_apex`), each face family
meeting a position at most once. The minimum is over the rows that vanish off the free positions and are symmetric
(`IsAdm`); it exists because the energy bounds the row's steps along the columns and the ray (`secEnergy_lower`), so
`π |u Q| ≤ 3 secEnergy` (`abs_le_secEnergy`). The directions of the apex and of `Q` plus its reflection are
admissible, and the reflection preserves the defect (`secDefect_swap`), so the minimizer is flat (`flat_of_isMin`).
At a largest value nearest the apex the angles are at most `π/3`: at the apex the angle is `2π/d > π/3`, and elsewhere
all six are `π/3` and the inward neighbour is as large; so the row is at most `0` (`nonpos_of_flat`).

Neither nw102's coercivity (the layer cake and the face counts) nor its minimum over all rows: a one-sector minimum
over the symmetric rows, the plan's departure (a), with a telescoping bound in place of the counts. The margins, `h`
largest at the apex and the limit are packets 3 and 4.

The math desk's note 1 on E1c's plan (its `e` is E1c's error, not an energy here): E1c's departures from fixed-base §4
make the cones' share of `e` `O(K^{−1/4} log³K)`, not the proof's `K^{−1/2} log³K`, so the Lean proof gives `e → 0`,
not the proof's rate.

* `secNbr`, `coneNbr_snd`, `secFace`, `faceVal`, `labAngle_coneFace`, `labAngle_coneApexFace`: one sector;
* `offApex`, `freePos`, `secEnergy`, `secDeriv`, `hasDerivAt_secEnergy`, `dirAt`, `secDefect`, `apexDefect`,
  `secDeriv_dirAt`, `secDeriv_dirAt_apex`: the energy and its derivative;
* `posSwap`, `IsSym`, `secDefect_swap`: the reflection;
* `IsSupp`, `secEnergy_lower`, `abs_le_secEnergy`, `IsAdm`, `exists_isMin`: coercivity and the minimum;
* `flat_of_isMin`, `nonpos_of_flat`: flatness and `h ≥ 1`;
* `IsFiniteRow`, `exists_isFiniteRow`: the finite rows.
-/

set_option autoImplicit false

namespace FixedSep.FinRow

noncomputable section

open FixedSep ConeLab CornerRow
open scoped Real

def secNbr (j : Fin 6) (P : ℕ × ℕ) : ℕ × ℕ :=
  match (j : ℕ) with
  | 0 => if 1 ≤ P.2 then (P.1 + 1, P.2 - 1) else (1, P.1)
  | 1 => (P.1 + 1, P.2)
  | 2 => (P.1, P.2 + 1)
  | 3 => if 2 ≤ P.1 then (P.1 - 1, P.2 + 1) else (P.2 + 1, 0)
  | 4 => if 2 ≤ P.1 then (P.1 - 1, P.2) else (P.2, 0)
  | _ => if 1 ≤ P.2 then (P.1, P.2 - 1) else (1, P.1 - 1)

theorem coneNbr_snd (d : ℕ) (j : Fin 6) (Q : ConeLabel) : (coneNbr d j Q).2 = secNbr j Q.2 := by
  obtain ⟨k, a, b⟩ := Q
  fin_cases j <;> simp only [coneNbr, secNbr] <;> (try split_ifs) <;> simp

def secFace (P : ℕ × ℕ) (j : Fin 6) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) := (P, secNbr j P, secNbr (j + 1) P)

def faceVal (u : ℕ × ℕ → ℝ) (F : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) : Fin 3 → ℝ := fun i => u (corner F i)

theorem potAngle_zero (u : ℕ × ℕ → ℝ) (p q r : ℕ × ℕ) :
    TriPot.potAngle (faceVal u (p, q, r)) 0 =
      triAngle (Real.exp (u q + u r)) (Real.exp (u r + u p)) (Real.exp (u p + u q)) := rfl

theorem potAngle_one (u : ℕ × ℕ → ℝ) (p q r : ℕ × ℕ) :
    TriPot.potAngle (faceVal u (p, q, r)) 1 =
      triAngle (Real.exp (u r + u p)) (Real.exp (u p + u q)) (Real.exp (u q + u r)) := rfl

theorem potAngle_two (u : ℕ × ℕ → ℝ) (p q r : ℕ × ℕ) :
    TriPot.potAngle (faceVal u (p, q, r)) 2 =
      triAngle (Real.exp (u p + u q)) (Real.exp (u q + u r)) (Real.exp (u r + u p)) := rfl

/-- The cone face's angle is the sector face's, for a row that forgets the sheet. -/
theorem labAngle_coneFace (d : ℕ) (u : ℕ × ℕ → ℝ) (P : ConeLabel) (j : Fin 6) (i : Fin 3) :
    labAngle (fun Q => u Q.2) (coneFace d P j) i = TriPot.potAngle (faceVal u (secFace P.2 j)) i := by
  have e : (fun l => (fun Q : ConeLabel => u Q.2) (corner (coneFace d P j) l)) = faceVal u (secFace P.2 j) := by
    funext l
    fin_cases l <;> simp [coneFace, secFace, faceVal, coneNbr_snd]
  rw [← e]
  rfl

theorem labAngle_coneApexFace (u : ℕ × ℕ → ℝ) (k : ℕ) :
    labAngle (fun Q => u Q.2) (coneApexFace k) 0 = TriPot.potAngle (faceVal u (secFace (0, 0) 0)) 0 := by
  simp only [labAngle, coneApexFace, coneApex, secFace, secNbr]
  rfl

/-! ## The ball, the sector energy and its derivative -/

/-- The positions off the apex in the ball of radius `R`: `1 ≤ a`, `a + b < R`. -/
def offApex (R : ℕ) : Finset (ℕ × ℕ) := (Finset.Ico 1 R ×ˢ Finset.range R).filter fun P => P.1 + P.2 < R

theorem mem_offApex {R : ℕ} {P : ℕ × ℕ} : P ∈ offApex R ↔ 1 ≤ P.1 ∧ P.1 + P.2 < R := by
  simp only [offApex, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
  omega

/-- The free positions: the apex and the positions off the apex. -/
def freePos (R : ℕ) : Finset (ℕ × ℕ) := insert (0, 0) (offApex R)

theorem mem_freePos {R : ℕ} {P : ℕ × ℕ} : P ∈ freePos R ↔ P = (0, 0) ∨ (1 ≤ P.1 ∧ P.1 + P.2 < R) := by
  simp [freePos, mem_offApex]

/-- One sector's share of the energy of a rotation-invariant row: the apex term divided by `d`, the faces
`secFace (a, 0) 0` on the ray and `secFace P 1`, `secFace P 2` off the apex. -/
def secEnergy (d R : ℕ) (u : ℕ × ℕ → ℝ) : ℝ :=
  2 * π * (u (0, 0) / d + ∑ P ∈ offApex R, u P) + ∑ a ∈ Finset.range R, TriPot.potE (faceVal u (secFace (a, 0) 0)) +
    ∑ P ∈ offApex R, (TriPot.potE (faceVal u (secFace P 1)) + TriPot.potE (faceVal u (secFace P 2)))

/-- A face's angles against a direction. -/
def faceDeriv (u v : ℕ × ℕ → ℝ) (F : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  ∑ i, TriPot.potAngle (faceVal u F) i * faceVal v F i

/-- The derivative of the sector energy along `v`. -/
def secDeriv (d R : ℕ) (u v : ℕ × ℕ → ℝ) : ℝ :=
  2 * π * (v (0, 0) / d + ∑ P ∈ offApex R, v P) - ∑ a ∈ Finset.range R, faceDeriv u v (secFace (a, 0) 0) -
    ∑ P ∈ offApex R, (faceDeriv u v (secFace P 1) + faceDeriv u v (secFace P 2))

theorem faceVal_add_smul (u v : ℕ × ℕ → ℝ) (t : ℝ) (F : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :
    faceVal (u + t • v) F = faceVal u F + t • faceVal v F := by
  funext i
  simp [faceVal]

theorem hasDerivAt_potE_face (u v : ℕ × ℕ → ℝ) (F : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :
    HasDerivAt (fun t : ℝ => TriPot.potE (faceVal (u + t • v) F)) (-faceDeriv u v F) 0 := by
  simp only [faceVal_add_smul]
  exact TriPot.hasDerivAt_potE _ _

theorem hasDerivAt_secEnergy (d R : ℕ) (u v : ℕ × ℕ → ℝ) :
    HasDerivAt (fun t : ℝ => secEnergy d R (u + t • v)) (secDeriv d R u v) 0 := by
  have e : (fun t : ℝ => 2 * π * ((u + t • v) (0, 0) / d + ∑ P ∈ offApex R, (u + t • v) P)) =
      fun t => 2 * π * (u (0, 0) / d + ∑ P ∈ offApex R, u P) +
        t * (2 * π * (v (0, 0) / d + ∑ P ∈ offApex R, v P)) := by
    funext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hlin : HasDerivAt (fun t : ℝ => 2 * π * ((u + t • v) (0, 0) / d + ∑ P ∈ offApex R, (u + t • v) P))
      (2 * π * (v (0, 0) / d + ∑ P ∈ offApex R, v P)) 0 := by
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (2 * π * (v (0, 0) / d + ∑ P ∈ offApex R, v P))).const_add
      (2 * π * (u (0, 0) / d + ∑ P ∈ offApex R, u P))
  have hray : HasDerivAt (fun t : ℝ => ∑ a ∈ Finset.range R, TriPot.potE (faceVal (u + t • v) (secFace (a, 0) 0)))
      (∑ a ∈ Finset.range R, -faceDeriv u v (secFace (a, 0) 0)) 0 :=
    HasDerivAt.fun_sum fun a _ => hasDerivAt_potE_face u v _
  have hoff : HasDerivAt (fun t : ℝ => ∑ P ∈ offApex R, (TriPot.potE (faceVal (u + t • v) (secFace P 1)) +
      TriPot.potE (faceVal (u + t • v) (secFace P 2))))
      (∑ P ∈ offApex R, (-faceDeriv u v (secFace P 1) + -faceDeriv u v (secFace P 2))) 0 :=
    HasDerivAt.fun_sum fun P _ => (hasDerivAt_potE_face u v _).add (hasDerivAt_potE_face u v _)
  unfold secEnergy
  convert (hlin.add hray).add hoff using 1
  simp only [secDeriv, Finset.sum_neg_distrib, ← neg_add, Finset.sum_add_distrib]
  ring

theorem secDeriv_add (d R : ℕ) (u v w : ℕ × ℕ → ℝ) :
    secDeriv d R u (v + w) = secDeriv d R u v + secDeriv d R u w := by
  simp only [secDeriv, faceDeriv, faceVal, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem faceDeriv_eq (u v : ℕ × ℕ → ℝ) (p q r : ℕ × ℕ) :
    faceDeriv u v (p, q, r) = TriPot.potAngle (faceVal u (p, q, r)) 0 * v p +
      TriPot.potAngle (faceVal u (p, q, r)) 1 * v q + TriPot.potAngle (faceVal u (p, q, r)) 2 * v r := by
  simp [faceDeriv, Fin.sum_univ_three, faceVal]

/-- The direction of one position. -/
def dirAt (Q : ℕ × ℕ) : ℕ × ℕ → ℝ := fun X => if X = Q then 1 else 0

theorem sum_mul_dirAt {α : Type*} (S : Finset α) (f : α → ℝ) (g : α → ℕ × ℕ) (Q : ℕ × ℕ) (P₀ : α)
    (h₀ : P₀ ∈ S) (hQ : g P₀ = Q) (hg : ∀ P ∈ S, g P = Q → P = P₀) :
    ∑ P ∈ S, f P * dirAt Q (g P) = f P₀ := by
  rw [Finset.sum_eq_single_of_mem P₀ h₀]
  · simp [dirAt, hQ]
  · intro P hP hne
    simp only [dirAt, mul_ite, mul_one, mul_zero]
    rw [if_neg fun h => hne (hg P hP h)]

theorem sum_mul_dirAt_zero {α : Type*} (S : Finset α) (f : α → ℝ) (g : α → ℕ × ℕ) (Q : ℕ × ℕ)
    (hg : ∀ P ∈ S, g P ≠ Q) : ∑ P ∈ S, f P * dirAt Q (g P) = 0 :=
  Finset.sum_eq_zero fun P hP => by simp [dirAt, hg P hP]

/-- The angle defect at a position off the apex. -/
def secDefect (u : ℕ × ℕ → ℝ) (Q : ℕ × ℕ) : ℝ := 2 * π - ∑ j : Fin 6, TriPot.potAngle (faceVal u (secFace Q j)) 0

/-- The angle defect at the apex, per sector. -/
def apexDefect (d : ℕ) (u : ℕ × ℕ → ℝ) : ℝ := 2 * π / d - TriPot.potAngle (faceVal u (secFace (0, 0) 0)) 0

theorem secNbr_zero (P : ℕ × ℕ) : secNbr 0 P = if 1 ≤ P.2 then (P.1 + 1, P.2 - 1) else (1, P.1) := rfl
theorem secNbr_one (P : ℕ × ℕ) : secNbr 1 P = (P.1 + 1, P.2) := rfl
theorem secNbr_two (P : ℕ × ℕ) : secNbr 2 P = (P.1, P.2 + 1) := rfl
theorem secNbr_three (P : ℕ × ℕ) : secNbr 3 P = if 2 ≤ P.1 then (P.1 - 1, P.2 + 1) else (P.2 + 1, 0) := rfl
theorem secNbr_four (P : ℕ × ℕ) : secNbr 4 P = if 2 ≤ P.1 then (P.1 - 1, P.2) else (P.2, 0) := rfl
theorem secNbr_five (P : ℕ × ℕ) : secNbr 5 P = if 1 ≤ P.2 then (P.1, P.2 - 1) else (1, P.1 - 1) := rfl

theorem secNbr_zero_ray (x : ℕ) : secNbr 0 (x, 0) = (1, x) := by simp [secNbr_zero]

theorem potAngle_rot_one (u : ℕ × ℕ → ℝ) (p q r : ℕ × ℕ) :
    TriPot.potAngle (faceVal u (p, q, r)) 1 = TriPot.potAngle (faceVal u (q, r, p)) 0 := rfl

theorem potAngle_rot_two (u : ℕ × ℕ → ℝ) (p q r : ℕ × ℕ) :
    TriPot.potAngle (faceVal u (p, q, r)) 2 = TriPot.potAngle (faceVal u (r, p, q)) 0 := rfl

/-! ### The direction of one position against the faces: each family meets it at most once -/

theorem sum_dirAt_self (R q1 q2 : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ P ∈ offApex R, f P * dirAt (q1, q2) P = if 1 ≤ q1 ∧ q1 + q2 < R then f (q1, q2) else 0 := by
  split_ifs with h
  · exact sum_mul_dirAt _ _ (fun P => P) _ _ (mem_offApex.2 h) rfl fun P _ hP => hP
  · refine sum_mul_dirAt_zero _ _ (fun P => P) _ fun P hP hP' => h ?_
    obtain rfl : P = (q1, q2) := hP'
    exact mem_offApex.1 hP

theorem sum_dirAt (R q1 q2 : ℕ) :
    ∑ P ∈ offApex R, dirAt (q1, q2) P = if 1 ≤ q1 ∧ q1 + q2 < R then 1 else 0 := by
  simpa using sum_dirAt_self R q1 q2 fun _ => 1

theorem sum_dirAt_nbr1 (R q1 q2 : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ P ∈ offApex R, f P * dirAt (q1, q2) (secNbr 1 P) =
      if 2 ≤ q1 ∧ q1 + q2 ≤ R then f (q1 - 1, q2) else 0 := by
  split_ifs with h
  · refine sum_mul_dirAt _ _ _ _ _ (mem_offApex.2 ⟨by dsimp only; omega, by dsimp only; omega⟩) ?_ ?_
    · simp only [secNbr_one, Prod.mk.injEq, and_true]; omega
    · intro P _ hP
      simp only [secNbr_one, Prod.mk.injEq] at hP
      ext <;> simp <;> omega
  · refine sum_mul_dirAt_zero _ _ _ _ fun P hP hP' => h ?_
    rw [mem_offApex] at hP
    simp only [secNbr_one, Prod.mk.injEq] at hP'
    omega

theorem sum_dirAt_nbr2 (R q1 q2 : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ P ∈ offApex R, f P * dirAt (q1, q2) (secNbr 2 P) =
      if 1 ≤ q1 ∧ 1 ≤ q2 ∧ q1 + q2 ≤ R then f (q1, q2 - 1) else 0 := by
  split_ifs with h
  · refine sum_mul_dirAt _ _ _ _ _ (mem_offApex.2 ⟨by dsimp only; omega, by dsimp only; omega⟩) ?_ ?_
    · simp only [secNbr_two, Prod.mk.injEq, true_and]; omega
    · intro P _ hP
      simp only [secNbr_two, Prod.mk.injEq] at hP
      ext <;> simp <;> omega
  · refine sum_mul_dirAt_zero _ _ _ _ fun P hP hP' => h ?_
    rw [mem_offApex] at hP
    simp only [secNbr_two, Prod.mk.injEq] at hP'
    omega

theorem sum_dirAt_nbr3 (R q1 q2 : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ P ∈ offApex R, f P * dirAt (q1, q2) (secNbr 3 P) =
      if 1 ≤ q1 ∧ q1 + q2 < R then (if 1 ≤ q2 then f (q1 + 1, q2 - 1) else f (1, q1 - 1)) else 0 := by
  split_ifs with h h2
  · refine sum_mul_dirAt _ _ _ _ _ (mem_offApex.2 ⟨by simp, by simp; omega⟩) ?_ ?_
    · simp only [secNbr_three]
      rw [if_pos (by simp; omega)]
      simp only [Prod.mk.injEq]; omega
    · intro P hP hP'
      rw [mem_offApex] at hP
      simp only [secNbr_three] at hP'
      split_ifs at hP' with h3
      · simp only [Prod.mk.injEq] at hP'
        ext <;> simp <;> omega
      · simp only [Prod.mk.injEq] at hP'
        omega
  · refine sum_mul_dirAt _ _ _ _ _ (mem_offApex.2 ⟨le_rfl, by simp; omega⟩) ?_ ?_
    · simp only [secNbr_three]
      rw [if_neg (by simp)]
      simp only [Prod.mk.injEq]; omega
    · intro P hP hP'
      rw [mem_offApex] at hP
      simp only [secNbr_three] at hP'
      split_ifs at hP' with h3
      · simp only [Prod.mk.injEq] at hP'
        omega
      · simp only [Prod.mk.injEq] at hP'
        ext <;> simp <;> omega
  · refine sum_mul_dirAt_zero _ _ _ _ fun P hP hP' => h ?_
    rw [mem_offApex] at hP
    simp only [secNbr_three] at hP'
    split_ifs at hP' with h3
    · simp only [Prod.mk.injEq] at hP'
      omega
    · simp only [Prod.mk.injEq] at hP'
      omega

theorem sum_dirAt_ray0 (R q1 q2 : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ Finset.range R, f x * dirAt (q1, q2) (x, 0) = if q2 = 0 ∧ q1 < R then f q1 else 0 := by
  split_ifs with h
  · refine sum_mul_dirAt _ _ _ _ _ (Finset.mem_range.2 h.2) (by rw [h.1]) ?_
    intro x _ hx
    simp only [Prod.mk.injEq] at hx
    omega
  · refine sum_mul_dirAt_zero _ _ _ _ fun x hx hx' => h ?_
    rw [Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at hx'
    omega

theorem sum_dirAt_ray1 (R q1 q2 : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ Finset.range R, f x * dirAt (q1, q2) (secNbr 0 (x, 0)) = if q1 = 1 ∧ q2 < R then f q2 else 0 := by
  split_ifs with h
  · refine sum_mul_dirAt _ _ _ _ _ (Finset.mem_range.2 h.2) ?_ ?_
    · simp [secNbr_zero_ray, h.1]
    · intro x _ hx
      simp only [secNbr_zero_ray, Prod.mk.injEq] at hx
      omega
  · refine sum_mul_dirAt_zero _ _ _ _ fun x hx hx' => h ?_
    rw [Finset.mem_range] at hx
    simp only [secNbr_zero_ray, Prod.mk.injEq] at hx'
    omega

theorem sum_dirAt_ray2 (R q1 q2 : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ Finset.range R, f x * dirAt (q1, q2) (secNbr 1 (x, 0)) =
      if q2 = 0 ∧ 1 ≤ q1 ∧ q1 ≤ R then f (q1 - 1) else 0 := by
  split_ifs with h
  · refine sum_mul_dirAt _ _ _ _ _ (Finset.mem_range.2 (by omega)) ?_ ?_
    · simp only [secNbr_one, Prod.mk.injEq]; omega
    · intro x _ hx
      simp only [secNbr_one, Prod.mk.injEq] at hx
      omega
  · refine sum_mul_dirAt_zero _ _ _ _ fun x hx hx' => h ?_
    rw [Finset.mem_range] at hx
    simp only [secNbr_one, Prod.mk.injEq] at hx'
    omega

/-! ### The derivative along one position's direction is its defect -/

theorem secDeriv_dirAt_A (d R : ℕ) (u : ℕ × ℕ → ℝ) (a b : ℕ) (hQ : a + 2 + (b + 1) < R) :
    secDeriv d R u (dirAt (a + 2, b + 1)) = secDefect u (a + 2, b + 1) := by
  simp only [secDeriv, secFace, faceDeriv_eq, Finset.sum_add_distrib, Fin.reduceAdd]
  simp only [sum_dirAt, sum_dirAt_self, sum_dirAt_nbr1, sum_dirAt_nbr2, sum_dirAt_nbr3, sum_dirAt_ray0,
    sum_dirAt_ray1, sum_dirAt_ray2]
  simp only [dirAt, Prod.mk.injEq]
  simp (disch := omega) only [if_pos, if_neg]
  simp [secDefect, Fin.sum_univ_six, secFace, secNbr_zero, secNbr_one, secNbr_two, secNbr_three,
    secNbr_four, secNbr_five, potAngle_rot_one, potAngle_rot_two, add_assoc]
  ring

theorem secDeriv_dirAt_B (d R : ℕ) (u : ℕ × ℕ → ℝ) (b : ℕ) (hQ : 1 + (b + 1) < R) :
    secDeriv d R u (dirAt (1, b + 1)) = secDefect u (1, b + 1) := by
  simp only [secDeriv, secFace, faceDeriv_eq, Finset.sum_add_distrib, Fin.reduceAdd]
  simp only [sum_dirAt, sum_dirAt_self, sum_dirAt_nbr1, sum_dirAt_nbr2, sum_dirAt_nbr3, sum_dirAt_ray0,
    sum_dirAt_ray1, sum_dirAt_ray2]
  simp only [dirAt, Prod.mk.injEq]
  simp (disch := omega) only [if_pos, if_neg, true_and]
  simp [secDefect, Fin.sum_univ_six, secFace, secNbr_zero, secNbr_one, secNbr_two, secNbr_three,
    secNbr_four, secNbr_five, potAngle_rot_one, potAngle_rot_two, add_assoc]
  ring

theorem secDeriv_dirAt_C (d R : ℕ) (u : ℕ × ℕ → ℝ) (a : ℕ) (hQ : a + 2 < R) :
    secDeriv d R u (dirAt (a + 2, 0)) = secDefect u (a + 2, 0) := by
  simp only [secDeriv, secFace, faceDeriv_eq, Finset.sum_add_distrib, Fin.reduceAdd]
  simp only [sum_dirAt, sum_dirAt_self, sum_dirAt_nbr1, sum_dirAt_nbr2, sum_dirAt_nbr3, sum_dirAt_ray0,
    sum_dirAt_ray1, sum_dirAt_ray2]
  simp only [dirAt, Prod.mk.injEq]
  simp (disch := omega) only [if_pos, if_neg, true_and, and_true]
  simp [secDefect, Fin.sum_univ_six, secFace, secNbr_zero, secNbr_one, secNbr_two, secNbr_three,
    secNbr_four, secNbr_five, potAngle_rot_one, potAngle_rot_two, add_assoc]
  ring

theorem secDeriv_dirAt_D (d R : ℕ) (u : ℕ × ℕ → ℝ) (hQ : 1 < R) :
    secDeriv d R u (dirAt (1, 0)) = secDefect u (1, 0) := by
  simp only [secDeriv, secFace, faceDeriv_eq, Finset.sum_add_distrib, Fin.reduceAdd]
  simp only [sum_dirAt, sum_dirAt_self, sum_dirAt_nbr1, sum_dirAt_nbr2, sum_dirAt_nbr3, sum_dirAt_ray0,
    sum_dirAt_ray1, sum_dirAt_ray2]
  simp only [dirAt, Prod.mk.injEq]
  simp (disch := omega) only [if_pos, if_neg, true_and, and_true]
  simp [secDefect, Fin.sum_univ_six, secFace, secNbr_zero, secNbr_one, secNbr_two, secNbr_three,
    secNbr_four, secNbr_five, potAngle_rot_one, potAngle_rot_two, add_assoc]
  ring

theorem secDeriv_dirAt_apex (d R : ℕ) (u : ℕ × ℕ → ℝ) (hR : 0 < R) :
    secDeriv d R u (dirAt (0, 0)) = apexDefect d u := by
  simp only [secDeriv, secFace, faceDeriv_eq, Finset.sum_add_distrib, Fin.reduceAdd]
  simp only [sum_dirAt, sum_dirAt_self, sum_dirAt_nbr1, sum_dirAt_nbr2, sum_dirAt_nbr3, sum_dirAt_ray0,
    sum_dirAt_ray1, sum_dirAt_ray2]
  simp only [dirAt]
  simp (disch := omega) only [if_pos, if_neg, true_and]
  simp [apexDefect, secFace, secNbr_zero, secNbr_one]
  ring

theorem secDeriv_dirAt (d R : ℕ) (u : ℕ × ℕ → ℝ) {Q : ℕ × ℕ} (hQ : Q ∈ offApex R) :
    secDeriv d R u (dirAt Q) = secDefect u Q := by
  obtain ⟨q1, q2⟩ := Q
  obtain ⟨h1, h2⟩ := mem_offApex.1 hQ
  dsimp only at h1 h2
  rcases q1 with _ | _ | a
  · omega
  · rcases q2 with _ | b
    · exact secDeriv_dirAt_D d R u (by omega)
    · exact secDeriv_dirAt_B d R u b (by omega)
  · rcases q2 with _ | b
    · exact secDeriv_dirAt_C d R u a (by omega)
    · exact secDeriv_dirAt_A d R u a b (by omega)

/-! ## The reflection -/

/-- The reflection of the sector: `(a, b) ↦ (b, a)` off the ray, the ray fixed. -/
def posSwap (P : ℕ × ℕ) : ℕ × ℕ := if 1 ≤ P.2 then (P.2, P.1) else P

/-- A row invariant under the reflection. -/
def IsSym (u : ℕ × ℕ → ℝ) : Prop := ∀ a b, 1 ≤ a → 1 ≤ b → u (b, a) = u (a, b)

theorem secNbr_swap (j : Fin 6) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    secNbr j (b, a) = posSwap (secNbr (3 - j) (a, b)) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rcases a with _ | a <;> rcases b with _ | b <;> fin_cases j <;>
    simp [posSwap, secNbr_zero, secNbr_one, secNbr_two, secNbr_three, secNbr_four, secNbr_five]

theorem fst_secNbr_pos (j : Fin 6) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ (secNbr j (a, b)).1 := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rcases a with _ | a <;> rcases b with _ | b <;> fin_cases j <;>
    simp [secNbr_zero, secNbr_one, secNbr_two, secNbr_three, secNbr_four, secNbr_five]

theorem IsSym.posSwap {u : ℕ × ℕ → ℝ} (hu : IsSym u) {X : ℕ × ℕ} (hX : 1 ≤ X.1) : u (posSwap X) = u X := by
  obtain ⟨x1, x2⟩ := X
  unfold FinRow.posSwap
  split_ifs with h
  · exact hu x1 x2 hX h
  · rfl

theorem fin6_three_sub_succ (j : Fin 6) : 3 - (j + 1) = 2 - j := by revert j; decide

theorem fin6_two_sub_succ (j : Fin 6) : 2 - j + 1 = 3 - j := by revert j; decide

theorem potAngle_zero_swap (u : ℕ × ℕ → ℝ) (p q r : ℕ × ℕ) :
    TriPot.potAngle (faceVal u (p, q, r)) 0 = TriPot.potAngle (faceVal u (p, r, q)) 0 := by
  rw [potAngle_zero, potAngle_zero, TriPot.triAngle_comm]
  congr 2 <;> ring

theorem potAngle_secFace_swap {u : ℕ × ℕ → ℝ} (hu : IsSym u) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (j : Fin 6) :
    TriPot.potAngle (faceVal u (secFace (b, a) j)) 0 = TriPot.potAngle (faceVal u (secFace (a, b) (2 - j))) 0 := by
  have e1 : u (secNbr j (b, a)) = u (secNbr (3 - j) (a, b)) := by
    rw [secNbr_swap j ha hb, hu.posSwap (fst_secNbr_pos _ ha hb)]
  have e2 : u (secNbr (j + 1) (b, a)) = u (secNbr (2 - j) (a, b)) := by
    rw [secNbr_swap (j + 1) ha hb, hu.posSwap (fst_secNbr_pos _ ha hb), fin6_three_sub_succ]
  simp only [secFace, fin6_two_sub_succ]
  rw [potAngle_zero_swap, potAngle_zero, potAngle_zero, e1, e2, hu a b ha hb]

theorem secDefect_swap {u : ℕ × ℕ → ℝ} (hu : IsSym u) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    secDefect u (b, a) = secDefect u (a, b) := by
  unfold secDefect
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [potAngle_secFace_swap hu ha hb, Fin.reduceSub]
  ring

/-! ## Coercivity -/

/-- A row vanishing off the free positions. -/
def IsSupp (R : ℕ) (u : ℕ × ℕ → ℝ) : Prop := ∀ P, P ∉ freePos R → u P = 0

theorem IsSupp.eq_zero {R : ℕ} {u : ℕ × ℕ → ℝ} (hu : IsSupp R u) (hR : 1 ≤ R) {a b : ℕ} (h : R ≤ a + b) :
    u (a, b) = 0 :=
  hu _ fun hP => by
    rcases mem_freePos.1 hP with hP | ⟨_, hP⟩
    · simp only [Prod.mk.injEq] at hP; omega
    · dsimp only at hP; omega

theorem sum_offApex (R : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ P ∈ offApex R, f P = ∑ a ∈ Finset.Ico 1 R, ∑ b ∈ Finset.range (R - a), f (a, b) := by
  rw [offApex, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_Ico] at ha
  rw [← Finset.sum_filter]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem abs_sub_le_sum_range (f : ℕ → ℝ) {k n : ℕ} (hk : k ≤ n) :
    |f k - f n| ≤ ∑ i ∈ Finset.range n, |f i - f (i + 1)| := by
  induction n with
  | zero => simp [Nat.le_zero.1 hk]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · have := ih (by omega)
      calc |f k - f (n + 1)| ≤ |f k - f n| + |f n - f (n + 1)| := abs_sub_le _ _ _
        _ ≤ _ := by linarith
    · obtain rfl : k = n + 1 := by omega
      simp only [sub_self, abs_zero]
      exact add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (abs_nonneg _)

theorem potE_ge_pair (x : Fin 3 → ℝ) (m m' : Fin 3) :
    -(π * (x m + x m')) / 2 + π * |x m - x m'| / 2 ≤ TriPot.potE x := by
  have h1 := TriPot.neg_pi_mul_le_potE x m
  have h2 := TriPot.neg_pi_mul_le_potE x m'
  rcases le_total (x m) (x m') with h | h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

/-- The energy bounds the row's steps along the columns and the ray. -/
theorem secEnergy_lower (d R : ℕ) (hR : 1 ≤ R) (u : ℕ × ℕ → ℝ) (hu : IsSupp R u) :
    π * ((2 / d - 1 / 2) * u (0, 0) + ∑ P ∈ offApex R, |u P - u (P.1, P.2 + 1)| +
      (∑ a ∈ Finset.range R, |u (a, 0) - u (a + 1, 0)|) / 2) ≤ secEnergy d R u := by
  have hpair : ∀ P ∈ offApex R, -(π * (u P + u (P.1, P.2 + 1))) + π * |u P - u (P.1, P.2 + 1)| ≤
      TriPot.potE (faceVal u (secFace P 1)) + TriPot.potE (faceVal u (secFace P 2)) := by
    intro P _
    have h1 := potE_ge_pair (faceVal u (secFace P 1)) 0 2
    have h2 := potE_ge_pair (faceVal u (secFace P 2)) 0 1
    simp only [faceVal, secFace, corner_zero, corner_one, corner_two, Fin.reduceAdd, secNbr_two] at h1 h2 ⊢
    linarith
  have hray : ∀ a ∈ Finset.range R, -(π * (u (a, 0) + u (a + 1, 0))) / 2 + π * |u (a, 0) - u (a + 1, 0)| / 2 ≤
      TriPot.potE (faceVal u (secFace (a, 0) 0)) := by
    intro a _
    have h := potE_ge_pair (faceVal u (secFace (a, 0) 0)) 0 2
    simp only [faceVal, secFace, corner_zero, corner_two, Fin.reduceAdd, secNbr_one] at h
    exact h
  have hcol : ∑ P ∈ offApex R, (u P - u (P.1, P.2 + 1)) = ∑ a ∈ Finset.Ico 1 R, u (a, 0) := by
    rw [sum_offApex]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_Ico] at ha
    rw [Finset.sum_range_sub' (fun b => u (a, b)), hu.eq_zero hR (a := a) (b := R - a) (by omega), sub_zero]
  have hT : ∑ a ∈ Finset.range R, u (a, 0) = u (0, 0) + ∑ a ∈ Finset.Ico 1 R, u (a, 0) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have hshift : ∑ a ∈ Finset.range R, u (a + 1, 0) = ∑ a ∈ Finset.range R, u (a, 0) - u (0, 0) := by
    have := Finset.sum_range_succ' (fun a => u (a, 0)) R
    rw [Finset.sum_range_succ, hu.eq_zero hR (by omega)] at this
    linarith
  have hs1 := Finset.sum_le_sum hpair
  have hs2 := Finset.sum_le_sum hray
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hs1
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_add_distrib] at hs2
  rw [Finset.sum_sub_distrib] at hcol
  have e1 : π * ∑ P ∈ offApex R, u P - π * ∑ P ∈ offApex R, u (P.1, P.2 + 1) =
      π * ∑ a ∈ Finset.range R, u (a, 0) - π * u (0, 0) := by
    rw [← mul_sub, ← mul_sub, hcol, hT]; ring
  have e2 : π * ∑ a ∈ Finset.range R, u (a + 1, 0) = π * ∑ a ∈ Finset.range R, u (a, 0) - π * u (0, 0) := by
    rw [hshift]; ring
  unfold secEnergy
  have e3 : π * ((2 / d - 1 / 2) * u (0, 0)) = 2 * π * (u (0, 0) / d) - π * u (0, 0) / 2 := by ring
  nlinarith [e1, e2, e3, hs1, hs2]

theorem abs_le_secEnergy (d R : ℕ) (hd3 : 3 ≤ d) (hd5 : d ≤ 5) (hR : 1 ≤ R) (u : ℕ × ℕ → ℝ) (hu : IsSupp R u)
    {Q : ℕ × ℕ} (hQ : Q ∈ freePos R) : π * |u Q| ≤ 3 * secEnergy d R u := by
  have hlow := secEnergy_lower d R hR u hu
  set A := ∑ P ∈ offApex R, |u P - u (P.1, P.2 + 1)| with hA
  set B := ∑ a ∈ Finset.range R, |u (a, 0) - u (a + 1, 0)| with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h00 : |u (0, 0)| ≤ B := by
    have := abs_sub_le_sum_range (fun a => u (a, 0)) (Nat.zero_le R)
    simp only at this
    rwa [hu.eq_zero hR (by omega : R ≤ R + 0), sub_zero] at this
  have hd : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hd' : (d : ℝ) ≤ 5 := by exact_mod_cast hd5
  have h23 : 2 / (d : ℝ) ≤ 2 / 3 := by gcongr
  have h25 : 2 / 5 ≤ 2 / (d : ℝ) := by gcongr
  have hc : -(1 / 6) * |u (0, 0)| ≤ (2 / d - 1 / 2) * u (0, 0) := by
    rcases le_total 0 (u (0, 0)) with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith
  have hpi := Real.pi_pos
  have k1 := mul_le_mul_of_nonneg_left hc hpi.le
  have k2 := mul_le_mul_of_nonneg_left h00 hpi.le
  have k3 := mul_nonneg hpi.le hA0
  rcases mem_freePos.1 hQ with rfl | ⟨h1, h2⟩
  · nlinarith
  · obtain ⟨q1, q2⟩ := Q
    dsimp only at h1 h2
    have hcolQ : |u (q1, q2)| ≤ A := by
      have := abs_sub_le_sum_range (fun b => u (q1, b)) (show q2 ≤ R - q1 by omega)
      simp only at this
      rw [hu.eq_zero hR (show R ≤ q1 + (R - q1) by omega), sub_zero] at this
      refine this.trans ?_
      rw [hA, sum_offApex]
      exact Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.range (R - a), |u (a, b) - u (a, b + 1)|)
        (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_Ico.2 ⟨h1, by omega⟩)
    have k4 := mul_le_mul_of_nonneg_left hcolQ hpi.le
    have k5 := mul_nonneg hpi.le (abs_nonneg (u (0, 0)))
    nlinarith

/-! ## The minimum over symmetric rows -/

/-- The rows of the minimum problem: vanishing off the free positions, symmetric. -/
def IsAdm (R : ℕ) (u : ℕ × ℕ → ℝ) : Prop := IsSupp R u ∧ IsSym u

theorem isClosed_isAdm (R : ℕ) : IsClosed {u : ℕ × ℕ → ℝ | IsAdm R u} := by
  simp only [IsAdm, IsSupp, IsSym, Set.setOf_and, Set.setOf_forall]
  exact (isClosed_iInter fun P => isClosed_iInter fun _ => isClosed_eq (continuous_apply P) continuous_const).inter
    (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply _) (continuous_apply _))

theorem continuous_secEnergy (d R : ℕ) : Continuous (secEnergy d R) := by
  have hface : ∀ F : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ), Continuous fun u : ℕ × ℕ → ℝ => TriPot.potE (faceVal u F) :=
    fun F => TriPot.continuous_potE.comp (continuous_pi fun i => continuous_apply _)
  unfold secEnergy
  exact ((continuous_const.mul (((continuous_apply _).div_const _).add
    (continuous_finset_sum _ fun P _ => continuous_apply P))).add
    (continuous_finset_sum _ fun a _ => hface _)).add (continuous_finset_sum _ fun P _ => (hface _).add (hface _))

theorem exists_isMin (d R : ℕ) (hd3 : 3 ≤ d) (hd5 : d ≤ 5) (hR : 1 ≤ R) :
    ∃ u, IsAdm R u ∧ ∀ v, IsAdm R v → secEnergy d R u ≤ secEnergy d R v := by
  have hpi := Real.pi_pos
  set C := 3 * |secEnergy d R 0| / π with hC
  have hC0 : 0 ≤ C := by positivity
  set K := {u : ℕ × ℕ → ℝ | IsAdm R u} ∩ Set.pi Set.univ fun _ => Set.Icc (-C) C with hK
  have hKc : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).inter_left (isClosed_isAdm R)
  have h0 : (0 : ℕ × ℕ → ℝ) ∈ K :=
    ⟨⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩, fun _ _ => ⟨by simp only [Pi.zero_apply]; linarith, by simpa using hC0⟩⟩
  obtain ⟨u, hu, hmin⟩ := hKc.exists_isMinOn ⟨0, h0⟩ (continuous_secEnergy d R).continuousOn
  refine ⟨u, hu.1, fun v hv => ?_⟩
  by_cases hvK : v ∈ K
  · exact isMinOn_iff.1 hmin v hvK
  · have : ∃ P, C < |v P| := by
      by_contra hne
      push Not at hne
      exact hvK ⟨hv, fun P _ => abs_le.1 (hne P)⟩
    obtain ⟨P, hP⟩ := this
    have hPfree : P ∈ freePos R := by
      by_contra h
      rw [hv.1 P h, abs_zero] at hP
      linarith
    have h1 := abs_le_secEnergy d R hd3 hd5 hR v hv.1 hPfree
    have h2 : secEnergy d R u ≤ secEnergy d R 0 := isMinOn_iff.1 hmin 0 h0
    have h3 : π * C = 3 * |secEnergy d R 0| := by rw [hC]; field_simp
    have h4 := le_abs_self (secEnergy d R 0)
    nlinarith [mul_lt_mul_of_pos_left hP hpi]

/-! ## Flatness, and `h ≥ 1` -/

theorem IsAdm.add_smul {R : ℕ} {u w : ℕ × ℕ → ℝ} (hu : IsAdm R u) (hw : IsAdm R w) (t : ℝ) :
    IsAdm R (u + t • w) :=
  ⟨fun P hP => by simp [hu.1 P hP, hw.1 P hP], fun a b ha hb => by simp [hu.2 a b ha hb, hw.2 a b ha hb]⟩

theorem secDeriv_eq_zero_of_isMin {d R : ℕ} {u w : ℕ × ℕ → ℝ} (hu : IsAdm R u) (hw : IsAdm R w)
    (hmin : ∀ v, IsAdm R v → secEnergy d R u ≤ secEnergy d R v) : secDeriv d R u w = 0 := by
  have hloc : IsLocalMin (fun t : ℝ => secEnergy d R (u + t • w)) 0 :=
    Filter.Eventually.of_forall fun t => by simpa using hmin _ (hu.add_smul hw t)
  exact hloc.hasDerivAt_eq_zero (hasDerivAt_secEnergy d R u w)

theorem isAdm_dirAt_apex (R : ℕ) : IsAdm R (dirAt (0, 0)) := by
  refine ⟨fun P hP => ?_, fun a b ha hb => ?_⟩
  · have : P ≠ (0, 0) := fun h => hP (h ▸ Finset.mem_insert_self _ _)
    simp [dirAt, this]
  · simp [dirAt, show a ≠ 0 by omega, show b ≠ 0 by omega]

theorem posSwap_mem {R : ℕ} {Q : ℕ × ℕ} (hQ : Q ∈ offApex R) : posSwap Q ∈ offApex R := by
  obtain ⟨q1, q2⟩ := Q
  rw [mem_offApex] at hQ ⊢
  unfold posSwap
  split_ifs with h
  · dsimp only at hQ h ⊢; omega
  · exact hQ

theorem isAdm_dirAt_pair {R : ℕ} {Q : ℕ × ℕ} (hQ : Q ∈ offApex R) : IsAdm R (dirAt Q + dirAt (posSwap Q)) := by
  refine ⟨fun P hP => ?_, fun a b ha hb => ?_⟩
  · have h1 : P ≠ Q := fun h => hP (h ▸ Finset.mem_insert_of_mem hQ)
    have h2 : P ≠ posSwap Q := fun h => hP (h ▸ Finset.mem_insert_of_mem (posSwap_mem hQ))
    simp [dirAt, h1, h2]
  · obtain ⟨q1, q2⟩ := Q
    have e : ∀ x y : ℕ, dirAt (x, y) (b, a) = dirAt (y, x) (a, b) := fun x y => by
      simp only [dirAt, Prod.mk.injEq, and_comm]
    simp only [Pi.add_apply]
    unfold posSwap
    split_ifs with h
    · dsimp only
      rw [e q1 q2, e q2 q1]
      ring
    · obtain rfl : q2 = 0 := by dsimp only at h; omega
      simp [dirAt, show a ≠ 0 by omega, show b ≠ 0 by omega]

theorem flat_of_isMin {d R : ℕ} (hR : 1 ≤ R) {u : ℕ × ℕ → ℝ} (hu : IsAdm R u)
    (hmin : ∀ v, IsAdm R v → secEnergy d R u ≤ secEnergy d R v) :
    apexDefect d u = 0 ∧ ∀ Q ∈ offApex R, secDefect u Q = 0 := by
  constructor
  · rw [← secDeriv_dirAt_apex d R u hR]
    exact secDeriv_eq_zero_of_isMin hu (isAdm_dirAt_apex R) hmin
  · intro Q hQ
    have h := secDeriv_eq_zero_of_isMin hu (isAdm_dirAt_pair hQ) hmin
    rw [secDeriv_add, secDeriv_dirAt d R u hQ, secDeriv_dirAt d R u (posSwap_mem hQ)] at h
    have hs : secDefect u (posSwap Q) = secDefect u Q := by
      obtain ⟨q1, q2⟩ := Q
      unfold posSwap
      split_ifs with h2
      · exact secDefect_swap hu.2 (mem_offApex.1 hQ).1 h2
      · rfl
    linarith

/-- A flat row is at most `0`: `h ≥ 1`. At a largest value nearest the apex, the six angles are at most `π/3`, so
all are `π/3` and the inward neighbour is as large; at the apex the angle `2π/d` exceeds `π/3`. -/
theorem nonpos_of_flat {d R : ℕ} (hd1 : 1 ≤ d) (hd5 : d ≤ 5) {u : ℕ × ℕ → ℝ} (hu : IsSupp R u)
    (hapex : apexDefect d u = 0) (hflat : ∀ Q ∈ offApex R, secDefect u Q = 0) (P : ℕ × ℕ) : u P ≤ 0 := by
  by_contra hcon
  push Not at hcon
  have hPfree : P ∈ freePos R := by
    by_contra h
    rw [hu P h] at hcon
    exact lt_irrefl _ hcon
  obtain ⟨M₀, hM₀mem, hM₀max⟩ := (freePos R).exists_max_image u ⟨P, hPfree⟩
  have hMpos : 0 < u M₀ := hcon.trans_le (hM₀max P hPfree)
  have hle : ∀ X, u X ≤ u M₀ := fun X => by
    by_cases hX : X ∈ freePos R
    · exact hM₀max X hX
    · rw [hu X hX]; exact hMpos.le
  obtain ⟨Q, hQT, hQmin⟩ := ((freePos R).filter fun X => u X = u M₀).exists_min_image (fun X => X.1 + X.2)
    ⟨M₀, Finset.mem_filter.2 ⟨hM₀mem, rfl⟩⟩
  obtain ⟨hQfree, hQM⟩ := Finset.mem_filter.1 hQT
  have hmaxQ : ∀ j : Fin 6, ∀ k, faceVal u (secFace Q j) k ≤ faceVal u (secFace Q j) 0 :=
    fun j k => (hle _).trans_eq hQM.symm
  have hpi := Real.pi_pos
  rcases mem_freePos.1 hQfree with rfl | hQoff
  · have h1 := TriPot.potAngle_le_pi_div_three (hmaxQ 0)
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hd' : (d : ℝ) ≤ 5 := by exact_mod_cast hd5
    have h2 : 2 * π / 5 ≤ 2 * π / d := div_le_div_of_nonneg_left (by positivity) hdpos hd'
    unfold apexDefect at hapex
    linarith
  · have hsum := hflat Q (mem_offApex.2 hQoff)
    unfold secDefect at hsum
    have hN : u (secNbr 4 Q) = u M₀ := by
      by_contra hne
      have hlt : u (secNbr 4 Q) < u M₀ := lt_of_le_of_ne (hle _) hne
      have h4 : TriPot.potAngle (faceVal u (secFace Q 4)) 0 < π / 3 :=
        TriPot.potAngle_lt_pi_div_three (hmaxQ 4) ⟨1, by show u (secNbr 4 Q) < u Q; rw [hQM]; exact hlt⟩
      have hj : ∀ j, TriPot.potAngle (faceVal u (secFace Q j)) 0 ≤ π / 3 :=
        fun j => TriPot.potAngle_le_pi_div_three (hmaxQ j)
      rw [Fin.sum_univ_six] at hsum
      linarith [hj 0, hj 1, hj 2, hj 3, hj 5]
    have hNfree : secNbr 4 Q ∈ freePos R := by
      by_contra h
      rw [hu _ h] at hN
      linarith
    have := hQmin _ (Finset.mem_filter.2 ⟨hNfree, hN⟩)
    obtain ⟨q1, q2⟩ := Q
    dsimp only at hQoff this
    simp only [secNbr_four] at this
    split_ifs at this <;> dsimp only at this <;> omega

/-! ## The finite rows on the cone -/

/-- A finite row of the lattice cone with `d` sectors and radius `R`: the same on every sheet, symmetric under the
reflection `(a, b) ↦ (b, a)`, `0` at distance at least `R` from the apex, flat at every label nearer, the apex
included, and at most `0` (`h = e^{−q} ≥ 1`). -/
structure IsFiniteRow (d R : ℕ) (q : ConeLabel → ℝ) : Prop where
  rot : ∀ k a b, q (k, a, b) = q (0, a, b)
  refl : ∀ k a b, 1 ≤ a → 1 ≤ b → q (k, b, a) = q (k, a, b)
  pin : ∀ k a b, R ≤ a + b → q (k, a, b) = 0
  flat : ∀ P : ConeLabel, 1 ≤ P.2.1 → P.2.1 + P.2.2 < R → ∑ j : Fin 6, labAngle q (coneFace d P j) 0 = 2 * π
  flat_apex : ∑ k ∈ Finset.range d, labAngle q (coneApexFace k) 0 = 2 * π
  nonpos : ∀ P, q P ≤ 0

theorem exists_isFiniteRow (d R : ℕ) (hd3 : 3 ≤ d) (hd5 : d ≤ 5) (hR : 1 ≤ R) : ∃ q, IsFiniteRow d R q := by
  obtain ⟨u, hu, hmin⟩ := exists_isMin d R hd3 hd5 hR
  obtain ⟨hapex, hflat⟩ := flat_of_isMin hR hu hmin
  refine ⟨fun P => u P.2, fun k a b => rfl, fun k a b ha hb => hu.2 a b ha hb, fun k a b h => hu.1.eq_zero hR h,
    fun P h1 h2 => ?_, ?_, fun P => nonpos_of_flat (by omega) hd5 hu.1 hapex hflat P.2⟩
  · simp only [labAngle_coneFace]
    have := hflat P.2 (mem_offApex.2 ⟨h1, h2⟩)
    unfold secDefect at this
    linarith
  · simp only [labAngle_coneApexFace, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold apexDefect at hapex
    have hα : TriPot.potAngle (faceVal u (secFace (0, 0) 0)) 0 = 2 * π / d := by linarith
    have hd : (d : ℝ) ≠ 0 := by positivity
    rw [hα]
    field_simp

end

end FixedSep.FinRow
