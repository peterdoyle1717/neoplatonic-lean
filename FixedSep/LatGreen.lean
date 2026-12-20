import FixedSep.AvgOp

/-!
# E1b part 2, packet 7a: the Green columns and Thomson's principle on the disk

The first half of step 4 of `notes/e1-trial/PLAN.md` §3 (nw113 (13), (14) and the voltage bound under (15);
`E1B2-PLAN.md` §3 item 7). For weights `w` on the directed edges of the lattice `L = ℤ²`, positive on a finite set
`Ω`, a function at most `0` off `Ω` with `latLap w u ≤ 0` on `Ω` is at most `0`: a largest value, taken at a point
farthest from `0`, would have a neighbour one step farther with a smaller value (`le_zero_of_latLap_nonpos`). So the
Dirichlet problem on `Ω` has exactly one solution (`eq_of_latLap_eq`, `exists_dirichlet`: an injective linear map of
a finite-dimensional space is onto), and the Green column `φ_y`, `0` off `Ω` with `latLap w φ_y = δ_y` on `Ω`, is
nonnegative and largest at its pole (`le_self_of_latLap`; nw113's `G_R(x, x) ≥ G_R(0, x)`).

For symmetric weights, `w (y + ustep j) (j + 3) = w y j` as for `avgW`, summation by parts over directed edges gives
`Σ_y u (latLap w v) = ½ Σ_{y, j} w (u(y) − u(y + e_j)) (v(y) − v(y + e_j))` for `u` zero off a finite set
(`finsum_mul_latLap`), and `Σ_y ψ (latDiv F) = Σ_{y, j} F (ψ(y) − ψ(y + e_j))` for a flow `F` on directed edges
(`finsum_mul_latDiv`). Thomson's principle follows: for positive symmetric weights, `ψ` zero off `Ω` and a finitely
supported flow carried by each edge one way only with `latDiv F = latLap w ψ` on `Ω`, the energy of `ψ` is at most
`Σ F²/w` (`latEnergy_le_flow`). For the Green column `φ` with pole `0` and a unit flow `F` from `0` to `z`,
`φ(0) − φ(z) ≤ Σ F²/w` (`sub_le_flowEnergy`): nw113 (14) with Thomson's principle.

For part 1's finite rows at `d = 4, 5`, the lift `v` vanishes off the disk `a + b < R`
(`latLift_eq_zero_of_isMarginRow`), and with packet 6's averaged weights `latLap w v = (2π − 12π/d) δ₀` on the disk;
so `v = −c φ`, `c = 12π/d − 2π > 0`, and the row less its apex value at `(k, a, b)` is at most `c / sin (gapOf d)`
times the energy `Σ F²` of any such flow from `0` to `(a, b)` (`sub_apex_le_flowEnergy`). Not here: the flows, of
energy `O(log (2 + a + b))`, and (15), (16) (packet 7b).

Departures from nw113 §3 and `E1B2-PLAN.md` §3 item 7. In the proof only: uniqueness for the Dirichlet problem by the
maximum principle, not by the positivity of the energy; and no symmetry of the Green matrix: the energy of `φ_0 − φ_z`
is `[φ_0(0) − φ_0(z)] + [φ_z(z) − φ_z(0)]`, and the second bracket is nonnegative by the maximum principle. In the
statements: the flow's divergence is prescribed on the disk only, so the flow may leave it (no `R ≥ Cd + C`); a flow
carried by each edge one way only keeps Thomson's constant `1`; and by `rot` the label `(k, a, b)` is taken at the
point `secPt 0 a b = (a, b)`, with no rotation of flows.

The math desk's note 1 on E1c's plan (its `e` is E1c's error, not an energy here): E1c's departures from fixed-base §4
make the cones' share of `e` `O(K^{−1/4} log³K)`, not the proof's `K^{−1/2} log³K`, so the Lean proof gives `e → 0`,
not the proof's rate.

* `latNorm`, `latNorm_bounds`, `latDisk`, `mem_latDisk`, `latNorm_zero`, `latNorm_secPt`, `exists_latNorm_add_ustep`:
  the disk;
* `le_zero_of_latLap_nonpos`: the maximum principle;
* `latLap_add`, `latLap_sub`, `latLap_smul`, `latLap_sub_const`: linearity;
* `eq_of_latLap_eq`, `extZero`, `extZero_add`, `extZero_smul`, `dirLap`, `dirLap_injective`, `exists_dirichlet`,
  `nonneg_of_latLap_nonneg`, `le_self_of_latLap`: the Dirichlet problem and the Green columns;
* `ustep_add_add_three`, `fin_add_three_add_three`, `revE`, `revE_revE`, `finsum_revE`, `finite_support_revE`,
  `finite_support_of_mem`, `finite_support_of_fst`, `finite_support_of_flow`, `finsum_pair`, `finsum_le_finsum_of`:
  directed edges;
* `finsum_mul_latLap`, `latEnergy`, `finsum_mul_latLap_self`, `latDiv`, `finsum_mul_latDiv`: summation by parts;
* `mul_le_half_add`, `latEnergy_le_flow`: Thomson's principle;
* `finsum_mul_ite_eq`, `finite_support_mul_ite`, `sub_le_flowEnergy`, `sub_le_mul_flowEnergy`: the voltage bound;
* `latLift_eq_zero_of_isMarginRow`, `sub_apex_le_flowEnergy`: part 1's rows.
-/

set_option autoImplicit false

namespace FixedSep.LatGreen

noncomputable section

open FixedSep Seam LatDev CornerRow LatLift AvgOp Fin.NatCast
open scoped Real

/-! ## The disk -/

/-- The graph distance `a + b` of a lattice point from `0`, `(a, b)` its position. -/
def latNorm (z : ℤ × ℤ) : ℕ := (latPos z).1 + (latPos z).2

theorem latNorm_bounds (z : ℤ × ℤ) :
    -(latNorm z : ℤ) ≤ z.1 ∧ z.1 ≤ latNorm z ∧ -(latNorm z : ℤ) ≤ z.2 ∧ z.2 ≤ latNorm z := by
  obtain ⟨m, n⟩ := z
  simp only [latNorm, latPos]
  split_ifs <;> (try dsimp only) <;> omega

/-- The disk `a + b < R`. -/
def latDisk (R : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R).filter fun z => latNorm z < R

theorem mem_latDisk {R : ℕ} {z : ℤ × ℤ} : z ∈ latDisk R ↔ latNorm z < R := by
  have hb := latNorm_bounds z
  simp only [latDisk, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, h⟩ <;> omega

theorem latNorm_zero : latNorm 0 = 0 := by
  simp [latNorm, latPos_zero]

theorem latNorm_secPt (s : Fin 6) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) : latNorm (secPt s a b) = a + b := by
  simp [latNorm, latPos_secPt s ha b]

/-- Every point has a neighbour one step farther from `0`. -/
theorem exists_latNorm_add_ustep (z : ℤ × ℤ) : ∃ j, latNorm (z + ustep j) = latNorm z + 1 := by
  by_cases hz : z = 0
  · refine ⟨0, ?_⟩
    rw [hz, zero_add, latNorm_zero]
    simp [latNorm, latPos_ustep]
  · obtain ⟨s, a, b, ha, rfl⟩ := exists_secPt_of_ne_zero hz
    refine ⟨s, ?_⟩
    rw [secPt_succ_left, latNorm_secPt s ha b, latNorm_secPt s (Nat.le_add_left 1 a) b]
    omega

/-! ## The maximum principle -/

/-- **The maximum principle**: for weights positive on a finite set `Ω`, a function at most `0` off `Ω` with
`latLap w u ≤ 0` on `Ω` is at most `0`. A largest value on `Ω`, taken at a point farthest from `0`, would have a
neighbour one step farther with a smaller value. -/
theorem le_zero_of_latLap_nonpos {Ω : Finset (ℤ × ℤ)} {w : ℤ × ℤ → Fin 6 → ℝ} {u : ℤ × ℤ → ℝ}
    (hw : ∀ z ∈ Ω, ∀ j, 0 < w z j) (hout : ∀ z ∉ Ω, u z ≤ 0) (hL : ∀ z ∈ Ω, latLap w u z ≤ 0) (z : ℤ × ℤ) :
    u z ≤ 0 := by
  classical
  refine not_lt.1 fun hpos => ?_
  have hzΩ : z ∈ Ω := by
    by_contra h
    exact absurd (hout z h) (not_le.2 hpos)
  obtain ⟨m, hmΩ, hm⟩ := Ω.exists_max_image u ⟨z, hzΩ⟩
  have hM : 0 < u m := hpos.trans_le (hm z hzΩ)
  obtain ⟨y, hyS, hy⟩ := (Ω.filter fun x => u x = u m).exists_max_image latNorm ⟨m, Finset.mem_filter.2 ⟨hmΩ, rfl⟩⟩
  obtain ⟨hyΩ, hyu⟩ := Finset.mem_filter.1 hyS
  have hle : ∀ i, u (y + ustep i) ≤ u y := by
    intro i
    rw [hyu]
    by_cases h : y + ustep i ∈ Ω
    · exact hm _ h
    · exact (hout _ h).trans hM.le
  obtain ⟨j, hj⟩ := exists_latNorm_add_ustep y
  have hlt : u (y + ustep j) < u y := by
    rcases (hle j).lt_or_eq with h | h
    · exact h
    · exfalso
      have hin : y + ustep j ∈ Ω := by
        by_contra hn
        have h' := hout _ hn
        rw [h, hyu] at h'
        linarith
      have h' := hy _ (Finset.mem_filter.2 ⟨hin, h.trans hyu⟩)
      omega
  have hsum : 0 < latLap w u y := by
    unfold latLap
    calc 0 < w y j * (u y - u (y + ustep j)) := mul_pos (hw y hyΩ j) (sub_pos.2 hlt)
      _ ≤ ∑ i, w y i * (u y - u (y + ustep i)) :=
        Finset.single_le_sum (fun i _ => mul_nonneg (hw y hyΩ i).le (sub_nonneg.2 (hle i))) (Finset.mem_univ j)
  exact absurd (hL y hyΩ) (not_le.2 hsum)

/-! ## Linearity -/

theorem latLap_add (w : ℤ × ℤ → Fin 6 → ℝ) (u v : ℤ × ℤ → ℝ) (z : ℤ × ℤ) :
    latLap w (u + v) z = latLap w u z + latLap w v z := by
  simp only [latLap, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem latLap_sub (w : ℤ × ℤ → Fin 6 → ℝ) (u v : ℤ × ℤ → ℝ) (z : ℤ × ℤ) :
    latLap w (u - v) z = latLap w u z - latLap w v z := by
  simp only [latLap, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem latLap_smul (w : ℤ × ℤ → Fin 6 → ℝ) (c : ℝ) (u : ℤ × ℤ → ℝ) (z : ℤ × ℤ) :
    latLap w (c • u) z = c * latLap w u z := by
  simp only [latLap, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem latLap_sub_const (w : ℤ × ℤ → Fin 6 → ℝ) (u : ℤ × ℤ → ℝ) (c : ℝ) (z : ℤ × ℤ) :
    latLap w (fun y => u y - c) z = latLap w u z := by
  simp only [latLap]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ## The Dirichlet problem -/

/-- Uniqueness: two functions equal off `Ω` with the same `latLap w` on `Ω` are equal. -/
theorem eq_of_latLap_eq {Ω : Finset (ℤ × ℤ)} {w : ℤ × ℤ → Fin 6 → ℝ} {u v : ℤ × ℤ → ℝ}
    (hw : ∀ z ∈ Ω, ∀ j, 0 < w z j) (hout : ∀ z ∉ Ω, u z = v z) (hL : ∀ z ∈ Ω, latLap w u z = latLap w v z) :
    u = v := by
  funext z
  have h1 := le_zero_of_latLap_nonpos (u := u - v) hw (fun y hy => by simp [hout y hy])
    (fun y hy => (by rw [latLap_sub, hL y hy, sub_self] : latLap w (u - v) y = 0).le) z
  have h2 := le_zero_of_latLap_nonpos (u := v - u) hw (fun y hy => by simp [hout y hy])
    (fun y hy => (by rw [latLap_sub, hL y hy, sub_self] : latLap w (v - u) y = 0).le) z
  simp only [Pi.sub_apply] at h1 h2
  linarith

/-- Extension by `0` from `Ω`. -/
def extZero (Ω : Finset (ℤ × ℤ)) (f : ↥Ω → ℝ) (z : ℤ × ℤ) : ℝ := if h : z ∈ Ω then f ⟨z, h⟩ else 0

theorem extZero_add (Ω : Finset (ℤ × ℤ)) (f g : ↥Ω → ℝ) : extZero Ω (f + g) = extZero Ω f + extZero Ω g := by
  funext z
  simp only [extZero, Pi.add_apply]
  split_ifs <;> simp

theorem extZero_smul (Ω : Finset (ℤ × ℤ)) (c : ℝ) (f : ↥Ω → ℝ) : extZero Ω (c • f) = c • extZero Ω f := by
  funext z
  simp only [extZero, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `latLap w` on functions on `Ω`: extend by `0`, apply, restrict. -/
def dirLap (w : ℤ × ℤ → Fin 6 → ℝ) (Ω : Finset (ℤ × ℤ)) : (↥Ω → ℝ) →ₗ[ℝ] (↥Ω → ℝ) where
  toFun f y := latLap w (extZero Ω f) y
  map_add' f g := by
    funext y
    simp only [Pi.add_apply, extZero_add, latLap_add]
  map_smul' c f := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, extZero_smul, latLap_smul]

theorem dirLap_injective {Ω : Finset (ℤ × ℤ)} {w : ℤ × ℤ → Fin 6 → ℝ} (hw : ∀ z ∈ Ω, ∀ j, 0 < w z j) :
    Function.Injective (dirLap w Ω) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have h0 : extZero Ω f = 0 := eq_of_latLap_eq hw (fun z hz => by simp [extZero, hz]) fun z hz => by
    have h := congrFun hf ⟨z, hz⟩
    simp only [dirLap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h
    rw [h]
    simp [latLap]
  funext y
  simpa [extZero, y.2] using congrFun h0 y

/-- **The Dirichlet problem** on a finite set `Ω` with weights positive there: some `u`, `0` off `Ω`, has
`latLap w u = g` on `Ω`. -/
theorem exists_dirichlet {Ω : Finset (ℤ × ℤ)} {w : ℤ × ℤ → Fin 6 → ℝ} (hw : ∀ z ∈ Ω, ∀ j, 0 < w z j)
    (g : ℤ × ℤ → ℝ) : ∃ u : ℤ × ℤ → ℝ, (∀ z ∉ Ω, u z = 0) ∧ ∀ z ∈ Ω, latLap w u z = g z := by
  obtain ⟨f, hf⟩ := LinearMap.injective_iff_surjective.1 (dirLap_injective hw) fun y : ↥Ω => g y
  refine ⟨extZero Ω f, fun z hz => by simp [extZero, hz], fun z hz => ?_⟩
  have h := congrFun hf ⟨z, hz⟩
  simpa [dirLap] using h

/-- A function `0` off `Ω` with `latLap w u ≥ 0` on `Ω` is nonnegative. -/
theorem nonneg_of_latLap_nonneg {Ω : Finset (ℤ × ℤ)} {w : ℤ × ℤ → Fin 6 → ℝ} {u : ℤ × ℤ → ℝ}
    (hw : ∀ z ∈ Ω, ∀ j, 0 < w z j) (hu : ∀ z ∉ Ω, u z = 0) (hL : ∀ z ∈ Ω, 0 ≤ latLap w u z) (z : ℤ × ℤ) :
    0 ≤ u z := by
  have h := le_zero_of_latLap_nonpos (u := (-1 : ℝ) • u) hw (fun y hy => by simp [hu y hy])
    (fun y hy => by rw [latLap_smul]; linarith [hL y hy]) z
  simp only [Pi.smul_apply, smul_eq_mul] at h
  linarith

/-- **The Green column is largest at its pole**: `0` off `Ω` and `latLap w φ = δ_y` on `Ω`. -/
theorem le_self_of_latLap {Ω : Finset (ℤ × ℤ)} {w : ℤ × ℤ → Fin 6 → ℝ} {φ : ℤ × ℤ → ℝ} {y : ℤ × ℤ}
    (hw : ∀ z ∈ Ω, ∀ j, 0 < w z j) (hφ : ∀ z ∉ Ω, φ z = 0)
    (hL : ∀ z ∈ Ω, latLap w φ z = if z = y then 1 else 0) (z : ℤ × ℤ) : φ z ≤ φ y := by
  have hnn : ∀ x, 0 ≤ φ x := nonneg_of_latLap_nonneg hw hφ fun x hx => by
    rw [hL x hx]
    split_ifs <;> norm_num
  have h : φ z - φ y ≤ 0 := le_zero_of_latLap_nonpos (Ω := Ω.erase y) (u := fun x => φ x - φ y)
    (fun x hx j => hw x (Finset.mem_of_mem_erase hx) j)
    (fun x hx => by
      by_cases hxy : x = y
      · simp [hxy]
      · have hxΩ : x ∉ Ω := fun h => hx (Finset.mem_erase.2 ⟨hxy, h⟩)
        simp only [hφ x hxΩ]
        linarith [hnn y])
    (fun x hx => by
      obtain ⟨hxy, hxΩ⟩ := Finset.mem_erase.1 hx
      exact (by rw [latLap_sub_const, hL x hxΩ, if_neg hxy] : latLap w (fun x => φ x - φ y) x = 0).le) z
  linarith

/-! ## Directed edges -/

theorem ustep_add_add_three (y : ℤ × ℤ) (j : Fin 6) : y + ustep j + ustep (j + 3) = y := by
  rw [add_assoc, ustep_add_ustep_add_three, add_zero]

theorem fin_add_three_add_three (j : Fin 6) : j + 3 + 3 = j := by
  revert j
  decide

/-- The reverse of the directed edge from `y` to `y + ustep j`. -/
def revE (e : (ℤ × ℤ) × Fin 6) : (ℤ × ℤ) × Fin 6 := (e.1 + ustep e.2, e.2 + 3)

theorem revE_revE (e : (ℤ × ℤ) × Fin 6) : revE (revE e) = e := by
  obtain ⟨y, j⟩ := e
  simp only [revE, ustep_add_add_three, fin_add_three_add_three]

/-- Sums over directed edges are unchanged by reversal. -/
theorem finsum_revE (g : (ℤ × ℤ) × Fin 6 → ℝ) : ∑ᶠ e, g (revE e) = ∑ᶠ e, g e :=
  finsum_comp_equiv (Function.Involutive.toPerm revE revE_revE)

theorem finite_support_revE {g : (ℤ × ℤ) × Fin 6 → ℝ} (hg : (Function.support g).Finite) :
    (Function.support fun e => g (revE e)).Finite :=
  (hg.image revE).subset fun e he => ⟨revE e, he, revE_revE e⟩

/-- A function on directed edges is finitely supported if it vanishes on the edges with neither end in a finite
set. -/
theorem finite_support_of_mem {g : (ℤ × ℤ) × Fin 6 → ℝ} (S : Finset (ℤ × ℤ))
    (h : ∀ e : (ℤ × ℤ) × Fin 6, g e ≠ 0 → e.1 ∈ S ∨ e.1 + ustep e.2 ∈ S) : (Function.support g).Finite := by
  have hS : ((S ×ˢ (Finset.univ : Finset (Fin 6)) : Finset ((ℤ × ℤ) × Fin 6)) : Set ((ℤ × ℤ) × Fin 6)).Finite :=
    Finset.finite_toSet _
  refine (hS.union (hS.image revE)).subset fun e he => ?_
  rcases h e he with h1 | h2
  · left
    simp [h1]
  · right
    exact ⟨revE e, by simp [revE, h2], revE_revE e⟩

theorem finite_support_of_fst {g : (ℤ × ℤ) × Fin 6 → ℝ} (S : Finset (ℤ × ℤ))
    (h : ∀ e : (ℤ × ℤ) × Fin 6, e.1 ∉ S → g e = 0) : (Function.support g).Finite :=
  finite_support_of_mem S fun e he => Or.inl (by by_contra h'; exact he (h e h'))

theorem finite_support_of_flow {F : ℤ × ℤ → Fin 6 → ℝ}
    (hF : (Function.support fun e : (ℤ × ℤ) × Fin 6 => F e.1 e.2).Finite) {g : (ℤ × ℤ) × Fin 6 → ℝ}
    (h : ∀ e : (ℤ × ℤ) × Fin 6, F e.1 e.2 = 0 → g e = 0) : (Function.support g).Finite :=
  hF.subset fun e he => Function.mem_support.2 fun h0 => he (h e h0)

/-- A finitely supported sum over directed edges, summed by points. -/
theorem finsum_pair {g : (ℤ × ℤ) × Fin 6 → ℝ} (hg : (Function.support g).Finite) :
    ∑ᶠ e, g e = ∑ᶠ y, ∑ j, g (y, j) := by
  rw [finsum_curry g hg]
  exact finsum_congr fun y => finsum_eq_sum_of_fintype _

theorem finsum_le_finsum_of {α : Type*} {f g : α → ℝ} (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) (h : ∀ a, f a ≤ g a) : ∑ᶠ a, f a ≤ ∑ᶠ a, g a := by
  classical
  rw [finsum_eq_sum_of_support_subset f (s := hf.toFinset ∪ hg.toFinset)
      fun a ha => Finset.mem_coe.2 (Finset.mem_union_left _ (hf.mem_toFinset.2 ha)),
    finsum_eq_sum_of_support_subset g (s := hf.toFinset ∪ hg.toFinset)
      fun a ha => Finset.mem_coe.2 (Finset.mem_union_right _ (hg.mem_toFinset.2 ha))]
  exact Finset.sum_le_sum fun a _ => h a

/-! ## Summation by parts and the energy -/

/-- **Summation by parts** for symmetric weights: for `u` zero off a finite set,
`Σ_y u(y) (latLap w v)(y) = ½ Σ_{y, j} w(y, j) (u(y) − u(y + e_j)) (v(y) − v(y + e_j))`. -/
theorem finsum_mul_latLap {Ω : Finset (ℤ × ℤ)} {w : ℤ × ℤ → Fin 6 → ℝ} {u : ℤ × ℤ → ℝ}
    (hsymm : ∀ y j, w (y + ustep j) (j + 3) = w y j) (hu : ∀ y ∉ Ω, u y = 0) (v : ℤ × ℤ → ℝ) :
    ∑ᶠ y, u y * latLap w v y = 1 / 2 * ∑ᶠ e : (ℤ × ℤ) × Fin 6,
      w e.1 e.2 * (u e.1 - u (e.1 + ustep e.2)) * (v e.1 - v (e.1 + ustep e.2)) := by
  let A : (ℤ × ℤ) × Fin 6 → ℝ := fun e => u e.1 * (w e.1 e.2 * (v e.1 - v (e.1 + ustep e.2)))
  have hA : (Function.support A).Finite := finite_support_of_fst Ω fun e he => by simp [A, hu _ he]
  have h1 : ∑ᶠ y, u y * latLap w v y = ∑ᶠ e, A e := by
    rw [finsum_pair hA]
    exact finsum_congr fun y => by simp only [A, latLap, Finset.mul_sum]
  have hrev : ∀ e, A (revE e) = -(u (e.1 + ustep e.2) * (w e.1 e.2 * (v e.1 - v (e.1 + ustep e.2)))) := by
    rintro ⟨y, j⟩
    simp only [A, revE, hsymm, ustep_add_add_three]
    ring
  have h2 : ∑ᶠ e, A e + ∑ᶠ e, A (revE e) = ∑ᶠ e : (ℤ × ℤ) × Fin 6,
      w e.1 e.2 * (u e.1 - u (e.1 + ustep e.2)) * (v e.1 - v (e.1 + ustep e.2)) := by
    rw [← finsum_add_distrib hA (finite_support_revE hA)]
    exact finsum_congr fun e => by rw [hrev e]; simp only [A]; ring
  have h3 := finsum_revE A
  rw [h1]
  linarith

/-- The energy `½ Σ_{y, j} w(y, j) (ψ(y) − ψ(y + e_j))²`, each edge counted from both ends. -/
def latEnergy (w : ℤ × ℤ → Fin 6 → ℝ) (ψ : ℤ × ℤ → ℝ) : ℝ :=
  1 / 2 * ∑ᶠ e : (ℤ × ℤ) × Fin 6, w e.1 e.2 * (ψ e.1 - ψ (e.1 + ustep e.2)) ^ 2

theorem finsum_mul_latLap_self {Ω : Finset (ℤ × ℤ)} {w : ℤ × ℤ → Fin 6 → ℝ} {ψ : ℤ × ℤ → ℝ}
    (hsymm : ∀ y j, w (y + ustep j) (j + 3) = w y j) (hψ : ∀ y ∉ Ω, ψ y = 0) :
    ∑ᶠ y, ψ y * latLap w ψ y = latEnergy w ψ := by
  rw [finsum_mul_latLap hsymm hψ ψ, latEnergy]
  congr 1
  exact finsum_congr fun e => by ring

/-- The divergence of a flow `F` on directed edges: what leaves `y` less what arrives. -/
def latDiv (F : ℤ × ℤ → Fin 6 → ℝ) (y : ℤ × ℤ) : ℝ := ∑ j, (F y j - F (y + ustep j) (j + 3))

/-- Summation by parts for a flow: for `ψ` zero off a finite set, `Σ_y ψ(y) (latDiv F)(y) =
Σ_{y, j} F(y, j) (ψ(y) − ψ(y + e_j))`. -/
theorem finsum_mul_latDiv {Ω : Finset (ℤ × ℤ)} {ψ : ℤ × ℤ → ℝ} (hψ : ∀ y ∉ Ω, ψ y = 0) (F : ℤ × ℤ → Fin 6 → ℝ) :
    ∑ᶠ y, ψ y * latDiv F y = ∑ᶠ e : (ℤ × ℤ) × Fin 6, F e.1 e.2 * (ψ e.1 - ψ (e.1 + ustep e.2)) := by
  let P : (ℤ × ℤ) × Fin 6 → ℝ := fun e => ψ e.1 * F e.1 e.2
  let Q : (ℤ × ℤ) × Fin 6 → ℝ := fun e => ψ e.1 * F (e.1 + ustep e.2) (e.2 + 3)
  have hP : (Function.support P).Finite := finite_support_of_fst Ω fun e he => by simp [P, hψ _ he]
  have hQ : (Function.support Q).Finite := finite_support_of_fst Ω fun e he => by simp [Q, hψ _ he]
  have hPQ : (Function.support fun e => P e - Q e).Finite :=
    finite_support_of_fst Ω fun e he => by simp [P, Q, hψ _ he]
  have hR : (Function.support fun e : (ℤ × ℤ) × Fin 6 => ψ (e.1 + ustep e.2) * F e.1 e.2).Finite :=
    finite_support_of_mem Ω fun e he => Or.inr (by by_contra h; exact he (by simp [hψ _ h]))
  have h1 : ∑ᶠ y, ψ y * latDiv F y = ∑ᶠ e, P e - ∑ᶠ e, Q e := by
    rw [← finsum_sub_distrib hP hQ, finsum_pair hPQ]
    exact finsum_congr fun y => by simp only [P, Q, latDiv, Finset.mul_sum, mul_sub]
  have h2 : ∑ᶠ e, Q e = ∑ᶠ e : (ℤ × ℤ) × Fin 6, ψ (e.1 + ustep e.2) * F e.1 e.2 := by
    rw [← finsum_revE Q]
    exact finsum_congr fun e => by simp only [Q, revE, ustep_add_add_three, fin_add_three_add_three]
  rw [h1, h2, ← finsum_sub_distrib hP hR]
  exact finsum_congr fun e => by simp only [P]; ring

/-! ## Thomson's principle -/

theorem mul_le_half_add {f d w : ℝ} (hw : 0 < w) : f * d ≤ 1 / 2 * (f ^ 2 / w) + 1 / 2 * (w * d ^ 2) := by
  have h : 0 ≤ (f - w * d) ^ 2 / w := div_nonneg (sq_nonneg _) hw.le
  have e : 1 / 2 * (f ^ 2 / w) + 1 / 2 * (w * d ^ 2) - f * d = 1 / 2 * ((f - w * d) ^ 2 / w) := by
    field_simp
    ring
  linarith

/-- **Thomson's principle**: for symmetric positive weights, `ψ` zero off a finite set `Ω`, and a finitely supported
flow `F` carried by each edge one way only, with `latDiv F = latLap w ψ` on `Ω`, the energy of `ψ` is at most
`Σ_{y, j} F(y, j)²/w(y, j)`. The flow may leave `Ω`. -/
theorem latEnergy_le_flow {Ω : Finset (ℤ × ℤ)} {w : ℤ × ℤ → Fin 6 → ℝ} {ψ : ℤ × ℤ → ℝ} {F : ℤ × ℤ → Fin 6 → ℝ}
    (hsymm : ∀ y j, w (y + ustep j) (j + 3) = w y j) (hpos : ∀ y j, 0 < w y j) (hψ : ∀ y ∉ Ω, ψ y = 0)
    (hF : (Function.support fun e : (ℤ × ℤ) × Fin 6 => F e.1 e.2).Finite)
    (hF1 : ∀ y j, F y j = 0 ∨ F (y + ustep j) (j + 3) = 0) (hdiv : ∀ y ∈ Ω, latLap w ψ y = latDiv F y) :
    latEnergy w ψ ≤ ∑ᶠ e : (ℤ × ℤ) × Fin 6, F e.1 e.2 ^ 2 / w e.1 e.2 := by
  have h1 : latEnergy w ψ = ∑ᶠ e : (ℤ × ℤ) × Fin 6, F e.1 e.2 * (ψ e.1 - ψ (e.1 + ustep e.2)) := by
    rw [← finsum_mul_latLap_self hsymm hψ, ← finsum_mul_latDiv hψ F]
    refine finsum_congr fun y => ?_
    by_cases hy : y ∈ Ω
    · rw [hdiv y hy]
    · simp [hψ y hy]
  let G : (ℤ × ℤ) × Fin 6 → ℝ := fun e => w e.1 e.2 * (ψ e.1 - ψ (e.1 + ustep e.2)) ^ 2
  let I : (ℤ × ℤ) × Fin 6 → ℝ := fun e => if F e.1 e.2 = 0 then 0 else 1
  have hE : latEnergy w ψ = 1 / 2 * ∑ᶠ e, G e := rfl
  have hG : (Function.support G).Finite := finite_support_of_mem Ω fun e he => by
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    exact he (by simp [G, hψ _ h1, hψ _ h2])
  have hIG : (Function.support fun e => I e * G e).Finite :=
    finite_support_of_flow hF fun e h0 => by simp [I, h0]
  have hpt : ∀ e : (ℤ × ℤ) × Fin 6, F e.1 e.2 * (ψ e.1 - ψ (e.1 + ustep e.2)) ≤
      1 / 2 * (F e.1 e.2 ^ 2 / w e.1 e.2) + 1 / 2 * (I e * G e) := by
    intro e
    by_cases hf : F e.1 e.2 = 0
    · simp [I, G, hf]
    · simp only [I, G, if_neg hf, one_mul]
      exact mul_le_half_add (hpos _ _)
  have hFw : (Function.support fun e : (ℤ × ℤ) × Fin 6 => 1 / 2 * (F e.1 e.2 ^ 2 / w e.1 e.2)).Finite :=
    finite_support_of_flow hF fun e h0 => by simp [h0]
  have hIG2 : (Function.support fun e => 1 / 2 * (I e * G e)).Finite :=
    finite_support_of_flow hF fun e h0 => by simp [I, h0]
  have hFd : (Function.support fun e : (ℤ × ℤ) × Fin 6 => F e.1 e.2 * (ψ e.1 - ψ (e.1 + ustep e.2))).Finite :=
    finite_support_of_flow hF fun e h0 => by simp [h0]
  have h2 : ∑ᶠ e : (ℤ × ℤ) × Fin 6, F e.1 e.2 * (ψ e.1 - ψ (e.1 + ustep e.2)) ≤
      1 / 2 * ∑ᶠ e : (ℤ × ℤ) × Fin 6, F e.1 e.2 ^ 2 / w e.1 e.2 + 1 / 2 * ∑ᶠ e, I e * G e := by
    rw [mul_finsum, mul_finsum, ← finsum_add_distrib hFw hIG2]
    exact finsum_le_finsum_of hFd ((hFw.union hIG2).subset (Function.support_add _ _)) hpt
  have hGrev : ∀ e, G (revE e) = G e := by
    rintro ⟨y, j⟩
    simp only [G, revE, hsymm, ustep_add_add_three]
    ring
  have hI : ∀ e, I e + I (revE e) ≤ 1 := by
    rintro ⟨y, j⟩
    simp only [I, revE]
    rcases hF1 y j with h | h
    · rw [if_pos h]
      split_ifs <;> norm_num
    · rw [if_pos h]
      split_ifs <;> norm_num
  have hGnn : ∀ e, 0 ≤ G e := fun e => mul_nonneg (hpos _ _).le (sq_nonneg _)
  have h3 : ∑ᶠ e, I e * G e + ∑ᶠ e, I (revE e) * G (revE e) ≤ ∑ᶠ e, G e := by
    rw [← finsum_add_distrib hIG (finite_support_revE hIG)]
    refine finsum_le_finsum_of ((hIG.union (finite_support_revE hIG)).subset (Function.support_add _ _)) hG
      fun e => ?_
    rw [hGrev e]
    nlinarith [mul_nonneg (sub_nonneg.2 (hI e)) (hGnn e)]
  have h4 : ∑ᶠ e, I (revE e) * G (revE e) = ∑ᶠ e, I e * G e := finsum_revE fun e => I e * G e
  linarith

/-! ## The voltage bound -/

theorem finsum_mul_ite_eq (f : ℤ × ℤ → ℝ) (y : ℤ × ℤ) :
    ∑ᶠ x, f x * (if x = y then (1 : ℝ) else 0) = f y := by
  rw [finsum_eq_single (fun x => f x * if x = y then (1 : ℝ) else 0) y fun x hx => by simp [hx]]
  simp

theorem finite_support_mul_ite (f : ℤ × ℤ → ℝ) (y₀ : ℤ × ℤ) :
    (Function.support fun y => f y * if y = y₀ then (1 : ℝ) else 0).Finite :=
  (Set.finite_singleton y₀).subset fun y hy => by
    rw [Set.mem_singleton_iff]
    by_contra h
    exact (Function.mem_support.1 hy) (by simp [h])

/-- **The voltage bound** (nw113 (14) with Thomson's principle): for symmetric positive weights, the Green column `φ`
with pole `0` on `Ω` and a finitely supported flow from `0` to `z` (divergence `δ₀ − δ_z` on `Ω`) carried by each edge
one way only, `φ(0) − φ(z)` is at most the flow's energy. No symmetry of the Green matrix: the column `φ_z` with pole
`z` has `φ_z(0) ≤ φ_z(z)`. -/
theorem sub_le_flowEnergy {Ω : Finset (ℤ × ℤ)} {w : ℤ × ℤ → Fin 6 → ℝ} {φ : ℤ × ℤ → ℝ}
    {F : ℤ × ℤ → Fin 6 → ℝ} {z : ℤ × ℤ}
    (hsymm : ∀ y j, w (y + ustep j) (j + 3) = w y j) (hpos : ∀ y j, 0 < w y j)
    (hφ : ∀ y ∉ Ω, φ y = 0) (hLφ : ∀ y ∈ Ω, latLap w φ y = if y = 0 then 1 else 0)
    (hF : (Function.support fun e : (ℤ × ℤ) × Fin 6 => F e.1 e.2).Finite)
    (hF1 : ∀ y j, F y j = 0 ∨ F (y + ustep j) (j + 3) = 0)
    (hdiv : ∀ y ∈ Ω, latDiv F y = (if y = 0 then 1 else 0) - if y = z then 1 else 0) :
    φ 0 - φ z ≤ ∑ᶠ e : (ℤ × ℤ) × Fin 6, F e.1 e.2 ^ 2 / w e.1 e.2 := by
  have hw : ∀ y ∈ Ω, ∀ j, 0 < w y j := fun y _ j => hpos y j
  obtain ⟨φz, hφz, hLφz⟩ : ∃ u : ℤ × ℤ → ℝ, (∀ y ∉ Ω, u y = 0) ∧
      ∀ y ∈ Ω, latLap w u y = if y = z then 1 else 0 := exists_dirichlet hw _
  have hmax := le_self_of_latLap hw hφz hLφz 0
  have hψ : ∀ y ∉ Ω, (φ - φz) y = 0 := fun y hy => by simp [hφ y hy, hφz y hy]
  have hLψ : ∀ y ∈ Ω, latLap w (φ - φz) y = latDiv F y := fun y hy => by
    rw [latLap_sub, hLφ y hy, hLφz y hy, hdiv y hy]
  have hT := latEnergy_le_flow hsymm hpos hψ hF hF1 hLψ
  have hE : latEnergy w (φ - φz) = (φ - φz) 0 - (φ - φz) z := by
    rw [← finsum_mul_latLap_self hsymm hψ]
    have hpt : ∀ y, (φ - φz) y * latLap w (φ - φz) y =
        (φ - φz) y * (if y = 0 then 1 else 0) - (φ - φz) y * (if y = z then 1 else 0) := fun y => by
      by_cases hy : y ∈ Ω
      · rw [hLψ y hy, hdiv y hy, mul_sub]
      · simp [hφ y hy, hφz y hy]
    rw [finsum_congr hpt, finsum_sub_distrib (finite_support_mul_ite (φ - φz) 0)
      (finite_support_mul_ite (φ - φz) z), finsum_mul_ite_eq, finsum_mul_ite_eq]
  simp only [Pi.sub_apply] at hE
  linarith

/-- The voltage bound for `v` zero off `Ω` with `latLap w v = −c δ₀` on `Ω`, `c > 0`: `v = −c φ`. -/
theorem sub_le_mul_flowEnergy {Ω : Finset (ℤ × ℤ)} {w : ℤ × ℤ → Fin 6 → ℝ} {v : ℤ × ℤ → ℝ} {c : ℝ}
    {F : ℤ × ℤ → Fin 6 → ℝ} {z : ℤ × ℤ}
    (hsymm : ∀ y j, w (y + ustep j) (j + 3) = w y j) (hpos : ∀ y j, 0 < w y j) (hc : 0 < c)
    (hv : ∀ y ∉ Ω, v y = 0) (hLv : ∀ y ∈ Ω, latLap w v y = if y = 0 then -c else 0)
    (hF : (Function.support fun e : (ℤ × ℤ) × Fin 6 => F e.1 e.2).Finite)
    (hF1 : ∀ y j, F y j = 0 ∨ F (y + ustep j) (j + 3) = 0)
    (hdiv : ∀ y ∈ Ω, latDiv F y = (if y = 0 then 1 else 0) - if y = z then 1 else 0) :
    v z - v 0 ≤ c * ∑ᶠ e : (ℤ × ℤ) × Fin 6, F e.1 e.2 ^ 2 / w e.1 e.2 := by
  have key := sub_le_flowEnergy (φ := (-c⁻¹) • v) hsymm hpos (fun y hy => by simp [hv y hy])
    (fun y hy => by
      rw [latLap_smul, hLv y hy]
      split_ifs
      · rw [neg_mul_neg, inv_mul_cancel₀ hc.ne']
      · rw [mul_zero]) hF hF1 hdiv
  simp only [Pi.smul_apply, smul_eq_mul] at key
  have e : v z - v 0 = c * (-c⁻¹ * v 0 - -c⁻¹ * v z) := by
    linear_combination (v 0 - v z) * mul_inv_cancel₀ hc.ne'
  rw [e]
  exact mul_le_mul_of_nonneg_left key hc.le

/-! ## Part 1's rows -/

/-- The lift of part 1's finite row vanishes off the disk `a + b < R`. -/
theorem latLift_eq_zero_of_isMarginRow {d R : ℕ} {x : ConeLabel → ℝ} (h : FinMargin.IsMarginRow d R x)
    {z : ℤ × ℤ} (hz : R ≤ latNorm z) : latLift (rowPos x) z = 0 := by
  unfold latLift rowPos
  exact h.pin 0 _ _ hz

/-- **The row's bound in flow form**: for part 1's finite row `x` at `d = 4, 5` and a finitely supported flow from
`0` to `(a, b)` on the disk `a + b < R` (divergence `δ₀ − δ_{(a, b)}` there) carried by each edge one way only, the
row less its apex value at `(k, a, b)` is at most `(12π/d − 2π)/sin (gapOf d)` times the flow's energy `Σ F²`. -/
theorem sub_apex_le_flowEnergy {d R : ℕ} (hd : d = 4 ∨ d = 5) {x : ConeLabel → ℝ} (h : FinMargin.IsMarginRow d R x)
    (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) {F : ℤ × ℤ → Fin 6 → ℝ}
    (hF : (Function.support fun e : (ℤ × ℤ) × Fin 6 => F e.1 e.2).Finite)
    (hF1 : ∀ y j, F y j = 0 ∨ F (y + ustep j) (j + 3) = 0)
    (hdiv : ∀ y ∈ latDisk R, latDiv F y = (if y = 0 then 1 else 0) - if y = secPt 0 a b then 1 else 0) :
    x (k, a, b) - x coneApex ≤
      (12 * π / d - 2 * π) / Real.sin (FinMargin.gapOf d) * ∑ᶠ e : (ℤ × ℤ) × Fin 6, F e.1 e.2 ^ 2 := by
  obtain ⟨-, -, hg0, hg2, -⟩ := margin_consts hd
  have hsin : 0 < Real.sin (FinMargin.gapOf d) :=
    Real.sin_pos_of_pos_of_lt_pi hg0 (hg2.trans_lt (by linarith [Real.pi_pos]))
  have hwlo : ∀ y j, Real.sin (FinMargin.gapOf d) ≤ avgW (latLift (rowPos x)) y j := fun y j =>
    (avgW_mem hd (isLatMargin_of_isMarginRow h) y j).1
  have hd0 : (0 : ℝ) < d := by rcases hd with rfl | rfl <;> norm_num
  have hd5 : (d : ℝ) ≤ 5 := by rcases hd with rfl | rfl <;> norm_num
  have hc : 0 < 12 * π / d - 2 * π := by
    rw [sub_pos, lt_div_iff₀ hd0]
    nlinarith [Real.pi_pos]
  have key := sub_le_mul_flowEnergy (Ω := latDisk R) (w := avgW (latLift (rowPos x))) (v := latLift (rowPos x))
    (z := secPt 0 a b) (avgW_symm _) (fun y j => hsin.trans_le (hwlo y j)) hc
    (fun y hy => latLift_eq_zero_of_isMarginRow h (not_lt.1 fun h' => hy (mem_latDisk.2 h')))
    (fun y hy => by
      by_cases h0 : y = 0
      · rw [if_pos h0, h0, latLap_zero_of_isMarginRow hd h]
        ring
      · rw [if_neg h0]
        exact latLap_eq_zero_of_isMarginRow hd h h0 (mem_latDisk.1 hy))
    hF hF1 hdiv
  have hxk : latLift (rowPos x) (secPt 0 a b) = x (k, a, b) := by
    simp only [latLift, rowPos, latPos_secPt 0 ha b, h.rot k a b]
  have hx0 : latLift (rowPos x) 0 = x coneApex := by
    simp only [latLift, rowPos, latPos_zero, coneApex]
  rw [hxk, hx0] at key
  calc x (k, a, b) - x coneApex
      ≤ (12 * π / d - 2 * π) * ∑ᶠ e : (ℤ × ℤ) × Fin 6, F e.1 e.2 ^ 2 / avgW (latLift (rowPos x)) e.1 e.2 := key
    _ ≤ (12 * π / d - 2 * π) * ((Real.sin (FinMargin.gapOf d))⁻¹ * ∑ᶠ e : (ℤ × ℤ) × Fin 6, F e.1 e.2 ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hc.le
        rw [mul_finsum]
        refine finsum_le_finsum_of (finite_support_of_flow hF fun e h0 => by simp [h0])
          (finite_support_of_flow hF fun e h0 => by simp [h0]) fun e => ?_
        rw [← div_eq_inv_mul]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hsin (hwlo _ _)
    _ = (12 * π / d - 2 * π) / Real.sin (FinMargin.gapOf d) * ∑ᶠ e : (ℤ × ℤ) × Fin 6, F e.1 e.2 ^ 2 := by
        ring

end

end FixedSep.LatGreen
