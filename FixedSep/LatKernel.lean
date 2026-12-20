import FixedSep.LatDefect
import FixedSep.LogBound

/-!
# E1b part 4, packet 15: the kernel

Step 6's (K), as `notes/e1-trial/E1B4-PLAN.md` §2 sets it out: some `g` has `L₀g = −πδ₀`, `g(0) = 0` and
`0 ≤ g(z) ≤ (π/w₀)(10 + 8 log(1 + N(z)))`.

On `latDisk R`, `L₀` has a Green column `φ` with pole `0` (`exists_dirichlet`). The rotation `Deck.rotZ 1` keeps the
disk (`mem_latDisk_rotZ_one`) and commutes with `L₀` (`latLap_comp_rotZ_one`), so `φ ∘ rotZ 1 = φ` by uniqueness
(`green_rotZ_one`), and `φ` takes the same value at `secPt s a b` for every sector `s` (`eq_secPt_zero_of_rotZ_one`). At
`secPt 0 a b = (a, b)` the voltage bound (`sub_le_flowEnergy`) with packet 7b's flow `logFlow a b`, of energy at most
`10 + 8 log(1 + a + b)` (`finsum_logFlow_sq_le`), gives `φ(0) − φ(z) ≤ (10 + 8 log(1 + N(z)))/w₀`, and the difference
is at least `0` since `φ` is largest at its pole (`le_self_of_latLap`) (`green_sub_le`). So `π(φ(0) − φ)` lies in the
product of the intervals `[0, (π/w₀)(10 + 8 log(1 + N(z)))]`, which is compact; a subsequence of these functions, one
for each radius, converges pointwise, and its limit is the kernel (`exists_kernel`), invariant under `rotZ 1` too.
-/

set_option autoImplicit false

namespace FixedSep.LatKernel

open FixedSep Seam LatDev LatLift AvgOp LatGreen LogBound LatDefect Filter Topology Fin.NatCast
open scoped Real

/-! ## The rotation -/

/-- An operator of constant weights commutes with the rotation `Deck.rotZ 1`, which takes `e_j` to `e_{j+1}`. -/
theorem latLap_comp_rotZ_one (c : ℝ) (f : ℤ × ℤ → ℝ) (z : ℤ × ℤ) :
    latLap (fun _ _ => c) (fun y => f (Deck.rotZ 1 y)) z = latLap (fun _ _ => c) f (Deck.rotZ 1 z) := by
  simp only [latLap, Deck.rotZ_add, Deck.rotZ_ustep]
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun j => rfl

theorem rotZ_one_eq_zero {z : ℤ × ℤ} : Deck.rotZ 1 z = 0 ↔ z = 0 := by
  obtain ⟨m, n⟩ := z
  have e : Deck.rotZ 1 (m, n) = (-n, m + n) := by
    ext <;> simp [Deck.rotZ, ustep]
  rw [e, Prod.ext_iff, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero]
  omega

theorem mem_latDisk_rotZ_one {R : ℕ} {z : ℤ × ℤ} : Deck.rotZ 1 z ∈ latDisk R ↔ z ∈ latDisk R := by
  simp only [mem_latDisk, latNorm, latPos_rotZ_one]

/-- A function invariant under `rotZ 1` takes the same value at `secPt s a b` for every sector `s`. -/
theorem eq_secPt_zero_of_rotZ_one {f : ℤ × ℤ → ℝ} (hf : ∀ z, f (Deck.rotZ 1 z) = f z) (s : Fin 6) (a b : ℕ) :
    f (secPt s a b) = f (secPt 0 a b) := by
  have h : ∀ n : ℕ, f (secPt (n : Fin 6) a b) = f (secPt 0 a b) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.cast_succ, ← Deck.rotZ_secPt 1 (n : Fin 6) a b, hf, ih]
  simpa using h s

/-! ## The Green columns -/

/-- The Green column of `L₀` on `latDisk R` with pole `0` is invariant under `rotZ 1`: the rotation keeps the disk and
commutes with `L₀`, and the Dirichlet problem has one solution (`eq_of_latLap_eq`). -/
theorem green_rotZ_one {R : ℕ} {φ : ℤ × ℤ → ℝ} (hφ : ∀ z ∉ latDisk R, φ z = 0)
    (hL : ∀ z ∈ latDisk R, latLap (fun _ _ => latW₀) φ z = if z = 0 then 1 else 0) (z : ℤ × ℤ) :
    φ (Deck.rotZ 1 z) = φ z := by
  have h := eq_of_latLap_eq (Ω := latDisk R) (w := fun _ _ => latW₀) (u := fun y => φ (Deck.rotZ 1 y)) (v := φ)
    (fun _ _ _ => latW₀_pos)
    (fun y hy => by show φ (Deck.rotZ 1 y) = φ y; rw [hφ y hy, hφ _ (mt mem_latDisk_rotZ_one.1 hy)])
    fun y hy => by
      rw [latLap_comp_rotZ_one, hL _ (mem_latDisk_rotZ_one.2 hy), hL y hy]
      simp only [rotZ_one_eq_zero]
  exact congrFun h z

/-- The voltage bound with packet 7b's flow from `0` to `(a, b)`: `φ(0) − φ(a, b) ≤ (10 + 8 log(1 + a + b))/w₀`. -/
theorem green_sub_le_natPt {R : ℕ} {φ : ℤ × ℤ → ℝ} (hφ : ∀ z ∉ latDisk R, φ z = 0)
    (hL : ∀ z ∈ latDisk R, latLap (fun _ _ => latW₀) φ z = if z = 0 then 1 else 0) {a b : ℕ} (hD : 1 ≤ a + b) :
    φ 0 - φ ((a : ℤ), (b : ℤ)) ≤ (10 + 8 * Real.log (1 + a + b)) / latW₀ := by
  have key := sub_le_flowEnergy (Ω := latDisk R) (w := fun _ _ => latW₀) (F := logFlow a b)
    (z := ((a : ℤ), (b : ℤ))) (fun _ _ => rfl) (fun _ _ => latW₀_pos) hφ hL (finite_support_logFlow a b)
    (logFlow_hF1 a b) fun y _ => latDiv_logFlow hD y
  refine key.trans ?_
  simp only [div_eq_mul_inv]
  rw [← finsum_mul]
  exact mul_le_mul_of_nonneg_right (finsum_logFlow_sq_le hD) (inv_nonneg.2 latW₀_pos.le)

/-- **The logarithmic bound** on the Green column: `0 ≤ φ(0) − φ(z) ≤ (10 + 8 log(1 + N(z)))/w₀` for every `z`. -/
theorem green_sub_le {R : ℕ} {φ : ℤ × ℤ → ℝ} (hφ : ∀ z ∉ latDisk R, φ z = 0)
    (hL : ∀ z ∈ latDisk R, latLap (fun _ _ => latW₀) φ z = if z = 0 then 1 else 0) (z : ℤ × ℤ) :
    0 ≤ φ 0 - φ z ∧ φ 0 - φ z ≤ (10 + 8 * Real.log (1 + latNorm z)) / latW₀ := by
  refine ⟨sub_nonneg.2 (le_self_of_latLap (fun _ _ _ => latW₀_pos) hφ hL z), ?_⟩
  by_cases hz : z = 0
  · rw [hz, sub_self, latNorm_zero, Nat.cast_zero, add_zero, Real.log_one, mul_zero, add_zero]
    exact div_nonneg (by norm_num) latW₀_pos.le
  · obtain ⟨s, a, b, ha, rfl⟩ := exists_secPt_of_ne_zero hz
    rw [eq_secPt_zero_of_rotZ_one (green_rotZ_one hφ hL) s a b, latNorm_secPt s ha b, (secPt_vals a b).1]
    push_cast
    rw [← add_assoc]
    exact green_sub_le_natPt hφ hL (by omega)

/-! ## The limit -/

/-- `L₀ (π(φ(0) − φ)) = −π L₀φ`. -/
theorem latLap_pi_sub (c : ℝ) (φ : ℤ × ℤ → ℝ) (z : ℤ × ℤ) :
    latLap (fun _ _ => c) (fun y => π * (φ 0 - φ y)) z = -π * latLap (fun _ _ => c) φ z := by
  simp only [latLap, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **(K)**, the kernel: some `g` has `L₀g = −πδ₀`, `g(0) = 0` and `0 ≤ g(z) ≤ (π/w₀)(10 + 8 log(1 + N(z)))`, and is
invariant under `rotZ 1`. It is a pointwise limit of `π(φ_R(0) − φ_R)` along a subsequence of radii, `φ_R` the Green
column of `L₀` on `latDisk R` with pole `0`. -/
theorem exists_kernel : ∃ g : ℤ × ℤ → ℝ, (∀ z, latLap (fun _ _ => latW₀) g z = if z = 0 then -π else 0) ∧
    g 0 = 0 ∧ (∀ z, 0 ≤ g z ∧ g z ≤ π / latW₀ * (10 + 8 * Real.log (1 + latNorm z))) ∧
    ∀ z, g (Deck.rotZ 1 z) = g z := by
  choose φ hφ hL using fun R : ℕ => exists_dirichlet (Ω := latDisk R) (w := fun _ _ => latW₀)
    (fun _ _ _ => latW₀_pos) fun z => if z = 0 then (1 : ℝ) else 0
  have ha : ∀ R z, π * (φ R 0 - φ R z) ∈ Set.Icc 0 (π / latW₀ * (10 + 8 * Real.log (1 + latNorm z))) :=
    fun R z => by
      obtain ⟨h0, h1⟩ := green_sub_le (hφ R) (hL R) z
      refine ⟨mul_nonneg Real.pi_pos.le h0, ?_⟩
      calc π * (φ R 0 - φ R z) ≤ π * ((10 + 8 * Real.log (1 + latNorm z)) / latW₀) :=
            mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
        _ = π / latW₀ * (10 + 8 * Real.log (1 + latNorm z)) := by ring
  have hK : IsCompact (Set.univ.pi fun z : ℤ × ℤ =>
      Set.Icc 0 (π / latW₀ * (10 + 8 * Real.log (1 + latNorm z)))) :=
    isCompact_univ_pi fun z => isCompact_Icc
  obtain ⟨g, -, ψ, hψ, hlim⟩ := hK.tendsto_subseq (x := fun R z => π * (φ R 0 - φ R z))
    fun R => Set.mem_univ_pi.2 (ha R)
  have hpt : ∀ z, Tendsto (fun m => π * (φ (ψ m) 0 - φ (ψ m) z)) atTop (𝓝 (g z)) :=
    tendsto_pi_nhds.1 hlim
  refine ⟨g, fun z => ?_, ?_, fun z => ⟨ge_of_tendsto' (hpt z) fun m => (ha _ z).1,
    le_of_tendsto' (hpt z) fun m => (ha _ z).2⟩, fun z => ?_⟩
  · have hLm : Tendsto (fun m => latLap (fun _ _ => latW₀) (fun y => π * (φ (ψ m) 0 - φ (ψ m) y)) z) atTop
        (𝓝 (latLap (fun _ _ => latW₀) g z)) := by
      simp only [latLap]
      exact tendsto_finset_sum _ fun j _ => ((hpt z).sub (hpt (z + ustep j))).const_mul latW₀
    refine tendsto_nhds_unique hLm (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop (latNorm z)] with m hm
    have hz : z ∈ latDisk (ψ m) := mem_latDisk.2 (hm.trans_le (hψ.id_le m))
    rw [latLap_pi_sub, hL _ z hz]
    split_ifs <;> ring
  · exact tendsto_nhds_unique (hpt 0) (by simp only [sub_self, mul_zero]; exact tendsto_const_nhds)
  · exact tendsto_nhds_unique (hpt (Deck.rotZ 1 z)) ((hpt z).congr fun m => by
      rw [green_rotZ_one (hφ _) (hL _) z])

end FixedSep.LatKernel
