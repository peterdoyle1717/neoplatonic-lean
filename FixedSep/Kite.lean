import FixedSep.Deck
import FixedSep.ConeChart

/-!
# The kite lemma (B2, part 3)

At a cone point `o` of degree at most five, if every other vertex within flat distance `M` of `o`
has degree six, no quadrant label of norm below `M` is `o`: the hypothesis `hret` of the cone
charts follows from `hcone`.

Take a shortest return `devQuad o k a b = o`, at the lattice point `p` of norm `ℓ = ‖latPt a b‖`.
The rotation `h y = rotZ r (y - p)` sends `p` to `0`, which has the same label `o`, and for the
right `r` it also matches one neighbour of `p` with a neighbour of `0`. On the kite of points `y`
with `y` and `h y` in the open upper half-disc of radius `ℓ` the labels are degree-six vertices of
a lattice chart, so the agreement `φ (h y) = φ y` spreads from star to star along lattice
segments, to a point `y*` with `h y* = y*` or `h y* = y* + ustep i`; there the star of `y*` is
inconsistent.
-/

set_option autoImplicit false

namespace FixedSep.Kite

noncomputable section

open FixedSep Net Complex Fin.NatCast Seam LatChart LatDev ConeChart Deck
open scoped Real

variable {N : Net}

/-! ## The lattice norm and the kite -/

/-- The squared norm of a lattice point: `‖latZ v‖ ^ 2 = nrmZ v`. -/
def nrmZ (v : ℤ × ℤ) : ℤ := v.1 * v.1 + v.1 * v.2 + v.2 * v.2

/-- `nrmZ` is the integer form of `LatDev.latQ`. -/
theorem latQ_eq_toNat (v : ℤ × ℤ) : latQ v = (nrmZ v).toNat := by
  rw [latQ, nrmZ]
  congr 1
  ring

theorem sq_norm_latZ (v : ℤ × ℤ) : ‖latZ v‖ ^ 2 = (nrmZ v : ℝ) := by
  rw [latZ, norm_latPt_sq, nrmZ]
  push_cast
  ring

theorem norm_latZ_lt {v w : ℤ × ℤ} (h : nrmZ v < nrmZ w) : ‖latZ v‖ < ‖latZ w‖ := by
  have h1 : ‖latZ v‖ ^ 2 < ‖latZ w‖ ^ 2 := by
    rw [sq_norm_latZ, sq_norm_latZ]
    exact_mod_cast h
  nlinarith [norm_nonneg (latZ v), norm_nonneg (latZ w)]

/-- The open upper half-disc `1 ≤ v.2, nrmZ v < n` contains every lattice point between two of
its points on a lattice line. -/
theorem upIn_seg {n : ℤ} {v u : ℤ × ℤ} {z t : ℤ} (ht0 : 0 ≤ t) (htz : t ≤ z)
    (h0 : 1 ≤ v.2 ∧ nrmZ v < n) (h1 : 1 ≤ (v + z • u).2 ∧ nrmZ (v + z • u) < n) :
    1 ≤ (v + t • u).2 ∧ nrmZ (v + t • u) < n := by
  obtain ⟨x, y⟩ := v
  obtain ⟨p, q⟩ := u
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, nrmZ] at h0 h1 ⊢
  rcases eq_or_lt_of_le ht0 with rfl | ht
  · simpa using h0
  have hz : 0 < z := lt_of_lt_of_le ht htz
  have hu : 0 ≤ p * p + p * q + q * q := by
    nlinarith [sq_nonneg (p + q), sq_nonneg p, sq_nonneg q]
  constructor
  · have key : z * (y + t * q) = (z - t) * y + t * (y + z * q) := by ring
    nlinarith
  · have key : z * ((x + t * p) * (x + t * p) + (x + t * p) * (y + t * q) +
        (y + t * q) * (y + t * q)) = (z - t) * (x * x + x * y + y * y) +
        t * ((x + z * p) * (x + z * p) + (x + z * p) * (y + z * q) + (y + z * q) * (y + z * q)) -
        (p * p + p * q + q * q) * (z * t * (z - t)) := by ring
    have hA : (z - t) * (x * x + x * y + y * y) ≤ (z - t) * (n - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hB : t * ((x + z * p) * (x + z * p) + (x + z * p) * (y + z * q) +
        (y + z * q) * (y + z * q)) ≤ t * (n - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) ht0
    have hC : 0 ≤ (p * p + p * q + q * q) * (z * t * (z - t)) :=
      mul_nonneg hu (mul_nonneg (mul_nonneg hz.le ht0) (by linarith))
    nlinarith

/-- The kite of the motion `y ↦ rotZ r (y - p)`: `y` and its image lie in the open upper
half-disc of radius `‖latZ p‖`. -/
def InKite (r : Fin 6) (p y : ℤ × ℤ) : Prop :=
  (1 ≤ y.2 ∧ nrmZ y < nrmZ p) ∧ (1 ≤ (rotZ r (y - p)).2 ∧ nrmZ (rotZ r (y - p)) < nrmZ p)

theorem inKite_seg {r : Fin 6} {p v u : ℤ × ℤ} {z t : ℤ} (ht0 : 0 ≤ t) (htz : t ≤ z)
    (h0 : InKite r p v) (h1 : InKite r p (v + z • u)) : InKite r p (v + t • u) := by
  have e : ∀ s : ℤ, rotZ r (v + s • u - p) = rotZ r (v - p) + s • rotZ r u := by
    intro s
    rw [show v + s • u - p = (v - p) + s • u by abel, rotZ_add, rotZ_zsmul]
  refine ⟨upIn_seg ht0 htz h0.1 h1.1, ?_⟩
  have h1' := h1.2
  rw [e] at h1' ⊢
  exact upIn_seg ht0 htz h0.2 h1'

/-! ## The upper region near the kite -/

theorem mem_latInt_upFaces {M : ℝ} {v : ℤ × ℤ} (hv1 : 1 ≤ v.2) (hvM : ‖latZ v‖ < M) :
    v ∈ latInt (upFaces M) := by
  intro j
  obtain ⟨h0, h1, h2⟩ := corner_sector v j
  refine ⟨isLatFace_sector v j, fun i => ?_, latZ v, ?_, hvM⟩
  · have key : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
    rcases key (sector v j).2 i with rfl | rfl | rfl
    · rw [h0]
      omega
    · rw [h1, Prod.snd_add]
      have := neg_one_le_ustep_snd j
      omega
    · rw [h2, Prod.snd_add]
      have := neg_one_le_ustep_snd (j + 1)
      omega
  · have := inLatFace_corner (sector v j).1 (sector v j).2
    rwa [h0] at this

/-- A sector face with its corners in the closed upper half-plane and a neighbour of its centre
in the open disc of radius `M` is a face of the upper region. -/
theorem sector_mem_upFaces {M : ℝ} {v : ℤ × ℤ} {j : Fin 6} (h0 : 0 ≤ v.2)
    (h1 : 0 ≤ (v + ustep j).2) (h2 : 0 ≤ (v + ustep (j + 1)).2)
    (hw : ‖latZ (v + ustep j)‖ < M ∨ ‖latZ (v + ustep (j + 1))‖ < M) :
    (sector v j).1 ∈ upFaces M := by
  obtain ⟨e0, e1, e2⟩ := corner_sector v j
  refine ⟨isLatFace_sector v j, fun i => ?_, ?_⟩
  · have key : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
    rcases key (sector v j).2 i with rfl | rfl | rfl
    · rwa [e0]
    · rwa [e1]
    · rwa [e2]
  · rcases hw with hw | hw
    · exact ⟨_, inLatFace_corner _ ((sector v j).2 + 1), by rwa [e1]⟩
    · exact ⟨_, inLatFace_corner _ ((sector v j).2 + 2), by rwa [e2]⟩

/-- The arc of a lattice chart on one sector face. -/
theorem sector_arc (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {v : ℤ × ℤ} {j : Fin 6} (hF : (sector v j).1 ∈ 𝓡) :
    (φ (v + ustep j), φ (v + ustep (j + 1))) ∈ N.linkArcs (φ v) := by
  obtain ⟨h0, h1, h2⟩ := corner_sector v j
  have h := arc_corner hN φ (hφ _ hF).2 (sector v j).2
  rw [h0, h1, h2] at h
  exact h

/-- **The rotated star step** for any lattice chart: if `φ v' = φ v`, `φ v` has degree six, and
one pair of neighbours `v' + ustep (j + k)`, `v + ustep j` agree, they agree around the star. -/
theorem star_rot_chart (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {v v' : ℤ × ℤ} (hv : v ∈ latInt 𝓡) (hv' : v' ∈ latInt 𝓡)
    (hd : N.deg (φ v) = 6) (e0 : φ v' = φ v) {k j : Fin 6}
    (ej : φ (v' + ustep (j + k)) = φ (v + ustep j)) (i : Fin 6) :
    φ (v' + ustep (i + k)) = φ (v + ustep i) := by
  obtain ⟨k₁, -, hk₁⟩ := exists_lv_eq h.1 hφ hv (h.2.1 _)
  obtain ⟨k₂, -, hk₂⟩ := exists_lv_eq h.1 hφ hv' (h.2.1 _)
  rw [e0] at hk₂
  have hL := h.2.1 (φ v)
  have a1 := hk₁ j.val
  have a2 := hk₂ (j + k).val
  rw [Fin.cast_val_eq_self] at a1 a2
  rw [← a1, ← a2, lv_eq_lv_iff h.1 hL, hd] at ej
  have b1 := hk₁ i.val
  have b2 := hk₂ (i + k).val
  rw [Fin.cast_val_eq_self] at b1 b2
  rw [← b1, ← b2, lv_eq_lv_iff h.1 hL, hd]
  rw [Fin.val_add] at ej ⊢
  omega

/-! ## The deck motion on the kite -/

/-- Points of the open upper half-disc of radius `‖latZ p‖ = ℓ` are interior to the upper region,
nonzero, and of norm below `ℓ`. -/
theorem upIn_int {ℓ : ℝ} {p y : ℤ × ℤ} (hpℓ : ‖latZ p‖ = ℓ) (hy : 1 ≤ y.2 ∧ nrmZ y < nrmZ p) :
    y ∈ latInt (upFaces ℓ) ∧ y ≠ 0 ∧ ‖latZ y‖ < ℓ := by
  have hlt : ‖latZ y‖ < ℓ := hpℓ ▸ norm_latZ_lt hy.2
  refine ⟨mem_latInt_upFaces hy.1 hlt, ?_, hlt⟩
  rintro rfl
  exact absurd hy.1 (by simp)

/-- The deck motion agrees with the labelling at `y` and around its star. -/
def StarAgree (N : Net) (o : Fin N.V) (m : ℕ) (r : Fin 6) (p y : ℤ × ℤ) : Prop :=
  devLabel N o m (rotZ r (y - p)) = devLabel N o m y ∧
    ∀ i : Fin 6, devLabel N o m (rotZ r (y + ustep i - p)) = devLabel N o m (y + ustep i)

section Motion

variable {o : Fin N.V} {m : ℕ} {ℓ : ℝ} {p : ℤ × ℤ} {r : Fin 6}

/-- **The star step on the kite**: agreement at `y` and at one neighbour gives agreement around
the star of `y`. -/
theorem kite_star (h : N.IsTriSurface) (hφ : IsLatChart N (devLabel N o m) (upFaces ℓ))
    (hdeg : ∀ u : ℤ × ℤ, u ≠ 0 → ‖latZ u‖ < ℓ → N.deg (devLabel N o m u) = 6)
    (hpℓ : ‖latZ p‖ = ℓ) {y : ℤ × ℤ} (hy : InKite r p y)
    (e0 : devLabel N o m (rotZ r (y - p)) = devLabel N o m y) {j : Fin 6}
    (ej : devLabel N o m (rotZ r (y + ustep j - p)) = devLabel N o m (y + ustep j)) :
    StarAgree N o m r p y := by
  have e : ∀ i : Fin 6, rotZ r (y + ustep i - p) = rotZ r (y - p) + ustep (i + r) := by
    intro i
    rw [show y + ustep i - p = (y - p) + ustep i by abel, rotZ_add, rotZ_ustep]
  obtain ⟨hyi, hy0, hyℓ⟩ := upIn_int hpℓ hy.1
  obtain ⟨hhi, -, -⟩ := upIn_int hpℓ hy.2
  refine ⟨e0, fun i => ?_⟩
  rw [e] at ej ⊢
  exact star_rot_chart h hφ hyi hhi (hdeg y hy0 hyℓ) e0 ej i

theorem agree_step (h : N.IsTriSurface) (hφ : IsLatChart N (devLabel N o m) (upFaces ℓ))
    (hdeg : ∀ u : ℤ × ℤ, u ≠ 0 → ‖latZ u‖ < ℓ → N.deg (devLabel N o m u) = 6)
    (hpℓ : ‖latZ p‖ = ℓ) {y : ℤ × ℤ} {e : Fin 6} (hF : StarAgree N o m r p y)
    (hy' : InKite r p (y + ustep e)) : StarAgree N o m r p (y + ustep e) := by
  have e1 : y + ustep e + ustep (e + 3) = y := by
    rw [add_assoc, ustep_add_ustep_add_three, add_zero]
  refine kite_star h hφ hdeg hpℓ hy' (hF.2 e) (j := e + 3) ?_
  rw [e1]
  exact hF.1

theorem agree_line (h : N.IsTriSurface) (hφ : IsLatChart N (devLabel N o m) (upFaces ℓ))
    (hdeg : ∀ u : ℤ × ℤ, u ≠ 0 → ‖latZ u‖ < ℓ → N.deg (devLabel N o m u) = 6)
    (hpℓ : ‖latZ p‖ = ℓ) {y : ℤ × ℤ} {e : Fin 6} (hF : StarAgree N o m r p y) (n : ℕ)
    (hn : ∀ t : ℕ, t ≤ n → InKite r p (y + (t : ℤ) • ustep e)) :
    StarAgree N o m r p (y + (n : ℤ) • ustep e) := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    have e2 : y + ((n + 1 : ℕ) : ℤ) • ustep e = y + (n : ℤ) • ustep e + ustep e := by
      push_cast
      rw [add_zsmul, one_zsmul, add_assoc]
    have hk := hn (n + 1) le_rfl
    rw [e2] at hk ⊢
    exact agree_step h hφ hdeg hpℓ (ih fun t ht => hn t (by omega)) hk

/-- **Agreement along a lattice segment of the kite**, in either direction. -/
theorem agree_seg (h : N.IsTriSurface) (hφ : IsLatChart N (devLabel N o m) (upFaces ℓ))
    (hdeg : ∀ u : ℤ × ℤ, u ≠ 0 → ‖latZ u‖ < ℓ → N.deg (devLabel N o m u) = 6)
    (hpℓ : ‖latZ p‖ = ℓ) {y : ℤ × ℤ} {e : Fin 6} {z : ℤ} (hF : StarAgree N o m r p y)
    (hy : InKite r p y) (hy' : InKite r p (y + z • ustep e)) :
    StarAgree N o m r p (y + z • ustep e) := by
  rcases le_or_gt 0 z with hz | hz
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    exact agree_line h hφ hdeg hpℓ hF n fun t ht =>
      inKite_seg (by positivity) (by exact_mod_cast ht) hy hy'
  · have e3 : z • ustep e = ((-z : ℤ)) • ustep (e + 3) := by
      rw [eq_neg_of_add_eq_zero_right (ustep_add_ustep_add_three e), smul_neg, neg_smul, neg_neg]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -z by omega)
    rw [e3, hn] at hy' ⊢
    exact agree_line h hφ hdeg hpℓ hF n fun t ht =>
      inKite_seg (by positivity) (by exact_mod_cast ht) hy hy'

/-- **The start**: the return `φ p = o = φ 0` and the matched neighbour give agreement around the
star of `p + ustep j`. -/
theorem agree_start (h : N.IsTriSurface) (hφ : IsLatChart N (devLabel N o m) (upFaces ℓ))
    (hdeg : ∀ u : ℤ × ℤ, u ≠ 0 → ‖latZ u‖ < ℓ → N.deg (devLabel N o m u) = 6)
    (hpℓ : ‖latZ p‖ = ℓ) (hp : devLabel N o m p = o) {j : Fin 6}
    (hpair : devLabel N o m (ustep (j + r)) = devLabel N o m (p + ustep j))
    (hx : InKite r p (p + ustep j)) : StarAgree N o m r p (p + ustep j) := by
  refine kite_star h hφ hdeg hpℓ hx ?_ (j := j + 3) ?_
  · rw [add_sub_cancel_left, rotZ_ustep]
    exact hpair
  · rw [add_assoc, ustep_add_ustep_add_three, add_zero, sub_self, rotZ_zero_right, devLabel_zero,
      hp]

/-- A fixed point of the motion contradicts its star. -/
theorem agree_fix_false (h : N.IsTriSurface) (hφ : IsLatChart N (devLabel N o m) (upFaces ℓ))
    (hdeg : ∀ u : ℤ × ℤ, u ≠ 0 → ‖latZ u‖ < ℓ → N.deg (devLabel N o m u) = 6)
    (hpℓ : ‖latZ p‖ = ℓ) (hr : r ≠ 0) {y : ℤ × ℤ} (hy : InKite r p y) (hF : StarAgree N o m r p y)
    (hfix : rotZ r (y - p) = y) : False := by
  obtain ⟨hyi, hy0, hyℓ⟩ := upIn_int hpℓ hy.1
  have hd := hdeg y hy0 hyℓ
  obtain ⟨k₁, -, hk₁⟩ := exists_lv_eq h.1 hφ hyi (h.2.1 _)
  have a := hF.2 0
  rw [show y + ustep 0 - p = (y - p) + ustep 0 by abel, rotZ_add, rotZ_ustep, hfix,
    zero_add] at a
  have b1 := hk₁ (r : ℕ)
  have b0 := hk₁ ((0 : Fin 6) : ℕ)
  rw [Fin.cast_val_eq_self] at b1 b0
  rw [← b1, ← b0, lv_eq_lv_iff h.1 (h.2.1 _), hd] at a
  have := r.isLt
  exact hr (Fin.ext (by simp at a ⊢; omega))

/-- A point moved to a neighbour contradicts its star. -/
theorem agree_step_false (h : N.IsTriSurface) (hφ : IsLatChart N (devLabel N o m) (upFaces ℓ))
    (hpℓ : ‖latZ p‖ = ℓ) {y : ℤ × ℤ} (hy : InKite r p y) (hF : StarAgree N o m r p y) {i : Fin 6}
    (hi : rotZ r (y - p) = y + ustep i) : False := by
  obtain ⟨hyi, -, -⟩ := upIn_int hpℓ hy.1
  obtain ⟨k₁, -, hk₁⟩ := exists_lv_eq h.1 hφ hyi (h.2.1 _)
  have a := hF.1
  rw [hi] at a
  have b := hk₁ (i : ℕ)
  rw [Fin.cast_val_eq_self] at b
  rw [← b] at a
  exact (lv_ne h.1 (h.2.1 _) _).1 a.symm

/-- **The kite contradiction**: a return `φ p = o` whose rotation `r ≠ 0` matches the neighbour
`p + ustep j`, with a path `p + ustep j → c → y` of two lattice segments in the kite ending at a
point `y` fixed or moved to a neighbour, is impossible. -/
theorem kite_false (h : N.IsTriSurface) (hφ : IsLatChart N (devLabel N o m) (upFaces ℓ))
    (hdeg : ∀ u : ℤ × ℤ, u ≠ 0 → ‖latZ u‖ < ℓ → N.deg (devLabel N o m u) = 6)
    (hpℓ : ‖latZ p‖ = ℓ) (hp : devLabel N o m p = o) (hr : r ≠ 0) {j : Fin 6}
    (hpair : devLabel N o m (ustep (j + r)) = devLabel N o m (p + ustep j))
    {x c y : ℤ × ℤ} {e₁ e₂ : Fin 6} {z₁ z₂ : ℤ} (hx : x = p + ustep j)
    (hc : c = x + z₁ • ustep e₁) (hy : y = c + z₂ • ustep e₂) (kx : InKite r p x)
    (kc : InKite r p c) (ky : InKite r p y)
    (hcen : rotZ r (y - p) = y ∨ ∃ i, rotZ r (y - p) = y + ustep i) : False := by
  subst hx hc hy
  have F1 := agree_start h hφ hdeg hpℓ hp hpair kx
  have F2 := agree_seg h hφ hdeg hpℓ F1 kx kc
  have F3 := agree_seg h hφ hdeg hpℓ F2 kc ky
  rcases hcen with hfix | ⟨i, hi⟩
  · exact agree_fix_false h hφ hdeg hpℓ hr ky F3 hfix
  · exact agree_step_false h hφ hpℓ ky F3 hi

end Motion

/-! ## Coordinates -/

theorem rotZ_one_mk (x y : ℤ) : rotZ 1 (x, y) = (-y, x + y) := by
  ext <;> simp [rotZ, ustep]

theorem rotZ_two_mk (x y : ℤ) : rotZ 2 (x, y) = (-x - y, x) := by
  ext <;> simp [rotZ, ustep]
  ring

theorem rotZ_three_mk (x y : ℤ) : rotZ 3 (x, y) = (-x, -y) := by
  ext <;> simp [rotZ, ustep]

theorem rotZ_four_mk (x y : ℤ) : rotZ 4 (x, y) = (y, -x - y) := by
  ext <;> simp [rotZ, ustep]
  ring

theorem rotZ_five_mk (x y : ℤ) : rotZ 5 (x, y) = (x + y, -x) := by
  ext <;> simp [rotZ, ustep]

/-- An equation of explicit lattice points. -/
local macro "lat_eq" : tactic =>
  `(tactic| (ext <;> simp [ustep, rotZ_one_mk, rotZ_two_mk, rotZ_three_mk, rotZ_four_mk,
    rotZ_five_mk] <;> ring))

/-- A kite condition at explicit lattice points. -/
local macro "kite_ineq" : tactic =>
  `(tactic| (unfold InKite; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    (try simp only [nrmZ, Prod.mk_sub_mk, rotZ_one_mk, rotZ_two_mk, rotZ_three_mk, rotZ_four_mk,
      rotZ_five_mk]) <;> nlinarith))

/-! ## The five deck rotations -/

section Cases

variable {o : Fin N.V} {m : ℕ} {ℓ : ℝ}

/-- The rotation by `180°`, about the midpoint of `p = (-B, A + B)`. -/
theorem kite_three (h : N.IsTriSurface) (hφ : IsLatChart N (devLabel N o m) (upFaces ℓ))
    (hdeg : ∀ u : ℤ × ℤ, u ≠ 0 → ‖latZ u‖ < ℓ → N.deg (devLabel N o m u) = 6)
    {A B : ℤ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hAB : 2 ≤ A + B)
    (hpℓ : ‖latZ (-B, A + B)‖ = ℓ) (hp : devLabel N o m (-B, A + B) = o)
    (hpair : devLabel N o m (ustep (4 + 3)) = devLabel N o m ((-B, A + B) + ustep 4)) :
    False := by
  obtain ⟨s, rfl | rfl⟩ := Int.even_or_odd' A <;> obtain ⟨t, rfl | rfl⟩ := Int.even_or_odd' B
  · have hs : 1 ≤ s := by omega
    have ht : 0 ≤ t := by omega
    exact kite_false h hφ hdeg hpℓ hp (by decide) hpair (x := (-(2 * t), 2 * s + 2 * t - 1))
      (e₁ := 4) (z₁ := s + t - 1) (c := (-(2 * t), s + t)) (e₂ := 0) (z₂ := t) (y := (-t, s + t))
      (by lat_eq) (by lat_eq) (by lat_eq) (by kite_ineq) (by kite_ineq) (by kite_ineq)
      (Or.inl (by lat_eq))
  · have hs : 1 ≤ s := by omega
    have ht : 0 ≤ t := by omega
    exact kite_false h hφ hdeg hpℓ hp (by decide) hpair (x := (-(2 * t + 1), 2 * s + 2 * t))
      (e₁ := 4) (z₁ := s + t) (c := (-(2 * t + 1), s + t)) (e₂ := 0) (z₂ := t + 1)
      (y := (-t, s + t)) (by lat_eq) (by lat_eq) (by lat_eq) (by kite_ineq) (by kite_ineq)
      (by kite_ineq) (Or.inr ⟨2, by lat_eq⟩)
  · have hs : 0 ≤ s := by omega
    have ht : 0 ≤ t := by omega
    have hst : 1 ≤ s + t := by omega
    exact kite_false h hφ hdeg hpℓ hp (by decide) hpair (x := (-(2 * t), 2 * s + 2 * t))
      (e₁ := 4) (z₁ := s + t) (c := (-(2 * t), s + t)) (e₂ := 0) (z₂ := t) (y := (-t, s + t))
      (by lat_eq) (by lat_eq) (by lat_eq) (by kite_ineq) (by kite_ineq) (by kite_ineq)
      (Or.inr ⟨1, by lat_eq⟩)
  · have hs : 0 ≤ s := by omega
    have ht : 0 ≤ t := by omega
    exact kite_false h hφ hdeg hpℓ hp (by decide) hpair
      (x := (-(2 * t + 1), 2 * s + 2 * t + 1)) (e₁ := 4) (z₁ := s + t)
      (c := (-(2 * t + 1), s + t + 1)) (e₂ := 0) (z₂ := t + 1) (y := (-t, s + t + 1))
      (by lat_eq) (by lat_eq) (by lat_eq) (by kite_ineq) (by kite_ineq) (by kite_ineq)
      (Or.inr ⟨3, by lat_eq⟩)

/-- The rotation by `240°`, about the centre of `0`, `p = (-B, A + B)` and `ω p`. -/
theorem kite_four (h : N.IsTriSurface) (hφ : IsLatChart N (devLabel N o m) (upFaces ℓ))
    (hdeg : ∀ u : ℤ × ℤ, u ≠ 0 → ‖latZ u‖ < ℓ → N.deg (devLabel N o m u) = 6)
    {A B : ℤ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hAB : 2 ≤ A + B)
    (hpℓ : ‖latZ (-B, A + B)‖ = ℓ) (hp : devLabel N o m (-B, A + B) = o)
    (hpair : devLabel N o m (ustep (4 + 4)) = devLabel N o m ((-B, A + B) + ustep 4)) :
    False := by
  rcases le_or_gt B A with hBA | hBA
  · obtain ⟨s, hs | hs | hs⟩ : ∃ s, A - B = 3 * s ∨ A - B = 3 * s + 1 ∨ A - B = 3 * s + 2 :=
      ⟨(A - B) / 3, by omega⟩
    · obtain rfl : A = 3 * s + B := by omega
      have h0 : 0 ≤ s := by omega
      have h1 : 1 ≤ 3 * s + B := by omega
      exact kite_false h hφ hdeg hpℓ hp (by decide) hpair (x := (-B, 3 * s + 2 * B - 1))
        (e₁ := 4) (z₁ := s + B - 1) (c := (-B, 2 * s + B)) (e₂ := 0) (z₂ := -s)
        (y := (-s - B, 2 * s + B)) (by lat_eq) (by lat_eq) (by lat_eq) (by kite_ineq)
        (by kite_ineq) (by kite_ineq) (Or.inl (by lat_eq))
    · obtain rfl : A = 3 * s + B + 1 := by omega
      have h0 : 0 ≤ s := by omega
      exact kite_false h hφ hdeg hpℓ hp (by decide) hpair (x := (-B, 3 * s + 2 * B))
        (e₁ := 4) (z₁ := s + B) (c := (-B, 2 * s + B)) (e₂ := 0) (z₂ := -s)
        (y := (-s - B, 2 * s + B)) (by lat_eq) (by lat_eq) (by lat_eq) (by kite_ineq)
        (by kite_ineq) (by kite_ineq) (Or.inr ⟨2, by lat_eq⟩)
    · obtain rfl : A = 3 * s + B + 2 := by omega
      have h0 : 0 ≤ s := by omega
      exact kite_false h hφ hdeg hpℓ hp (by decide) hpair (x := (-B, 3 * s + 2 * B + 1))
        (e₁ := 4) (z₁ := s + B) (c := (-B, 2 * s + B + 1)) (e₂ := 0) (z₂ := -s)
        (y := (-s - B, 2 * s + B + 1)) (by lat_eq) (by lat_eq) (by lat_eq) (by kite_ineq)
        (by kite_ineq) (by kite_ineq) (Or.inr ⟨3, by lat_eq⟩)
  · obtain ⟨t, ht | ht | ht⟩ : ∃ t, B - A = 3 * t + 1 ∨ B - A = 3 * t + 2 ∨ B - A = 3 * t + 3 :=
      ⟨(B - A - 1) / 3, by omega⟩
    · obtain rfl : B = A + 3 * t + 1 := by omega
      have h0 : 0 ≤ t := by omega
      exact kite_false h hφ hdeg hpℓ hp (by decide) hpair
        (x := (-(A + 3 * t + 1), 2 * A + 3 * t)) (e₁ := 4) (z₁ := A + 2 * t)
        (c := (-(A + 3 * t + 1), A + t)) (e₂ := 0) (z₂ := t + 1) (y := (-A - 2 * t, A + t))
        (by lat_eq) (by lat_eq) (by lat_eq) (by kite_ineq) (by kite_ineq) (by kite_ineq)
        (Or.inr ⟨3, by lat_eq⟩)
    · obtain rfl : B = A + 3 * t + 2 := by omega
      have h0 : 0 ≤ t := by omega
      exact kite_false h hφ hdeg hpℓ hp (by decide) hpair
        (x := (-(A + 3 * t + 2), 2 * A + 3 * t + 1)) (e₁ := 4) (z₁ := A + 2 * t + 1)
        (c := (-(A + 3 * t + 2), A + t)) (e₂ := 0) (z₂ := t + 1) (y := (-A - 2 * t - 1, A + t))
        (by lat_eq) (by lat_eq) (by lat_eq) (by kite_ineq) (by kite_ineq) (by kite_ineq)
        (Or.inr ⟨2, by lat_eq⟩)
    · obtain rfl : B = A + 3 * t + 3 := by omega
      have h0 : 0 ≤ t := by omega
      exact kite_false h hφ hdeg hpℓ hp (by decide) hpair
        (x := (-(A + 3 * t + 3), 2 * A + 3 * t + 2)) (e₁ := 4) (z₁ := A + 2 * t + 1)
        (c := (-(A + 3 * t + 3), A + t + 1)) (e₂ := 0) (z₂ := t + 1)
        (y := (-A - 2 * t - 2, A + t + 1)) (by lat_eq) (by lat_eq) (by lat_eq) (by kite_ineq)
        (by kite_ineq) (by kite_ineq) (Or.inl (by lat_eq))

/-- The rotation by `120°`, about the centre of `0`, `p = (-B, A + B)` and `ω⁻¹ p`. -/
theorem kite_two (h : N.IsTriSurface) (hφ : IsLatChart N (devLabel N o m) (upFaces ℓ))
    (hdeg : ∀ u : ℤ × ℤ, u ≠ 0 → ‖latZ u‖ < ℓ → N.deg (devLabel N o m u) = 6)
    {A B : ℤ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hAB : 2 ≤ A + B)
    (hpℓ : ‖latZ (-B, A + B)‖ = ℓ) (hp : devLabel N o m (-B, A + B) = o)
    (hpair : devLabel N o m (ustep (5 + 2)) = devLabel N o m ((-B, A + B) + ustep 5)) :
    False := by
  rcases le_or_gt B A with hBA | hBA
  · obtain ⟨s, hs | hs | hs⟩ : ∃ s, A - B = 3 * s ∨ A - B = 3 * s + 1 ∨ A - B = 3 * s + 2 :=
      ⟨(A - B) / 3, by omega⟩
    · obtain rfl : A = 3 * s + B := by omega
      have h0 : 0 ≤ s := by omega
      have h1 : 1 ≤ 3 * s + B := by omega
      exact kite_false h hφ hdeg hpℓ hp (by decide) hpair (x := (1 - B, 3 * s + 2 * B - 1))
        (e₁ := 4) (z₁ := 2 * s + B - 1) (c := (1 - B, s + B)) (e₂ := 0) (z₂ := s + B - 1)
        (y := (s, s + B)) (by lat_eq) (by lat_eq) (by lat_eq) (by kite_ineq) (by kite_ineq)
        (by kite_ineq) (Or.inl (by lat_eq))
    · obtain rfl : A = 3 * s + B + 1 := by omega
      have h0 : 0 ≤ s := by omega
      have h1 : 1 ≤ s + B := by omega
      exact kite_false h hφ hdeg hpℓ hp (by decide) hpair (x := (1 - B, 3 * s + 2 * B))
        (e₁ := 4) (z₁ := 2 * s + B - 1) (c := (1 - B, s + B + 1)) (e₂ := 0) (z₂ := s + B - 1)
        (y := (s, s + B + 1)) (by lat_eq) (by lat_eq) (by lat_eq) (by kite_ineq) (by kite_ineq)
        (by kite_ineq) (Or.inr ⟨4, by lat_eq⟩)
    · obtain rfl : A = 3 * s + B + 2 := by omega
      have h0 : 0 ≤ s := by omega
      rcases eq_or_lt_of_le (show 0 ≤ s + B by omega) with h1 | h1
      · obtain rfl : s = 0 := by omega
        obtain rfl : B = 0 := by omega
        exact kite_false h hφ hdeg hpℓ hp (by decide) hpair (x := (1, 1)) (e₁ := 0) (z₁ := 0)
          (c := (1, 1)) (e₂ := 0) (z₂ := 0) (y := (1, 1)) (by lat_eq) (by lat_eq) (by lat_eq)
          (by kite_ineq) (by kite_ineq) (by kite_ineq) (Or.inr ⟨3, by lat_eq⟩)
      · exact kite_false h hφ hdeg hpℓ hp (by decide) hpair (x := (1 - B, 3 * s + 2 * B + 1))
          (e₁ := 4) (z₁ := 2 * s + B) (c := (1 - B, s + B + 1)) (e₂ := 0) (z₂ := s + B - 1)
          (y := (s, s + B + 1)) (by lat_eq) (by lat_eq) (by lat_eq) (by kite_ineq)
          (by kite_ineq) (by kite_ineq) (Or.inr ⟨5, by lat_eq⟩)
  · obtain ⟨t, ht | ht | ht⟩ : ∃ t, B - A = 3 * t + 1 ∨ B - A = 3 * t + 2 ∨ B - A = 3 * t + 3 :=
      ⟨(B - A - 1) / 3, by omega⟩
    · obtain rfl : B = A + 3 * t + 1 := by omega
      have h0 : 0 ≤ t := by omega
      exact kite_false h hφ hdeg hpℓ hp (by decide) hpair (x := (-A - 3 * t, 2 * A + 3 * t))
        (e₁ := 4) (z₁ := A + t - 1) (c := (-A - 3 * t, A + 2 * t + 1)) (e₂ := 0)
        (z₂ := A + 2 * t - 1) (y := (-t - 1, A + 2 * t + 1)) (by lat_eq) (by lat_eq) (by lat_eq)
        (by kite_ineq) (by kite_ineq) (by kite_ineq) (Or.inr ⟨5, by lat_eq⟩)
    · obtain rfl : B = A + 3 * t + 2 := by omega
      have h0 : 0 ≤ t := by omega
      exact kite_false h hφ hdeg hpℓ hp (by decide) hpair
        (x := (-A - 3 * t - 1, 2 * A + 3 * t + 1)) (e₁ := 4) (z₁ := A + t - 1)
        (c := (-A - 3 * t - 1, A + 2 * t + 2)) (e₂ := 0) (z₂ := A + 2 * t)
        (y := (-t - 1, A + 2 * t + 2)) (by lat_eq) (by lat_eq) (by lat_eq) (by kite_ineq)
        (by kite_ineq) (by kite_ineq) (Or.inr ⟨4, by lat_eq⟩)
    · obtain rfl : B = A + 3 * t + 3 := by omega
      have h0 : 0 ≤ t := by omega
      exact kite_false h hφ hdeg hpℓ hp (by decide) hpair
        (x := (-A - 3 * t - 2, 2 * A + 3 * t + 2)) (e₁ := 4) (z₁ := A + t)
        (c := (-A - 3 * t - 2, A + 2 * t + 2)) (e₂ := 0) (z₂ := A + 2 * t + 1)
        (y := (-t - 1, A + 2 * t + 2)) (by lat_eq) (by lat_eq) (by lat_eq) (by kite_ineq)
        (by kite_ineq) (by kite_ineq) (Or.inl (by lat_eq))

/-- The rotation by `300°` in the labelling where the return is `p = (A, 0)`. -/
theorem kite_five_zero (h : N.IsTriSurface) (hφ : IsLatChart N (devLabel N o m) (upFaces ℓ))
    (hdeg : ∀ u : ℤ × ℤ, u ≠ 0 → ‖latZ u‖ < ℓ → N.deg (devLabel N o m u) = 6)
    {A B : ℤ} (hA : 2 ≤ A) (hB : B = 0) (hpℓ : ‖latZ (A, B)‖ = ℓ) (hp : devLabel N o m (A, B) = o)
    (hpair : devLabel N o m (ustep (2 + 5)) = devLabel N o m ((A, B) + ustep 2)) : False := by
  subst hB
  exact kite_false h hφ hdeg hpℓ hp (by decide) hpair (x := (A - 1, 1)) (e₁ := 0) (z₁ := 0)
    (c := (A - 1, 1)) (e₂ := 2) (z₂ := A - 2) (y := (1, A - 1)) (by lat_eq) (by lat_eq)
    (by lat_eq) (by kite_ineq) (by kite_ineq) (by kite_ineq) (Or.inr ⟨3, by lat_eq⟩)

/-- The rotation by `300°` in the labelling where the return is `p = (A, B)`, `B ≥ 1`. -/
theorem kite_five_pos (h : N.IsTriSurface) (hφ : IsLatChart N (devLabel N o m) (upFaces ℓ))
    (hdeg : ∀ u : ℤ × ℤ, u ≠ 0 → ‖latZ u‖ < ℓ → N.deg (devLabel N o m u) = 6)
    {A B : ℤ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hpℓ : ‖latZ (A, B)‖ = ℓ) (hp : devLabel N o m (A, B) = o)
    (hpair : devLabel N o m (ustep (3 + 5)) = devLabel N o m ((A, B) + ustep 3)) : False :=
  kite_false h hφ hdeg hpℓ hp (by decide) hpair (x := (A - 1, B)) (e₁ := 4) (z₁ := B - 1)
    (c := (A - 1, 1)) (e₂ := 2) (z₂ := A + B - 2) (y := (1 - B, A + B - 1)) (by lat_eq)
    (by lat_eq) (by lat_eq) (by kite_ineq) (by kite_ineq) (by kite_ineq) (Or.inr ⟨3, by lat_eq⟩)

/-- The rotation by `60°` in the labelling where the return is `p = (-A - B, A)`. -/
theorem kite_one (h : N.IsTriSurface) (hφ : IsLatChart N (devLabel N o m) (upFaces ℓ))
    (hdeg : ∀ u : ℤ × ℤ, u ≠ 0 → ‖latZ u‖ < ℓ → N.deg (devLabel N o m u) = 6)
    {A B : ℤ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hAB : 2 ≤ A + B)
    (hpℓ : ‖latZ (-A - B, A)‖ = ℓ) (hp : devLabel N o m (-A - B, A) = o)
    (hpair : devLabel N o m (ustep (0 + 1)) = devLabel N o m ((-A - B, A) + ustep 0)) : False :=
  kite_false h hφ hdeg hpℓ hp (by decide) hpair (x := (1 - A - B, A)) (e₁ := 5) (z₁ := A - 1)
    (c := (-B, 1)) (e₂ := 1) (z₂ := A + B - 2) (y := (-B, A + B - 1)) (by lat_eq) (by lat_eq)
    (by lat_eq) (by kite_ineq) (by kite_ineq) (by kite_ineq) (Or.inr ⟨0, by lat_eq⟩)

end Cases

/-! ## The labels at a shortest return -/

theorem devLabel_ustep_lv {x₀ : Fin N.V} {k₀ : ℕ} (j : Fin 6) :
    devLabel N x₀ k₀ (ustep j) = N.lv x₀ (k₀ + j) := by
  have e : ustep j = secPt j 1 0 := by simp [secPt]
  rw [e, devLabel_secPt_pos j le_rfl 0, devQuad_zero_right]
  rfl

/-- On the closed upper half-plane, rotating the position by `60°` advances the labelling by one. -/
theorem devLabel_rotZ_one {x₀ : Fin N.V} {k₀ : ℕ} {v : ℤ × ℤ} (hv : 0 ≤ v.2) :
    devLabel N x₀ k₀ (rotZ 1 v) = devLabel N x₀ (k₀ + 1) v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [rotZ_zero_right, devLabel_zero, devLabel_zero]
  obtain ⟨j, a, b, ha, rfl⟩ := exists_secPt_pos hv0
  have hj : (j : ℕ) ≠ 5 := by
    intro hj5
    obtain rfl : j = 5 := Fin.ext hj5
    rw [(secPt_vals a b).2.2.2.2.2] at hv
    simp only at hv
    omega
  rw [rotZ_secPt, devLabel_secPt_pos _ ha, devLabel_secPt_pos _ ha]
  have e : ((j + 1 : Fin 6) : ℕ) = (j : ℕ) + 1 := by
    have := j.isLt
    rw [Fin.val_add, Fin.val_one]
    omega
  rw [e, add_assoc, add_comm 1 (j : ℕ)]

/-- Every link vertex of `o` is `lv o (m + δ)` for an offset `δ < deg o`. -/
theorem lv_offset (h : N.IsTriSurface) (o : Fin N.V) (m c : ℕ) :
    ∃ δ < N.deg o, N.lv o (m + δ) = N.lv o c := by
  have hd0 := deg_pos h.1 (h.2.1 o)
  refine ⟨(c + (N.deg o - m % N.deg o)) % N.deg o, Nat.mod_lt _ hd0, ?_⟩
  rw [lv_eq_lv_iff h.1 (h.2.1 o), Nat.add_mod_mod]
  have e1 := Nat.mod_add_div m (N.deg o)
  have e2 := Nat.mod_lt m hd0
  have e3 : m + (c + (N.deg o - m % N.deg o)) = c + N.deg o * (m / N.deg o + 1) := by
    rw [Nat.mul_succ]
    omega
  rw [e3, Nat.add_mul_mod_self_left]

/-- **The kite contradiction at a shortest return**: with `hcone` and `hret` below the norm `ℓ`
of a return `devQuad o k a b = o`, the degree of `o` is at least six. -/
theorem kite_contra (h : N.IsTriSurface) {o : Fin N.V} (hd5 : N.deg o ≤ 5) {ℓ : ℝ}
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal ℓ →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < ℓ → devQuad N o k a b ≠ o)
    {k a b : ℕ} (ha : 1 ≤ a) (hℓ : ‖latPt a b‖ = ℓ) (hk : devQuad N o k a b = o) : False := by
  have hL := h.2.1 o
  have hd0 := deg_pos h.1 hL
  have hab : 2 ≤ a + b := by
    by_contra hc
    obtain rfl : a = 1 := by omega
    obtain rfl : b = 0 := by omega
    rw [devQuad_zero_right] at hk
    exact (lv_ne h.1 hL k).1 hk.symm
  have hφ : ∀ m, IsLatChart N (devLabel N o m) (upFaces ℓ) := isLatChart_up h hcone hret
  have hdeg : ∀ m, ∀ u : ℤ × ℤ, u ≠ 0 → ‖latZ u‖ < ℓ → N.deg (devLabel N o m u) = 6 :=
    fun m u hu0 hu => deg_devLabel_cone h hcone hret m hu0 hu
  have hA : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hB : (0 : ℤ) ≤ b := by positivity
  have hAB : (2 : ℤ) ≤ a + b := by exact_mod_cast hab
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ + 1 = k + N.deg o := ⟨k + N.deg o - 1, by omega⟩
  -- the return `p₁ = secPt 1 a b` in the labelling `m₁`
  have hp₁ : devLabel N o m₁ (-(b : ℤ), (a : ℤ) + b) = o := by
    rw [← (secPt_vals a b).2.1, devLabel_secPt_pos 1 ha b, Fin.val_one, hm₁,
      devQuad_add_deg h.1 hL, hk]
  have hp₁ℓ : ‖latZ (-(b : ℤ), (a : ℤ) + b)‖ = ℓ := by
    rw [← (secPt_vals a b).2.1, norm_latZ_secPt, hℓ]
  have hn₁ : ∀ v : ℤ × ℤ, nrmZ v < nrmZ (-(b : ℤ), (a : ℤ) + b) → ‖latZ v‖ < ℓ :=
    fun v hv => hp₁ℓ ▸ norm_latZ_lt hv
  -- the arc of the sector-4 face at `p₁`: `(lv o c, lv o (c + 1))`
  have hF4 : (sector (-(b : ℤ), (a : ℤ) + b) 4).1 ∈ upFaces ℓ := by
    refine sector_mem_upFaces ?_ ?_ ?_ (Or.inl (hn₁ _ ?_))
    all_goals simp [ustep, nrmZ]
    all_goals nlinarith
  have harc := sector_arc h.1 (hφ m₁) hF4
  rw [hp₁, show (4 : Fin 6) + 1 = 5 from rfl] at harc
  obtain ⟨c, -, hc0, hc1⟩ := exists_lv_of_mem h.1 hL harc
  obtain ⟨δ, hδ, hδc⟩ := lv_offset h o m₁ c
  have hδc1 : N.lv o (m₁ + δ + 1) = N.lv o (c + 1) := by rw [lv_succ, lv_succ, hδc]
  rcases (by omega : δ = 0 ∨ δ = 1 ∨ δ = 2 ∨ δ = 3 ∨ δ = 4) with rfl | rfl | rfl | rfl | rfl
  · -- offset 0: the rotation by `120°`
    refine kite_two h (hφ m₁) (hdeg m₁) hA hB hAB hp₁ℓ hp₁ ?_
    calc devLabel N o m₁ (ustep (5 + 2)) = N.lv o (m₁ + 0 + 1) := by
          rw [devLabel_ustep_lv]; rfl
      _ = N.lv o (c + 1) := hδc1
      _ = _ := hc1
  · -- offset 1: the rotation by `180°`
    refine kite_three h (hφ m₁) (hdeg m₁) hA hB hAB hp₁ℓ hp₁ ?_
    calc devLabel N o m₁ (ustep (4 + 3)) = N.lv o (m₁ + 1) := by
          rw [devLabel_ustep_lv]; rfl
      _ = N.lv o c := hδc
      _ = _ := hc0
  · -- offset 2: the rotation by `240°`
    refine kite_four h (hφ m₁) (hdeg m₁) hA hB hAB hp₁ℓ hp₁ ?_
    calc devLabel N o m₁ (ustep (4 + 4)) = N.lv o (m₁ + 2) := by
          rw [devLabel_ustep_lv]; rfl
      _ = N.lv o c := hδc
      _ = _ := hc0
  · -- offset 3: the rotation by `300°` in the labelling `m₁ + 1`, return `p₀ = (a, b)`
    have hp₀ : devLabel N o (m₁ + 1) ((a : ℤ), (b : ℤ)) = o := by
      rw [← (secPt_vals a b).1, devLabel_secPt_pos 0 ha b, Fin.val_zero, add_zero, hm₁,
        devQuad_add_deg h.1 hL, hk]
    have hp₀ℓ : ‖latZ ((a : ℤ), (b : ℤ))‖ = ℓ := by
      rw [← (secPt_vals a b).1, norm_latZ_secPt, hℓ]
    rcases Nat.eq_zero_or_pos b with hb | hb
    · -- `b = 0`: start from `p₀ + ustep 2`, matched through the sector-3 arc at `p₁`
      have hF3 : (sector (-(b : ℤ), (a : ℤ) + b) 3).1 ∈ upFaces ℓ := by
        refine sector_mem_upFaces ?_ ?_ ?_ (Or.inr (hn₁ _ ?_))
        all_goals simp [ustep, nrmZ]
        all_goals nlinarith
      have harc3 := sector_arc h.1 (hφ m₁) hF3
      rw [hp₁, show (3 : Fin 6) + 1 = 4 from rfl] at harc3
      obtain ⟨c', -, hc'0, hc'1⟩ := exists_lv_of_mem h.1 hL harc3
      have e : N.lv o c' = N.lv o (m₁ + 2) := by
        have e1 : N.lv o (c' + 1) = N.lv o (m₁ + 2 + 1) := by rw [hc'1, ← hc0, ← hδc]
        rw [lv_eq_lv_iff h.1 hL] at e1 ⊢
        exact Nat.ModEq.add_right_cancel' 1 e1
      refine kite_five_zero h (hφ (m₁ + 1)) (hdeg (m₁ + 1)) (A := a) (B := b) (by omega)
        (by simp [hb]) hp₀ℓ hp₀ ?_
      calc devLabel N o (m₁ + 1) (ustep (2 + 5)) = N.lv o (m₁ + 2) := by
            rw [devLabel_ustep_lv]; rfl
        _ = devLabel N o m₁ ((-(b : ℤ), (a : ℤ) + b) + ustep 3) := e.symm.trans hc'0
        _ = devLabel N o m₁ (rotZ 1 (((a : ℤ), (b : ℤ)) + ustep 2)) := by
            congr 1; lat_eq
        _ = _ := devLabel_rotZ_one (by simp [ustep]; omega)
    · -- `b ≥ 1`: start from `p₀ + ustep 3`
      refine kite_five_pos h (hφ (m₁ + 1)) (hdeg (m₁ + 1)) hA (by exact_mod_cast hb) hp₀ℓ hp₀ ?_
      calc devLabel N o (m₁ + 1) (ustep (3 + 5)) = N.lv o (m₁ + 3) := by
            rw [devLabel_ustep_lv]; rfl
        _ = devLabel N o m₁ ((-(b : ℤ), (a : ℤ) + b) + ustep 4) := hδc.trans hc0
        _ = devLabel N o m₁ (rotZ 1 (((a : ℤ), (b : ℤ)) + ustep 3)) := by
            congr 1; lat_eq
        _ = _ := devLabel_rotZ_one (by simp [ustep])
  · -- offset 4, so `deg o = 5`: the rotation by `60°` in the labelling `m₁ - 1`
    have hd5' : N.deg o = 5 := by omega
    obtain ⟨m₂, rfl⟩ : ∃ m₂, m₁ = m₂ + 1 := ⟨m₁ - 1, by omega⟩
    have e₂ : ((-(a : ℤ) - b, (a : ℤ)) : ℤ × ℤ) = rotZ 1 (-(b : ℤ), (a : ℤ) + b) := by lat_eq
    have hp₂ : devLabel N o m₂ (-(a : ℤ) - b, (a : ℤ)) = o := by
      rw [e₂, devLabel_rotZ_one (by simp; omega), hp₁]
    have hp₂ℓ : ‖latZ (-(a : ℤ) - b, (a : ℤ))‖ = ℓ := by
      rw [← (secPt_vals a b).2.2.1, norm_latZ_secPt, hℓ]
    have hF5 : (sector (-(a : ℤ) - b, (a : ℤ)) 5).1 ∈ upFaces ℓ := by
      refine sector_mem_upFaces ?_ ?_ ?_ (Or.inl (hn₁ _ ?_))
      all_goals simp [ustep, nrmZ]
      all_goals nlinarith
    have harc5 := sector_arc h.1 (hφ m₂) hF5
    rw [hp₂, show (5 : Fin 6) + 1 = 0 from rfl] at harc5
    obtain ⟨c'', -, hc''0, hc''1⟩ := exists_lv_of_mem h.1 hL harc5
    have e1 : N.lv o c'' = N.lv o c := by
      rw [hc''0, hc0, show ((-(a : ℤ) - b, (a : ℤ)) : ℤ × ℤ) + ustep 5 =
        rotZ 1 ((-(b : ℤ), (a : ℤ) + b) + ustep 4) by lat_eq,
        devLabel_rotZ_one (by simp [ustep]; omega)]
    have e2 : N.lv o (c'' + 1) = N.lv o (m₂ + 1) := by
      rw [lv_succ, e1, ← lv_succ, ← hδc1, lv_eq_lv_iff h.1 hL, hd5']
      omega
    refine kite_one h (hφ m₂) (hdeg m₂) hA hB hAB hp₂ℓ hp₂ ?_
    calc devLabel N o m₂ (ustep (0 + 1)) = N.lv o (m₂ + 1) := by
          rw [devLabel_ustep_lv]; rfl
      _ = N.lv o (c'' + 1) := e2.symm
      _ = _ := hc''1

/-- **The kite lemma**: at a cone point `o` of degree at most five, if every other vertex within
flat distance `M` of `o` has degree six, no quadrant label of norm below `M` is `o`. -/
theorem hret_of_hcone (h : N.IsTriSurface) {o : Fin N.V} (hd5 : N.deg o ≤ 5) {M : ℝ}
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6) :
    ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o := by
  classical
  by_contra hc
  push Not at hc
  have hex : ∃ n : ℕ, ∃ k a b : ℕ, 1 ≤ a ∧ ‖latPt a b‖ < M ∧ devQuad N o k a b = o ∧
      a * a + a * b + b * b = n := by
    obtain ⟨k, a, b, ha, hM, hk⟩ := hc
    exact ⟨_, k, a, b, ha, hM, hk, rfl⟩
  obtain ⟨k, a, b, ha, hM, hk, hn⟩ := Nat.find_spec hex
  have hsq : ∀ a' b' : ℕ, ‖latPt a' b'‖ ^ 2 = ((a' * a' + a' * b' + b' * b' : ℕ) : ℝ) := by
    intro a' b'
    rw [latPt_natCast, sq_norm_add_mul_ω]
    push_cast
    ring
  refine kite_contra h hd5 (fun v hv hvd => hcone v hv (hvd.trans_le
    (ENNReal.ofReal_le_ofReal hM.le))) ?_ ha rfl hk
  intro k' a' b' ha' hlt hk'
  refine Nat.find_min hex (m := a' * a' + a' * b' + b' * b') ?_
    ⟨k', a', b', ha', hlt.trans hM, hk', rfl⟩
  rw [← hn]
  have h1 : ‖latPt a' b'‖ ^ 2 < ‖latPt a b‖ ^ 2 := by
    nlinarith [norm_nonneg (latPt (a' : ℤ) (b' : ℤ))]
  rw [hsq, hsq] at h1
  exact_mod_cast h1

end

end FixedSep.Kite
