import IdealPrime.Rivin
import FixedSep.Link

/-!
# The Farey labelling of a net

The developing map of the zero-shear surface of a closed oriented net onto the Farey
tessellation, built by recursion on the tree of Farey triangles (G1 spec
`notes/g1-specs/2026-11-05-idealprime-rivin.md`, §4a).

A unimodular pair `(A, B)` (`det2 A B = 1`) is a dart of the Farey tessellation: the edge from `A`
to `B` with the counterclockwise triangle `(A, B, -A-B)` on its left. It is sent to a dart
`dart N d₀ A B` of `N`, a directed edge `(a, b)`. The two moves are `S : (A, B) ↦ (B, -A)`, across
the edge, and `R : (A, B) ↦ (B, -A-B)`, around the triangle; on `N` they are `iot (a, b) = (b, a)`
and `sig (a, b) = (b, linkNext a b)`. The recursion runs down the Farey tree: with
`Q(X) = X₀² - X₀X₁ + X₁²` and its polarization `B2` (twice the bilinear form), a triangle has at most
one edge with `B2 > 0`, its parent edge, crossing it lowers `Q A + Q B + Q C`, and only the root
triangle `(e₁, e₂, -e₁-e₂)` has none.
-/

namespace IdealPrime

open FixedSep Matrix

/-! ## The hexagonal form -/

/-- The hexagonal quadratic form `x² - xy + y²`. -/
def Qf (X : Z2) : ℤ := X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2

/-- Its polarization, doubled: `Qf (X + Y) = Qf X + Qf Y + B2 X Y`. -/
def B2 (X Y : Z2) : ℤ := 2 * X 0 * Y 0 - X 0 * Y 1 - X 1 * Y 0 + 2 * X 1 * Y 1

theorem Qf_nonneg (X : Z2) : 0 ≤ Qf X := by
  unfold Qf; nlinarith [sq_nonneg (X 0 - X 1), sq_nonneg (X 0), sq_nonneg (X 1)]

section identities
variable (A B : Z2)

theorem Qf_neg : Qf (-A) = Qf A := by simp only [Qf, Pi.neg_apply]; ring
theorem B2_sq : B2 A B ^ 2 = 4 * Qf A * Qf B - 3 * det2 A B ^ 2 := by
  simp only [B2, Qf, det2]; ring
theorem Qf_add : Qf (A + B) = Qf A + Qf B + B2 A B := by
  simp only [Qf, B2, Pi.add_apply]; ring
theorem Qf_c : Qf (-A - B) = Qf A + Qf B + B2 A B := by
  simp only [Qf, B2, Pi.sub_apply, Pi.neg_apply]; ring
theorem Qf_s1 : Qf (B + -A) = Qf A + Qf B - B2 A B := by
  simp only [Qf, B2, Pi.add_apply, Pi.neg_apply]; ring
theorem Qf_s2 : Qf (-A - B + -B) = Qf A + 4 * Qf B + 2 * B2 A B := by
  simp only [Qf, B2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
theorem Qf_s3 : Qf (A + (A + B)) = 4 * Qf A + Qf B + 2 * B2 A B := by
  simp only [Qf, B2, Pi.add_apply]; ring
theorem B2_y : B2 B (-A - B) = -B2 A B - 2 * Qf B := by
  simp only [Qf, B2, Pi.sub_apply, Pi.neg_apply]; ring
theorem B2_z : B2 (-A - B) A = -B2 A B - 2 * Qf A := by
  simp only [Qf, B2, Pi.sub_apply, Pi.neg_apply]; ring
theorem B2_neg_neg : B2 (-A) (-B) = B2 A B := by simp only [B2, Pi.neg_apply]; ring
theorem B2_swap_neg : B2 B (-A) = -B2 A B := by simp only [B2, Pi.neg_apply]; ring
theorem det2_S : det2 B (-A) = det2 A B := by simp only [det2, Pi.neg_apply]; ring
theorem det2_R : det2 B (-A - B) = det2 A B := by
  simp only [det2, Pi.sub_apply, Pi.neg_apply]; ring
theorem det2_neg_neg : det2 (-A) (-B) = det2 A B := by simp only [det2, Pi.neg_apply]; ring

end identities

/-- `B2` never vanishes on a unimodular pair. -/
theorem B2_ne_zero {A B : Z2} (h : det2 A B = 1) : B2 A B ≠ 0 := by
  intro h0
  have := B2_sq A B
  rw [h, h0] at this
  have h4 : (4 : ℤ) * (Qf A * Qf B) = 3 := by linarith
  omega

/-! ## The measure -/

/-- The size of the Farey triangle `(A, B, -A-B)`. -/
def mu (A B : Z2) : ℕ := (Qf A + Qf B + Qf (A + B)).toNat

theorem toNat_lt_of {a b : ℤ} (ha : 0 ≤ a) (h : a < b) : a.toNat < b.toNat := by omega

theorem mu_case1 {A B : Z2} (h : 0 < B2 A B) : mu B (-A) < mu A B := by
  unfold mu
  refine toNat_lt_of (add_nonneg (add_nonneg (Qf_nonneg _) (Qf_nonneg _)) (Qf_nonneg _)) ?_
  rw [Qf_add A B, Qf_neg, Qf_s1]; linarith

theorem mu_case2 {A B : Z2} (h : 0 < B2 B (-A - B)) : mu (-A - B) (-B) < mu A B := by
  unfold mu
  refine toNat_lt_of (add_nonneg (add_nonneg (Qf_nonneg _) (Qf_nonneg _)) (Qf_nonneg _)) ?_
  rw [Qf_add A B, Qf_neg, Qf_c, Qf_s2]
  rw [B2_y] at h; linarith

theorem mu_case3 {A B : Z2} (h : 0 < B2 (-A - B) A) : mu A (A + B) < mu A B := by
  unfold mu
  refine toNat_lt_of (add_nonneg (add_nonneg (Qf_nonneg _) (Qf_nonneg _)) (Qf_nonneg _)) ?_
  rw [Qf_add A B, Qf_s3]
  rw [B2_z] at h; linarith

theorem mu_neg (A B : Z2) : mu (-A) (-B) = mu A B := by
  unfold mu; rw [← neg_add, Qf_neg, Qf_neg, Qf_neg]

/-! ## Darts of a net and the recursion -/

/-- Rotation of a dart about its face: `(a, b) ↦ (b, c)` for the face `(a, b, c)`. -/
def sig (N : Net) (d : Fin N.V × Fin N.V) : Fin N.V × Fin N.V := (d.2, N.linkNext d.1 d.2)

/-- Reversal of a dart. -/
def iot {α : Type*} (d : α × α) : α × α := (d.2, d.1)

@[simp] theorem iot_iot {α : Type*} (d : α × α) : iot (iot d) = d := rfl

/-- The darts of the root triangle `(e₁, e₂, -e₁-e₂)` and their negatives. -/
def rootDart (N : Net) (d₀ : Fin N.V × Fin N.V) (A : Z2) : Fin N.V × Fin N.V :=
  if A 1 = 0 then d₀ else if A 0 = 0 then sig N d₀ else sig N (sig N d₀)

/-- The dart of `N` carried by the Farey dart `(A, B)`, with `(e₁, e₂) ↦ d₀`. -/
def dart (N : Net) (d₀ : Fin N.V × Fin N.V) (A B : Z2) : Fin N.V × Fin N.V :=
  if h₁ : 0 < B2 A B then iot (dart N d₀ B (-A))
  else if h₂ : 0 < B2 B (-A - B) then sig N (sig N (iot (dart N d₀ (-A - B) (-B))))
  else if h₃ : 0 < B2 (-A - B) A then sig N (iot (dart N d₀ A (A + B)))
  else rootDart N d₀ A
termination_by mu A B
decreasing_by
  · exact mu_case1 h₁
  · exact mu_case2 h₂
  · exact mu_case3 h₃


theorem dart_eq (N : Net) (d₀ : Fin N.V × Fin N.V) (A B : Z2) : dart N d₀ A B =
    if 0 < B2 A B then iot (dart N d₀ B (-A))
    else if 0 < B2 B (-A - B) then sig N (sig N (iot (dart N d₀ (-A - B) (-B))))
    else if 0 < B2 (-A - B) A then sig N (iot (dart N d₀ A (A + B)))
    else rootDart N d₀ A := by
  rw [dart]; simp only [dite_eq_ite]

/-! ## Darts of a closed oriented net -/

section darts
variable {N : Net} (hN : N.ClosedOriented)
include hN

/-- The face of a dart `(a, b)`: `linkNext a b` is its third vertex. -/
theorem dart_face {d : Fin N.V × Fin N.V} (hd : d ∈ N.dedges) :
    (d.2, N.linkNext d.1 d.2) ∈ N.linkArcs d.1 := by
  obtain ⟨y, hy⟩ := exists_linkArcs_of_dedge hN hd
  rwa [linkNext_eq_of_mem hN hy]

theorem sig_mem {d : Fin N.V × Fin N.V} (hd : d ∈ N.dedges) : sig N d ∈ N.dedges :=
  (dedges_of_mem_linkArcs (dart_face hN hd)).2.1

theorem iot_mem {d : Fin N.V × Fin N.V} (hd : d ∈ N.dedges) : iot d ∈ N.dedges :=
  (closedOriented_parts hN).2.1 d hd

/-- The third vertex, then the first again: `sig` has order 3. -/
theorem linkNext_linkNext {d : Fin N.V × Fin N.V} (hd : d ∈ N.dedges) :
    N.linkNext d.2 (N.linkNext d.1 d.2) = d.1 :=
  linkNext_eq_of_mem hN ((mem_linkArcs_rotate hN).1 (dart_face hN hd))

theorem sig_three {d : Fin N.V × Fin N.V} (hd : d ∈ N.dedges) : sig N (sig N (sig N d)) = d := by
  have h1 := linkNext_linkNext hN hd
  have h2 := linkNext_linkNext hN (sig_mem hN hd)
  simp only [sig] at h1 h2 ⊢
  rw [h1] at h2 ⊢; rw [h2]

theorem isFaceRot_of_dart {d : Fin N.V × Fin N.V} (hd : d ∈ N.dedges) :
    IsFaceRot N d.1 d.2 (N.linkNext d.1 d.2) := by
  have := (mem_linkArcs_iff hN).1 (dart_face hN hd)
  unfold IsFaceRot; tauto

end darts

/-! ## The two moves -/

section moves
variable {N : Net} {d₀ : Fin N.V × Fin N.V}

theorem rootDart_neg (A : Z2) : rootDart N d₀ (-A) = rootDart N d₀ A := by
  simp only [rootDart, Pi.neg_apply, neg_eq_zero]

theorem dart_neg_aux : ∀ n, ∀ A B : Z2, mu A B = n → dart N d₀ (-A) (-B) = dart N d₀ A B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn
  have f1 : -(-A) - -B = -(-A - B) := by abel
  have f2 : -A + -B = -(A + B) := by abel
  rw [dart_eq N d₀ (-A) (-B), dart_eq N d₀ A B, f1, f2, B2_neg_neg, B2_neg_neg, B2_neg_neg,
    rootDart_neg]
  split_ifs with h1 h2 h3
  · rw [ih _ (hn ▸ mu_case1 h1) B (-A) rfl]
  · rw [ih _ (hn ▸ mu_case2 h2) (-A - B) (-B) rfl]
  · rw [ih _ (hn ▸ mu_case3 h3) A (A + B) rfl]
  · rfl

theorem dart_neg (A B : Z2) : dart N d₀ (-A) (-B) = dart N d₀ A B := dart_neg_aux _ A B rfl

variable (hN : N.ClosedOriented) (hd₀ : d₀ ∈ N.dedges)
include hN hd₀

theorem dart_mem_aux : ∀ n, ∀ A B : Z2, mu A B = n → dart N d₀ A B ∈ N.dedges := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn
  rw [dart_eq]
  split_ifs with h1 h2 h3
  · exact iot_mem hN (ih _ (hn ▸ mu_case1 h1) _ _ rfl)
  · exact sig_mem hN (sig_mem hN (iot_mem hN (ih _ (hn ▸ mu_case2 h2) _ _ rfl)))
  · exact sig_mem hN (iot_mem hN (ih _ (hn ▸ mu_case3 h3) _ _ rfl))
  · unfold rootDart; split_ifs
    · exact hd₀
    · exact sig_mem hN hd₀
    · exact sig_mem hN (sig_mem hN hd₀)

theorem dart_mem (A B : Z2) : dart N d₀ A B ∈ N.dedges := dart_mem_aux hN hd₀ _ A B rfl

/-- The move across an edge. -/
theorem dart_S {A B : Z2} (h : det2 A B = 1) : dart N d₀ B (-A) = iot (dart N d₀ A B) := by
  rcases lt_or_gt_of_ne (B2_ne_zero h) with hx | hx
  · rw [dart_eq N d₀ B (-A), if_pos (by rw [B2_swap_neg]; linarith), dart_neg]
  · rw [dart_eq N d₀ A B, if_pos hx, iot_iot]

end moves

/-- The root triangle: a unimodular pair with no parent edge is `±(e₁, e₂)`, `±(e₂, -e₁-e₂)` or
`±(-e₁-e₂, e₁)`. -/
theorem root_class {A B : Z2} (h : det2 A B = 1) (hx : ¬0 < B2 A B) (hy : ¬0 < B2 B (-A - B))
    (hz : ¬0 < B2 (-A - B) A) :
    (A 0 = 1 ∧ A 1 = 0 ∧ B 0 = 0 ∧ B 1 = 1) ∨ (A 0 = 0 ∧ A 1 = 1 ∧ B 0 = -1 ∧ B 1 = -1) ∨
    (A 0 = -1 ∧ A 1 = -1 ∧ B 0 = 1 ∧ B 1 = 0) ∨ (A 0 = -1 ∧ A 1 = 0 ∧ B 0 = 0 ∧ B 1 = -1) ∨
    (A 0 = 0 ∧ A 1 = -1 ∧ B 0 = 1 ∧ B 1 = 1) ∨ (A 0 = 1 ∧ A 1 = 1 ∧ B 0 = -1 ∧ B 1 = 0) := by
  have hsq := B2_sq A B
  have hsq' := B2_sq B (-A - B)
  rw [h] at hsq; rw [det2_R, h] at hsq'
  rw [B2_y] at hy hsq'; rw [B2_z] at hz
  rw [Qf_c] at hsq'
  push Not at hx hy hz
  have qa := Qf_nonneg A; have qb := Qf_nonneg B
  set x := B2 A B; set a := Qf A; set b := Qf B
  have hb1 : 1 ≤ b := by
    by_contra hb; have : b = 0 := by omega
    rw [this] at hsq; nlinarith
  have ha1 : 1 ≤ a := by
    by_contra ha; have : a = 0 := by omega
    rw [this] at hsq; nlinarith
  have hab : a ≤ b := by nlinarith
  have hba : b ≤ a := by nlinarith
  have hc : a + b + x ≤ b := by nlinarith
  have hC1 : 1 ≤ a + b + x := by nlinarith
  have hy2 : (-x - 2 * b) ^ 2 ≤ (2 * (a + b + x)) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ 2 * (a + b + x) - (-x - 2 * b))
      (by linarith : (0:ℤ) ≤ 2 * (a + b + x) + (-x - 2 * b))]
  have hc' : b ≤ a + b + x := by nlinarith
  have hxa : x = -a := by linarith
  have ha : a = 1 := by
    have hab' : b = a := le_antisymm hba hab
    rw [hxa, hab'] at hsq; nlinarith
  have hb : b = 1 := by linarith
  have hx1 : x = -1 := by linarith
  have bd : ∀ X : Z2, Qf X = 1 → -1 ≤ X 0 ∧ X 0 ≤ 1 ∧ -1 ≤ X 1 ∧ X 1 ≤ 1 := by
    intro X hX; unfold Qf at hX
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (X 0 - X 1), sq_nonneg (X 0 + X 1),
      sq_nonneg (2 * X 0 - X 1), sq_nonneg (2 * X 1 - X 0)]
  obtain ⟨a0l, a0u, a1l, a1u⟩ := bd A ha
  obtain ⟨b0l, b0u, b1l, b1u⟩ := bd B hb
  have hd : A 0 * B 1 - A 1 * B 0 = 1 := h
  have hx2 : 2 * A 0 * B 0 - A 0 * B 1 - A 1 * B 0 + 2 * A 1 * B 1 = -1 := hx1
  generalize A 0 = a0 at *; generalize A 1 = a1 at *; generalize B 0 = b0 at *
  generalize B 1 = b1 at *
  interval_cases a0 <;> interval_cases a1 <;> interval_cases b0 <;> interval_cases b1 <;> omega


section rules
variable {N : Net} {d₀ : Fin N.V × Fin N.V} (hN : N.ClosedOriented) (hd₀ : d₀ ∈ N.dedges)
include hN hd₀

/-- The move around a triangle. -/
theorem dart_R {A B : Z2} (h : det2 A B = 1) :
    dart N d₀ B (-A - B) = sig N (dart N d₀ A B) := by
  have e1 : -B - (-A - B) = A := by abel
  have e2 : -(-A - B) = A + B := by abel
  have e3 : B + (-A - B) = -A := by abel
  have hy := B2_y A B; have hz := B2_z A B
  have qa := Qf_nonneg A; have qb := Qf_nonneg B; have qc := Qf_nonneg (-A - B)
  have hzy := B2_y B (-A - B); rw [e1] at hzy
  rw [dart_eq N d₀ B (-A - B), e1, e2, e3, dart_eq N d₀ A B]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> first | rfl | (exfalso; linarith) | skip
  · exact (sig_three hN (iot_mem hN (dart_mem hN hd₀ _ _))).symm
  · rcases root_class h (by assumption) (by assumption) (by assumption) with ⟨a0, a1, b0, b1⟩ | ⟨a0, a1, b0, b1⟩ | ⟨a0, a1, b0, b1⟩ |
      ⟨a0, a1, b0, b1⟩ | ⟨a0, a1, b0, b1⟩ | ⟨a0, a1, b0, b1⟩ <;>
      simp only [rootDart, a0, a1, b0, b1, one_ne_zero, neg_eq_zero, if_true, if_false] <;> first | rfl | exact (sig_three hN hd₀).symm

/-- `S` twice: `dart` is even. -/
theorem dart_fst_shift {X Y : Z2} (h : det2 X Y = 1) :
    (dart N d₀ X (X + Y)).1 = (dart N d₀ X Y).1 := by
  have h1 := dart_R hN hd₀ h
  have h2 := dart_R hN hd₀ (A := Y) (B := -X - Y) (by rw [det2_R, h])
  have e1 : -Y - (-X - Y) = X := by abel
  rw [e1, h1] at h2
  have h3 := dart_S hN hd₀ (A := -X - Y) (B := X) (by
    have := det2_R Y (-X - Y); rw [e1, det2_R, h] at this; exact this)
  have e2 : -(-X - Y) = X + Y := by abel
  rw [e2, h2] at h3
  rw [h3]
  exact linkNext_linkNext hN (dart_mem hN hd₀ X Y)

theorem dart_fst_shift_int {X Y : Z2} (h : det2 X Y = 1) (k : ℤ) :
    (dart N d₀ X (Y + k • X)).1 = (dart N d₀ X Y).1 := by
  have hd : ∀ j : ℤ, det2 X (Y + j • X) = 1 := fun j => by
    rw [← h]; simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have e : Y + ((k : ℤ) + 1) • X = X + (Y + (k : ℤ) • X) := by
      funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, dart_fst_shift hN hd₀ (hd k), ih]
  | pred k ih =>
    have e : Y + (-(k : ℤ)) • X = X + (Y + (-(k : ℤ) - 1) • X) := by
      funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [← ih, e, dart_fst_shift hN hd₀ (hd _)]

omit hN hd₀ in
theorem primitive_of_det {X Y : Z2} (h : det2 X Y = 1) : Primitive X := by
  unfold Primitive; rw [← Int.isCoprime_iff_gcd_eq_one]
  exact ⟨Y 1, -Y 0, by unfold det2 at h; linarith⟩

omit hN hd₀ in
theorem gcd_ab {X : Z2} (hX : Primitive X) :
    X 0 * Int.gcdA (X 0) (X 1) + X 1 * Int.gcdB (X 0) (X 1) = 1 := by
  have := Int.gcd_eq_gcd_ab (X 0) (X 1); unfold Primitive at hX; rw [hX] at this; exact this.symm

/-- The first vertex of `dart N d₀ X Y` does not depend on the partner `Y`. -/
theorem dart_fst_indep {X Y Y' : Z2} (h : det2 X Y = 1) (h' : det2 X Y' = 1) :
    (dart N d₀ X Y').1 = (dart N d₀ X Y).1 := by
  have hg := gcd_ab (primitive_of_det h)
  set gA := Int.gcdA (X 0) (X 1); set gB := Int.gcdB (X 0) (X 1)
  set k := (Y' 0 - Y 0) * gA + (Y' 1 - Y 1) * gB
  have e : Y' = Y + k • X := by
    unfold det2 at h h'
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, k]
      linear_combination (-(Y' 0 - Y 0)) * hg - gB * h' + gB * h
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, k]
      linear_combination (-(Y' 1 - Y 1)) * hg + gA * h' - gA * h
  rw [e, dart_fst_shift_int hN hd₀ h]

end rules

/-! ## The labelling -/

/-- A partner of `X` by Bézout: `det2 X (partner X) = 1` when `X` is primitive. -/
def partner (X : Z2) : Z2 := ![-Int.gcdB (X 0) (X 1), Int.gcdA (X 0) (X 1)]

theorem det2_partner {X : Z2} (hX : Primitive X) : det2 X (partner X) = 1 := by
  have := gcd_ab hX
  simp only [det2, partner, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith

/-- The Farey labelling with `(e₁, e₂) ↦ d₀`: the first vertex of the dart at a primitive vector. -/
def lab (N : Net) (d₀ : Fin N.V × Fin N.V) (X : Z2) : Fin N.V :=
  if Int.gcd (X 0) (X 1) = 1 then (dart N d₀ X (partner X)).1 else d₀.1

section labels
variable {N : Net} {d₀ : Fin N.V × Fin N.V} (hN : N.ClosedOriented) (hd₀ : d₀ ∈ N.dedges)
include hN hd₀

theorem lab_spec {X Y : Z2} (h : det2 X Y = 1) : lab N d₀ X = (dart N d₀ X Y).1 := by
  have hX := primitive_of_det h
  unfold lab; rw [if_pos (by exact hX)]; exact dart_fst_indep hN hd₀ h (det2_partner hX)

/-- The labels of the three corners of a Farey triangle. -/
theorem lab_tri {A B : Z2} (h : det2 A B = 1) :
    lab N d₀ A = (dart N d₀ A B).1 ∧ lab N d₀ B = (dart N d₀ A B).2 ∧
      lab N d₀ (-A - B) = N.linkNext (dart N d₀ A B).1 (dart N d₀ A B).2 := by
  have hB : det2 B (-A) = 1 := by rw [det2_S, h]
  have hC : det2 (-A - B) (-B - (-A - B)) = 1 := by rw [det2_R, det2_R, h]
  refine ⟨lab_spec hN hd₀ h, ?_, ?_⟩
  · rw [lab_spec hN hd₀ hB, dart_S hN hd₀ h]; rfl
  · rw [lab_spec hN hd₀ hC, dart_R hN hd₀ (by rw [det2_R, h]), dart_R hN hd₀ h]; rfl

/-- **The Farey labelling exists**: `lab N d₀` is one, for every closed oriented net and dart. -/
theorem fareyLabelling : FareyLabelling N (lab N d₀) where
  neg X := by
    by_cases hX : Int.gcd (X 0) (X 1) = 1
    · have h := det2_partner hX
      rw [lab_spec hN hd₀ (X := -X) (Y := -partner X) (by rw [det2_neg_neg, h]), dart_neg,
        lab_spec hN hd₀ h]
    · have : ¬Int.gcd ((-X) 0) ((-X) 1) = 1 := by
        simpa only [Int.gcd, Pi.neg_apply, Int.natAbs_neg] using hX
      unfold lab; rw [if_neg hX, if_neg this]
  tri A B h := by
    obtain ⟨h1, h2, h3⟩ := lab_tri hN hd₀ h
    rw [h1, h2, h3]; exact isFaceRot_of_dart hN (dart_mem hN hd₀ A B)

end labels


/-! ## Uniqueness, transport, and the deck transformations -/

/-- The standard basis. -/
def e1 : Z2 := ![1, 0]
def e2 : Z2 := ![0, 1]

theorem neg_e1_sub_e2 : -e1 - e2 = ![-1, -1] := by
  funext i; fin_cases i <;> simp [e1, e2]

theorem vec_eq {A : Z2} {a b : ℤ} (h0 : A 0 = a) (h1 : A 1 = b) : A = ![a, b] := by
  funext i; fin_cases i <;> simp [h0, h1]

/-- Any assignment of darts to unimodular pairs obeying the two moves is `dart` with its value at
`(e₁, e₂)` as base. -/
theorem eq_dart_of_rules {N : Net} (F : Z2 → Z2 → Fin N.V × Fin N.V)
    (hS : ∀ A B, det2 A B = 1 → F B (-A) = iot (F A B))
    (hR : ∀ A B, det2 A B = 1 → F B (-A - B) = sig N (F A B)) :
    ∀ A B, det2 A B = 1 → F A B = dart N (F e1 e2) A B := by
  have Fneg : ∀ A B, det2 A B = 1 → F (-A) (-B) = F A B := by
    intro A B h
    have h1 := hS B (-A) (by rw [det2_S, h])
    rw [h1, hS A B h, iot_iot]
  have key : ∀ n, ∀ A B, mu A B = n → det2 A B = 1 → F A B = dart N (F e1 e2) A B := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro A B hn h
    have hBC : det2 B (-A - B) = 1 := by rw [det2_R, h]
    have hCA : det2 (-A - B) A = 1 := by
      have := det2_R B (-A - B); rw [show -B - (-A - B) = A by abel, hBC] at this; exact this
    have fAB : F A B = sig N (F (-A - B) A) := by
      have := hR (-A - B) A hCA; rwa [show -(-A - B) - A = B by abel] at this
    have fCA : F (-A - B) A = sig N (F B (-A - B)) := by
      have := hR B (-A - B) hBC; rwa [show -B - (-A - B) = A by abel] at this
    rw [dart_eq]
    split_ifs with h1 h2 h3
    · rw [← ih _ (hn ▸ mu_case1 h1) B (-A) rfl (by rw [det2_S, h]), hS A B h, iot_iot]
    · have hC' : det2 (-A - B) (-B) = 1 := by
        have := det2_S (-A - B) B
        rw [show -(-A - B) = A + B by abel] at this
        rw [← det2_neg_neg, neg_neg, show -(-A - B) = A + B by abel]
        simp only [det2, Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at h ⊢; linarith
      rw [← ih _ (hn ▸ mu_case2 h2) (-A - B) (-B) rfl hC', fAB, fCA,
        ← hS (-A - B) (-B) hC', Fneg B (-A - B) hBC]
    · have hA' : det2 A (A + B) = 1 := by
        simp only [det2, Pi.add_apply] at h ⊢; linarith
      rw [← ih _ (hn ▸ mu_case3 h3) A (A + B) rfl hA', fAB, ← hS A (A + B) hA',
        show A + B = -(-A - B) by abel, Fneg (-A - B) A hCA]
    · have r0 : F e2 ![-1, -1] = sig N (F e1 e2) := by
        rw [← neg_e1_sub_e2]; exact hR e1 e2 (by simp [det2, e1, e2])
      have r1 : F ![-1, -1] e1 = sig N (sig N (F e1 e2)) := by
        have := hR e2 ![-1, -1] (by simp [det2, e2])
        rw [show -e2 - ![-1, -1] = e1 by funext i; fin_cases i <;> simp [e1, e2], r0] at this
        exact this
      have d12 : det2 e1 e2 = 1 := by simp [det2, e1, e2]
      have d23 : det2 e2 ![-1, -1] = 1 := by simp [det2, e2]
      have d31 : det2 ![-1, -1] e1 = 1 := by simp [det2, e1]
      have n12 := Fneg _ _ d12; have n23 := Fneg _ _ d23; have n31 := Fneg _ _ d31
      have ne1 : -e1 = ![-1, 0] := by funext i; fin_cases i <;> simp [e1]
      have ne2 : -e2 = ![0, -1] := by funext i; fin_cases i <;> simp [e2]
      have ne3 : -(![-1, -1] : Z2) = ![1, 1] := by funext i; fin_cases i <;> simp
      rw [ne1, ne2] at n12; rw [ne2, ne3] at n23; rw [ne3, ne1] at n31
      have h1' := h1; have h2' := h2; have h3' := h3
      rcases root_class h (by assumption) (by assumption) (by assumption) with
        ⟨a0, a1, b0, b1⟩ | ⟨a0, a1, b0, b1⟩ | ⟨a0, a1, b0, b1⟩ |
        ⟨a0, a1, b0, b1⟩ | ⟨a0, a1, b0, b1⟩ | ⟨a0, a1, b0, b1⟩ <;>
        rw [vec_eq a0 a1, vec_eq b0 b1] <;>
        simp only [rootDart, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero,
          neg_eq_zero, if_true, if_false, Matrix.cons_val_fin_one] <;>
        first
        | rfl
        | exact n12 | exact r0 | exact r1 | exact n23.trans r0 | exact n31.trans r1
        | skip
  exact fun A B h => key _ A B rfl h


/-- The linear map with columns `P`, `Q`: `e₁ ↦ P`, `e₂ ↦ Q`. -/
def lin (P Q X : Z2) : Z2 := X 0 • P + X 1 • Q

/-- The columns of the inverse of the map with columns `P`, `Q` (determinant 1). -/
def invP (P Q : Z2) : Z2 := ![Q 1, -P 1]
def invQ (P Q : Z2) : Z2 := ![-Q 0, P 0]

section lin
variable (P Q : Z2)

theorem lin_neg (X : Z2) : lin P Q (-X) = -lin P Q X := by
  funext i; simp only [lin, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
theorem lin_negsub (A B : Z2) : lin P Q (-A - B) = -lin P Q A - lin P Q B := by
  funext i; simp only [lin, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring
theorem det2_lin (X Y : Z2) : det2 (lin P Q X) (lin P Q Y) = det2 P Q * det2 X Y := by
  simp only [det2, lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem lin_e1 : lin P Q e1 = P := by funext i; simp [lin, e1]
theorem lin_e2 : lin P Q e2 = Q := by funext i; simp [lin, e2]
theorem det2_inv (h : det2 P Q = 1) : det2 (invP P Q) (invQ P Q) = 1 := by
  simp only [det2, invP, invQ, Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢; linarith
theorem lin_lin_inv (h : det2 P Q = 1) (X : Z2) : lin P Q (lin (invP P Q) (invQ P Q) X) = X := by
  unfold det2 at h
  funext i; fin_cases i <;>
    simp only [lin, invP, invQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination X 0 * h
  · linear_combination X 1 * h
theorem lin_inv_lin (h : det2 P Q = 1) (X : Z2) : lin (invP P Q) (invQ P Q) (lin P Q X) = X := by
  unfold det2 at h
  funext i; fin_cases i <;>
    simp only [lin, invP, invQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination X 0 * h
  · linear_combination X 1 * h

/-- The matrix of `lin P Q`. -/
def toMat : Matrix (Fin 2) (Fin 2) ℤ := !![P 0, Q 0; P 1, Q 1]

theorem toMat_mulVec (X : Z2) : toMat P Q *ᵥ X = lin P Q X := by
  funext i; fin_cases i <;>
    simp [toMat, lin, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem det_toMat : (toMat P Q).det = det2 P Q := by
  simp [toMat, Matrix.det_fin_two_of, det2]; ring

end lin

section transport
variable {N : Net} {d₀ : Fin N.V × Fin N.V} (hN : N.ClosedOriented) (hd₀ : d₀ ∈ N.dedges)
include hN hd₀

/-- Transport of the base: `dart` read through `lin P Q` is `dart` based at `dart P Q`. -/
theorem dart_lin {P Q : Z2} (hPQ : det2 P Q = 1) {A B : Z2} (h : det2 A B = 1) :
    dart N d₀ (lin P Q A) (lin P Q B) = dart N (dart N d₀ P Q) A B := by
  have := eq_dart_of_rules (fun A B => dart N d₀ (lin P Q A) (lin P Q B))
    (fun A B h => by
      simp only; rw [lin_neg]; exact dart_S hN hd₀ (by rw [det2_lin, hPQ, h, one_mul]))
    (fun A B h => by
      simp only; rw [lin_negsub]; exact dart_R hN hd₀ (by rw [det2_lin, hPQ, h, one_mul]))
    A B h
  simpa only [lin_e1, lin_e2] using this

/-- Two Farey darts carrying the same dart of `N` differ by a label-preserving map. -/
theorem dart_deck {P Q U W : Z2} (hPQ : det2 P Q = 1) (hUW : det2 U W = 1)
    (heq : dart N d₀ U W = dart N d₀ P Q) {A B : Z2} (h : det2 A B = 1) :
    dart N d₀ (lin U W (lin (invP P Q) (invQ P Q) A)) (lin U W (lin (invP P Q) (invQ P Q) B)) =
      dart N d₀ A B := by
  have h' : det2 (lin (invP P Q) (invQ P Q) A) (lin (invP P Q) (invQ P Q) B) = 1 := by
    rw [det2_lin, det2_inv P Q hPQ, h, one_mul]
  rw [dart_lin hN hd₀ hUW h', heq, ← dart_lin hN hd₀ hPQ h', lin_lin_inv P Q hPQ,
    lin_lin_inv P Q hPQ]

/-- The deck transformation taking the Farey dart `(P, Q)` to `(U, W)`. -/
theorem isDeck_of_dart_eq {P Q U W : Z2} (hPQ : det2 P Q = 1) (hUW : det2 U W = 1)
    (heq : dart N d₀ U W = dart N d₀ P Q) :
    IsDeck (lab N d₀) (toMat U W * toMat (invP P Q) (invQ P Q)) ∧
      (toMat U W * toMat (invP P Q) (invQ P Q)) *ᵥ P = U ∧
      (toMat U W * toMat (invP P Q) (invQ P Q)) *ᵥ Q = W := by
  have hg : ∀ X, (toMat U W * toMat (invP P Q) (invQ P Q)) *ᵥ X =
      lin U W (lin (invP P Q) (invQ P Q) X) := fun X => by
    rw [← Matrix.mulVec_mulVec, toMat_mulVec, toMat_mulVec]
  refine ⟨⟨?_, fun X hX => ?_⟩, ?_, ?_⟩
  · rw [Matrix.det_mul, det_toMat, det_toMat, hUW, det2_inv P Q hPQ, one_mul]
  · have hY := det2_partner hX
    have hY' : det2 ((toMat U W * toMat (invP P Q) (invQ P Q)) *ᵥ X)
        ((toMat U W * toMat (invP P Q) (invQ P Q)) *ᵥ partner X) = 1 := by
      rw [hg, hg, det2_lin, det2_lin, hUW, det2_inv P Q hPQ, hY]; ring
    rw [lab_spec hN hd₀ hY', lab_spec hN hd₀ hY, hg, hg, dart_deck hN hd₀ hPQ hUW heq hY]
  · have := lin_inv_lin P Q hPQ e1; rw [lin_e1] at this; rw [hg, this, lin_e1]
  · have := lin_inv_lin P Q hPQ e2; rw [lin_e2] at this; rw [hg, this, lin_e2]

end transport


/-! ## Every dart of the net is carried by a Farey dart -/

section surj
variable {N : Net} {d₀ : Fin N.V × Fin N.V} (hN : N.ClosedOriented) (hd₀ : d₀ ∈ N.dedges)
include hN hd₀

omit hN hd₀ in
theorem dart_e1_e2 : dart N d₀ e1 e2 = d₀ := by
  rw [dart_eq, if_neg (by simp [B2, e1, e2]), if_neg (by simp [B2, e1, e2]),
    if_neg (by simp [B2, e1, e2])]
  simp [rootDart, e1]

/-- `d` is carried by some Farey dart. -/
def Carried (N : Net) (d₀ d : Fin N.V × Fin N.V) : Prop :=
  ∃ A B : Z2, det2 A B = 1 ∧ dart N d₀ A B = d

omit hN in
theorem carried_base : Carried N d₀ d₀ := ⟨e1, e2, by simp [det2, e1, e2], dart_e1_e2⟩

theorem carried_turn {d : Fin N.V × Fin N.V} (hd : Carried N d₀ d) :
    Carried N d₀ (d.1, N.linkNext d.1 d.2) := by
  obtain ⟨A, B, h, rfl⟩ := hd
  have hBC : det2 B (-A - B) = 1 := by rw [det2_R, h]
  have hCA : det2 (-A - B) (-B - (-A - B)) = 1 := by rw [det2_R, hBC]
  refine ⟨-B - (-A - B), -(-A - B), by rw [det2_S, hCA], ?_⟩
  rw [dart_S hN hd₀ hCA, dart_R hN hd₀ hBC, dart_R hN hd₀ h]
  simp only [iot, sig]
  rw [linkNext_linkNext hN (dart_mem hN hd₀ A B)]

theorem carried_iot {d : Fin N.V × Fin N.V} (hd : Carried N d₀ d) : Carried N d₀ (iot d) := by
  obtain ⟨A, B, h, rfl⟩ := hd
  exact ⟨B, -A, by rw [det2_S, h], dart_S hN hd₀ h⟩

theorem carried_iter {v x : Fin N.V} (hd : Carried N d₀ (v, x)) (k : ℕ) :
    Carried N d₀ (v, (N.linkNext v)^[k] x) := by
  induction k with
  | zero => exact hd
  | succ k ih => rw [Function.iterate_succ_apply']; exact carried_turn hN hd₀ ih

/-- **Surjectivity**: on a connected net whose links are cycles, every dart is carried. -/
theorem carried_all (hC : N.connectedB = true) (hL : ∀ w, N.linkCycleB w = true)
    {d : Fin N.V × Fin N.V} (hd : d ∈ N.dedges) : Carried N d₀ d := by
  classical
  have spread : ∀ {v x w y : Fin N.V}, Carried N d₀ (v, x) → (w, y) ∈ N.linkArcs v →
      Carried N d₀ (v, w) := by
    intro v x w y hc hw
    obtain ⟨A, B, h, hAB⟩ := hc
    have hm := dart_mem hN hd₀ A B; rw [hAB] at hm
    obtain ⟨k, -, hk⟩ := exists_iterate_eq_of_linkCycleB hN (hL v) (dart_face hN hm) hw
    have := carried_iter hN hd₀ ⟨A, B, h, hAB⟩ k
    rwa [hk] at this
  let s := Finset.univ.filter fun v => ∃ x, Carried N d₀ (v, x)
  have hs : s = Finset.univ := by
    refine eq_univ_of_adj_closed hC ⟨d₀.1, by simp [s]; exact ⟨d₀.2, carried_base hd₀⟩⟩ ?_
    intro u w hu huw
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨x, hx⟩ := hu
    obtain ⟨y, hy⟩ := exists_linkArcs_of_adjB hN huw
    exact ⟨u, carried_iot hN hd₀ (spread hx hy)⟩
  have ha : d.1 ∈ s := hs ▸ Finset.mem_univ _
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := exists_linkArcs_of_dedge hN hd
  exact spread hx hy

end surj

end IdealPrime
