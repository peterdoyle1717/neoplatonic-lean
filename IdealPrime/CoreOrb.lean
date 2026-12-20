import IdealPrime.CoreStart
import IdealPrime.CoreFlip

/-!
# The variational core, packet C3: vertex orbits

G1 spec `notes/g1-specs/2026-11-06-idealprime-core-c3.md` §4 with the audit's fixes. For `lab = IdealPrime.lab N d₀`,
the corners of an `ITri` about one vertex form one orbit of `σ (f, i) = opp (f, i − 1)`, and every label occurs.

* the parabolic period: `lab (Y₀ + n X) = linkNext v ^[n] (lab Y₀)` (`lab_shear`), so a deck taking `Y₀` to
  `Y₀ + n X` has `deg v ∣ n` (`deg_dvd_of_shear`);
* the fan: the holonomy `P₀ = 1`, `P_{m+1} = P_m * deck (prev (σ^m c))` carries `σ^m c` to `X = lift c`, and the
  fan coordinate `fanQ X Y₀ W = det2 Y₀ W / det2 X W` of the next corner drops by the corner lengths (`hol_spec`);
  at the period, `P_r` is a shear by `k = Σ cornerLen > 0` (`fanQ_shear`), so each orbit carries at least `deg v`
  (`deg_le_orbit`);
* `cusp` gives total `deg v` with positive terms: one orbit (`vertexOrb`).
-/

namespace IdealPrime.Core
open IdealPrime FixedSep Matrix

/-- The fan coordinate about `X` with partner `Y₀`, rational. -/
def fanQ (X Y₀ W : Z2) : ℚ := (det2 Y₀ W : ℚ) / det2 X W

theorem fanQ_neg (X Y₀ W : Z2) : fanQ X Y₀ (-W) = fanQ X Y₀ W := by
  simp only [fanQ, det2_neg_right, Int.cast_neg, neg_div_neg_eq]

/-- The fan coordinate decreases by the corner length. -/
theorem fanQ_sub {X Y₀ Y Z : Z2} (hXY₀ : det2 X Y₀ = 1) (hY : det2 X Y ≠ 0) (hZ : det2 Z X ≠ 0) :
    fanQ X Y₀ Y - fanQ X Y₀ Z = cornerLen X Y Z := by
  have hZ' : det2 X Z ≠ 0 := by rw [det2_comm]; exact neg_ne_zero.2 hZ
  have hp : (det2 Y₀ Y : ℚ) * det2 X Z - det2 Y₀ Z * det2 X Y = -det2 Y Z := by
    have h1 : (det2 X Y₀ : ℚ) = 1 := by exact_mod_cast hXY₀
    rw [← mul_one (-(det2 Y Z : ℚ)), ← h1]; simp only [det2]; push_cast; ring
  have hZX : (det2 Z X : ℚ) = -det2 X Z := by simp only [det2]; push_cast; ring
  unfold fanQ cornerLen
  rw [hZX]
  have hy : (det2 X Y : ℚ) ≠ 0 := by exact_mod_cast hY
  have hz : (det2 X Z : ℚ) ≠ 0 := by exact_mod_cast hZ'
  field_simp
  linear_combination hp

/-- Cramer: in the basis `(X, Y₀)` with `det2 X Y₀ = 1`. -/
theorem cramer {X Y₀ : Z2} (h : det2 X Y₀ = 1) (W : Z2) : W = det2 W Y₀ • X + det2 X W • Y₀ := by
  funext a; fin_cases a <;> simp [det2] at h ⊢ <;> linear_combination (-(W _)) * h

/-- A unimodular matrix fixing `X` is a shear: `P W = W + k · det2 X W · X` with `k = det2 (P Y₀) Y₀`. -/
theorem shear_eq {X Y₀ : Z2} (h : det2 X Y₀ = 1) {P : Matrix (Fin 2) (Fin 2) ℤ} (hP : P.det = 1)
    (hPX : P *ᵥ X = X) : P *ᵥ Y₀ = Y₀ + det2 (P *ᵥ Y₀) Y₀ • X := by
  have h1 : det2 X (P *ᵥ Y₀) = 1 := by rw [← hPX, det2_deck hP, h]
  conv_lhs => rw [cramer h (P *ᵥ Y₀), h1, one_smul]
  abel

theorem fanQ_shear {X Y₀ : Z2} (h : det2 X Y₀ = 1) {P : Matrix (Fin 2) (Fin 2) ℤ} (hP : P.det = 1)
    (hPX : P *ᵥ X = X) {W : Z2} (hW : det2 X W ≠ 0) :
    fanQ X Y₀ (P *ᵥ W) = fanQ X Y₀ W - det2 (P *ᵥ Y₀) Y₀ := by
  have hS := shear_eq h hP hPX
  set k := det2 (P *ᵥ Y₀) Y₀
  have hPW : P *ᵥ W = det2 W Y₀ • X + det2 X W • (Y₀ + k • X) := by
    conv_lhs => rw [cramer h W]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hPX, hS]
  have hn : det2 Y₀ (P *ᵥ W) = -det2 W Y₀ - det2 X W * k := by
    rw [hPW]; simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢; linear_combination
      (-(W 0 * Y₀ 1 - W 1 * Y₀ 0) - (X 0 * W 1 - X 1 * W 0) * k) * h
  have hd : det2 X (P *ᵥ W) = det2 X W := by conv_lhs => rw [← hPX, det2_deck hP]
  have hY : det2 Y₀ W = -det2 W Y₀ := det2_comm _ _
  have hw : (det2 X W : ℚ) ≠ 0 := by exact_mod_cast hW
  unfold fanQ; rw [hn, hd, hY]; push_cast; field_simp

section period
variable {N : Net} {d₀ : Fin N.V × Fin N.V} (hN : N.ClosedOriented) (hd₀ : d₀ ∈ N.dedges)
include hN hd₀

/-- The move `(A, B) ↦ (A, A + B)` turns about `A`'s label. -/
theorem dart_turn {A B : Z2} (h : det2 A B = 1) :
    dart N d₀ A (A + B) = ((dart N d₀ A B).1, N.linkNext (dart N d₀ A B).1 (dart N d₀ A B).2) := by
  have hBC : det2 B (-A - B) = 1 := by rw [det2_R, h]
  have hCA : det2 (-A - B) (-B - (-A - B)) = 1 := by rw [det2_R, hBC]
  have e1 : -B - (-A - B) = A := by abel
  have e2 : -(-A - B) = A + B := by abel
  have := dart_S hN hd₀ hCA
  rw [dart_R hN hd₀ hBC, dart_R hN hd₀ h, e1, e2] at this
  rw [this]; simp only [iot, sig]; rw [linkNext_linkNext hN (dart_mem hN hd₀ A B)]

omit hN hd₀ in
theorem det2_shear {X Y₀ : Z2} (h : det2 X Y₀ = 1) (n : ℕ) : det2 X (Y₀ + n • X) = 1 := by
  simp only [det2, Pi.add_apply, Pi.smul_apply] at h ⊢; linear_combination h

theorem dart_shear {X Y₀ : Z2} (h : det2 X Y₀ = 1) (n : ℕ) :
    dart N d₀ X (Y₀ + n • X) = (lab N d₀ X, (N.linkNext (lab N d₀ X))^[n] (lab N d₀ Y₀)) := by
  induction n with
  | zero =>
    obtain ⟨h1, h2, -⟩ := lab_tri hN hd₀ h
    rw [zero_smul, add_zero, h1, h2]; rfl
  | succ n ih =>
    rw [show Y₀ + (n + 1) • X = X + (Y₀ + n • X) by rw [succ_nsmul]; abel, dart_turn hN hd₀ (det2_shear h n),
      ih, Function.iterate_succ_apply']

/-- **Labels along the parabolic fan**: `lab (Y₀ + n X) = linkNext v ^[n] (lab Y₀)`. -/
theorem lab_shear {X Y₀ : Z2} (h : det2 X Y₀ = 1) (n : ℕ) :
    lab N d₀ (Y₀ + n • X) = (N.linkNext (lab N d₀ X))^[n] (lab N d₀ Y₀) := by
  rw [(lab_tri hN hd₀ (det2_shear h n)).2.1, dart_shear hN hd₀ h n]

/-- **The parabolic period**: a deck fixing `X` shifts by a multiple of `deg (lab X)`. -/
theorem deg_dvd_of_shear (hL : ∀ w, N.linkCycleB w = true) {X Y₀ : Z2} (h : det2 X Y₀ = 1)
    {P : Matrix (Fin 2) (Fin 2) ℤ} (hP : IsDeck (lab N d₀) P) {n : ℕ} (hn : P *ᵥ Y₀ = Y₀ + n • X) :
    N.deg (lab N d₀ X) ∣ n := by
  have hY : Primitive Y₀ := primitive_of_det (show det2 Y₀ (-X) = 1 by rw [det2_S, h])
  have h1 := hP.2 Y₀ hY
  rw [hn, lab_shear hN hd₀ h n] at h1
  have hm : (lab N d₀ X, lab N d₀ Y₀) ∈ N.dedges := by
    obtain ⟨e1, e2, -⟩ := lab_tri hN hd₀ h; rw [e1, e2]; exact dart_mem hN hd₀ X Y₀
  obtain ⟨y, hy⟩ := exists_linkArcs_of_dedge hN hm
  rw [← length_linkArcs hN, ← minimalPeriod_linkNext hN (hL _) hy]
  exact Function.IsPeriodicPt.minimalPeriod_dvd h1

end period

namespace ITri

variable {N : Net} {lab : Z2 → Fin N.V} {vinf : Fin N.V} (T : ITri N lab vinf)

theorem fin3_sub1 (i : Fin 3) : i - 1 = i + 2 := by fin_cases i <;> rfl

/-- The side ending at corner `c`. -/
def prevS (c : Side N.faces.length) : Side N.faces.length := (c.1, c.2 - 1)

/-- `σ`: the next corner about the same vertex, the start of the side across the side ending at `c`. -/
def sig : Equiv.Perm (Side N.faces.length) where
  toFun c := T.opp (prevS c)
  invFun c := ((T.opp c).1, (T.opp c).2 + 1)
  left_inv c := by simp [prevS, T.opp_opp]
  right_inv c := by simp [prevS, T.opp_opp]

theorem sig_apply (c : Side N.faces.length) : T.sig c = T.opp (prevS c) := rfl

/-- The corner length at corner `c`. -/
def cl (c : Side N.faces.length) : ℚ :=
  cornerLen (T.lift c.1 c.2) (T.lift c.1 (c.2 + 1)) (T.lift c.1 (c.2 + 2))

theorem cl_pos (c : Side N.faces.length) : 0 < T.cl c := by
  have h0 := T.ccw c.1 c.2
  have h1 := T.ccw c.1 (c.2 + 1); rw [Core.fin3_add11] at h1
  have h2 := T.ccw c.1 (c.2 + 2); rw [Core.fin3_add21] at h2
  unfold cl cornerLen
  have : (0 : ℚ) < det2 (T.lift c.1 c.2) (T.lift c.1 (c.2 + 1)) := by exact_mod_cast h0
  have : (0 : ℚ) < det2 (T.lift c.1 (c.2 + 1)) (T.lift c.1 (c.2 + 2)) := by exact_mod_cast h1
  have : (0 : ℚ) < det2 (T.lift c.1 (c.2 + 2)) (T.lift c.1 c.2) := by exact_mod_cast h2
  positivity

theorem vert_sig (c : Side N.faces.length) : T.vert (T.sig c) = T.vert c := by
  have := T.lab_opp_st (prevS c)
  simp only [st, en, prevS, sub_add_cancel] at this
  exact this

theorem vert_sig_pow (c : Side N.faces.length) (m : ℕ) : T.vert ((T.sig ^ m) c) = T.vert c := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, T.vert_sig, ih]

/-- The fan holonomy about corner `c`: `P₀ = 1`, `P_{m+1} = P_m * deck (prev (σ^m c))`. -/
def hol (c : Side N.faces.length) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | m + 1 => hol c m * T.deck (prevS ((T.sig ^ m) c))

/-- **The fan**: `P_m` is a deck carrying the corner `σ^m c` to `X = lift c`, and the fan coordinate of the next
corner has dropped by the corner lengths so far. -/
theorem hol_spec (c : Side N.faces.length) (m : ℕ) :
    IsDeck lab (T.hol c m) ∧
      T.hol c m *ᵥ T.lift ((T.sig ^ m) c).1 ((T.sig ^ m) c).2 = T.lift c.1 c.2 ∧
      ∀ Y₀, det2 (T.lift c.1 c.2) Y₀ = 1 →
        fanQ (T.lift c.1 c.2) Y₀ (T.hol c m *ᵥ T.lift ((T.sig ^ m) c).1 (((T.sig ^ m) c).2 + 1)) =
          fanQ (T.lift c.1 c.2) Y₀ (T.lift c.1 (c.2 + 1)) - ∑ l ∈ Finset.range m, T.cl ((T.sig ^ l) c) := by
  induction m with
  | zero =>
    refine ⟨⟨by simp [hol], fun X _ => by simp [hol]⟩, ?_, fun Y₀ _ => ?_⟩
    · simp [hol]
    · simp [hol]
  | succ m ih =>
    obtain ⟨hD, hX, hf⟩ := ih
    set c' := (T.sig ^ m) c with hc'
    set H := T.hol c m
    have hs : (T.sig ^ (m + 1)) c = T.opp (prevS c') := by rw [pow_succ', Equiv.Perm.mul_apply]; rfl
    have hH : T.hol c (m + 1) = H * T.deck (prevS c') := rfl
    rw [hs, hH]
    refine ⟨hD.mul (T.deck_isDeck _), ?_, fun Y₀ hY₀ => ?_⟩
    · rw [← Matrix.mulVec_mulVec, T.deck_fst]; simp only [prevS, sub_add_cancel]; exact hX
    · rw [← Matrix.mulVec_mulVec, T.deck_snd, Matrix.mulVec_neg, fanQ_neg, Finset.sum_range_succ]
      have h0 := hf Y₀ hY₀
      have e : T.cl ((T.sig ^ m) c) = T.cl c' := rfl
      simp only [prevS, fin3_sub1]
      have hY₀' : det2 (H *ᵥ T.lift c'.1 c'.2) Y₀ = 1 := by rw [hX]; exact hY₀
      have hdY : det2 (H *ᵥ T.lift c'.1 c'.2) (H *ᵥ T.lift c'.1 (c'.2 + 1)) ≠ 0 := by
        rw [det2_deck hD.1]; exact (T.ccw _ _).ne'
      have hdZ : det2 (H *ᵥ T.lift c'.1 (c'.2 + 2)) (H *ᵥ T.lift c'.1 c'.2) ≠ 0 := by
        rw [det2_deck hD.1]; have := T.ccw c'.1 (c'.2 + 2); rw [Core.fin3_add21] at this; exact this.ne'
      have k := fanQ_sub hY₀' hdY hdZ
      rw [cornerLen_deck hD.1, hX] at k
      have : T.cl c' = cornerLen (T.lift c'.1 c'.2) (T.lift c'.1 (c'.2 + 1)) (T.lift c'.1 (c'.2 + 2)) := rfl
      rw [this]; linarith

section orbits
variable {d₀ : Fin N.V × Fin N.V} (T : ITri N (IdealPrime.lab N d₀) vinf) (hN : N.ClosedOriented)
  (hd₀ : d₀ ∈ N.dedges) (hL : ∀ w, N.linkCycleB w = true)
include hN hd₀ hL

omit hN hd₀ hL in
theorem sig_period_pos (c : Side N.faces.length) : 0 < Function.minimalPeriod T.sig c :=
  Function.minimalPeriod_pos_of_mem_periodicPts (T.sig.injective.mem_periodicPts c)

omit hN hd₀ hL in
theorem sum_orbit_pos (c : Side N.faces.length) :
    0 < ∑ l ∈ Finset.range (Function.minimalPeriod T.sig c), T.cl ((T.sig ^ l) c) :=
  Finset.sum_pos (fun _ _ => T.cl_pos _) (Finset.nonempty_range_iff.2 (T.sig_period_pos c).ne')

/-- **Each orbit carries at least the degree**: the corner lengths around one `σ`-orbit add up to a positive
multiple of `deg v`. -/
theorem deg_le_orbit (c : Side N.faces.length) :
    (N.deg (T.vert c) : ℚ) ≤ ∑ l ∈ Finset.range (Function.minimalPeriod T.sig c), T.cl ((T.sig ^ l) c) := by
  set r := Function.minimalPeriod T.sig c
  have hper : (T.sig ^ r) c = c := by rw [Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod
  obtain ⟨hD, hX, hf⟩ := T.hol_spec c r
  rw [hper] at hX hf
  set X := T.lift c.1 c.2
  have hY₀ := det2_partner (T.prim c.1 c.2)
  have hW : det2 X (T.lift c.1 (c.2 + 1)) ≠ 0 := (T.ccw _ _).ne'
  have h1 := hf _ hY₀
  rw [fanQ_shear hY₀ hD.1 hX hW] at h1
  set k := det2 (T.hol c r *ᵥ partner X) (partner X)
  have hk : (k : ℚ) = ∑ l ∈ Finset.range r, T.cl ((T.sig ^ l) c) := by linarith
  have hk0 : 0 < k := by have := T.sum_orbit_pos c; rw [← hk] at this; exact_mod_cast this
  have hn : T.hol c r *ᵥ partner X = partner X + k.toNat • X := by
    rw [shear_eq hY₀ hD.1 hX, ← natCast_zsmul, Int.toNat_of_nonneg hk0.le]
  have hd := deg_dvd_of_shear hN hd₀ hL hY₀ hD hn
  have hle := Nat.le_of_dvd (by omega) hd
  rw [← hk, show (k : ℚ) = ((k.toNat : ℤ) : ℚ) by rw [Int.toNat_of_nonneg hk0.le]]
  exact_mod_cast hle

/-- **Vertex orbits**: two corners lie in one `σ`-orbit iff they carry the same label. -/
theorem vertexOrb (c c' : Side N.faces.length) : T.sig.SameCycle c c' ↔ T.vert c = T.vert c' := by
  classical
  constructor
  · intro h; obtain ⟨i, -, hi⟩ := h.exists_pow_eq'; rw [← hi, T.vert_sig_pow]
  intro hv; by_contra hnc
  set r := Function.minimalPeriod T.sig c
  set r' := Function.minimalPeriod T.sig c'
  let O := (Finset.range r).image fun l => (T.sig ^ l) c
  let O' := (Finset.range r').image fun l => (T.sig ^ l) c'
  have inj : ∀ x : Side N.faces.length, Set.InjOn (fun l => (T.sig ^ l) x)
      (Finset.range (Function.minimalPeriod T.sig x) : Set ℕ) := by
    intro x a ha b hb hab
    simp only [Equiv.Perm.coe_pow] at hab
    exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using ha) (by simpa using hb) hab
  have hO : ∑ y ∈ O, T.cl y = ∑ l ∈ Finset.range r, T.cl ((T.sig ^ l) c) := Finset.sum_image (inj c)
  have hO' : ∑ y ∈ O', T.cl y = ∑ l ∈ Finset.range r', T.cl ((T.sig ^ l) c') :=
    Finset.sum_image (inj c')
  have hdisj : Disjoint O O' := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hx'
    have : T.sig.SameCycle ((T.sig ^ a) c) ((T.sig ^ b) c') := by rw [hb]
    exact hnc (Equiv.Perm.sameCycle_pow_right.1 (Equiv.Perm.sameCycle_pow_left.1 this))
  let S := Finset.univ.filter fun y : Side N.faces.length => IdealPrime.lab N d₀ (T.lift y.1 y.2) = T.vert c
  have hsub : O ∪ O' ⊆ S := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; exact T.vert_sig_pow c a
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; rw [hv]; exact T.vert_sig_pow c' a
  have hS : ∑ y ∈ S, T.cl y = N.deg (T.vert c) := T.cusp (T.vert c)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => (T.cl_pos y).le)
  rw [Finset.sum_union hdisj, hO, hO', hS] at hle
  have := T.deg_le_orbit hN hd₀ hL c
  have := T.sum_orbit_pos c'
  linarith

omit hd₀ in
/-- Every label occurs at some corner. -/
theorem vert_surj (hC : N.connectedB = true) (v : Fin N.V) : ∃ c, T.vert c = v := by
  classical
  by_contra h; push Not at h
  have hS := T.cusp v
  simp only [vert] at h
  rw [Finset.filter_false_of_mem (fun c _ => h c), Finset.sum_empty] at hS
  have := three_le_deg hN hC hL v
  have : (0 : ℚ) < N.deg v := by exact_mod_cast (show 0 < N.deg v by omega)
  linarith

end orbits

/-- `vertexOrb` and `vert_surj` for a prime 6-net. -/
theorem vertexOrb_prime {d₀ : Fin N.V × Fin N.V} (T : ITri N (IdealPrime.lab N d₀) vinf) (hP : N.IsPrimeSixNet)
    (hd₀ : d₀ ∈ N.dedges) :
    (∀ c c', T.sig.SameCycle c c' ↔ T.vert c = T.vert c') ∧ ∀ v, ∃ c, T.vert c = v := by
  obtain ⟨hN, hC, hL, -⟩ := isPrimeSixNet_parts hP
  exact ⟨T.vertexOrb hN hd₀ hL, T.vert_surj hN hL hC⟩

end ITri

end IdealPrime.Core
