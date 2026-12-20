import FixedSep.SeamAssembly
import FixedSep.SeamCount

/-!
# The seam loads (E4, part 1): summation by parts along cycles, and the flat star

The proof's step for the seams (proof §5, "Seams"): loads of zero sum along a closed edge path of
`N` vertices with `|δ| ≤ M` have dual size at most a constant times `N^{3/2} M / τ`, by summation by
parts and the face bound (35) (`sq_sub_le_energyFormT`).

* `dualLe_path`: on an injective path `w 0, …, w (n − 1)` whose consecutive vertices are corners of a
  common face, loads of zero sum and size at most `M` have dual size at most `√(3n) · n · M / τ`
  (each face is charged by at most three path edges, one per corner);
* `dualLe_cycles`: on a finite set `S` mapped injectively into itself by `σ`, each point periodic with
  period at most `L`, loads summing to zero around every closing of length at most `L` have dual size
  at most `√(3L) · |S| · M / τ` (one cycle at a time);
* `chordExcess_eq_zero_of_ccw`: six positively oriented triangles at `v` whose angles sum to within
  `2π` of `2π` sum to exactly `2π` (telescoping in `Real.Angle`);
* `chordExcess_eq_zero_of_model`: hence a star whose six triangles are positively oriented with angles
  within `θ` of the exponential model's, `6θ < 2π`, is flat;
* `dualLe_seam`: for a labelling `φ` of the lattice by `N`, `c`-periodic and injective modulo `c` on
  the seam of `(c, T)`, the seam's labels `seamSet φ c T` with the successor `seamMap φ c T` carry
  loads of size at most `M`, summing to zero along the seam cycles, of dual size at most
  `√(12ℓ) · (10ℓ/3) · M / τ` (`dualLe_cycles`, and fewer than `10ℓ/3` labels by `card_classes_lt`);
* `dualLe_seam_near`, `dualLe_seam_far`: on the band of the long cylinder both seams are interior,
  so the band labelling meets these hypotheses, and with the seam bound `7300/ℓ²` the dual size is at
  most `84300/(√ℓ τ)`; `disjoint_seamSet`: the two seams have disjoint labels;
* `exists_seam_loads`, `refDefect2_add`: the two-sided reference defect is `c`-periodic when `Z` and
  `P` are, and so gives loads at the labels of both seams;
* `seam_loads_placed`: both, for the two-sided reference defect of `seam_lemmas_placed`.
-/

set_option autoImplicit false

namespace FixedSep.SeamLoad

noncomputable section

open FixedSep Net Complex Seam LatChart LatDev LatBand FixedSep.EdgeForm FixedSep.SeamBand
  FixedSep.SeamAssembly
open scoped Real

variable {N : Net}

theorem lsum_finset_comm {ι κ : Type*} (l : List ι) (s : Finset κ) (g : ι → κ → ℝ) :
    (l.map fun f => ∑ i ∈ s, g f i).sum = ∑ i ∈ s, (l.map fun f => g f i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- Each face is charged at most three times by an injective path. -/
theorem sum_energyFormT_path_le {q : Fin N.V → ℝ} {τ : ℝ} (hτ : 0 < τ) (hq : N.SineMargin q τ)
    (φ : Fin N.V → ℝ) {n : ℕ} {w : ℕ → Fin N.V} (hw : ∀ i < n, ∀ j < n, w i = w j → i = j)
    (F : ℕ → Fin N.V × Fin N.V × Fin N.V) (hF : ∀ i < n, F i ∈ N.faces)
    (hFw : ∀ i < n, ∃ a : Fin 3, N.faceVertex (F i) a = w i) :
    ∑ i ∈ Finset.range n, N.energyFormT q φ φ (F i) ≤ 3 * N.energy q φ := by
  set m : Fin N.V × Fin N.V × Fin N.V → ℕ → ℝ :=
    fun f i => ∑ a : Fin 3, if N.faceVertex f a = w i then 1 else 0 with hm
  have hE : ∀ f ∈ N.faces, 0 ≤ N.energyFormT q φ φ f :=
    fun f hf => energyFormT_nonneg φ fun k => hτ.trans_le (hq f hf k)
  have hm0 : ∀ f i, 0 ≤ m f i := fun f i => Finset.sum_nonneg fun a _ => by split_ifs <;> norm_num
  -- each term is bounded by the charged sum over all faces
  have step : ∀ i ∈ Finset.range n, N.energyFormT q φ φ (F i) ≤
      (N.faces.map fun f => m f i * N.energyFormT q φ φ f).sum := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    obtain ⟨a, ha⟩ := hFw i hi'
    have h1 : 1 ≤ m (F i) i := by
      have : (if N.faceVertex (F i) a = w i then (1 : ℝ) else 0) ≤ m (F i) i :=
        Finset.single_le_sum (f := fun a => if N.faceVertex (F i) a = w i then (1 : ℝ) else 0)
          (fun b _ => by dsimp only; split_ifs <;> norm_num) (Finset.mem_univ a)
      rwa [if_pos ha] at this
    calc N.energyFormT q φ φ (F i) ≤ m (F i) i * N.energyFormT q φ φ (F i) :=
          le_mul_of_one_le_left (hE _ (hF i hi')) h1
      _ ≤ _ := single_le_lsum (g := fun f => m f i * N.energyFormT q φ φ f)
          (fun f hf => mul_nonneg (hm0 f i) (hE f hf)) (hF i hi')
  -- each face's total charge is at most three
  have hcount : ∀ f, ∑ i ∈ Finset.range n, m f i ≤ 3 := by
    intro f
    rw [hm, Finset.sum_comm]
    calc ∑ a : Fin 3, ∑ i ∈ Finset.range n, (if N.faceVertex f a = w i then (1 : ℝ) else 0)
        ≤ ∑ _a : Fin 3, (1 : ℝ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Finset.sum_boole]
          have : ((Finset.range n).filter fun i => N.faceVertex f a = w i).card ≤ 1 := by
            refine Finset.card_le_one.2 fun i hi j hj => ?_
            simp only [Finset.mem_filter, Finset.mem_range] at hi hj
            exact hw i hi.1 j hj.1 (hi.2.symm.trans hj.2)
          exact_mod_cast this
      _ = 3 := by simp
  calc ∑ i ∈ Finset.range n, N.energyFormT q φ φ (F i)
      ≤ ∑ i ∈ Finset.range n, (N.faces.map fun f => m f i * N.energyFormT q φ φ f).sum :=
        Finset.sum_le_sum step
    _ = (N.faces.map fun f => (∑ i ∈ Finset.range n, m f i) * N.energyFormT q φ φ f).sum := by
        rw [← lsum_finset_comm]
        simp only [Finset.sum_mul]
    _ ≤ (N.faces.map fun f => 3 * N.energyFormT q φ φ f).sum :=
        lsum_le_lsum fun f hf => mul_le_mul_of_nonneg_right (hcount f) (hE f hf)
    _ = 3 * N.energy q φ := by rw [lsum_mul_left]; rfl

/-- **Summation by parts along a path**: loads of zero sum and size at most `M` on an injective
path of `n` vertices, consecutive vertices corners of a common face, have dual size at most
`√(3n) · n · M / τ`. -/
theorem dualLe_path {q : Fin N.V → ℝ} {free : Finset (Fin N.V)} {τ M : ℝ} (hτ : 0 < τ)
    (hq : N.SineMargin q τ) {n : ℕ} {w : ℕ → Fin N.V} (hw : ∀ i < n, ∀ j < n, w i = w j → i = j)
    (hadj : ∀ i, i + 1 < n → ∃ f ∈ N.faces, ∃ a b : Fin 3,
      N.faceVertex f a = w i ∧ N.faceVertex f b = w (i + 1))
    {δ : ℕ → ℝ} (hsum : ∑ i ∈ Finset.range n, δ i = 0) (hM : ∀ i < n, |δ i| ≤ M) :
    N.DualLe free q (fun v => ∑ i ∈ Finset.range n, if w i = v then δ i else 0)
      (√(3 * n) * n * M / τ) := by
  intro φ _
  have e1 : ∑ v, (∑ i ∈ Finset.range n, if w i = v then δ i else 0) * φ v =
      ∑ i ∈ Finset.range n, δ i * φ (w i) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  rw [e1]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 hn)
  set G : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, δ i with hG
  -- summation by parts
  have e2 : ∑ i ∈ Finset.range n, δ i * φ (w i) =
      ∑ i ∈ Finset.range (n - 1), G (i + 1) * (φ (w i) - φ (w (i + 1))) := by
    have h := Finset.sum_range_by_parts (fun i => φ (w i)) δ n
    simp only [smul_eq_mul] at h
    rw [show ∑ i ∈ Finset.range n, δ i * φ (w i) = ∑ i ∈ Finset.range n, φ (w i) * δ i by
      simp_rw [mul_comm], h, hsum, mul_zero, zero_sub, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e2]
  -- the partial sums
  have hGb : ∀ i ∈ Finset.range (n - 1), G (i + 1) ^ 2 ≤ (n * M) ^ 2 := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have h1 : |G (i + 1)| ≤ n * M := by
      calc |G (i + 1)| ≤ ∑ j ∈ Finset.range (i + 1), |δ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range (i + 1), M :=
            Finset.sum_le_sum fun j hj => hM j (by have := Finset.mem_range.1 hj; omega)
        _ = (i + 1) * M := by simp
        _ ≤ n * M := by
            refine mul_le_mul_of_nonneg_right ?_ hM0
            exact_mod_cast (by omega : i + 1 ≤ n)
    exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  -- the faces of the path edges
  have hface : ∀ i ∈ Finset.range (n - 1), ∃ f ∈ N.faces, ∃ a b : Fin 3,
      N.faceVertex f a = w i ∧ N.faceVertex f b = w (i + 1) := by
    intro i hi
    exact hadj i (by have := Finset.mem_range.1 hi; omega)
  haveI : Nonempty (Fin N.V × Fin N.V × Fin N.V) := ⟨(w 0, w 0, w 0)⟩
  choose! F hF a b ha hb using hface
  have hd : ∀ i ∈ Finset.range (n - 1), (φ (w i) - φ (w (i + 1))) ^ 2 ≤
      N.energyFormT q φ φ (F i) / τ ^ 2 := by
    intro i hi
    rw [← ha i hi, ← hb i hi]
    exact sq_sub_le_energyFormT φ hτ (hq _ (hF i hi)) _ _
  have hsumE : ∑ i ∈ Finset.range (n - 1), N.energyFormT q φ φ (F i) ≤ 3 * N.energy q φ :=
    sum_energyFormT_path_le hτ hq φ (fun i hi j hj e => hw i (by omega) j (by omega) e) F
      (fun i hi => hF i (Finset.mem_range.2 hi)) (fun i hi => ⟨_, ha i (Finset.mem_range.2 hi)⟩)
  have hE0 : 0 ≤ N.energy q φ := energy_nonneg hτ hq φ
  calc ∑ i ∈ Finset.range (n - 1), G (i + 1) * (φ (w i) - φ (w (i + 1)))
      ≤ √(∑ i ∈ Finset.range (n - 1), G (i + 1) ^ 2) *
          √(∑ i ∈ Finset.range (n - 1), (φ (w i) - φ (w (i + 1))) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(n * (n * M) ^ 2) * √(3 * N.energy q φ / τ ^ 2) := by
        gcongr
        · calc ∑ i ∈ Finset.range (n - 1), G (i + 1) ^ 2 ≤ ∑ _i ∈ Finset.range (n - 1), (n * M) ^ 2 :=
                Finset.sum_le_sum hGb
            _ = (n - 1 : ℕ) * (n * M) ^ 2 := by simp
            _ ≤ n * (n * M) ^ 2 := by
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                exact_mod_cast Nat.sub_le n 1
        · calc ∑ i ∈ Finset.range (n - 1), (φ (w i) - φ (w (i + 1))) ^ 2
              ≤ ∑ i ∈ Finset.range (n - 1), N.energyFormT q φ φ (F i) / τ ^ 2 := Finset.sum_le_sum hd
            _ = (∑ i ∈ Finset.range (n - 1), N.energyFormT q φ φ (F i)) / τ ^ 2 := by
                rw [Finset.sum_div]
            _ ≤ 3 * N.energy q φ / τ ^ 2 := by gcongr
    _ = √(3 * n) * n * M / τ * √(N.energy q φ) := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rw [Real.sqrt_mul hn0, Real.sqrt_sq (mul_nonneg hn0 hM0), Real.sqrt_div' _ (sq_nonneg τ),
          Real.sqrt_sq hτ.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
        field_simp

/-- The points of a cycle are images of points of the cycle. -/
theorem exists_iterate_pred {σ : Fin N.V → Fin N.V} {u : Fin N.V} {p : ℕ} (hp : 0 < p)
    (hpu : σ^[p] u = u) {i : ℕ} (hi : i < p) :
    ∃ j < p, σ (σ^[j] u) = σ^[i] u := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · refine ⟨p - 1, by omega, ?_⟩
    rw [← Function.iterate_succ_apply' σ (p - 1) u, Nat.succ_eq_add_one, Nat.sub_add_cancel hp, hpu]
    rfl
  · refine ⟨i - 1, by omega, ?_⟩
    rw [← Function.iterate_succ_apply' σ (i - 1) u, Nat.succ_eq_add_one, Nat.sub_add_cancel hi0]

/-- **Loads on a family of cycles**: on a finite set `S` mapped injectively into itself by `σ`, each
point periodic with period at most `L` and joined to its image by a face, loads of size at most `M`
summing to zero around every closing of length at most `L` have dual size at most
`√(3L) · |S| · M / τ`. -/
theorem dualLe_cycles {q : Fin N.V → ℝ} {free : Finset (Fin N.V)} {τ M : ℝ} (hτ : 0 < τ)
    (hq : N.SineMargin q τ) {L : ℕ} {σ : Fin N.V → Fin N.V} {x : Fin N.V → ℝ} :
    ∀ S : Finset (Fin N.V), (∀ u ∈ S, σ u ∈ S) → (∀ u ∈ S, ∀ u' ∈ S, σ u = σ u' → u = u') →
    (∀ u ∈ S, ∃ f ∈ N.faces, ∃ a b : Fin 3, N.faceVertex f a = u ∧ N.faceVertex f b = σ u) →
    (∀ u ∈ S, ∃ n, 1 ≤ n ∧ n ≤ L ∧ σ^[n] u = u) →
    (∀ u ∈ S, ∀ n, 1 ≤ n → n ≤ L → σ^[n] u = u → ∑ i ∈ Finset.range n, x (σ^[i] u) = 0) →
    (∀ u ∈ S, |x u| ≤ M) →
    N.DualLe free q (fun v => if v ∈ S then x v else 0) (√(3 * L) * S.card * M / τ) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro hS hinj hadj hper hzero hM
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · intro φ _
    simp
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM u hu)
  obtain ⟨n, hn1, hnL, hnu⟩ := hper u hu
  have hP : Function.IsPeriodicPt σ n u := hnu
  set p := Function.minimalPeriod σ u with hp
  have hp0 : 0 < p := hP.minimalPeriod_pos (by omega)
  have hpn : p ≤ n := hP.minimalPeriod_le (by omega)
  have hpu : σ^[p] u = u := Function.isPeriodicPt_minimalPeriod σ u
  have hit : ∀ i, σ^[i] u ∈ S := by
    intro i
    induction i with
    | zero => exact hu
    | succ i ih => rw [Function.iterate_succ_apply']; exact hS _ ih
  have hwinj : ∀ i < p, ∀ j < p, σ^[i] u = σ^[j] u → i = j := fun i hi j hj e =>
    (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).1 e
  set O : Finset (Fin N.V) := (Finset.range p).image fun i => σ^[i] u with hO
  have hOS : O ⊆ S := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact hit i
  have hOcard : O.card = p := by
    rw [hO, Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj e
      exact hwinj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) e
  -- the cycle through `u`
  have hcyc : N.DualLe free q (fun v => if v ∈ O then x v else 0) (√(3 * L) * O.card * M / τ) := by
    have h := dualLe_path (free := free) (M := M) hτ hq (n := p) (w := fun i => σ^[i] u) hwinj
      (fun i _ => by
        obtain ⟨f, hf, a, b, ha, hb⟩ := hadj _ (hit i)
        exact ⟨f, hf, a, b, ha, by rw [hb, ← Function.iterate_succ_apply' σ i u]⟩)
      (δ := fun i => x (σ^[i] u)) (hzero u hu p hp0 (hpn.trans hnL) hpu)
      (fun i _ => hM _ (hit i))
    have e : (fun v => ∑ i ∈ Finset.range p, if σ^[i] u = v then x (σ^[i] u) else 0) =
        fun v => if v ∈ O then x v else 0 := by
      funext v
      rw [hO, ← Finset.sum_image (s := Finset.range p) (g := fun i => σ^[i] u)
        (f := fun y => if y = v then x y else 0)
        (fun i hi j hj e => hwinj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) e),
        Finset.sum_ite_eq']
    rw [e] at h
    refine dualLe_mono h ?_
    rw [hOcard]
    have : √(3 * p) ≤ √(3 * L) := Real.sqrt_le_sqrt (by
      have : (p : ℝ) ≤ L := by exact_mod_cast hpn.trans hnL
      linarith)
    have hpM : 0 ≤ (p : ℝ) * M / τ := by positivity
    calc √(3 * p) * p * M / τ = √(3 * p) * (p * M / τ) := by ring
      _ ≤ √(3 * L) * (p * M / τ) := mul_le_mul_of_nonneg_right this hpM
      _ = √(3 * L) * p * M / τ := by ring
  -- the rest of `S`
  have hsub : S \ O ⊂ S := by
    refine Finset.sdiff_ssubset hOS ?_
    exact ⟨u, Finset.mem_image.2 ⟨0, Finset.mem_range.2 hp0, rfl⟩⟩
  have hrest := ih (S \ O) hsub
    (fun y hy => by
      obtain ⟨hyS, hyO⟩ := Finset.mem_sdiff.1 hy
      refine Finset.mem_sdiff.2 ⟨hS y hyS, fun hσy => hyO ?_⟩
      obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hσy
      obtain ⟨j, hj, e'⟩ := exists_iterate_pred hp0 hpu (Finset.mem_range.1 hi)
      have : σ^[j] u = y := hinj _ (hit j) _ hyS (e'.trans e)
      rw [← this]
      exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩)
    (fun y hy y' hy' e => hinj y (Finset.sdiff_subset hy) y' (Finset.sdiff_subset hy') e)
    (fun y hy => hadj y (Finset.sdiff_subset hy))
    (fun y hy => hper y (Finset.sdiff_subset hy))
    (fun y hy => hzero y (Finset.sdiff_subset hy))
    (fun y hy => hM y (Finset.sdiff_subset hy))
  have hsum := dualLe_add hcyc hrest
  have e : ((fun v => if v ∈ O then x v else 0) + fun v => if v ∈ S \ O then x v else 0) =
      fun v => if v ∈ S then x v else 0 := by
    funext v
    simp only [Pi.add_apply, Finset.mem_sdiff]
    by_cases h1 : v ∈ O
    · rw [if_pos h1, if_pos (hOS h1), if_neg (fun h => h.2 h1), add_zero]
    · rw [if_neg h1, zero_add]
      by_cases h2 : v ∈ S
      · rw [if_pos ⟨h2, h1⟩, if_pos h2]
      · rw [if_neg (fun h => h2 h.1), if_neg h2]
  rw [e] at hsum
  refine dualLe_mono hsum (le_of_eq ?_)
  have hc : ((S \ O).card : ℝ) + O.card = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hOS
  rw [← hc]
  ring

/-- **The flat star**: if the six triangles of `X` at `v` are positively oriented and its chord
excess is less than `2π` in size, the excess is `0`. -/
theorem chordExcess_eq_zero_of_ccw {X : ℤ × ℤ → ℂ} {v : ℤ × ℤ} (hccw : ∀ k, Ccw X v k)
    (hsmall : |chordExcess X v| < 2 * π) : chordExcess X v = 0 := by
  have e : chordExcess X v = ∑ k : Fin 6, chordAngle X (sector v k).1 (sector v k).2 - 2 * π := by
    rw [chordExcess, starSum_eq_sum_sector]
  have hang : ((∑ k : Fin 6, chordAngle X (sector v k).1 (sector v k).2 : ℝ) : Real.Angle) = 0 := by
    rw [coe_angle_sum]
    simp_rw [coe_chordAngle_sector (hccw _)]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun k => rfl)
  obtain ⟨m, hm⟩ := Real.Angle.coe_eq_zero_iff.1 hang
  rw [zsmul_eq_mul] at hm
  rw [e] at hsmall ⊢
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hsmall
  rw [← hm] at h1 h2 ⊢
  have a : (0 : ℝ) < m := by
    by_contra h
    replace h := not_lt.1 h
    nlinarith
  have b : (m : ℝ) < 2 := by
    by_contra h
    replace h := not_lt.1 h
    nlinarith
  have a' : (0 : ℤ) < m := by exact_mod_cast a
  have b' : m < 2 := by exact_mod_cast b
  have : m = 1 := by omega
  rw [this]
  simp

/-- **The flat star near the model**: six positively oriented triangles at `v` whose angles are
within `θ` of the exponential model's, with `6θ < 2π`, close up flat. -/
theorem chordExcess_eq_zero_of_model {mc nc : ℤ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hℓ : 32 * π ≤ ellOf mc nc) {X : ℤ × ℤ → ℂ} {v : ℤ × ℤ} {θ : ℝ} (hθ : 6 * θ < 2 * π)
    (hccw : ∀ k, Ccw X v k)
    (hang : ∀ k, |chordAngle X (sector v k).1 (sector v k).2 -
      chordAngle (devX (expE mc nc ε) (ω * expE mc nc ε)) (sector v k).1 (sector v k).2| ≤ θ) :
    chordExcess X v = 0 := by
  refine chordExcess_eq_zero_of_ccw hccw ?_
  have hπ := Real.pi_pos
  obtain ⟨A, B, -, hM, -, hc, -⟩ := lemmaP hε (by linarith : 8 * π ≤ ellOf mc nc)
  have hE := lemmaP_chordExcess hε hℓ hc hM (A' := expE mc nc ε) (B' := ω * expE mc nc ε)
    (by rw [norm_sub_rev, norm_sub_rev (ω * expE mc nc ε)]; exact hc) v
  have e : chordExcess X v = ∑ k : Fin 6, (chordAngle X (sector v k).1 (sector v k).2 -
      chordAngle (devX (expE mc nc ε) (ω * expE mc nc ε)) (sector v k).1 (sector v k).2) := by
    rw [chordExcess, starSum_eq_sum_sector] at hE ⊢
    rw [Finset.sum_sub_distrib]
    linarith
  rw [e]
  calc |∑ k : Fin 6, _| ≤ ∑ k : Fin 6, |chordAngle X (sector v k).1 (sector v k).2 -
        chordAngle (devX (expE mc nc ε) (ω * expE mc nc ε)) (sector v k).1 (sector v k).2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 6, θ := Finset.sum_le_sum fun k _ => hang k
    _ = 6 * θ := by simp
    _ < 2 * π := hθ

/-! ## The seam on the net -/

open Classical in
/-- The labels of the seam vertices of `(c, T)` under `φ`. -/
def seamSet (φ : ℤ × ℤ → Fin N.V) (c : ℤ × ℤ) (T : ℤ) : Finset (Fin N.V) :=
  Finset.univ.filter fun y => ∃ v, IsSeam c T v ∧ φ v = y

open Classical in
/-- The successor of a seam label: the label of the successor of a seam vertex carrying it (the
identity off the seam labels). -/
def seamMap (φ : ℤ × ℤ → Fin N.V) (c : ℤ × ℤ) (T : ℤ) (y : Fin N.V) : Fin N.V :=
  if h : ∃ v, IsSeam c T v ∧ φ v = y then φ (seamNext c T h.choose) else y

section transfer

variable {φ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {T : ℤ}

theorem mem_seamSet {y : Fin N.V} : y ∈ seamSet φ c T ↔ ∃ v, IsSeam c T v ∧ φ v = y := by
  unfold seamSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem per_zsmul {α : Type*} {g : ℤ × ℤ → α} (hper : ∀ v, g (v + c) = g v) (v : ℤ × ℤ) (n : ℤ) :
    g (v + n • c) = g v := by
  refine Int.induction_on n (by rw [zero_smul, add_zero]) (fun k ih => ?_) (fun k ih => ?_)
  · rw [add_smul, one_smul, ← add_assoc, hper, ih]
  · rw [← ih, ← hper (v + (-(k : ℤ) - 1) • c)]
    congr 1
    rw [sub_smul, one_smul]
    abel

theorem seamMap_spec (hper : ∀ v, φ (v + c) = φ v)
    (hmod : ∀ v w, IsSeam c T v → IsSeam c T w → φ v = φ w → ∃ n : ℤ, v - w = n • c)
    {v : ℤ × ℤ} (hv : IsSeam c T v) : seamMap φ c T (φ v) = φ (seamNext c T v) := by
  have h : ∃ w, IsSeam c T w ∧ φ w = φ v := ⟨v, hv, rfl⟩
  unfold seamMap
  rw [dif_pos h]
  obtain ⟨hw, hwv⟩ := h.choose_spec
  obtain ⟨n, hn⟩ := hmod _ _ hw hv hwv
  have hc0 : cH c (n • c) = 0 := by rw [cH_zsmul, cH_self, mul_zero]
  rw [sub_eq_iff_eq_add'.1 hn, seamNext_add hc0, per_zsmul hper]

theorem iterate_seamMap (hper : ∀ v, φ (v + c) = φ v)
    (hmod : ∀ v w, IsSeam c T v → IsSeam c T w → φ v = φ w → ∃ n : ℤ, v - w = n • c)
    {v : ℤ × ℤ} (hv : IsSeam c T v) (i : ℕ) :
    (seamMap φ c T)^[i] (φ v) = φ ((seamNext c T)^[i] v) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      seamMap_spec hper hmod (isSeam_iterate hv i)]

open Classical in
/-- Loads exist: if `φ` is injective modulo `c` on two seams whose labels are disjoint, a
`c`-periodic function `D` on the lattice is the load at the labels of both. -/
theorem exists_seam_loads {c' : ℤ × ℤ} {T' : ℤ}
    (hmod : ∀ v w, IsSeam c T v → IsSeam c T w → φ v = φ w → ∃ n : ℤ, v - w = n • c)
    (hmod' : ∀ v w, IsSeam c' T' v → IsSeam c' T' w → φ v = φ w → ∃ n : ℤ, v - w = n • c)
    (hdisj : Disjoint (seamSet φ c T) (seamSet φ c' T')) {D : ℤ × ℤ → ℝ}
    (hD : ∀ v, D (v + c) = D v) :
    ∃ x : Fin N.V → ℝ, (∀ v, IsSeam c T v → x (φ v) = D v) ∧
      ∀ v, IsSeam c' T' v → x (φ v) = D v := by
  have key : ∀ v, (IsSeam c T v ∨ IsSeam c' T' v) →
      (if h : ∃ w, (IsSeam c T w ∨ IsSeam c' T' w) ∧ φ w = φ v then D h.choose else 0) = D v := by
    intro v hv
    have h : ∃ w, (IsSeam c T w ∨ IsSeam c' T' w) ∧ φ w = φ v := ⟨v, hv, rfl⟩
    rw [dif_pos h]
    obtain ⟨hw, hwv⟩ := h.choose_spec
    obtain ⟨n, hn⟩ : ∃ n : ℤ, h.choose - v = n • c := by
      rcases hw with hw | hw <;> rcases hv with hv | hv
      · exact hmod _ _ hw hv hwv
      · exact (Finset.disjoint_left.1 hdisj (mem_seamSet.2 ⟨_, hw, rfl⟩)
          (mem_seamSet.2 ⟨v, hv, hwv.symm⟩)).elim
      · exact (Finset.disjoint_left.1 hdisj (mem_seamSet.2 ⟨v, hv, rfl⟩)
          (mem_seamSet.2 ⟨_, hw, hwv⟩)).elim
      · exact hmod' _ _ hw hv hwv
    rw [sub_eq_iff_eq_add'.1 hn, per_zsmul hD]
  exact ⟨fun y => if h : ∃ w, (IsSeam c T w ∨ IsSeam c' T' w) ∧ φ w = y then D h.choose else 0,
    fun v hv => key v (Or.inl hv), fun v hv => key v (Or.inr hv)⟩

/-- Fewer than `10ℓ/3` seam labels (`card_classes_lt`). -/
theorem card_seamSet_lt (hc : c ≠ 0) (hper : ∀ v, φ (v + c) = φ v) :
    ((seamSet φ c T).card : ℝ) < 10 / 3 * ellOf c.1 c.2 := by
  have hrep : ∀ y ∈ seamSet φ c T, ∃ v, IsSeam c T v ∧ φ v = y := fun y hy => mem_seamSet.1 hy
  choose! r hr hrφ using hrep
  have hinj : Set.InjOn r (seamSet φ c T) := fun y hy y' hy' e => by
    rw [← hrφ y hy, ← hrφ y' hy', e]
  have hS := card_classes_lt (T := T) hc ((seamSet φ c T).image r)
    (fun v hv => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
      exact hr y hy)
    (fun v hv w hw k e => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hw
      have h2 : y = y' := by
        rw [← hrφ y hy, ← hrφ y' hy', sub_eq_iff_eq_add'.1 e, per_zsmul hper]
      rw [h2])
  rwa [Finset.card_image_of_injOn hinj] at hS

/-- **The seam loads on the net.** Let `φ` be `c`-periodic and injective modulo `c` on the seam of
`(c, T)`, with each seam vertex and its successor labelled by corners of a face. Loads `x` that are
`d` at the seam labels, with `|d| ≤ M` there, every seam vertex on a seam cycle of at most `4ℓ`
vertices and `d` summing to zero along every such cycle, have dual size at most
`√(12ℓ) · (10ℓ/3) · M / τ` on the seam labels (`dualLe_cycles` with `L = ⌊4ℓ⌋`, and
`card_seamSet_lt`). -/
theorem dualLe_seam {q : Fin N.V → ℝ} {free : Finset (Fin N.V)} {τ M ℓ : ℝ} (hτ : 0 < τ)
    (hq : N.SineMargin q τ) (hc : c ≠ 0) (hℓ : ellOf c.1 c.2 = ℓ) (hper : ∀ v, φ (v + c) = φ v)
    (hmod : ∀ v w, IsSeam c T v → IsSeam c T w → φ v = φ w → ∃ n : ℤ, v - w = n • c)
    (hadj : ∀ v, IsSeam c T v → ∃ f ∈ N.faces, ∃ a b : Fin 3,
      N.faceVertex f a = φ v ∧ N.faceVertex f b = φ (seamNext c T v))
    {x : Fin N.V → ℝ} {d : ℤ × ℤ → ℝ} (hx : ∀ v, IsSeam c T v → x (φ v) = d v) (hM0 : 0 ≤ M)
    (hM : ∀ v, IsSeam c T v → |d v| ≤ M)
    (hcyc : ∀ v, IsSeam c T v → ∃ n : ℕ, ∃ j : ℤ, 1 ≤ n ∧ (n : ℝ) ≤ 4 * ℓ ∧ 0 < j ∧
      (seamNext c T)^[n] v = v + j • c)
    (hzero : ∀ v, IsSeam c T v → ∀ (n : ℕ) (j : ℤ), 1 ≤ n → (n : ℝ) ≤ 4 * ℓ →
      (seamNext c T)^[n] v = v + j • c → ∑ i ∈ Finset.range n, d ((seamNext c T)^[i] v) = 0) :
    N.DualLe free q (fun y => if y ∈ seamSet φ c T then x y else 0)
      (√(12 * ℓ) * (10 / 3 * ℓ) * M / τ) := by
  have hℓ0 : 0 ≤ ℓ := hℓ ▸ norm_nonneg _
  have hLℓ : ((⌊4 * ℓ⌋₊ : ℕ) : ℝ) ≤ 4 * ℓ := Nat.floor_le (by linarith)
  have hσ : ∀ v, IsSeam c T v → seamMap φ c T (φ v) = φ (seamNext c T v) :=
    fun v hv => seamMap_spec hper hmod hv
  have hit : ∀ v, IsSeam c T v → ∀ i : ℕ,
      (seamMap φ c T)^[i] (φ v) = φ ((seamNext c T)^[i] v) :=
    fun v hv i => iterate_seamMap hper hmod hv i
  have h := dualLe_cycles (free := free) (L := ⌊4 * ℓ⌋₊) (σ := seamMap φ c T) (x := x) hτ hq
    (seamSet φ c T)
    (fun y hy => by
      obtain ⟨v, hv, rfl⟩ := mem_seamSet.1 hy
      exact mem_seamSet.2 ⟨_, isSeam_seamNext hv, (hσ v hv).symm⟩)
    (fun y hy y' hy' e => by
      obtain ⟨v, hv, rfl⟩ := mem_seamSet.1 hy
      obtain ⟨w, hw, rfl⟩ := mem_seamSet.1 hy'
      rw [hσ v hv, hσ w hw] at e
      obtain ⟨n, hn⟩ := hmod _ _ (isSeam_seamNext hv) (isSeam_seamNext hw) e
      have hc0 : cH c (n • c) = 0 := by rw [cH_zsmul, cH_self, mul_zero]
      have e' : seamNext c T v = seamNext c T (w + n • c) := by
        rw [seamNext_add hc0]
        exact sub_eq_iff_eq_add'.1 hn
      rw [seamNext_injOn hv ((isSeam_add hc0 w).2 hw) e', per_zsmul hper])
    (fun y hy => by
      obtain ⟨v, hv, rfl⟩ := mem_seamSet.1 hy
      obtain ⟨f, hf, a, b, ha, hb⟩ := hadj v hv
      exact ⟨f, hf, a, b, ha, by rw [hb, hσ v hv]⟩)
    (fun y hy => by
      obtain ⟨v, hv, rfl⟩ := mem_seamSet.1 hy
      obtain ⟨n, j, hn1, hn, -, hj⟩ := hcyc v hv
      exact ⟨n, hn1, Nat.le_floor hn, by rw [hit v hv, hj, per_zsmul hper]⟩)
    (fun y hy n hn1 hnL hny => by
      obtain ⟨v, hv, rfl⟩ := mem_seamSet.1 hy
      rw [hit v hv] at hny
      obtain ⟨j, hj⟩ := hmod _ _ (isSeam_iterate hv n) hv hny
      have hn : (n : ℝ) ≤ 4 * ℓ := (Nat.cast_le.2 hnL).trans hLℓ
      calc ∑ i ∈ Finset.range n, x ((seamMap φ c T)^[i] (φ v))
          = ∑ i ∈ Finset.range n, d ((seamNext c T)^[i] v) :=
            Finset.sum_congr rfl fun i _ => by rw [hit v hv, hx _ (isSeam_iterate hv i)]
        _ = 0 := hzero v hv n j hn1 hn (sub_eq_iff_eq_add'.1 hj))
    (fun y hy => by
      obtain ⟨v, hv, rfl⟩ := mem_seamSet.1 hy
      rw [hx v hv]
      exact hM v hv)
  refine dualLe_mono h ?_
  have hcard := (card_seamSet_lt (T := T) hc hper).le
  rw [hℓ] at hcard
  have hs : √(3 * (⌊4 * ℓ⌋₊ : ℕ)) ≤ √(12 * ℓ) := Real.sqrt_le_sqrt (by linarith)
  have hMτ : 0 ≤ M / τ := div_nonneg hM0 hτ.le
  calc √(3 * (⌊4 * ℓ⌋₊ : ℕ)) * (seamSet φ c T).card * M / τ
      = √(3 * (⌊4 * ℓ⌋₊ : ℕ)) * (seamSet φ c T).card * (M / τ) := by ring
    _ ≤ √(12 * ℓ) * (10 / 3 * ℓ) * (M / τ) := by gcongr
    _ = √(12 * ℓ) * (10 / 3 * ℓ) * M / τ := by ring

end transfer

/-! ## The two seams of the band -/

section band

variable {x₀ : Fin N.V} {k₀ : ℕ}

theorem seamHt_pos {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : 0 < seamHt ℓ := by
  unfold seamHt
  have := Real.log_nonneg hℓ
  exact mul_pos (by linarith) (by linarith)

/-- The band height of a lattice point is that of `z₀` plus its strip height. -/
theorem bandY_latZ_eq {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (z₀ : ℂ) (v : ℤ × ℤ) :
    bandY c (latZ v) = bandY c z₀ + (stripPt c z₀ v).im := by
  rw [← bandY_strip hc (stripPt c z₀ v), ← bandY_add]
  congr 1
  exact (stripPt_spec (norm_pos_iff.1 hc) z₀ v).symm

/-- A lattice point in the window of the threshold `T₀` has strip height within `√3/3` of it. -/
theorem abs_im_stripPt_sub_le {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (z₀ : ℂ) {v : ℤ × ℤ} {T₀ : ℤ}
    (hw : |3 * cH c v - T₀| ≤ offsBound c) : |(stripPt c z₀ v).im - thrHt c z₀ T₀| ≤ √3 / 3 := by
  have hc' : latPt c.1 c.2 ≠ 0 := norm_pos_iff.1 hc
  have hn : 0 < ‖latPt c.1 c.2‖ := hc
  have hob : (offsBound c : ℝ) ≤ 2 * ‖latPt c.1 c.2‖ := offsBound_le_two_ell c
  have hw' : |3 * (cH c v : ℝ) - T₀| ≤ offsBound c := by exact_mod_cast hw
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  rw [im_stripPt_sub_thrHt hc', abs_div, abs_mul, abs_of_pos hn,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ √3 / 6), div_le_iff₀ hn]
  calc √3 / 6 * |3 * (cH c v : ℝ) - T₀| ≤ √3 / 6 * (2 * ‖latPt c.1 c.2‖) := by
        gcongr
        exact hw'.trans hob
    _ = √3 / 3 * ‖latPt c.1 c.2‖ := by ring

/-- The near seam is interior to the band. -/
theorem abs_bandY_add_one_lt_near {c : ℤ × ℤ} (hℓ : 1 ≤ ‖latZ c‖) {Y : ℝ} {z₀ : ℂ} {H : ℝ}
    (hz₀ : -Y + 1 + √3 / 3 ≤ bandY c z₀) (hz₀H : bandY c z₀ + H + 1 + √3 / 3 ≤ Y)
    (hH : 2 * seamHt ‖latZ c‖ + ‖latZ c‖ ≤ H) {T : ℤ} (t2 : seamHt ‖latZ c‖ < thrHt c z₀ T)
    (t3 : thrHt c z₀ T < seamHt ‖latZ c‖ + 1) {v : ℤ × ℤ} (hv : IsSeam c T v) :
    |bandY c (latZ v)| + 1 < Y := by
  have hc : 0 < ‖latZ c‖ := by linarith
  have hs := abs_le.1 (abs_im_stripPt_sub_le hc z₀ (abs_three_cH_sub_le hv))
  have hY := bandY_latZ_eq hc z₀ v
  have h0 := seamHt_pos hℓ
  have : |bandY c (latZ v)| < Y - 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  linarith

/-- The far seam is interior to the band. -/
theorem abs_bandY_add_one_lt_far {c : ℤ × ℤ} (hℓ : 1 ≤ ‖latZ c‖) {Y : ℝ} {z₀ : ℂ} {H : ℝ}
    (hz₀ : -Y + 1 + √3 / 3 ≤ bandY c z₀) (hz₀H : bandY c z₀ + H + 1 + √3 / 3 ≤ Y)
    (hH : 2 * seamHt ‖latZ c‖ + ‖latZ c‖ ≤ H) {Tf : ℤ}
    (t4 : H - seamHt ‖latZ c‖ - 1 ≤ thrHt c z₀ (Tf - 1))
    (t5 : thrHt c z₀ (Tf - 1) < H - seamHt ‖latZ c‖) {v : ℤ × ℤ}
    (hv : IsSeam (-c.1, -c.2) (1 - Tf) v) : |bandY c (latZ v)| + 1 < Y := by
  have hc : 0 < ‖latZ c‖ := by linarith
  have hw : |3 * cH c v - (Tf - 1)| ≤ offsBound c := by
    have := abs_three_cH_add_le hv
    rwa [show -(1 - Tf) = Tf - 1 by ring] at this
  have hs := abs_le.1 (abs_im_stripPt_sub_le hc z₀ hw)
  have hY := bandY_latZ_eq hc z₀ v
  have h0 := seamHt_pos hℓ
  have : |bandY c (latZ v)| < Y - 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  linarith

theorem mem_latVerts_band {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) {Y : ℝ} {v : ℤ × ℤ}
    (hv : |bandY c (latZ v)| + 1 < Y) : v ∈ latVerts (bandFaces c Y) :=
  ⟨(sector v 0).1, mem_latInt_band hc hv 0, (sector v 0).2, (corner_sector v 0).1⟩

/-- The corners of a chart face are labelled by the corners of a face of `N`. -/
theorem exists_face_of_chart (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {F : LatFace} (hF : F ∈ 𝓡) :
    ∃ f ∈ N.faces, ∀ i : Fin 3, ∃ a : Fin 3, N.faceVertex f a = φ (corner F i) := by
  rcases (mem_linkArcs_iff hN).1 (hφ F hF).2 with h | h | h
  · exact ⟨_, h, fun i => ⟨i, by fin_cases i <;> rfl⟩⟩
  · exact ⟨_, h, fun i => ⟨i + 1, by fin_cases i <;> rfl⟩⟩
  · exact ⟨_, h, fun i => ⟨i + 2, by fin_cases i <;> rfl⟩⟩

/-- An interior vertex of the band and each of its six neighbours are labelled by corners of a
face of `N`. -/
theorem adj_band (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2) {v : ℤ × ℤ}
    (hv : |bandY c (latZ v)| + 1 < Y) (k : Fin 6) :
    ∃ f ∈ N.faces, ∃ a b : Fin 3, N.faceVertex f a = bandLabel N x₀ k₀ c v ∧
      N.faceVertex f b = bandLabel N x₀ k₀ c (v + ustep k) := by
  obtain ⟨f, hf, hfi⟩ := exists_face_of_chart h.1
    (isLatChart_band h h6 hcone hc hcR hclose hband) (mem_latInt_band hc hv k)
  obtain ⟨h0, h1, -⟩ := corner_sector v k
  obtain ⟨a, ha⟩ := hfi (sector v k).2
  obtain ⟨b, hb⟩ := hfi ((sector v k).2 + 1)
  exact ⟨f, hf, a, b, by rw [ha, h0], by rw [hb, h1]⟩

/-- `√(12ℓ) · (10ℓ/3) · (7300/ℓ²) ≤ 84300/√ℓ`. -/
theorem seam_const_le {ℓ τ : ℝ} (hℓ : 0 < ℓ) (hτ : 0 < τ) :
    √(12 * ℓ) * (10 / 3 * ℓ) * (7300 / ℓ ^ 2) / τ ≤ 84300 / √ℓ / τ := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ ℓ = s ^ 2 :=
    ⟨√ℓ, Real.sqrt_pos.2 hℓ, (Real.sq_sqrt hℓ.le).symm⟩
  have hs0 : s ≠ 0 := hs.ne'
  have h12 : √12 < 34642 / 10000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have e1 : √(12 * s ^ 2) = √12 * s := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hs.le]
  have e2 : √12 * s * (10 / 3 * s ^ 2) * (7300 / (s ^ 2) ^ 2) = √12 * (73000 / 3) / s := by
    field_simp
    ring
  rw [e1, e2, Real.sqrt_sq hs.le]
  have : √12 * (73000 / 3) ≤ 84300 := by linarith
  gcongr

variable {q : Fin N.V → ℝ} {free : Finset (Fin N.V)} {τ : ℝ}

/-- **The near seam load** (proof §5, "Seams"). On the band of `seam_lemmas_placed`, loads that are
a function `d` at the near seam's labels, `|d| ≤ 7300/ℓ²` there, with the seam cycles and zero
sums of `seam_lemmas_placed`, have dual size at most `84300/(√ℓ τ)` on the near seam's labels. -/
theorem dualLe_seam_near (hτ : 0 < τ) (hq : N.SineMargin q τ) (h : N.IsTriSurface)
    (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hℓ : 1 ≤ ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c)
    {z₀ : ℂ} {H : ℝ} (hz₀ : -Y + 1 + √3 / 3 ≤ bandY c z₀)
    (hz₀H : bandY c z₀ + H + 1 + √3 / 3 ≤ Y) (hH : 2 * seamHt ‖latZ c‖ + ‖latZ c‖ ≤ H) {T : ℤ}
    (t2 : seamHt ‖latZ c‖ < thrHt c z₀ T) (t3 : thrHt c z₀ T < seamHt ‖latZ c‖ + 1)
    {x : Fin N.V → ℝ} {d : ℤ × ℤ → ℝ} (hx : ∀ v, IsSeam c T v → x (bandLabel N x₀ k₀ c v) = d v)
    (hM : ∀ v, IsSeam c T v → |d v| ≤ 7300 / ‖latZ c‖ ^ 2)
    (hcyc : ∀ v, IsSeam c T v → ∃ n : ℕ, ∃ j : ℤ, 1 ≤ n ∧ (n : ℝ) ≤ 4 * ‖latZ c‖ ∧ 0 < j ∧
      (seamNext c T)^[n] v = v + j • c)
    (hzero : ∀ v, IsSeam c T v → ∀ (n : ℕ) (j : ℤ), 1 ≤ n → (n : ℝ) ≤ 4 * ‖latZ c‖ →
      (seamNext c T)^[n] v = v + j • c → ∑ i ∈ Finset.range n, d ((seamNext c T)^[i] v) = 0) :
    N.DualLe free q (fun y => if y ∈ seamSet (bandLabel N x₀ k₀ c) c T then x y else 0)
      (84300 / √‖latZ c‖ / τ) := by
  have hc : 0 < ‖latZ c‖ := by linarith
  have hR : 1 ≤ R := by linarith [norm_nonneg (latZ c)]
  have hnear : ∀ v, IsSeam c T v → |bandY c (latZ v)| + 1 < Y :=
    fun v hv => abs_bandY_add_one_lt_near hℓ hz₀ hz₀H hH t2 t3 hv
  refine dualLe_mono (dualLe_seam (ℓ := ‖latZ c‖) hτ hq (ne_zero_of_norm_pos hc) rfl
    (bandLabel_add hc)
    (fun v w hv hw e => hmod_band hc hR hband hembc v (mem_latVerts_band hc (hnear v hv)) w
      (mem_latVerts_band hc (hnear w hw)) e)
    (fun v hv => adj_band h h6 hcone hc hcR hclose hband (hnear v hv) (upStep c T v))
    hx (by positivity) hM hcyc hzero) (seam_const_le hc hτ)

/-- **The far seam load**: as `dualLe_seam_near`, for the far seam `(−c, 1 − Tf)`. -/
theorem dualLe_seam_far (hτ : 0 < τ) (hq : N.SineMargin q τ) (h : N.IsTriSurface)
    (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hℓ : 1 ≤ ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c)
    {z₀ : ℂ} {H : ℝ} (hz₀ : -Y + 1 + √3 / 3 ≤ bandY c z₀)
    (hz₀H : bandY c z₀ + H + 1 + √3 / 3 ≤ Y) (hH : 2 * seamHt ‖latZ c‖ + ‖latZ c‖ ≤ H) {Tf : ℤ}
    (t4 : H - seamHt ‖latZ c‖ - 1 ≤ thrHt c z₀ (Tf - 1))
    (t5 : thrHt c z₀ (Tf - 1) < H - seamHt ‖latZ c‖)
    {x : Fin N.V → ℝ} {d : ℤ × ℤ → ℝ}
    (hx : ∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v → x (bandLabel N x₀ k₀ c v) = d v)
    (hM : ∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v → |d v| ≤ 7300 / ‖latZ c‖ ^ 2)
    (hcyc : ∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v → ∃ n : ℕ, ∃ j : ℤ, 1 ≤ n ∧
      (n : ℝ) ≤ 4 * ‖latZ c‖ ∧ 0 < j ∧
      (seamNext (-c.1, -c.2) (1 - Tf))^[n] v = v + j • (-c.1, -c.2))
    (hzero : ∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v → ∀ (n : ℕ) (j : ℤ), 1 ≤ n →
      (n : ℝ) ≤ 4 * ‖latZ c‖ →
      (seamNext (-c.1, -c.2) (1 - Tf))^[n] v = v + j • (-c.1, -c.2) →
      ∑ i ∈ Finset.range n, d ((seamNext (-c.1, -c.2) (1 - Tf))^[i] v) = 0) :
    N.DualLe free q
      (fun y => if y ∈ seamSet (bandLabel N x₀ k₀ c) (-c.1, -c.2) (1 - Tf) then x y else 0)
      (84300 / √‖latZ c‖ / τ) := by
  have hc : 0 < ‖latZ c‖ := by linarith
  have hR : 1 ≤ R := by linarith [norm_nonneg (latZ c)]
  have hfar : ∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v → |bandY c (latZ v)| + 1 < Y :=
    fun v hv => abs_bandY_add_one_lt_far hℓ hz₀ hz₀H hH t4 t5 hv
  have hc0 := ne_zero_of_norm_pos hc
  have hc' : ((-c.1, -c.2) : ℤ × ℤ) ≠ 0 := fun e => hc0 (by
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at e1 e2
    exact Prod.ext e1 e2)
  have hper : ∀ v, bandLabel N x₀ k₀ c (v + (-c.1, -c.2)) = bandLabel N x₀ k₀ c v := fun v => by
    rw [← bandLabel_add hc (v + (-c.1, -c.2))]
    congr 1
    ext <;> simp
  refine dualLe_mono (dualLe_seam (ℓ := ‖latZ c‖) hτ hq hc' (ellOf_neg c.1 c.2) hper
    (fun v w hv hw e => by
      obtain ⟨n, hn⟩ := hmod_band hc hR hband hembc v (mem_latVerts_band hc (hfar v hv)) w
        (mem_latVerts_band hc (hfar w hw)) e
      exact ⟨-n, by rw [hn]; ext <;> simp⟩)
    (fun v hv => adj_band h h6 hcone hc hcR hclose hband (hfar v hv)
      (upStep (-c.1, -c.2) (1 - Tf) v))
    hx (by positivity) hM hcyc hzero) (seam_const_le hc hτ)

/-- The labels of the two seams are disjoint. -/
theorem disjoint_seamSet {R : ℝ} {c : ℤ × ℤ} (hℓ : 1 ≤ ‖latZ c‖)
    (hcR : ‖latZ c‖ + 1 ≤ R) {Y : ℝ} (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c)
    {z₀ : ℂ} {H : ℝ} (hz₀ : -Y + 1 + √3 / 3 ≤ bandY c z₀)
    (hz₀H : bandY c z₀ + H + 1 + √3 / 3 ≤ Y) (hH : 2 * seamHt ‖latZ c‖ + ‖latZ c‖ ≤ H)
    {T Tf : ℤ} (hTT : T + 2 * offsBound c ≤ Tf)
    (t2 : seamHt ‖latZ c‖ < thrHt c z₀ T) (t3 : thrHt c z₀ T < seamHt ‖latZ c‖ + 1)
    (t4 : H - seamHt ‖latZ c‖ - 1 ≤ thrHt c z₀ (Tf - 1))
    (t5 : thrHt c z₀ (Tf - 1) < H - seamHt ‖latZ c‖) :
    Disjoint (seamSet (bandLabel N x₀ k₀ c) c T)
      (seamSet (bandLabel N x₀ k₀ c) (-c.1, -c.2) (1 - Tf)) := by
  have hc : 0 < ‖latZ c‖ := by linarith
  have hR : 1 ≤ R := by linarith [norm_nonneg (latZ c)]
  rw [Finset.disjoint_left]
  intro y hy hy'
  obtain ⟨v, hv, rfl⟩ := mem_seamSet.1 hy
  obtain ⟨w, hw, e⟩ := mem_seamSet.1 hy'
  obtain ⟨n, hn⟩ := hmod_band hc hR hband hembc w
    (mem_latVerts_band hc (abs_bandY_add_one_lt_far hℓ hz₀ hz₀H hH t4 t5 hw)) v
    (mem_latVerts_band hc (abs_bandY_add_one_lt_near hℓ hz₀ hz₀H hH t2 t3 hv)) e
  have hc0 : cH c (n • c) = 0 := by rw [cH_zsmul, cH_self, mul_zero]
  refine not_isSeam_far_of_isSeam_near hTT ((isSeam_add hc0 v).2 hv) ?_
  rwa [← sub_eq_iff_eq_add'.1 hn]

end band

/-! ## The periodic reference defect -/

theorem sector_add_snd (v t : ℤ × ℤ) (k : Fin 6) : (sector (v + t) k).2 = (sector v k).2 := by
  fin_cases k <;> simp [sector]

theorem chordAngle_transFace {X : ℤ × ℤ → ℂ} {t : ℤ × ℤ} (hX : ∀ v, X (v + t) = X v)
    (F : LatFace) (j : Fin 3) : chordAngle X (transFace F t) j = chordAngle X F j := by
  simp only [chordAngle, corner_transFace, hX]

/-- The two-sided reference defect is `c`-periodic when `Z` and `P` are. -/
theorem refDefect2_add {Z P : ℤ × ℤ → ℂ} {c : ℤ × ℤ} {T Tf : ℤ} (hZ : ∀ v, Z (v + c) = Z v)
    (hP : ∀ v, P (v + c) = P v) (v : ℤ × ℤ) :
    refDefect2 Z P c T Tf (v + c) = refDefect2 Z P c T Tf v := by
  unfold refDefect2
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hD : Deep2 c T Tf (sector (v + c) k).1 ↔ Deep2 c T Tf (sector v k).1 := by
    simp only [Deep2, fH_sector, cH_add, cH_self, add_zero]
  by_cases h : Deep2 c T Tf (sector v k).1
  · rw [if_pos (hD.2 h), if_pos h, sector_add_snd, sector_add_fst, chordAngle_transFace hP]
  · rw [if_neg (mt hD.1 h), if_neg h, sector_add_snd, sector_add_fst, chordAngle_transFace hZ]

/-! ## The seam loads of the lattice model of the band -/

section placed

variable {x₀ : Fin N.V} {k₀ : ℕ} {q : Fin N.V → ℝ} {free : Finset (Fin N.V)} {τ : ℝ}

/-- **The seam loads for the lattice model of a long cylinder** (proof §5, "Seams"). Under the
hypotheses of `seam_lemmas_placed`, for its winding `ε` and thresholds `T`, `Tf`, the labels of the
two seams are disjoint, and for every `(A, B)` with Lemma P's conditions there are loads equal at
the labels of both seams to the two-sided reference defect of the lattice model, and every such
load has dual size at most `84300/(√ℓ τ)` on the labels of each seam. -/
theorem seam_loads_placed {hP : N.IsPrimeSixNet} {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f)
    (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hℓ : 4644 ≤ ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c)
    (hpole : ∀ u : ℤ × ℤ, ‖latZ u‖ < R → |bandY c (latZ u)| < Y → devLabel N x₀ k₀ u ≠ h₀)
    {z₀ : ℂ} {H : ℝ} (hz₀ : -Y + 1 + √3 / 3 ≤ bandY c z₀)
    (hz₀H : bandY c z₀ + H + 1 + √3 / 3 ≤ Y) (hH : 2 * seamHt ‖latZ c‖ + ‖latZ c‖ ≤ H)
    (hτ : 0 < τ) (hq : N.SineMargin q τ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ T Tf : ℤ, T + 2 * offsBound c < Tf ∧
      Disjoint (seamSet (bandLabel N x₀ k₀ c) c T)
        (seamSet (bandLabel N x₀ k₀ c) (-c.1, -c.2) (1 - Tf)) ∧
      ∀ A B : ℂ, (c.1 : ℂ) * A + c.2 * B = 2 * π * I * ((ε : ℝ) : ℂ) → ModulusEq A B →
        ‖A - expE c.1 c.2 ε‖ + ‖B - ω * expE c.1 c.2 ε‖ ≤ kappaOf c.1 c.2 ^ 3 →
        (∃ x : Fin N.V → ℝ,
          (∀ v, IsSeam c T v → x (bandLabel N x₀ k₀ c v) =
            refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf v) ∧
          ∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v → x (bandLabel N x₀ k₀ c v) =
            refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf v) ∧
        ∀ x : Fin N.V → ℝ,
        (∀ v, IsSeam c T v → x (bandLabel N x₀ k₀ c v) =
          refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf v) →
        (∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v → x (bandLabel N x₀ k₀ c v) =
          refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf v) →
        N.DualLe free q (fun y => if y ∈ seamSet (bandLabel N x₀ k₀ c) c T then x y else 0)
          (84300 / √‖latZ c‖ / τ) ∧
        N.DualLe free q
          (fun y => if y ∈ seamSet (bandLabel N x₀ k₀ c) (-c.1, -c.2) (1 - Tf) then x y else 0)
          (84300 / √‖latZ c‖ / τ) := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hℓ1 : 1 ≤ ‖latZ c‖ := by linarith
  have hc0 : 0 < ‖latZ c‖ := by linarith
  have hR : 1 ≤ R := by linarith [norm_nonneg (latZ c)]
  obtain ⟨ε, hε, hZper, T, Tf, hTT, -, t2, t3, t4, t5, -, -, hs⟩ :=
    seam_lemmas_placed hU h6 hcone hℓ hcR hclose hband hembc hpole hz₀ hz₀H hH
  have hdisj := disjoint_seamSet hℓ1 hcR hband hembc hz₀ hz₀H hH hTT.le t2 t3 t4 t5
  refine ⟨ε, hε, T, Tf, hTT, hdisj, fun A B hcl hM hc => ⟨?_, fun x hxn hxf => ?_⟩⟩
  · have hPper : ∀ v, devX A B (v + c) = devX A B v := fun v =>
      devX_add_period A B (exp_eq_one_of_winding A B (k := ε) (by rw [hcl, Complex.ofReal_intCast])) v
    exact exists_seam_loads
      (fun v w hv hw e => hmod_band hc0 hR hband hembc v
        (mem_latVerts_band hc0 (abs_bandY_add_one_lt_near hℓ1 hz₀ hz₀H hH t2 t3 hv)) w
        (mem_latVerts_band hc0 (abs_bandY_add_one_lt_near hℓ1 hz₀ hz₀H hH t2 t3 hw)) e)
      (fun v w hv hw e => hmod_band hc0 hR hband hembc v
        (mem_latVerts_band hc0 (abs_bandY_add_one_lt_far hℓ1 hz₀ hz₀H hH t4 t5 hv)) w
        (mem_latVerts_band hc0 (abs_bandY_add_one_lt_far hℓ1 hz₀ hz₀H hH t4 t5 hw)) e)
      hdisj (refDefect2_add hZper hPper)
  obtain ⟨n1, n2, n3, f1, f2, f3, -⟩ := hs A B hcl hM hc
  exact ⟨dualLe_seam_near hτ hq h h6 hcone hℓ1 hcR hclose hband hembc hz₀ hz₀H hH t2 t3 hxn n1
      n2 n3,
    dualLe_seam_far hτ hq h h6 hcone hℓ1 hcR hclose hband hembc hz₀ hz₀H hH t4 t5 hxf f1 f2 f3⟩

end placed

end

end FixedSep.SeamLoad
