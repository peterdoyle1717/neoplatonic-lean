import IdealPrime.Informal.BendBudget
import IdealPrime.FlatCharts

/-!
# §8. No flat edges

> **Key idea 8.** A flat net edge is the case `β = 0` of §7. The budget now balances exactly, so every inequality is an
> equality. That rigid picture contains a third common neighbour of the edge's two ends, which primeness forbids.

Under packing (`q ≥ 1`) every net edge has `L = 1` (`unit_of_pack_H`). A flat edge `x y` (`Flat R x y`: the faces
`(x, l, y)` and `(x, y, k)` coplanar) is set up in the charts at `x` and at `y` by `two_charts` (FlatCharts.lean): `Z`
at `x` with `y = 0`, `k = 1`, `l = −1`, net in `Im ≥ 0`; `Z'` at `y` with `x = 0`, `k = 1`, `l = −1`, net in `Im ≤ 0`
(the text's `I` followed by conjugation); and the cross formula `−⟨p, p'⟩ = |Z p · Z' p' − 1|²`. The four turns are
§7's `arccos turnCos`, so §7's `old_end` and `gained_end` (at `q = 1`) give the four inequalities.

G1 spec `notes/g1-specs/2026-11-06-informal-noflat.md` (section 6 governs).
-/

namespace IdealPrime.Informal

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Real

noncomputable section

/-! ## Plane and turn facts -/

/-- The turn read off coordinates: with chord 1 at `k` and `−⟨l, a⟩ = 5 + 4r`, `turnCos k l a = r`. -/
theorem tc_of {k l a : Fin 4 → ℝ} {r : ℝ} (h1 : -mink k a = 1) (h2 : -mink l a = 5 + 4 * r) : turnCos k l a = r := by
  unfold turnCos; rw [h1, h2, sqrt_one]; ring

/-- Two turns at full balance: `arccos r + arccos r' = π` gives `r' = −r`. -/
theorem pair_eq {r r' : ℝ} (hr : -1 ≤ r) (hr1 : r ≤ 1) (hr' : -1 ≤ r') (hr'1 : r' ≤ 1)
    (h : arccos r + arccos r' = π) : r' = -r := by
  have e : arccos r' = π - arccos r := by linarith
  rw [← cos_arccos hr' hr'1, ← cos_arccos hr hr1, e, cos_pi_sub]

theorem re_bound {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 = 1) : -1 ≤ z.re ∧ z.re ≤ 1 := by
  constructor <;> nlinarith [sq_nonneg z.im, sq_nonneg (z.re + 1), sq_nonneg (z.re - 1)]

/-- Unit vectors in one closed half-plane with the same real part coincide. -/
theorem unit_same {z w : ℂ} (hz : z.re ^ 2 + z.im ^ 2 = 1) (hw : w.re ^ 2 + w.im ^ 2 = 1) (hre : w.re = z.re)
    (hzi : 0 ≤ z.im) (hwi : 0 ≤ w.im) : w = z := by
  have hi : w.im = z.im := eq_of_sq_eq_i hwi hzi (by rw [hre] at hw; linarith)
  exact Complex.ext hre hi

/-- Unit vectors in opposite closed half-planes with opposite real parts are opposite. -/
theorem unit_opp {z w : ℂ} (hz : z.re ^ 2 + z.im ^ 2 = 1) (hw : w.re ^ 2 + w.im ^ 2 = 1) (hre : w.re = -z.re)
    (hzi : 0 ≤ z.im) (hwi : w.im ≤ 0) : w = -z := by
  have hi : -w.im = z.im := eq_of_sq_eq_i (by linarith) hzi (by rw [hre] at hw; nlinarith)
  exact Complex.ext (by simp [hre]) (by simp; linarith)

theorem nsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := norm_sq_eq_re_im z

/-- **The determinant bridge** (spec §6.2). In a frame at `ℓ`, if `l, y, k` are at height 1 with `|l − y| = |y − k| = 1`
and `|l − k| = 2`, then `y` is the midpoint in the chart, so `det4 ℓ l k p = 2 det4 ℓ l y p`. -/
theorem mid_det {ℓ m e₁ e₂ l k y p : Fin 4 → ℝ} (hF : CuspFrame ℓ m e₁ e₂) (nl : mink l l = 0) (nk : mink k k = 0)
    (ny : mink y y = 0) (hl : ht ℓ l = 1) (hk : ht ℓ k = 1) (hy : ht ℓ y = 1) (hp : ht ℓ p ≠ 0)
    (hly : -mink l y = 1) (hyk : -mink y k = 1) (hlk : -mink l k = 4) : det4 ℓ l k p = 2 * det4 ℓ l y p := by
  have one : (1 : ℝ) ≠ 0 := one_ne_zero
  have d1 := hF.neg_mink_chart nl ny (hl ▸ one) (hy ▸ one)
  have d2 := hF.neg_mink_chart ny nk (hy ▸ one) (hk ▸ one)
  have d3 := hF.neg_mink_chart nl nk (hl ▸ one) (hk ▸ one)
  rw [hl, hy, hly, one_mul, one_mul] at d1
  rw [hy, hk, hyk, one_mul, one_mul] at d2
  rw [hl, hk, hlk, one_mul, one_mul] at d3
  set cl := chart ℓ e₁ e₂ l
  set ck := chart ℓ e₁ e₂ k
  set cy := chart ℓ e₁ e₂ y
  have hmid : cy = cl + ((1 / 2 : ℝ) : ℂ) * (ck - cl) := seg_of_dist
    (by rw [← norm_neg, neg_sub, ← d1, ← norm_neg, neg_sub, ← d3]; norm_num)
    (by rw [← d2, ← norm_neg, neg_sub, ← d3]; norm_num)
  have e1 := hF.det4_chart (a := l) (b := k) (c := p) (hl ▸ one) (hk ▸ one) hp
  have e2 := hF.det4_chart (a := l) (b := y) (c := p) (hl ▸ one) (hy ▸ one) hp
  have ho : orient cl cy (chart ℓ e₁ e₂ p) = (1 / 2) * orient cl ck (chart ℓ e₁ e₂ p) := by
    rw [hmid]; simp only [orient, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im]; ring
  rw [hl, hk, one_mul, one_mul] at e1
  rw [hl, hy, one_mul, one_mul, ho] at e2
  have hD := hF.pos
  have : (det4 ℓ l k p - 2 * det4 ℓ l y p) * det4 ℓ m e₁ e₂ = 0 := by linear_combination e1 - 2 * e2
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hD.ne')

/-! ## `A ≠ E`: the link of `k` cannot close at three -/

variable {N : Net}

/-- §7's link closure, at any degrees (spec §6.4). The faces `kAx`, `kxy`, `kyE` make `A, x, y, E` consecutive in
the link of `k`; `A = E` closes it at three, so `deg k = 3`, so `V = 4` (`nets_deg`). -/
theorem link_three (hPr : N.IsPrimeSixNet) {x y k A E : Fin N.V} (hxy : (x, y) ∈ N.dedges)
    (hk : N.linkNext x y = k) (hA : N.linkNext x k = A) (hyE : (y, E) ∈ N.dedges) (hE : N.linkNext y E = k)
    (hAE : A = E) : N.V = 4 := by
  obtain ⟨hN, -, hL, -, -, -⟩ := isPrimeSixNet_parts hPr
  obtain ⟨hdeg, h3⟩ := nets_deg hPr
  have dyk : (y, k) ∈ N.dedges := by have := sig_mem hN hxy; simp only [sig] at this; rwa [hk] at this
  have dxk : (x, k) ∈ N.dedges := by
    have := (dedges_of_mem_linkArcs (dart_face hN hxy)).2.2; simp only at this; rw [hk] at this
    exact dedge_symm hN this
  have dkA : (k, A) ∈ N.dedges := by have := sig_mem hN dxk; simp only [sig] at this; rwa [hA] at this
  have s1 : N.linkNext k A = x := by have := linkNext_linkNext hN dxk; simp only at this; rwa [hA] at this
  have yk : N.linkNext y k = x := by have := linkNext_linkNext hN hxy; simp only at this; rwa [hk] at this
  have s2 : N.linkNext k x = y := by have := linkNext_linkNext hN dyk; simp only at this; rwa [yk] at this
  have dEk : (E, k) ∈ N.dedges := by have := sig_mem hN hyE; simp only [sig] at this; rwa [hE] at this
  have s3 : N.linkNext E k = y := by have := linkNext_linkNext hN hyE; simp only at this; rwa [hE] at this
  have s4 : N.linkNext k y = E := by have := linkNext_linkNext hN dEk; simp only at this; rwa [s3] at this
  have it : ∀ v a j, N.linkIter v a (j + 1) = N.linkNext v (N.linkIter v a j) := fun v a j => by
    simp only [linkIter_eq_iterate, Function.iterate_succ_apply']
  have i0 : ∀ v a, N.linkIter v a 0 = a := fun v a => by simp only [linkIter_eq_iterate, Function.iterate_zero, id]
  have h3it : N.linkIter k A 3 = A := by rw [it, it, it, i0, s1, s2, s4, hAE]
  have harc := dart_face hN dkA
  simp only at harc
  by_cases h0 : 3 % N.deg k = 0
  · exact h3 k (le_antisymm (Nat.le_of_dvd (by norm_num) (Nat.dvd_of_mod_eq_zero h0)) (hdeg k).1)
  · exact absurd h3it (linkIter_ne hN (hL k) harc h0)

/-- Five distinct vertices: `x` and four of its neighbours. -/
theorem five_le {x : Fin N.V} (L : ℕ → Fin N.V) (hinj : ∀ i j, i < 4 → j < 4 → L i = L j → i = j)
    (hx : ∀ i, L i ≠ x) : 5 ≤ N.V := by
  have hc : ((Finset.range 4).image L).card = 4 := by
    rw [Finset.card_image_of_injOn (fun i hi j hj h => hinj i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h)]
    simp
  have hn : x ∉ (Finset.range 4).image L := by
    simp only [Finset.mem_image, not_exists, not_and]; exact fun i _ => hx i
  have := Finset.card_le_univ (insert x ((Finset.range 4).image L))
  rw [Finset.card_insert_of_notMem hn, hc, Fintype.card_fin] at this
  exact this

theorem unit_same_lo {z w : ℂ} (hz : z.re ^ 2 + z.im ^ 2 = 1) (hw : w.re ^ 2 + w.im ^ 2 = 1) (hre : w.re = z.re)
    (hzi : z.im ≤ 0) (hwi : w.im ≤ 0) : w = z := by
  have hi : -w.im = -z.im := eq_of_sq_eq_i (by linarith) (by linarith) (by rw [hre] at hw; nlinarith)
  exact Complex.ext hre (by linarith)


/-- The three cross lengths of the endgame, for a unit `α = c + is`: `L(A, D)² = (1 + 2c)²`, `L(B, D)² = 4c²`,
`L(A', D)² = (1 − 2c)²`, with `A = 1 + α`, `B = α`, `A' = α − 1` over `x` and `D = −α` over `y`. -/
theorem cross_three {α : ℂ} (h : α.re ^ 2 + α.im ^ 2 = 1) :
    ‖(1 + α) * -α - 1‖ ^ 2 = (1 + 2 * α.re) ^ 2 ∧ ‖α * -α - 1‖ ^ 2 = 4 * α.re ^ 2 ∧
      ‖(α - 1) * -α - 1‖ ^ 2 = (1 - 2 * α.re) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [nsq] <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
  · linear_combination (2 * α.re + α.re ^ 2 + α.im ^ 2) * h
  · linear_combination (α.re ^ 2 + α.im ^ 2 - 1) * h
  · linear_combination (α.re ^ 2 + α.im ^ 2 - 2 * α.re) * h

/-- Distances of a unit step from `±1`: `|±2 + α|² = 5 ± 4 Re α`, and from `0`: `|α ± 1|² = 2 ± 2 Re α`. -/
theorem steps {α : ℂ} (h : α.re ^ 2 + α.im ^ 2 = 1) :
    ‖-1 - (1 + α)‖ ^ 2 = 5 + 4 * α.re ∧ ‖1 - (α - 1)‖ ^ 2 = 5 + 4 * -α.re ∧
      ‖1 + α - 0‖ ^ 2 = 2 + 2 * α.re ∧ ‖α - 1 - 0‖ ^ 2 = 2 - 2 * α.re := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [nsq] <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im] <;> linear_combination h

theorem unit_of {α : ℂ} (h : ‖α‖ ^ 2 = 1) : α.re ^ 2 + α.im ^ 2 = 1 := by rw [← nsq]; exact h

/-! ## The flat-edge theorem -/

variable {R : RivinWitness N}

/-- **§8, no flat edges.** Under packing, no net edge `x y` is flat. In the chart at `x` (`y = 0`, `k = 1`, `l = −1`)
and at `y`: *Old* (`old_end`, chords 1) `u + u' ≥ π`, `w + w' ≥ π`; *Gained* (`gained_end` at `q = 1`, `A ≠ E` by
`link_three`) `u + w ≤ π`, `u' + w' ≤ π`. Adding, equality throughout: `A' = A − 2` (the parallelogram), the chain
`A → A'` is straight, `deg x = deg y = 6`, `B = α`, `D = −α` in the chart at `y`. `|c| ≤ 1/2` from `L(A, y)`,
`L(A', y) ≥ 1`; `D ≠ B` gives `L(B, D)² = 4c² ≥ 1`, so `c = ±1/2` and `D = A'` or `A`. So `D` is a common neighbour of
`x` and `y` other than `k, l`, a 3-cycle bounding no face. -/
theorem no_flat (hPr : N.IsPrimeSixNet) (hP : PolyhedronFaces R.T R.vec)
    (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) {x y : Fin N.V} (hfl : Flat R x y) : False := by
  obtain ⟨hN, hC, hL, -, hpr, hM⟩ := isPrimeSixNet_parts hPr
  have hH := lemma_3_1 hP
  obtain ⟨l, k, hly, hyk, h0⟩ := hfl
  have hkx : (k, x) ∈ N.linkArcs y := (arc_rot hN).1 hyk
  have hxl : (x, l) ∈ N.linkArcs y := (arc_rot hN).1 ((arc_rot hN).1 hly)
  obtain ⟨Larc, Linj, Ly, Ll⟩ := link_pos hN (hL x) hly hyk
  obtain ⟨Marc, Minj, Mx, Mk⟩ := link_pos hN (hL y) hkx hxl
  rw [length_linkArcs hN] at Linj Ly Ll Minj Mx Mk
  have hd3 : 3 ≤ N.deg x := three_le_deg hN hC hL x
  have hd6 : N.deg x ≤ 6 := (deg_le_maxDeg x).trans hM
  have hd3' : 3 ≤ N.deg y := three_le_deg hN hC hL y
  have hd6' : N.deg y ≤ 6 := (deg_le_maxDeg y).trans hM
  set d := N.deg x
  set d' := N.deg y
  set L := N.linkIter x k with hLdef
  set M := N.linkIter y l with hMdef
  have L0 : L 0 = k := rfl
  have M0 : M 0 = l := rfl
  have unit : ∀ {p q : Fin N.V}, (p, q) ∈ N.dedges → -mink (R.vec p) (R.vec q) = 1 :=
    fun h => unit_of_pack_H hP hH hN hL hpack h
  have cm : ∀ p q : Fin N.V, -mink (R.vec p) (R.vec q) = -mink (R.vec q) (R.vec p) := fun p q => by rw [mink_comm]
  have unitL : ∀ j, -mink (R.vec x) (R.vec (L j)) = 1 := fun j => unit (dedges_of_mem_linkArcs (Larc j)).1
  have unitM : ∀ j, -mink (R.vec y) (R.vec (M j)) = 1 := fun j => unit (dedges_of_mem_linkArcs (Marc j)).1
  have stepL : ∀ j, -mink (R.vec (L (j + 1))) (R.vec (L j)) = 1 := fun j => by
    rw [cm]; exact unit (dedges_of_mem_linkArcs (Larc j)).2.1
  have stepM : ∀ j, -mink (R.vec (M (j + 1))) (R.vec (M j)) = 1 := fun j => by
    rw [cm]; exact unit (dedges_of_mem_linkArcs (Marc j)).2.1
  have hxy : -mink (R.vec x) (R.vec y) = 1 := by rw [← Ly]; exact unitL _
  have hxk : -mink (R.vec x) (R.vec k) = 1 := unitL 0
  have hxl1 : -mink (R.vec x) (R.vec l) = 1 := by rw [← Ll]; exact unitL _
  have hyk1 : -mink (R.vec y) (R.vec k) = 1 := by rw [← Mk]; exact unitM _
  have hyl1 : -mink (R.vec y) (R.vec l) = 1 := unitM 0
  have hlk : l ≠ k := fun h => by have := Linj (d - 2) 0 (by omega) (by omega) (by rw [Ll, h, L0]); omega
  obtain ⟨Z, Z', Zy, Zk, Zl, Z'x, Z'k, Z'l, imZ, imZ', dZ, dZ', xZ⟩ := two_charts hxy hxk hxl1 hyk1 hyl1 hlk h0
    (arc_det_H hP hH hN hL hpack hly) (arc_det_H hP hH hN hL hpack hkx)
  have sL : ∀ j, ‖Z (L (j + 1)) - Z (L j)‖ = 1 := fun j => by
    have e := dZ (L (j + 1)) (L j) (unitL _) (unitL _); rw [stepL] at e; exact norm_eq_one_of_sq e.symm
  have sM : ∀ j, ‖Z' (M (j + 1)) - Z' (M j)‖ = 1 := fun j => by
    have e := dZ' (M (j + 1)) (M j) (unitM _) (unitM _); rw [stepM] at e; exact norm_eq_one_of_sq e.symm
  have Lx : ∀ j, L j ≠ x := fun j => (ne_of_mem_linkArcs hN (Larc j)).1.symm
  have My : ∀ j, M j ≠ y := fun j => (ne_of_mem_linkArcs hN (Marc j)).1.symm
  -- degree three: `A = l`, two from `k`
  have hd4 : 4 ≤ d := by
    by_contra h
    have e : L 1 = l := by rw [← Ll]; congr 1; omega
    have := sL 0
    rw [zero_add, e, Zl, L0, Zk] at this
    norm_num at this
  have hd4' : 4 ≤ d' := by
    by_contra h
    have e : M 1 = k := by rw [← Mk]; congr 1; omega
    have := sM 0
    rw [zero_add, e, Z'k, M0, Z'l] at this
    norm_num at this
  have hV5 : 5 ≤ N.V := five_le L (fun i j hi hj h => Linj i j (by omega) (by omega) h) Lx
  -- the marks: `A, A'` at `x`, `E', E` at `y`
  have hkl4 : -mink (R.vec k) (R.vec l) = 4 := by
    rw [dZ k l hxk hxl1, Zk, Zl]; norm_num
  have hly1 : -mink (R.vec l) (R.vec y) = 1 := unit (dedges_of_mem_linkArcs hly).2.1
  have hlA' : -mink (R.vec l) (R.vec (L (d - 3))) = 1 := by
    have := stepL (d - 3); rwa [show d - 3 + 1 = d - 2 by omega, Ll] at this
  have hkA : -mink (R.vec k) (R.vec (L 1)) = 1 := by rw [cm]; exact stepL 0
  have hkE : -mink (R.vec k) (R.vec (M (d' - 3))) = 1 := by
    have := stepM (d' - 3); rwa [show d' - 3 + 1 = d' - 2 by omega, Mk] at this
  have hlE' : -mink (R.vec l) (R.vec (M 1)) = 1 := by rw [cm]; exact stepM 0
  -- the determinant bridge and the support sides
  obtain ⟨f₁, f₂, hFx⟩ := exists_frame (R.null x) (R.null k) (by linarith : mink (R.vec x) (R.vec k) = -1)
  obtain ⟨g₁, g₂, hFy⟩ := exists_frame (R.null y) (R.null l) (by linarith : mink (R.vec y) (R.vec l) = -1)
  have bx : ∀ p, p ≠ x → 0 ≤ det4 (R.vec x) (R.vec l) (R.vec k) (R.vec p) := fun p hp => by
    rw [mid_det hFx (R.null l) (R.null k) (R.null y) (ht_vec_one hxl1) (ht_vec_one hxk) (ht_vec_one hxy)
      (neg_mink_pos R hp).ne' hly1 hyk1 (by rw [cm]; exact hkl4)]
    exact mul_nonneg zero_le_two (arc_det_H hP hH hN hL hpack hly p)
  have hkx1 : -mink (R.vec k) (R.vec x) = 1 := by rw [cm]; exact hxk
  have by' : ∀ p, p ≠ y → 0 ≤ det4 (R.vec y) (R.vec k) (R.vec l) (R.vec p) := fun p hp => by
    rw [mid_det hFy (R.null k) (R.null l) (R.null x) (ht_vec_one hyk1) (ht_vec_one hyl1)
      (ht_vec_one (by rw [cm]; exact hxy)) (neg_mink_pos R hp).ne' hkx1 hxl1 hkl4]
    exact mul_nonneg zero_le_two (arc_det_H hP hH hN hL hpack hkx p)
  -- Old, at `x` and at `y`
  have n6 : ∀ (P : ℕ → Fin N.V), (∀ j, -mink (R.vec (P (j + 1))) (R.vec (P j)) = 1) → ∀ e, 4 ≤ e → e ≤ 6 →
      -mink (R.vec (P 2)) (R.vec (P (e - 3))) ≤ 1 := fun P hs e h4 h6 => by
    interval_cases e
    · show -mink (R.vec (P (1 + 1))) (R.vec (P 1)) ≤ 1; exact (hs 1).le
    · show -mink (R.vec (P 2)) (R.vec (P 2)) ≤ 1; rw [R.null]; norm_num
    · show -mink (R.vec (P 2)) (R.vec (P (2 + 1))) ≤ 1; rw [cm]; exact (hs 2).le
  have Ox := old_end hFx (R.null k) (R.null l) (R.null (L 1)) (R.null (L 2)) (R.null (L (d - 3)))
    (ht_vec_one hxk) (ht_vec_one hxl1) (ht_vec_one (unitL 1)) (ht_vec_one (unitL 2)) (ht_vec_one (unitL _)) hkl4
    (by rw [hkA]; norm_num) hkA.le (by rw [hlA']; norm_num) hlA'.le (by rw [cm]; exact (stepL 1).le)
    (n6 L stepL d hd4 hd6) (bx _ (Lx 1)) (bx _ (Lx _))
  have Oy := old_end hFy (R.null l) (R.null k) (R.null (M 1)) (R.null (M 2)) (R.null (M (d' - 3)))
    (ht_vec_one hyl1) (ht_vec_one hyk1) (ht_vec_one (unitM 1)) (ht_vec_one (unitM 2)) (ht_vec_one (unitM _))
    (by rw [cm]; exact hkl4) (by rw [hlE']; norm_num) hlE'.le (by rw [hkE]; norm_num) hkE.le
    (by rw [cm]; exact (stepM 1).le) (n6 M stepM d' hd4' hd6') (by' _ (My 1)) (by' _ (My _))
  -- Gained, at `k` and at `l`
  have it : ∀ v a j, N.linkIter v a (j + 1) = N.linkNext v (N.linkIter v a j) := fun v a j => by
    simp only [linkIter_eq_iterate, Function.iterate_succ_apply']
  have i0 : ∀ v a, N.linkIter v a 0 = a := fun v a => by simp only [linkIter_eq_iterate, Function.iterate_zero, id]
  have nxtL : ∀ j, N.linkNext x (L j) = L (j + 1) := fun j => (it x k j).symm
  have nxtM : ∀ j, N.linkNext y (M j) = M (j + 1) := fun j => (it y l j).symm
  have hAE : L 1 ≠ M (d' - 3) := fun h => by
    have := link_three hPr (dedges_of_mem_linkArcs hyk).1 (linkNext_eq_of_mem hN hyk)
      (by rw [← L0, nxtL]) (dedges_of_mem_linkArcs (Marc _)).1
      (by rw [nxtM, show d' - 3 + 1 = d' - 2 by omega, Mk]) h
    omega
  have hAE' : M 1 ≠ L (d - 3) := fun h => by
    have := link_three hPr (dedges_of_mem_linkArcs hxl).1 (linkNext_eq_of_mem hN hxl)
      (by rw [← M0, nxtM]) (dedges_of_mem_linkArcs (Larc _)).1
      (by rw [nxtL, show d - 3 + 1 = d - 2 by omega, Ll]) h
    omega
  have pk : ∀ {p q : Fin N.V}, p ≠ q → 1 ≤ -mink (R.vec p) (R.vec q) := fun h => hpack _ _ h
  have Ay : L 1 ≠ y := fun h => by have := Linj 1 (d - 1) (by omega) (by omega) (by rw [h, Ly]); omega
  have A'y : L (d - 3) ≠ y := fun h => by have := Linj (d - 3) (d - 1) (by omega) (by omega) (by rw [h, Ly]); omega
  have Ex : M (d' - 3) ≠ x := fun h => by have := Minj (d' - 3) (d' - 1) (by omega) (by omega) (by rw [h, Mx]); omega
  have E'x : M 1 ≠ x := fun h => by have := Minj 1 (d' - 1) (by omega) (by omega) (by rw [h, Mx]); omega
  have Gk := gained_end (R.null k) (R.null x) (R.null y) (R.null l) (R.null (L 1)) (R.null (M (d' - 3)))
    (by norm_num : (3 : ℝ) / 4 ≤ 1) le_rfl hxy hkx1 (by rw [cm]; exact hyk1) hkl4 hxl1 hyl1 (unitL 1) (unitM _)
    hkA.ge hkA.le hkE.ge hkE.le (pk Ay) (pk Ex) (pk hAE) (bx _ (Lx 1)) (bx _ (fun h => by
      rw [h] at hxy; rw [R.null] at hxy; norm_num at hxy)) (by' _ (My _))
  have Gl := gained_end (R.null l) (R.null y) (R.null x) (R.null k) (R.null (M 1)) (R.null (L (d - 3)))
    (by norm_num : (3 : ℝ) / 4 ≤ 1) le_rfl (by rw [cm]; exact hxy) (by rw [cm]; exact hyl1)
    (by rw [cm]; exact hxl1) (by rw [cm]; exact hkl4) hyk1 hxk (unitM 1) (unitL _)
    hlE'.ge hlE'.le hlA'.ge hlA'.le (pk E'x) (pk A'y) (pk hAE') (by' _ (My 1)) (by' _ (fun h => by
      rw [h] at hxy; rw [R.null] at hxy; norm_num at hxy)) (bx _ (Lx _))
  simp only [hkA, hlA', hkE, hlE', sqrt_one, arccos_one, add_zero, mul_zero, sub_zero, lt_self_iff_false,
    IsEmpty.forall_iff, and_true] at Ox Oy Gk Gl

  -- coordinates: `A = 1 + α`, `A' = α' − 1` over `x`; `E = 1 + β`, `E' = β' − 1` over `y`
  obtain ⟨α, hZA⟩ : ∃ α, Z (L 1) = 1 + α := ⟨Z (L 1) - 1, by ring⟩
  obtain ⟨α', hZA'⟩ : ∃ α', Z (L (d - 3)) = α' - 1 := ⟨Z (L (d - 3)) + 1, by ring⟩
  obtain ⟨β, hZE⟩ : ∃ β, Z' (M (d' - 3)) = 1 + β := ⟨Z' (M (d' - 3)) - 1, by ring⟩
  obtain ⟨β', hZE'⟩ : ∃ β', Z' (M 1) = β' - 1 := ⟨Z' (M 1) + 1, by ring⟩
  have uα : α.re ^ 2 + α.im ^ 2 = 1 := unit_of (by
    have e := dZ k (L 1) hxk (unitL 1); rwa [hkA, Zk, hZA, show (1 : ℂ) - (1 + α) = -α by ring, norm_neg, eq_comm] at e)
  have uα' : α'.re ^ 2 + α'.im ^ 2 = 1 := unit_of (by
    have e := dZ l (L (d - 3)) hxl1 (unitL _)
    rwa [hlA', Zl, hZA', show (-1 : ℂ) - (α' - 1) = -α' by ring, norm_neg, eq_comm] at e)
  have uβ : β.re ^ 2 + β.im ^ 2 = 1 := unit_of (by
    have e := dZ' k (M (d' - 3)) hyk1 (unitM _)
    rwa [hkE, Z'k, hZE, show (1 : ℂ) - (1 + β) = -β by ring, norm_neg, eq_comm] at e)
  have uβ' : β'.re ^ 2 + β'.im ^ 2 = 1 := unit_of (by
    have e := dZ' l (M 1) hyl1 (unitM 1)
    rwa [hlE', Z'l, hZE', show (-1 : ℂ) - (β' - 1) = -β' by ring, norm_neg, eq_comm] at e)
  -- the four turns in coordinates
  have tA : turnCos (R.vec k) (R.vec l) (R.vec (L 1)) = α.re := tc_of hkA (by
    rw [dZ l (L 1) hxl1 (unitL 1), Zl, hZA]; exact (steps uα).1)
  have tA' : turnCos (R.vec l) (R.vec k) (R.vec (L (d - 3))) = -α'.re := tc_of hlA' (by
    rw [dZ k (L (d - 3)) hxk (unitL _), Zk, hZA']; exact (steps uα').2.1)
  have tE : turnCos (R.vec k) (R.vec l) (R.vec (M (d' - 3))) = β.re := tc_of hkE (by
    rw [dZ' l (M (d' - 3)) hyl1 (unitM _), Z'l, hZE]; exact (steps uβ).1)
  have tE' : turnCos (R.vec l) (R.vec k) (R.vec (M 1)) = -β'.re := tc_of hlE' (by
    rw [dZ' k (M 1) hyk1 (unitM 1), Z'k, hZE']; exact (steps uβ').2.1)
  simp only [tA, tA', tE, tE'] at Ox Oy Gk Gl
  -- adding: equality throughout
  have bα := re_bound uα
  have bα' := re_bound uα'
  have bβ := re_bound uβ
  have bβ' := re_bound uβ'
  have e1 := pair_eq bα.1 bα.2 (by linarith) (by linarith) (by linarith : arccos α.re + arccos (-α'.re) = π)
  have e2 := pair_eq bα.1 bα.2 bβ.1 bβ.2 (by linarith : arccos α.re + arccos β.re = π)
  have e3 := pair_eq bβ.1 bβ.2 (by linarith) (by linarith) (by linarith : arccos β.re + arccos (-β'.re) = π)
  have iα : 0 ≤ α.im := by have := imZ _ (Lx 1); rw [hZA] at this; simpa using this
  have iα' : 0 ≤ α'.im := by have := imZ _ (Lx (d - 3)); rw [hZA'] at this; simpa using this
  have iβ : β.im ≤ 0 := by have := imZ' _ (My (d' - 3)); rw [hZE] at this; simpa using this
  have iβ' : β'.im ≤ 0 := by have := imZ' _ (My 1); rw [hZE'] at this; simpa using this
  have hα' : α' = α := unit_same uα uα' (by linarith) iα iα'
  have hβ : β = -α := unit_opp uα uβ e2 iα iβ
  have hβ' : β' = β := unit_same_lo uβ uβ' (by linarith) iβ iβ'
  rw [hα'] at hZA'
  rw [hβ', hβ] at hZE'
  rw [hβ] at hZE
  -- the chains are straight: both degrees are 6
  have hd : d = 6 := by
    have cL := chain_le (fun j => Z (L j)) sL 1 (d - 4)
    rw [show 1 + (d - 4) = d - 3 by omega] at cL

    rw [hZA', hZA, show α - 1 - (1 + α) = (-2 : ℂ) by ring] at cL
    norm_num at cL
    have : 2 ≤ d - 4 := by exact_mod_cast cL
    omega
  have hd' : d' = 6 := by
    have cM := chain_le (fun j => Z' (M j)) sM 1 (d' - 4)
    rw [show 1 + (d' - 4) = d' - 3 by omega] at cM

    rw [hZE, hZE', show 1 + -α - (-α - 1) = (2 : ℂ) by ring] at cM
    norm_num at cM
    have : 2 ≤ d' - 4 := by exact_mod_cast cM
    omega
  rw [hd] at hZA' Ly
  rw [hd'] at hZE Mk
  simp only [show (6 : ℕ) - 3 = 3 by rfl, show (6 : ℕ) - 2 = 4 by rfl, show (6 : ℕ) - 1 = 5 by rfl] at hZA' hZE Mk Ly
  -- the middle marks: `B = α` over `x`, `D = −α` over `y`
  have hZB : Z (L 2) = α := by
    have h := seg_of_dist (p := Z (L 2)) (a := Z (L 1)) (b := Z (L 3)) (t := 1 / 2)
      (by rw [sL 1, hZA, hZA', show α - 1 - (1 + α) = -2 by ring, norm_neg]; norm_num)
      (by rw [← norm_neg, neg_sub, sL 2, hZA, hZA', show α - 1 - (1 + α) = -2 by ring, norm_neg]; norm_num)
    rw [h, hZA, hZA']; push_cast; ring
  have hZD : Z' (M 2) = -α := by
    have h := seg_of_dist (p := Z' (M 2)) (a := Z' (M 1)) (b := Z' (M 3)) (t := 1 / 2)
      (by rw [sM 1, hZE', hZE, show 1 + -α - (-α - 1) = 2 by ring]; norm_num)
      (by rw [← norm_neg, neg_sub, sM 2, hZE', hZE, show 1 + -α - (-α - 1) = 2 by ring]; norm_num)
    rw [h, hZE', hZE]; push_cast; ring
  -- `|c| ≤ 1/2`, and `D` is `B`, `A'` or `A`
  have hc1 : 1 ≤ 2 + 2 * α.re := by
    have := pk Ay; rwa [dZ (L 1) y (unitL 1) hxy, hZA, Zy, (steps uα).2.2.1] at this
  have hc2 : 1 ≤ 2 - 2 * α.re := by
    have A3y : L 3 ≠ y := fun h => by have := Linj 3 5 (by omega) (by omega) (by rw [h, Ly]); omega
    have := pk A3y; rwa [dZ (L 3) y (unitL 3) hxy, hZA', Zy, (steps uα).2.2.2] at this
  obtain ⟨c1, c2, c3⟩ := cross_three uα
  have hD : ∃ j, M 2 = L j := by
    by_cases hDB : M 2 = L 2
    · exact ⟨2, hDB⟩
    have h4 : 1 ≤ 4 * α.re ^ 2 := by
      have := pk (Ne.symm hDB); rwa [xZ (L 2) (M 2) (unitL 2) (unitM 2), hZB, hZD, c2] at this
    have hpm : (2 * α.re - 1) * (2 * α.re + 1) = 0 := by
      have : (2 * α.re - 1) * (2 * α.re + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      exact le_antisymm this (by linear_combination h4)
    rcases mul_eq_zero.1 hpm with h | h
    · refine ⟨3, by_contra fun hne => ?_⟩
      have := pk (Ne.symm hne); rw [xZ (L 3) (M 2) (unitL 3) (unitM 2), hZA', hZD, c3,
        show (1 : ℝ) - 2 * α.re = -(2 * α.re - 1) by ring, h] at this; norm_num at this
    · refine ⟨1, by_contra fun hne => ?_⟩
      have := pk (Ne.symm hne); rw [xZ (L 1) (M 2) (unitL 1) (unitM 2), hZA, hZD, c1,
        show (1 : ℝ) + 2 * α.re = 2 * α.re + 1 by ring, h] at this; norm_num at this
  -- a third common neighbour of `x` and `y`: primeness
  obtain ⟨j, hj⟩ := hD
  have hy1 : (x, M 2) ∈ N.dedges := by rw [hj]; exact (dedges_of_mem_linkArcs (Larc j)).1
  rcases common_nbr hN hpr hly hyk hy1 (dedges_of_mem_linkArcs (Marc 2)).1 with h | h
  · have := Minj 2 4 (by omega) (by omega) (by rw [h, Mk]); omega
  · have := Minj 2 0 (by omega) (by omega) (by rw [h, M0]); omega

/-- **End of proof**: every net edge is straight and none is flat, so `P` has exactly `N`'s edges, with positive bend
on each. In the encoding: each net face supports `P` strictly. A fourth vertex in a face's plane would make an edge of
that face flat (`flat_of_zero_H`, the reduction), and `no_flat` forbids it. -/
theorem strict (hPr : N.IsPrimeSixNet) (hP : PolyhedronFaces R.T R.vec)
    (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) :
    StrictlyConvex (packed hP (isPrimeSixNet_parts hPr).1 (isPrimeSixNet_parts hPr).2.2.1 hpack) := by
  obtain ⟨hN, -, hL, -, -, -⟩ := isPrimeSixNet_parts hPr
  rintro ⟨u, a, b⟩ hf x ⟨hxu, hxa, hxb⟩
  show 0 < det4 (R.vec u) (R.vec a) (R.vec b) (R.vec x)
  rcases (net_face_support_H hP (lemma_3_1 hP) hN hL hpack hf x).lt_or_eq with h | h
  · exact h
  exfalso
  have hab : (a, b) ∈ N.linkArcs u := (mem_linkArcs_iff hN).2 (Or.inl hf)
  rcases flat_of_zero_H hP (lemma_3_1 hP) hN hL hpack hab hxu hxa hxb h.symm with h' | h' | h' <;>
    exact no_flat hPr hP hpack h'

end

end IdealPrime.Informal
