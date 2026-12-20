import IdealPrime.TwoCusp

/-!
# Strictness under packing: the flat-edge theorem (IdealPrime)

G1 spec `notes/g1-specs/2026-11-05-idealprime-flat.md` (verdict APPROVE WITH FIXES). Hand source:
`two-cusp-theorems-corrected.md`, "Every flat supplied edge forces a separating triangle". Under packing the net's
faces support (`net_face_support`); here they support strictly. A degenerate face-vertex pair gives a flat edge
(`flat_of_zero`); a flat edge, in the charts at its two ends, gives the planar configuration of `two_cusp`, whose
rigid solution the packing of the second ring rules out (`flat_false`).

Two departures from the spec, both simplifications: the chart is normalized by multiplying by a unit complex number
(`orient_mul`) rather than by rotating the frame, and the values of the chart at the other end at `a` and `c` come
from the cross formula at `y = y'` rather than from the inversion.
The general setup (plane facts, the two charts, support along arcs, the reduction, link positions, `common_nbr`,
`chain_le`) is in `FlatCharts.lean`.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset

variable {N : Net} {R : RivinWitness N}

/-- Support along an arc of a link (wrapper of `arc_det_H`). -/
theorem arc_det (hP : PolyhedronFaces R.T R.vec) (hN : N.ClosedOriented) (hL : ∀ v, N.linkCycleB v = true)
    (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) {u x y : Fin N.V} (h : (x, y) ∈ N.linkArcs u)
    (w : Fin N.V) : 0 ≤ det4 (R.vec u) (R.vec x) (R.vec y) (R.vec w) :=
  arc_det_H hP (hingeCmp_of_poly hP) hN hL hpack h w

/-- The exterior cases, wrapper of `exterior_H`. -/
theorem exterior (hP : PolyhedronFaces R.T R.vec) (hN : N.ClosedOriented) (hL : ∀ v, N.linkCycleB v = true)
    (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) {v a b x : Fin N.V} (hab : (a, b) ∈ N.linkArcs v)
    (hxv : x ≠ v) (hF : CuspFrame (R.vec v) m e₁ e₂) {t : ℝ}
    (hz : chart (R.vec v) e₁ e₂ (R.vec x) =
      chart (R.vec v) e₁ e₂ (R.vec a) + (t : ℂ) * (chart (R.vec v) e₁ e₂ (R.vec b) - chart (R.vec v) e₁ e₂ (R.vec a))) :
    (1 < t → Flat R v b) ∧ (t < 0 → Flat R v a) :=
  exterior_H hP (hingeCmp_of_poly hP) hN hL hpack hab hxv hF hz

/-- **Reduction** (spec §2), wrapper of `flat_of_zero_H`. -/
theorem flat_of_zero (hP : PolyhedronFaces R.T R.vec) (hN : N.ClosedOriented) (hL : ∀ v, N.linkCycleB v = true)
    (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) {v a b x : Fin N.V} (hab : (a, b) ∈ N.linkArcs v)
    (hxv : x ≠ v) (hxa : x ≠ a) (hxb : x ≠ b) (h0 : det4 (R.vec v) (R.vec a) (R.vec b) (R.vec x) = 0) :
    Flat R v b ∨ Flat R v a ∨ Flat R a b :=
  flat_of_zero_H hP (hingeCmp_of_poly hP) hN hL hpack hab hxv hxa hxb h0

/-- The rigid configuration of `two_cusp` against the second ring: three cross products and two packings. -/
theorem endgame {α : ℂ} (hα : ‖α‖ = 1) (h1 : 1 ≤ ‖1 + α‖) (h2 : 1 ≤ ‖α - 1‖) (h3 : 1 ≤ ‖(1 + α) * -α - 1‖)
    (h4 : 1 ≤ ‖α * -α - 1‖) (h5 : 1 ≤ ‖(α - 1) * -α - 1‖) : False := by
  have hu := unit_re_im hα
  have sq : ∀ w : ℂ, 1 ≤ ‖w‖ → 1 ≤ w.re ^ 2 + w.im ^ 2 := fun w h => by
    rw [← norm_sq_eq_re_im]; nlinarith [norm_nonneg w]
  have k1 := sq _ h1
  have k2 := sq _ h2
  have k3 := sq _ h3
  have k4 := sq _ h4
  have k5 := sq _ h5
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im] at k1 k2 k3 k4 k5
  set x := α.re
  set y := α.im
  have e1 : 1 ≤ 2 + 2 * x := by linear_combination k1 + hu
  have e2 : 1 ≤ 2 - 2 * x := by linear_combination k2 + hu
  have e3 : 1 ≤ (1 + 2 * x) ^ 2 := by linear_combination k3 + (2 * x + x ^ 2 + y ^ 2) * hu
  have e4 : 1 ≤ 4 * x ^ 2 := by linear_combination k4 + (x ^ 2 + y ^ 2 - 1) * hu
  have e5 : 1 ≤ (1 - 2 * x) ^ 2 := by linear_combination k5 + (x ^ 2 + y ^ 2 - 2 * x) * hu
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - x) (by linarith : (0 : ℝ) ≤ 1 / 2 + x)]

/-- **The flat-edge theorem** (spec §3): under packing no edge of the net is flat. -/
theorem flat_false (hP : PolyhedronFaces R.T R.vec) (hN : N.ClosedOriented) (hC : N.connectedB = true)
    (hL : ∀ v, N.linkCycleB v = true) (hPr : N.IsPrime) (hM : N.maxDeg ≤ 6)
    (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) {v b : Fin N.V} (hfl : Flat R v b) : False := by
  obtain ⟨c, a, hcb, hba, h0⟩ := hfl
  have hav : (a, v) ∈ N.linkArcs b := (arc_rot hN).1 hba
  have hvc : (v, c) ∈ N.linkArcs b := (arc_rot hN).1 ((arc_rot hN).1 hcb)
  obtain ⟨Larc, Linj, Lb, Lc⟩ := link_pos hN (hL v) hcb hba
  obtain ⟨Marc, Minj, Mv, Ma⟩ := link_pos hN (hL b) hav hvc
  have hd3 : 3 ≤ (N.linkArcs v).length := by rw [length_linkArcs hN]; exact three_le_deg hN hC hL v
  have hd6 : (N.linkArcs v).length ≤ 6 := by rw [length_linkArcs hN]; exact (deg_le_maxDeg v).trans hM
  have hd3' : 3 ≤ (N.linkArcs b).length := by rw [length_linkArcs hN]; exact three_le_deg hN hC hL b
  have hd6' : (N.linkArcs b).length ≤ 6 := by rw [length_linkArcs hN]; exact (deg_le_maxDeg b).trans hM
  set d := (N.linkArcs v).length
  set d' := (N.linkArcs b).length
  set L := N.linkIter v a with hLdef
  set M := N.linkIter b c with hMdef
  have L0 : L 0 = a := rfl
  have M0 : M 0 = c := rfl
  have unit : ∀ {p q : Fin N.V}, (p, q) ∈ N.dedges → -mink (R.vec p) (R.vec q) = 1 :=
    fun h => unit_of_pack hP hN hL hpack h
  have unitL : ∀ k, -mink (R.vec v) (R.vec (L k)) = 1 := fun k => unit (dedges_of_mem_linkArcs (Larc k)).1
  have unitM : ∀ k, -mink (R.vec b) (R.vec (M k)) = 1 := fun k => unit (dedges_of_mem_linkArcs (Marc k)).1
  have stepL : ∀ k, -mink (R.vec (L (k + 1))) (R.vec (L k)) = 1 := fun k => by
    rw [mink_comm]; exact unit (dedges_of_mem_linkArcs (Larc k)).2.1
  have stepM : ∀ k, -mink (R.vec (M (k + 1))) (R.vec (M k)) = 1 := fun k => by
    rw [mink_comm]; exact unit (dedges_of_mem_linkArcs (Marc k)).2.1
  have hvb : -mink (R.vec v) (R.vec b) = 1 := by rw [← Lb]; exact unitL _
  have hbv : -mink (R.vec b) (R.vec v) = 1 := by rw [mink_comm]; exact hvb
  have hva : -mink (R.vec v) (R.vec a) = 1 := unitL 0
  have hvc' : -mink (R.vec v) (R.vec c) = 1 := by rw [← Lc]; exact unitL _
  have hba' : -mink (R.vec b) (R.vec a) = 1 := by rw [← Ma]; exact unitM _
  have hbc : -mink (R.vec b) (R.vec c) = 1 := unitM 0
  have hca : c ≠ a := by
    intro h
    have := Linj (d - 2) 0 (by omega) (by omega) (by rw [Lc, h, L0])
    omega
  obtain ⟨Z, Z', Zb, Za, Zc, Zv', Za', Zc', imZ, imZ', dZ, dZ', xZ⟩ := two_charts hvb hva hvc' hba' hbc hca h0
    (arc_det hP hN hL hpack hcb) (arc_det hP hN hL hpack hav)
  -- consecutive link vertices are at distance one; link vertices are off the hub
  have sL : ∀ k, ‖Z (L (k + 1)) - Z (L k)‖ = 1 := fun k => by
    have e := dZ (L (k + 1)) (L k) (unitL _) (unitL _); rw [stepL] at e; exact norm_eq_one_of_sq e.symm
  have sM : ∀ k, ‖Z' (M (k + 1)) - Z' (M k)‖ = 1 := fun k => by
    have e := dZ' (M (k + 1)) (M k) (unitM _) (unitM _); rw [stepM] at e; exact norm_eq_one_of_sq e.symm
  have Lv : ∀ k, L k ≠ v := fun k => (ne_of_mem_linkArcs hN (Larc k)).1.symm
  have Mb : ∀ k, M k ≠ b := fun k => (ne_of_mem_linkArcs hN (Marc k)).1.symm
  -- packing against the other end of the edge
  have pL : ∀ k, k < d - 1 → 1 ≤ ‖Z (L k)‖ := fun k hk => by
    have e := dZ (L k) b (unitL k) hvb
    rw [Zb, sub_zero] at e
    have hne : L k ≠ b := fun h => by have := Linj k (d - 1) (by omega) (by omega) (by rw [h, Lb]); omega
    exact one_le_norm_of_sq (e ▸ hpack _ _ hne)
  have pM : ∀ k, k < d' - 1 → 1 ≤ ‖Z' (M k)‖ := fun k hk => by
    have e := dZ' (M k) v (unitM k) hbv
    rw [Zv', sub_zero] at e
    have hne : M k ≠ v := fun h => by have := Minj k (d' - 1) (by omega) (by omega) (by rw [h, Mv]); omega
    exact one_le_norm_of_sq (e ▸ hpack _ _ hne)
  -- the cross packing: the two links meet only at the apexes
  have xL : ∀ k j, 0 < k → k < d - 2 → 1 ≤ ‖Z (L k) * Z' (M j) - 1‖ := fun k j hk1 hk2 => by
    have hne : L k ≠ M j := fun h => by
      rcases common_nbr hN hPr hcb hba (dedges_of_mem_linkArcs (Larc k)).1
          (h ▸ (dedges_of_mem_linkArcs (Marc j)).1) with h' | h'
      · have := Linj k 0 (by omega) (by omega) (by rw [h', L0]); omega
      · have := Linj k (d - 2) (by omega) (by omega) (by rw [h', Lc]); omega
    have e := xZ (L k) (M j) (unitL k) (unitM j)
    exact one_le_norm_of_sq (e ▸ hpack _ _ hne)
  -- degree three is excluded
  have hd4 : 4 ≤ d := by
    by_contra h
    have e : L 1 = c := by rw [← Lc]; congr 1; omega
    have := sL 0
    rw [zero_add, e, Zc, L0, Za] at this
    norm_num at this
  have hd4' : 4 ≤ d' := by
    by_contra h
    have e : M 1 = a := by rw [← Ma]; congr 1; omega
    have := sM 0
    rw [zero_add, e, Za', M0, Zc'] at this
    norm_num at this
  -- the chains
  have cL : ‖Z (L (d - 3)) - Z (L 1)‖ ≤ ((d - 4 : ℕ) : ℝ) := by
    have := chain_le (fun k => Z (L k)) sL 1 (d - 4)
    rwa [show 1 + (d - 4) = d - 3 by omega] at this
  have cM : ‖Z' (M (d' - 3)) - Z' (M 1)‖ ≤ ((d' - 4 : ℕ) : ℝ) := by
    have := chain_le (fun k => Z' (M k)) sM 1 (d' - 4)
    rwa [show 1 + (d' - 4) = d' - 3 by omega] at this
  have c2 : ((d - 4 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : d - 4 ≤ 2)
  have c2' : ((d' - 4 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : d' - 4 ≤ 2)
  -- the planar data
  have sγ := sL (d - 3)
  rw [show d - 3 + 1 = d - 2 by omega, Lc, Zc] at sγ
  have sβ := sM (d' - 3)
  rw [show d' - 3 + 1 = d' - 2 by omega, Ma, Za'] at sβ
  have sα := sL 0
  rw [zero_add, L0, Za] at sα
  have sδ := sM 0
  rw [zero_add, M0, Zc'] at sδ
  obtain ⟨hγα, hβα, hδα⟩ := two_cusp (α := Z (L 1) - 1) (β := Z' (M (d' - 3)) - 1) (γ := Z (L (d - 3)) + 1)
    (δ := Z' (M 1) + 1) sα (by rw [← norm_neg]; convert sβ using 2; ring) (by rw [← norm_neg]; convert sγ using 2; ring)
    (by convert sδ using 2; ring)
    (by simpa using imZ _ (Lv 1)) (by simpa using imZ _ (Lv _)) (by simpa using imZ' _ (Mb _))
    (by simpa using imZ' _ (Mb 1))
    (by convert pL 1 (by omega) using 2; ring) (by convert pL (d - 3) (by omega) using 2; ring)
    (by convert pM (d' - 3) (by omega) using 2; ring) (by convert pM 1 (by omega) using 2; ring)
    (by rw [← norm_neg]; convert cL.trans c2 using 2; ring) (by convert cM.trans c2' using 2; ring)
    (by convert xL 1 (d' - 3) (by omega) (by omega) using 2; ring)
    (by convert xL (d - 3) 1 (by omega) (by omega) using 2; ring)
  -- the endgame: both degrees are 6 and the middle of each chain is straight
  set α := Z (L 1) - 1 with hαdef
  have hd : d = 6 := by
    have h2 : ‖Z (L (d - 3)) - Z (L 1)‖ = 2 := by
      rw [show Z (L (d - 3)) - Z (L 1) = (Z (L (d - 3)) + 1) - (Z (L 1) - 1) - 2 by ring, hγα, sub_self, zero_sub,
        norm_neg]; norm_num
    have : (2 : ℝ) ≤ ((d - 4 : ℕ) : ℝ) := h2 ▸ cL
    have : 2 ≤ d - 4 := by exact_mod_cast this
    omega
  have hd' : d' = 6 := by
    have h2 : ‖Z' (M (d' - 3)) - Z' (M 1)‖ = 2 := by
      rw [show Z' (M (d' - 3)) - Z' (M 1) = (Z' (M (d' - 3)) - 1) - (Z' (M 1) + 1) + 2 by ring, hβα, hδα, sub_self,
        zero_add]; norm_num
    have : (2 : ℝ) ≤ ((d' - 4 : ℕ) : ℝ) := h2 ▸ cM
    have : 2 ≤ d' - 4 := by exact_mod_cast this
    omega
  rw [hd] at hγα xL pL
  rw [hd'] at hβα
  have Z1 : Z (L 1) = 1 + α := by rw [hαdef]; ring
  have Z3 : Z (L 3) = α - 1 := by linear_combination hγα
  have W1 : Z' (M 1) = -1 - α := by linear_combination hδα
  have W3 : Z' (M 3) = 1 - α := by linear_combination hβα
  have Z2 : Z (L 2) = α := by
    have h := seg_of_dist (p := Z (L 2)) (a := Z (L 1)) (b := Z (L 3)) (t := 1 / 2)
      (by rw [sL 1, Z1, Z3, show α - 1 - (1 + α) = -2 by ring, norm_neg]; norm_num)
      (by rw [← norm_neg, neg_sub, sL 2, Z1, Z3, show α - 1 - (1 + α) = -2 by ring, norm_neg]; norm_num)
    rw [h, Z1, Z3]; push_cast; ring
  have W2 : Z' (M 2) = -α := by
    have h := seg_of_dist (p := Z' (M 2)) (a := Z' (M 1)) (b := Z' (M 3)) (t := 1 / 2)
      (by rw [sM 1, W1, W3, show 1 - α - (-1 - α) = 2 by ring]; norm_num)
      (by rw [← norm_neg, neg_sub, sM 2, W1, W3, show 1 - α - (-1 - α) = 2 by ring]; norm_num)
    rw [h, W1, W3]; push_cast; ring
  have hα : ‖α‖ = 1 := sα
  refine endgame hα (by rw [← Z1]; exact pL 1 (by omega)) (by rw [← Z3]; exact pL 3 (by omega)) ?_ ?_ ?_
  · rw [← Z1, ← W2]; exact xL 1 2 (by omega) (by omega)
  · rw [← W2, ← Z2]; exact xL 2 2 (by omega) (by omega)
  · rw [← Z3, ← W2]; exact xL 3 2 (by omega) (by omega)

/-! ## Strict convexity -/

/-- **Strictness under packing** (spec §4). -/
theorem strict_of_pack (hP : PolyhedronFaces R.T R.vec) (hN : N.ClosedOriented) (hC : N.connectedB = true)
    (hL : ∀ v, N.linkCycleB v = true) (hPr : N.IsPrime) (hM : N.maxDeg ≤ 6)
    (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) :
    StrictlyConvex (realizationOfPack hP hN hL hpack) := by
  rintro ⟨u, a, b⟩ hf x ⟨hxu, hxa, hxb⟩
  show 0 < det4 (R.vec u) (R.vec a) (R.vec b) (R.vec x)
  rcases (net_face_support hP hN hL hpack hf x).lt_or_eq with h | h
  · exact h
  exfalso
  have hab : (a, b) ∈ N.linkArcs u := (mem_linkArcs_iff hN).2 (Or.inl hf)
  rcases flat_of_zero hP hN hL hpack hab hxu hxa hxb h.symm with h' | h' | h' <;>
    exact flat_false hP hN hC hL hPr hM hpack h'

end IdealPrime
