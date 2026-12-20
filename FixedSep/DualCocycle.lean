import FixedSep.Cocycle

/-!
# F, packet 2: sums on the sphere

`notes/f-realization/PLAN.md`, packet 2, as the math desk accepted it
(`neoconvex-archive/math-desk/audits/f-realization-plan-2026-11-02/CHECK.md`): tools for the development of the disk
(packet 3) and for degree one (packet 5). The divergence of an edge function `c` at `w` is its sum over the directed
edges leaving `w`, `((N.dedges.filter fun d => d.1 = w).map fun d => c d.1 d.2).sum`; for an antisymmetric `c` it is
minus `(bdMatᵀ c)(w)` (`bdMat_transpose_mulVec`).

* `sum_dedges_eq_zero`, `sum_faces_eq_zero`, `sum_univ_div_eq_zero`: (Σ), an antisymmetric function sums to 0 over
  the directed edges, so the sum over the faces of its sums around them is 0, and so is the sum of its divergences;
* `prod_out_eq`, `prod_in_eq`, `sum_out_eq`, `sum_in_eq`, `perm_in_out`, `sum_corners_eq_zero`: (Π), the directed
  edges leaving `v`, and those entering it, through the corners at `v` of the faces; reversed, the edges leaving `v`
  are those entering it, so an antisymmetric function on the two edges at each corner at `v` sums to 0;
* `ker_bdMat_transpose_eq_range`, `exists_face_potential`: (H), `ker bdMatᵀ = range incMatᵀ`: an antisymmetric edge
  function with divergence 0 at every vertex is `φ f − φ g` on each directed edge, `f` the face holding it and `g`
  the face holding its reverse;
* `exists_walk_flow`: (Wk), for a walk from `v` to `p`, an integer antisymmetric edge function with divergence
  `δ_v − δ_p`.
-/

set_option autoImplicit false

namespace FixedSep.DualCocycle

open FixedSep Net Matrix

variable {N : Net}

/-! ## (Σ): antisymmetric functions -/

/-- Summing over `w` the sums over the pairs with first entry `w` gives the sum over the list. -/
theorem sum_univ_filter {M : Type*} [AddCommMonoid M] (L : List (Fin N.V × Fin N.V))
    (G : Fin N.V × Fin N.V → M) : ∑ w, ((L.filter fun d => d.1 = w).map G).sum = (L.map G).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have h : ∀ w, (((d :: L).filter fun e => e.1 = w).map G).sum =
        (if d.1 = w then G d else 0) + ((L.filter fun e => e.1 = w).map G).sum := by
      intro w
      by_cases hw : d.1 = w <;> simp [hw]
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, ih, List.map_cons,
      List.sum_cons]

/-- (Σ), the core: an antisymmetric function sums to 0 over the directed edges. -/
theorem sum_dedges_eq_zero (hN : N.ClosedOriented) {M : Type*} [AddCommGroup M] (c : Fin N.V → Fin N.V → M)
    (hc : ∀ x y, (x, y) ∈ N.dedges → c y x = -c x y) : (N.dedges.map fun d => c d.1 d.2).sum = 0 := by
  obtain ⟨hnd, hrev, -⟩ := closedOriented_parts hN
  rw [← List.sum_toFinset _ hnd]
  refine Finset.sum_involution (fun d _ => (d.2, d.1)) (fun d hd => ?_) (fun d hd _ h => ?_) (fun d hd => ?_)
    (fun d _ => rfl)
  · rw [List.mem_toFinset] at hd
    rw [hc d.1 d.2 hd, add_neg_cancel]
  · rw [List.mem_toFinset] at hd
    exact fst_ne_snd_of_mem_dedges hN hd (congrArg Prod.fst h).symm
  · rw [List.mem_toFinset] at hd ⊢
    exact hrev d hd

/-- (Σ): for an antisymmetric function, the sum over the faces of its sums around them is 0. -/
theorem sum_faces_eq_zero (hN : N.ClosedOriented) {M : Type*} [AddCommGroup M] (c : Fin N.V → Fin N.V → M)
    (hc : ∀ x y, (x, y) ∈ N.dedges → c y x = -c x y) :
    (N.faces.map fun f => c f.1 f.2.1 + c f.2.1 f.2.2 + c f.2.2 f.1).sum = 0 := by
  rw [← sum_dedges_eq_zero hN c hc]
  show _ = ((N.faces.flatMap fedges).map fun d => c d.1 d.2).sum
  generalize N.faces = L
  induction L with
  | nil => rfl
  | cons f L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.map_append, List.sum_append]
    congr 1
    simp [fedges, add_assoc]

/-- (Σ): the divergences of an antisymmetric function sum to 0 over the vertices. -/
theorem sum_univ_div_eq_zero (hN : N.ClosedOriented) {M : Type*} [AddCommGroup M] (c : Fin N.V → Fin N.V → M)
    (hc : ∀ x y, (x, y) ∈ N.dedges → c y x = -c x y) :
    ∑ w, ((N.dedges.filter fun d => d.1 = w).map fun d => c d.1 d.2).sum = 0 := by
  rw [sum_univ_filter]
  exact sum_dedges_eq_zero hN c hc

/-! ## (Π): the edges at a vertex through the corners there -/

/-- (Π), one face, a product: its directed edges leaving `v`, through its corners at `v`. -/
theorem prod_fedges_out {M : Type*} [CommMonoid M] (G : Fin N.V × Fin N.V → M)
    (f : Fin N.V × Fin N.V × Fin N.V) (v : Fin N.V) :
    (((fedges f).filter fun d => d.1 = v).map G).prod =
      ∏ j, if N.faceVertex f j = v then G (v, N.faceVertex f (j + 1)) else 1 := by
  obtain ⟨a, b, c⟩ := f
  simp only [fedges, Fin.prod_univ_three, Net.faceVertex]
  by_cases ha : a = v <;> by_cases hb : b = v <;> by_cases hc : c = v <;>
    simp [ha, hb, hc, mul_assoc]

/-- (Π), one face, a sum: its directed edges leaving `v`, through its corners at `v`. -/
theorem sum_fedges_out {M : Type*} [AddCommMonoid M] (G : Fin N.V × Fin N.V → M)
    (f : Fin N.V × Fin N.V × Fin N.V) (v : Fin N.V) :
    (((fedges f).filter fun d => d.1 = v).map G).sum =
      ∑ j, if N.faceVertex f j = v then G (v, N.faceVertex f (j + 1)) else 0 := by
  obtain ⟨a, b, c⟩ := f
  simp only [fedges, Fin.sum_univ_three, Net.faceVertex]
  by_cases ha : a = v <;> by_cases hb : b = v <;> by_cases hc : c = v <;>
    simp [ha, hb, hc, add_assoc]

/-- (Π), one face, a product: its directed edges entering `v`, through its corners at `v`. -/
theorem prod_fedges_in {M : Type*} [CommMonoid M] (G : Fin N.V × Fin N.V → M)
    (f : Fin N.V × Fin N.V × Fin N.V) (v : Fin N.V) :
    (((fedges f).filter fun d => d.2 = v).map G).prod =
      ∏ j, if N.faceVertex f j = v then G (N.faceVertex f (j + 2), v) else 1 := by
  obtain ⟨a, b, c⟩ := f
  simp only [fedges, Fin.prod_univ_three, Net.faceVertex]
  by_cases ha : a = v <;> by_cases hb : b = v <;> by_cases hc : c = v <;>
    simp [ha, hb, hc, mul_comm]

/-- (Π), one face, a sum: its directed edges entering `v`, through its corners at `v`. -/
theorem sum_fedges_in {M : Type*} [AddCommMonoid M] (G : Fin N.V × Fin N.V → M)
    (f : Fin N.V × Fin N.V × Fin N.V) (v : Fin N.V) :
    (((fedges f).filter fun d => d.2 = v).map G).sum =
      ∑ j, if N.faceVertex f j = v then G (N.faceVertex f (j + 2), v) else 0 := by
  obtain ⟨a, b, c⟩ := f
  simp only [fedges, Fin.sum_univ_three, Net.faceVertex]
  by_cases ha : a = v <;> by_cases hb : b = v <;> by_cases hc : c = v <;>
    simp [ha, hb, hc, add_comm]

/-- (Π), a product: the directed edges leaving `v`, through the corners at `v` of the faces. -/
theorem prod_out_eq {M : Type*} [CommMonoid M] (G : Fin N.V × Fin N.V → M) (v : Fin N.V) :
    ((N.dedges.filter fun d => d.1 = v).map G).prod =
      (N.faces.map fun f => ∏ j, if N.faceVertex f j = v then G (v, N.faceVertex f (j + 1)) else 1).prod := by
  show (((N.faces.flatMap fedges).filter fun d => d.1 = v).map G).prod = _
  generalize N.faces = L
  induction L with
  | nil => rfl
  | cons f L ih =>
    rw [List.flatMap_cons, List.filter_append, List.map_append, List.prod_append, ih, prod_fedges_out, List.map_cons,
      List.prod_cons]

/-- (Π), a sum: the directed edges leaving `v`, through the corners at `v` of the faces. -/
theorem sum_out_eq {M : Type*} [AddCommMonoid M] (G : Fin N.V × Fin N.V → M) (v : Fin N.V) :
    ((N.dedges.filter fun d => d.1 = v).map G).sum =
      (N.faces.map fun f => ∑ j, if N.faceVertex f j = v then G (v, N.faceVertex f (j + 1)) else 0).sum := by
  show (((N.faces.flatMap fedges).filter fun d => d.1 = v).map G).sum = _
  generalize N.faces = L
  induction L with
  | nil => rfl
  | cons f L ih =>
    rw [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append, ih, sum_fedges_out, List.map_cons,
      List.sum_cons]

/-- (Π), a product: the directed edges entering `v`, through the corners at `v` of the faces. -/
theorem prod_in_eq {M : Type*} [CommMonoid M] (G : Fin N.V × Fin N.V → M) (v : Fin N.V) :
    ((N.dedges.filter fun d => d.2 = v).map G).prod =
      (N.faces.map fun f => ∏ j, if N.faceVertex f j = v then G (N.faceVertex f (j + 2), v) else 1).prod := by
  show (((N.faces.flatMap fedges).filter fun d => d.2 = v).map G).prod = _
  generalize N.faces = L
  induction L with
  | nil => rfl
  | cons f L ih =>
    rw [List.flatMap_cons, List.filter_append, List.map_append, List.prod_append, ih, prod_fedges_in, List.map_cons,
      List.prod_cons]

/-- (Π), a sum: the directed edges entering `v`, through the corners at `v` of the faces. -/
theorem sum_in_eq {M : Type*} [AddCommMonoid M] (G : Fin N.V × Fin N.V → M) (v : Fin N.V) :
    ((N.dedges.filter fun d => d.2 = v).map G).sum =
      (N.faces.map fun f => ∑ j, if N.faceVertex f j = v then G (N.faceVertex f (j + 2), v) else 0).sum := by
  show (((N.faces.flatMap fedges).filter fun d => d.2 = v).map G).sum = _
  generalize N.faces = L
  induction L with
  | nil => rfl
  | cons f L ih =>
    rw [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append, ih, sum_fedges_in, List.map_cons,
      List.sum_cons]

/-- (Π), reversal: reversed, the directed edges leaving `v` are those entering it. -/
theorem perm_in_out (hN : N.ClosedOriented) (v : Fin N.V) :
    ((N.dedges.filter fun d => d.1 = v).map Prod.swap).Perm (N.dedges.filter fun d => d.2 = v) := by
  obtain ⟨hnd, hrev, -⟩ := closedOriented_parts hN
  rw [List.perm_ext_iff_of_nodup ((hnd.filter _).map Prod.swap_injective) (hnd.filter _)]
  intro d
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨he, rfl⟩, rfl⟩
    exact ⟨hrev e he, rfl⟩
  · rintro ⟨hd, rfl⟩
    exact ⟨(d.2, d.1), ⟨hrev d hd, rfl⟩, rfl⟩

/-- (Π), the edges at a vertex cancel: an antisymmetric function on the edge leaving `v` and on the edge entering `v`,
summed over the corners at `v` of the faces, gives 0. -/
theorem sum_corners_eq_zero (hN : N.ClosedOriented) {M : Type*} [AddCommGroup M] (c : Fin N.V → Fin N.V → M)
    (hc : ∀ x y, (x, y) ∈ N.dedges → c y x = -c x y) (v : Fin N.V) :
    (N.faces.map fun f => ∑ j, if N.faceVertex f j = v then
      c v (N.faceVertex f (j + 1)) + c (N.faceVertex f (j + 2)) v else 0).sum = 0 := by
  have hsplit : ∀ f : Fin N.V × Fin N.V × Fin N.V, (∑ j, if N.faceVertex f j = v then
      c v (N.faceVertex f (j + 1)) + c (N.faceVertex f (j + 2)) v else 0) =
      (∑ j, if N.faceVertex f j = v then c v (N.faceVertex f (j + 1)) else 0) +
      ∑ j, if N.faceVertex f j = v then c (N.faceVertex f (j + 2)) v else 0 := by
    intro f
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  simp only [hsplit, List.sum_map_add]
  rw [← sum_out_eq (fun d => c d.1 d.2) v, ← sum_in_eq (fun d => c d.1 d.2) v,
    ← ((perm_in_out hN v).map fun d => c d.1 d.2).sum_eq, List.map_map, ← List.sum_map_add]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
  rw [List.mem_filter] at hd
  simp only [Function.comp, Prod.fst_swap, Prod.snd_swap]
  rw [hc d.1 d.2 hd.1, add_neg_cancel]

/-! ## (H): the dual potential -/

/-- `incMat · bdMat = 0`, `incMat_mulVec_bdMat` as a product of matrices. -/
theorem incMat_mul_bdMat (hN : N.ClosedOriented) : N.incMat * N.bdMat = 0 := by
  ext f w
  have h := congrFun (incMat_mulVec_bdMat hN (Pi.single w 1)) f
  simpa [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] using h

/-- (H): `ker bdMatᵀ = range incMatᵀ`, by `incMat · bdMat = 0`, the kernels of `bdMat` and `incMatᵀ` (the constants)
and Euler's formula, as `ker_incMat_eq_range_bdMat`. -/
theorem ker_bdMat_transpose_eq_range (hN : N.ClosedOriented) (hC : N.connectedB = true)
    (hL : ∀ w, N.linkCycleB w = true) (hE : N.eulerB = true) :
    LinearMap.ker N.bdMatᵀ.mulVecLin = LinearMap.range N.incMatᵀ.mulVecLin := by
  have hle : LinearMap.range N.incMatᵀ.mulVecLin ≤ LinearMap.ker N.bdMatᵀ.mulVecLin := by
    rintro _ ⟨φ, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      ← Matrix.transpose_mul, incMat_mul_bdMat hN, Matrix.transpose_zero, Matrix.zero_mulVec]
  have h1 := LinearMap.finrank_range_add_finrank_ker N.bdMat.mulVecLin
  rw [Module.finrank_fin_fun] at h1
  have h2 := (Submodule.finrank_mono (ker_bdMat_le hC)).trans finrank_span_one_le
  have h3 := LinearMap.finrank_range_add_finrank_ker N.bdMatᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, card_edges_type] at h3
  have h4 : Module.finrank ℝ (LinearMap.range N.bdMatᵀ.mulVecLin) =
      Module.finrank ℝ (LinearMap.range N.bdMat.mulVecLin) := Matrix.rank_transpose N.bdMat
  have h5 := LinearMap.finrank_range_add_finrank_ker N.incMatᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, card_faces_type hN] at h5
  have h6 := (Submodule.finrank_mono (ker_incMat_transpose_le hN hC hL)).trans finrank_span_one_le
  have hE' : N.V + N.faces.length = N.edges.length + 2 := by simpa [Net.eulerB] using hE
  have h7 := Submodule.finrank_mono hle
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- Over the directed edges leaving `w`, the signs on an edge `e` sum to `1` at its first end and `−1` at its second. -/
theorem sum_dsgn_filter (hN : N.ClosedOriented) {e : Fin N.V × Fin N.V} (he : e ∈ N.edges) (w : Fin N.V) :
    ((N.dedges.filter fun d => d.1 = w).map fun d => dsgn d e).sum =
      (if e.1 = w then 1 else 0) - (if e.2 = w then 1 else 0) := by
  obtain ⟨hnd, hrev, -⟩ := closedOriented_parts hN
  have hne := fst_ne_snd_of_mem_edges hN he
  have h1 : e ∈ N.dedges := by
    obtain ⟨d₀, hd₀, rfl⟩ := mem_edges.1 he
    rcases edgeOf_eq_or d₀ with h | h <;> rw [h]
    · exact hd₀
    · exact hrev d₀ hd₀
  have h2 : (e.2, e.1) ∈ N.dedges := hrev e h1
  have hd : ∀ d : Fin N.V × Fin N.V, dsgn d e = (if d = e then 1 else 0) - (if d = (e.2, e.1) then 1 else 0) := by
    intro d
    have hsw : ((d.2, d.1) = e) = (d = (e.2, e.1)) := by
      obtain ⟨d1, d2⟩ := d
      obtain ⟨e1, e2⟩ := e
      simp only [Prod.mk.injEq]
      exact propext ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    unfold dsgn
    simp only [hsw]
    by_cases ha : d = e
    · have hb : ¬d = (e.2, e.1) := fun h => hne (by rw [ha] at h; exact congrArg Prod.fst h)
      rw [if_pos ha, if_pos ha, if_neg hb, sub_zero]
    · rw [if_neg ha, if_neg ha]
      split_ifs <;> norm_num
  simp only [hd]
  rw [← List.sum_toFinset _ (hnd.filter _), Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [List.mem_toFinset, h1, h2]

/-- An antisymmetric edge function under `bdMatᵀ`: minus its divergence. -/
theorem bdMat_transpose_mulVec (hN : N.ClosedOriented) (c : Fin N.V → Fin N.V → ℝ)
    (hc : ∀ x y, (x, y) ∈ N.dedges → c y x = -c x y) (w : Fin N.V) :
    (N.bdMatᵀ *ᵥ fun e => c e.1.1 e.1.2) w = -((N.dedges.filter fun d => d.1 = w).map fun d => c d.1 d.2).sum := by
  obtain ⟨hnd, -, -⟩ := closedOriented_parts hN
  have hs : ((N.dedges.filter fun d => d.1 = w).map fun d => c d.1 d.2).sum =
      ((N.dedges.filter fun d => d.1 = w).map fun d =>
        ∑ e : {e // e ∈ N.edges}, dsgn d e.1 * c e.1.1 e.1.2).sum := by
    refine congrArg List.sum (List.map_congr_left fun d hd => ?_)
    exact (sum_dsgn_mul hN c hc (List.mem_filter.1 hd).1).symm
  rw [hs, ← List.sum_toFinset _ (hnd.filter _), Finset.sum_comm]
  simp only [mulVec, dotProduct, transpose_apply, bdMat, ← Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [List.sum_toFinset _ (hnd.filter _), sum_dsgn_filter hN e.2 w]
  split_ifs <;> ring

/-- (H): an antisymmetric edge function with divergence 0 at every vertex is `φ f − φ g` on each directed edge, `f`
the face holding it and `g` the face holding its reverse. -/
theorem exists_face_potential (hN : N.ClosedOriented) (hC : N.connectedB = true)
    (hL : ∀ w, N.linkCycleB w = true) (hE : N.eulerB = true) (c : Fin N.V → Fin N.V → ℝ)
    (hc : ∀ x y, (x, y) ∈ N.dedges → c y x = -c x y)
    (hdiv : ∀ w, ((N.dedges.filter fun d => d.1 = w).map fun d => c d.1 d.2).sum = 0) :
    ∃ φ : {f // f ∈ N.faces} → ℝ, ∀ f g : {f // f ∈ N.faces}, ∀ x y,
      (x, y) ∈ fedges f.1 → (y, x) ∈ fedges g.1 → c x y = φ f - φ g := by
  have hmem : (fun e : {e // e ∈ N.edges} => c e.1.1 e.1.2) ∈ LinearMap.ker N.bdMatᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext w
    rw [bdMat_transpose_mulVec hN c hc w, hdiv w, neg_zero, Pi.zero_apply]
  rw [ker_bdMat_transpose_eq_range hN hC hL hE] at hmem
  obtain ⟨φ, hφ⟩ := hmem
  rw [Matrix.mulVecLin_apply] at hφ
  refine ⟨φ, fun f g x y hf hg => ?_⟩
  have hxy : (x, y) ∈ N.dedges := mem_dedges_of_mem f.2 hf
  have h0 := congrFun hφ ⟨N.edgeOf (x, y), edgeOf_mem_edges hxy⟩
  rcases edgeOf_eq_or (x, y) with h | h
  · rw [incMat_transpose_mulVec hN φ _ (f₁ := f) (f₂ := g)
      (by show N.edgeOf (x, y) ∈ fedges f.1; rw [h]; exact hf)
      (by show ((N.edgeOf (x, y)).2, (N.edgeOf (x, y)).1) ∈ fedges g.1; rw [h]; exact hg)] at h0
    simp only [h] at h0
    exact h0.symm
  · rw [incMat_transpose_mulVec hN φ _ (f₁ := g) (f₂ := f)
      (by show N.edgeOf (x, y) ∈ fedges g.1; rw [h]; exact hg)
      (by show ((N.edgeOf (x, y)).2, (N.edgeOf (x, y)).1) ∈ fedges f.1; rw [h]; exact hf)] at h0
    simp only [h] at h0
    have := hc x y hxy
    linarith

/-! ## (Wk): the flow along a walk -/

/-- Over the directed edges leaving `w`, the indicator of a directed edge `d₀` sums to `a` if `d₀` leaves `w`. -/
theorem sum_filter_ite (hN : N.ClosedOriented) {d₀ : Fin N.V × Fin N.V} (hd₀ : d₀ ∈ N.dedges) (a : ℤ)
    (w : Fin N.V) :
    ((N.dedges.filter fun d => d.1 = w).map fun d => if d = d₀ then a else 0).sum = if d₀.1 = w then a else 0 := by
  rw [← List.sum_toFinset _ ((closedOriented_parts hN).1.filter _), Finset.sum_ite_eq']
  simp [List.mem_toFinset, hd₀]

/-- (Wk): for a walk from `v` to `p`, an integer antisymmetric edge function with divergence `δ_v − δ_p`. -/
theorem exists_walk_flow (hN : N.ClosedOriented) {v p : Fin N.V}
    (hvp : Relation.ReflTransGen (fun a b => N.adjB a b = true) v p) :
    ∃ n : Fin N.V → Fin N.V → ℤ, (∀ x y, (x, y) ∈ N.dedges → n y x = -n x y) ∧
      ∀ w, ((N.dedges.filter fun d => d.1 = w).map fun d => n d.1 d.2).sum =
        (if v = w then 1 else 0) - (if p = w then 1 else 0) := by
  induction hvp with
  | refl => exact ⟨fun _ _ => 0, fun _ _ _ => by simp, fun w => by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, hn, hdiv⟩ := ih
    obtain ⟨-, hrev, -⟩ := closedOriented_parts hN
    have hbc' : (b, c) ∈ N.dedges ∧ (c, b) ∈ N.dedges := by
      unfold Net.adjB at hbc
      rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at hbc
      rcases hbc with h | h
      · exact ⟨h, hrev _ h⟩
      · exact ⟨hrev _ h, h⟩
    refine ⟨fun x y => n x y + ((if (x, y) = (b, c) then 1 else 0) + (if (x, y) = (c, b) then -1 else 0)),
      fun x y hxy => ?_, fun w => ?_⟩
    · have e1 : ((y, x) = (b, c)) = ((x, y) = (c, b)) := by
        simp only [Prod.mk.injEq]
        exact propext ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      have e2 : ((y, x) = (c, b)) = ((x, y) = (b, c)) := by
        simp only [Prod.mk.injEq]
        exact propext ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      simp only [e1, e2, hn x y hxy]
      split_ifs <;> omega
    · simp only [List.sum_map_add, hdiv w, sum_filter_ite hN hbc'.1, sum_filter_ite hN hbc'.2]
      split_ifs <;> omega

end FixedSep.DualCocycle
