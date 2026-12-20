import FixedSep.TrialExport

/-!
# F, packet 1: the margins for the flat row, the hub's combinatorics, and the count

`notes/f-realization/PLAN.md`, packet 1, as the math desk accepted it
(`neoconvex-archive/math-desk/audits/f-realization-plan-2026-11-02/CHECK.md`). F takes (X), `trial_export`, at
`ε = r₀/2` and turns its row `q` into the flat row `q'` by `exists_flat_near`, every angle moved by at most `g/8`.
This packet carries (X)'s margins to `q'` and counts what the development of the disk needs. The pins are `h₀`'s
neighbours, its link vertices `pᵢ = lv h₀ i`; `free` is every other vertex but `h₀`; the hub faces are the six faces
at `h₀`, the disk faces the others.

* `gap_flat`, `sector_flat`: (M'), the edge gap `π − 3g/4` and the pin sectors in `[g/4, π − g/4]` for `q'`;
* `adjB_hub_iff`, `lv_eq_iff`, `hub_face`, `pin_adj`: (Hb), the pins are `pᵢ`, `i < 6`, indexed mod 6; the faces at
  `h₀` are `(h₀, pᵢ, pᵢ₊₁)` up to rotation; two pins are adjacent only along the hexagon;
* `exists_reverse`, `disk_of_edge`, `interior_of_free`, `exists_hexagon_face`, `disk_of_hexagon`: (Hb), every edge
  of a face is held backwards by a face; both faces of an interior disk edge, and the face holding `pᵢ₊₁ → pᵢ`, are
  disk faces; an edge at a free vertex is an interior disk edge;
* `length_faces`, `length_hub_faces`, `card_free`, `length_disk_faces`, `sector_sum`: (GB), `F + 4 = 2V`, six hub
  faces, `#free + 7 = V`, `2·#free + 4` disk faces, and the pin sectors of a flat row sum to `4π`;
* `five_le_V`: (V5), at least five vertices when the cone points are more than 1 apart.
-/

set_option autoImplicit false

namespace FixedSep.FlatMargins

noncomputable section

open FixedSep Net BlendLoad TrialExport
open scoped Real

variable {N : Net}

/-! ## Faces and their corners -/

/-- Read from corner `j`, a face goes on to corners `j + 1` and `j + 2`: an arc of the link there. -/
theorem arc_at (hN : N.ClosedOriented) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (j : Fin 3) :
    (N.faceVertex f (j + 1), N.faceVertex f (j + 2)) ∈ N.linkArcs (N.faceVertex f j) := by
  rw [mem_linkArcs_iff hN]
  obtain ⟨a, b, c⟩ := f
  fin_cases j <;> simp [Net.faceVertex, hf]

/-- Two different corners of a face are adjacent. -/
theorem adjB_corners (hN : N.ClosedOriented) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) {j k : Fin 3}
    (hjk : j ≠ k) : N.adjB (N.faceVertex f j) (N.faceVertex f k) = true := by
  have d := dedges_of_mem_linkArcs (arc_at hN hf j)
  rcases (show k = j + 1 ∨ k = j + 2 by fin_cases j <;> fin_cases k <;> simp_all) with rfl | rfl
  · exact (adjB_of_dedge d.1).1
  · exact (adjB_of_dedge d.2.2).2

/-- A face has a corner at `v` when one of its three entries is `v`. -/
theorem exists_corner_iff {f : Fin N.V × Fin N.V × Fin N.V} {v : Fin N.V} :
    (∃ a, N.faceVertex f a = v) ↔ f.1 = v ∨ f.2.1 = v ∨ f.2.2 = v := by
  constructor
  · rintro ⟨a, ha⟩
    fin_cases a <;> simp_all [Net.faceVertex]
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

/-- A directed edge `x → y` is the edge of a face from corner `j + 1` to corner `j + 2`, opposite corner `j`. -/
theorem exists_face_of_dedge {x y : Fin N.V} (h : (x, y) ∈ N.dedges) :
    ∃ f ∈ N.faces, ∃ j : Fin 3, N.faceVertex f (j + 1) = x ∧ N.faceVertex f (j + 2) = y := by
  simp only [Net.dedges, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at h
  obtain ⟨f, hf, h⟩ := h
  refine ⟨f, hf, ?_⟩
  rcases h with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact ⟨2, rfl, rfl⟩
  · exact ⟨0, rfl, rfl⟩
  · exact ⟨1, rfl, rfl⟩

/-- Every edge of a face is held backwards by a face: the `f'` and `j'` of (X)'s edge form exist. -/
theorem exists_reverse (hN : N.ClosedOriented) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (j : Fin 3) :
    ∃ f' ∈ N.faces, ∃ j' : Fin 3, N.faceVertex f' (j' + 1) = N.faceVertex f (j + 2) ∧
      N.faceVertex f' (j' + 2) = N.faceVertex f (j + 1) :=
  exists_face_of_dedge ((closedOriented_parts hN).2.1 _ (dedges_of_mem_linkArcs (arc_at hN hf j)).2.1)

/-! ## (M'): the margins for the flat row -/

/-- The edge gap for the flat row: every angle of `q'` within `g/8` of `q`'s, the two angles opposite an edge with
neither end `h₀` and not both ends pins sum to at most `π − 3g/4` where (X) gives `π − g`, in (X)'s edge form. -/
theorem gap_flat {h₀ : Fin N.V} {q q' : Fin N.V → ℝ} {g : ℝ}
    (hnear : ∀ f ∈ N.faces, ∀ j, |N.angle q' f j - N.angle q f j| ≤ g / 8)
    (hgap : ∀ f ∈ N.faces, ∀ f' ∈ N.faces, ∀ j j' : Fin 3,
      N.faceVertex f' (j' + 1) = N.faceVertex f (j + 2) → N.faceVertex f' (j' + 2) = N.faceVertex f (j + 1) →
      N.faceVertex f (j + 1) ≠ h₀ → N.faceVertex f (j + 2) ≠ h₀ →
      (N.adjB h₀ (N.faceVertex f (j + 1)) = false ∨ N.adjB h₀ (N.faceVertex f (j + 2)) = false) →
      N.angle q f j + N.angle q f' j' ≤ π - g) :
    ∀ f ∈ N.faces, ∀ f' ∈ N.faces, ∀ j j' : Fin 3,
      N.faceVertex f' (j' + 1) = N.faceVertex f (j + 2) → N.faceVertex f' (j' + 2) = N.faceVertex f (j + 1) →
      N.faceVertex f (j + 1) ≠ h₀ → N.faceVertex f (j + 2) ≠ h₀ →
      (N.adjB h₀ (N.faceVertex f (j + 1)) = false ∨ N.adjB h₀ (N.faceVertex f (j + 2)) = false) →
      N.angle q' f j + N.angle q' f' j' ≤ π - 3 * g / 4 := by
  intro f hf f' hf' j j' h1 h2 h3 h4 h5
  have e := hgap f hf f' hf' j j' h1 h2 h3 h4 h5
  have a := (abs_le.1 (hnear f hf j)).2
  have b := (abs_le.1 (hnear f' hf' j')).2
  linarith

/-- A corner function moved by at most `b` at every corner at `v` moves its sum at `v` by at most `b · deg v`. -/
theorem cornerStar_near (hT : N.IsTriSurface) {θ θ' : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ} {v : Fin N.V}
    {b : ℝ} (h : ∀ f ∈ N.faces, ∀ j, N.faceVertex f j = v → |θ' f j - θ f j| ≤ b) :
    |cornerStar N θ' v - cornerStar N θ v| ≤ b * N.deg v := by
  rw [← cornerStar_sub, ← cornerStar_one hT]
  exact abs_cornerStar_le h

/-- The pin sectors for the flat row: a vertex of degree at most six lies in at most six faces, so its sector, the
sum of its angles in the faces without `h₀`, moves by at most `6 · g/8`; from `[g, π − g]` it stays in
`[g/4, π − g/4]`. -/
theorem sector_flat (hT : N.IsTriSurface) (hM : N.maxDeg ≤ 6) {h₀ p : Fin N.V} {q q' : Fin N.V → ℝ} {g : ℝ}
    (hg : 0 ≤ g) (hnear : ∀ f ∈ N.faces, ∀ j, |N.angle q' f j - N.angle q f j| ≤ g / 8)
    (h1 : g ≤ cornerStar N (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else N.angle q F j) p)
    (h2 : cornerStar N (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else N.angle q F j) p ≤ π - g) :
    g / 4 ≤ cornerStar N (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else N.angle q' F j) p ∧
      cornerStar N (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else N.angle q' F j) p ≤ π - g / 4 := by
  have hb : ∀ f ∈ N.faces, ∀ j, N.faceVertex f j = p →
      |(if ∃ a, N.faceVertex f a = h₀ then 0 else N.angle q' f j) -
        (if ∃ a, N.faceVertex f a = h₀ then 0 else N.angle q f j)| ≤ g / 8 := by
    intro f hf j _
    by_cases h : ∃ a, N.faceVertex f a = h₀
    · simp only [h, if_true, sub_self, abs_zero]
      positivity
    · simp only [h, if_false]
      exact hnear f hf j
  have hd := cornerStar_near hT hb
  have hdeg : (N.deg p : ℝ) ≤ 6 := by exact_mod_cast (deg_le_maxDeg p).trans hM
  have hk : g / 8 * (N.deg p : ℝ) ≤ 3 * g / 4 := by nlinarith
  have := abs_le.1 (hd.trans hk)
  constructor <;> linarith [this.1, this.2]

/-! ## (Hb): the hub's combinatorics -/

/-- The link of a vertex of degree six is indexed mod 6. -/
theorem lv_six_mul_add (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (n r : ℕ) : N.lv h₀ (6 * n + r) = N.lv h₀ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 6 * (n + 1) + r = N.deg h₀ + (6 * n + r) by rw [h6]; ring, lv_deg_add hN hL, ih]

/-- At a vertex of degree six, `lv h₀ m = lv h₀ n` exactly when `m ≡ n` mod 6: the six pins are distinct. -/
theorem lv_eq_iff (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (m n : ℕ) : N.lv h₀ m = N.lv h₀ n ↔ m % 6 = n % 6 := by
  have hm : N.lv h₀ m = N.lv h₀ (m % 6) := by
    conv_lhs => rw [← Nat.div_add_mod m 6]
    exact lv_six_mul_add hN hL h6 _ _
  have hn : N.lv h₀ n = N.lv h₀ (n % 6) := by
    conv_lhs => rw [← Nat.div_add_mod n 6]
    exact lv_six_mul_add hN hL h6 _ _
  rw [hm, hn]
  constructor
  · exact lv_inj hN hL (by rw [h6]; exact Nat.mod_lt _ (by norm_num)) (by rw [h6]; exact Nat.mod_lt _ (by norm_num))
  · intro h
    rw [h]

/-- The pins, `h₀`'s neighbours, are its link vertices `lv h₀ i`, `i < 6`. -/
theorem adjB_hub_iff (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (p : Fin N.V) : N.adjB h₀ p = true ↔ ∃ i < 6, N.lv h₀ i = p := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := exists_linkArcs_of_adjB hN h
    obtain ⟨k, hk, h1, -⟩ := exists_lv_of_mem hN hL hy
    exact ⟨k, by omega, h1⟩
  · rintro ⟨i, -, rfl⟩
    exact (adjB_of_dedge (dedges_of_mem_linkArcs (lv_arc hN hL i)).1).1

/-- The faces at `h₀` are its six star faces `(h₀, pᵢ, pᵢ₊₁)`, up to rotation. -/
theorem hub_face (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hv : ∃ a, N.faceVertex f a = h₀) :
    ∃ i < 6, f = (h₀, N.lv h₀ i, N.lv h₀ (i + 1)) ∨ f = (N.lv h₀ (i + 1), h₀, N.lv h₀ i) ∨
      f = (N.lv h₀ i, N.lv h₀ (i + 1), h₀) := by
  obtain ⟨a, ha⟩ := hv
  have harc := arc_at hN hf a
  rw [ha] at harc
  obtain ⟨k, hk, h1, h2⟩ := exists_lv_of_mem hN hL harc
  refine ⟨k, by omega, ?_⟩
  rw [h1, h2]
  obtain ⟨x, y, z⟩ := f
  fin_cases a <;> simp only [Net.faceVertex] at ha ⊢ <;> simp_all

/-- Primality: three pairwise adjacent vertices are the corners of a face. -/
theorem exists_face_of_triangle (hP : N.IsPrime) {a b c : Fin N.V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : N.adjB a b = true) (h2 : N.adjB b c = true) (h3 : N.adjB a c = true) :
    ∃ f ∈ N.faces, (∃ i, N.faceVertex f i = a) ∧ (∃ i, N.faceVertex f i = b) ∧ (∃ i, N.faceVertex f i = c) := by
  unfold Net.IsPrime Net.isPrimeB at hP
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hP
  have hF := hP a b c
  simp [hab, hbc, hac, h1, h2, h3] at hF
  obtain ⟨f1, f2, f3, hf, hF⟩ := hF
  refine ⟨(f1, f2, f3), hf, ?_⟩
  simp only [exists_corner_iff]
  aesop

/-- No chords: two pins are adjacent only along the hexagon (primality). -/
theorem pin_adj (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} (h6 : N.deg h₀ = 6) {i j : ℕ} (hi : i < 6) (hj : j < 6)
    (hij : N.adjB (N.lv h₀ i) (N.lv h₀ j) = true) : j = (i + 1) % 6 ∨ i = (j + 1) % 6 := by
  obtain ⟨hN, -, hL, -, hPr, -⟩ := isPrimeSixNet_parts hP
  have hL0 := hL h₀
  have key : ∀ m n, N.lv h₀ m = N.lv h₀ n ↔ m % 6 = n % 6 := lv_eq_iff hN hL0 h6
  have hne : N.lv h₀ i ≠ N.lv h₀ j := by
    intro h
    rw [h] at hij
    unfold Net.adjB at hij
    simp only [Bool.or_self, List.contains_iff_mem] at hij
    exact fst_ne_snd_of_mem_dedges hN hij rfl
  have hne' : i % 6 ≠ j % 6 := fun h => hne ((key i j).2 h)
  have h1 := (adjB_hub_iff hN hL0 h6 _).2 ⟨i, hi, rfl⟩
  have h3 := (adjB_hub_iff hN hL0 h6 _).2 ⟨j, hj, rfl⟩
  obtain ⟨f, hf, ha, hb, hc⟩ :=
    exists_face_of_triangle hPr (lv_ne hN hL0 i).1 hne (lv_ne hN hL0 j).1 h1 hij h3
  obtain ⟨k, hk, hrot⟩ := hub_face hN hL0 h6 hf ha
  have hi0 : N.lv h₀ i ≠ h₀ := (lv_ne hN hL0 i).1.symm
  have hj0 : N.lv h₀ j ≠ h₀ := (lv_ne hN hL0 j).1.symm
  rw [exists_corner_iff] at hb hc
  rcases hrot with rfl | rfl | rfl <;> simp only at hb hc <;>
    rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc <;>
    first
    | exact absurd hb.symm hi0
    | exact absurd hc.symm hj0
    | (rw [key] at hb hc; omega)

/-- A face holding an edge with neither end `h₀` and not both ends pins has no corner at `h₀`: both faces of an
interior disk edge are disk faces. -/
theorem disk_of_edge (hN : N.ClosedOriented) {h₀ : Fin N.V} {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    {j : Fin 3} (h1 : N.faceVertex f (j + 1) ≠ h₀) (h2 : N.faceVertex f (j + 2) ≠ h₀)
    (h3 : N.adjB h₀ (N.faceVertex f (j + 1)) = false ∨ N.adjB h₀ (N.faceVertex f (j + 2)) = false) (a : Fin 3) :
    N.faceVertex f a ≠ h₀ := by
  intro ha
  rcases (show a = j ∨ a = j + 1 ∨ a = j + 2 by fin_cases a <;> fin_cases j <;> decide) with rfl | rfl | rfl
  · have e1 := adjB_corners hN hf (show a ≠ a + 1 by fin_cases a <;> decide)
    have e2 := adjB_corners hN hf (show a ≠ a + 2 by fin_cases a <;> decide)
    rw [ha] at e1 e2
    rcases h3 with h | h
    · rw [e1] at h
      exact Bool.noConfusion h
    · rw [e2] at h
      exact Bool.noConfusion h
  · exact h1 ha
  · exact h2 ha

/-- An edge at a free vertex is an interior disk edge: its other end is not `h₀`, and the free end is no pin. -/
theorem interior_of_free (hN : N.ClosedOriented) {h₀ : Fin N.V} {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    {j : Fin 3} (hv : N.faceVertex f (j + 1) ≠ h₀ ∧ N.adjB h₀ (N.faceVertex f (j + 1)) = false) :
    N.faceVertex f (j + 1) ≠ h₀ ∧ N.faceVertex f (j + 2) ≠ h₀ ∧
      (N.adjB h₀ (N.faceVertex f (j + 1)) = false ∨ N.adjB h₀ (N.faceVertex f (j + 2)) = false) := by
  refine ⟨hv.1, fun h => ?_, Or.inl hv.2⟩
  have e := adjB_corners hN hf (show j + 2 ≠ j + 1 by fin_cases j <;> decide)
  rw [h, hv.2] at e
  exact Bool.noConfusion e

/-- The hexagon edge `pᵢ → pᵢ₊₁` is held backwards by a face. -/
theorem exists_hexagon_face (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (i : ℕ) :
    ∃ f ∈ N.faces, ∃ j : Fin 3, N.faceVertex f (j + 1) = N.lv h₀ (i + 1) ∧ N.faceVertex f (j + 2) = N.lv h₀ i :=
  exists_face_of_dedge ((closedOriented_parts hN).2.1 _ (dedges_of_mem_linkArcs (lv_arc hN hL i)).2.1)

/-- The face holding a hexagon edge backwards, `pᵢ₊₁ → pᵢ`, has no corner at `h₀`. -/
theorem disk_of_hexagon (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) {j : Fin 3} {i : ℕ}
    (h1 : N.faceVertex f (j + 1) = N.lv h₀ (i + 1)) (h2 : N.faceVertex f (j + 2) = N.lv h₀ i) (a : Fin 3) :
    N.faceVertex f a ≠ h₀ := by
  intro ha
  rcases (show a = j ∨ a = j + 1 ∨ a = j + 2 by fin_cases a <;> fin_cases j <;> decide) with rfl | rfl | rfl
  · have harc := arc_at hN hf a
    rw [ha, h1, h2] at harc
    obtain ⟨m, -, hm1, hm2⟩ := exists_lv_of_mem hN hL harc
    rw [lv_eq_iff hN hL h6] at hm1 hm2
    omega
  · exact (lv_ne hN hL (i + 1)).1 (ha.symm.trans h1)
  · exact (lv_ne hN hL i).1 (ha.symm.trans h2)

/-! ## (GB): the count -/

/-- `F + 4 = 2V` on a prime six-net: Euler's formula with `3F = 2E`. -/
theorem length_faces (hP : N.IsPrimeSixNet) : N.faces.length + 4 = 2 * N.V := by
  obtain ⟨hN, -, -, hE, -, -⟩ := isPrimeSixNet_parts hP
  have h1 := length_dedges (N := N)
  have h2 := length_dedges_eq hN
  unfold Net.eulerB at hE
  simp only [beq_iff_eq] at hE
  omega

/-- Six faces have a corner at a vertex `h₀` of degree six. -/
theorem length_hub_faces (hN : N.ClosedOriented) {h₀ : Fin N.V} (h6 : N.deg h₀ = 6) :
    (N.faces.filter fun f => ∃ a, N.faceVertex f a = h₀).length = 6 := by
  rw [← h6, ← length_linkArcs hN h₀]
  unfold Net.linkArcs
  rw [List.length_filterMap_eq_countP, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro f _
  rw [Bool.eq_iff_iff, decide_eq_true_iff, exists_corner_iff]
  obtain ⟨x, y, z⟩ := f
  unfold Net.rotAt
  by_cases hx : x = h₀ <;> by_cases hy : y = h₀ <;> by_cases hz : z = h₀ <;> simp [hx, hy, hz]

/-- Off `free` are `h₀` and the six pins. -/
theorem nonfree_eq (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6) :
    (Finset.univ.filter fun v => ¬(v ≠ h₀ ∧ N.adjB h₀ v = false)) =
      insert h₀ ((Finset.range 6).image (N.lv h₀)) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
  have e := adjB_hub_iff hN hL h6 v
  by_cases hv : v = h₀
  · simp [hv]
  · rw [← e]
    simp [hv]

/-- `h₀` is no pin, and the six pins are distinct. -/
theorem card_nonfree (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6) :
    h₀ ∉ (Finset.range 6).image (N.lv h₀) ∧ Set.InjOn (N.lv h₀) (Finset.range 6 : Set ℕ) ∧
      (insert h₀ ((Finset.range 6).image (N.lv h₀))).card = 7 := by
  have hinj : Set.InjOn (N.lv h₀) (Finset.range 6 : Set ℕ) := by
    intro m hm n hn hmn
    rw [Finset.mem_coe, Finset.mem_range] at hm hn
    exact lv_inj hN hL (by omega) (by omega) hmn
  have hnot : h₀ ∉ (Finset.range 6).image (N.lv h₀) := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro x _ hx
    exact (lv_ne hN hL x).1 hx.symm
  refine ⟨hnot, hinj, ?_⟩
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- `V − 7` free vertices. -/
theorem card_free (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6) :
    (Finset.univ.filter fun v => v ≠ h₀ ∧ N.adjB h₀ v = false).card + 7 = N.V := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N.V)))
    (fun v => v ≠ h₀ ∧ N.adjB h₀ v = false)
  rw [nonfree_eq hN hL h6, (card_nonfree hN hL h6).2.2, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- `2·#free + 4` disk faces. -/
theorem length_disk_faces (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} (h6 : N.deg h₀ = 6) :
    (N.faces.filter fun f => ¬∃ a, N.faceVertex f a = h₀).length =
      2 * (Finset.univ.filter fun v => v ≠ h₀ ∧ N.adjB h₀ v = false).card + 4 := by
  obtain ⟨hN, -, hL, -, -, -⟩ := isPrimeSixNet_parts hP
  have h1 := length_faces hP
  have h2 := length_hub_faces hN h6
  have h3 := card_free hN (hL h₀) h6
  have h4 := List.length_eq_length_filter_add (l := N.faces) (fun f => decide (∃ a, N.faceVertex f a = h₀))
  simp only [decide_not]
  omega

/-- A list sum of a constant off a predicate is the constant times the length off it. -/
theorem sum_map_ite_zero {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] (c : ℝ) :
    (l.map fun x => if p x then 0 else c).sum = c * ((l.filter fun x => ¬p x).length : ℝ) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : p x
    · simp [h, ih]
    · simp [h, ih]
      ring

/-- With a positive sine margin and no angle excess on `free`, the pin sectors sum to `4π`: the disk faces' angle
sums, `π(2·#free + 4)`, are the corner sums at the free vertices, `2π` each, and at the pins. -/
theorem sector_sum (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} (h6 : N.deg h₀ = 6) {q : Fin N.V → ℝ} {τ : ℝ}
    (hτ : 0 < τ) (hS : N.SineMargin q τ)
    (hF : ∀ v ∈ Finset.univ.filter (fun v => v ≠ h₀ ∧ N.adjB h₀ v = false), N.angleExcess q v = 0) :
    ∑ i ∈ Finset.range 6,
      cornerStar N (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else N.angle q F j) (N.lv h₀ i) = 4 * π := by
  obtain ⟨hN, -, hL, -, -, -⟩ := isPrimeSixNet_parts hP
  have hL0 := hL h₀
  obtain ⟨hnot, hinj, -⟩ := card_nonfree hN hL0 h6
  set θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ :=
    fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else N.angle q F j with hθ
  -- the faces
  have hface : ∀ f ∈ N.faces, ∑ j, θ f j = if ∃ a, N.faceVertex f a = h₀ then 0 else π := by
    intro f hf
    by_cases h : ∃ a, N.faceVertex f a = h₀
    · simp [hθ, h]
    · simp only [hθ, h, if_false]
      exact angle_sum (lt_of_lt_of_le hτ (hS f hf 0))
  have htot : ∑ v, cornerStar N θ v =
      π * ((N.faces.filter fun f => ¬∃ a, N.faceVertex f a = h₀).length : ℝ) := by
    rw [sum_cornerStar, List.map_congr_left hface]
    exact sum_map_ite_zero _ _ _
  -- at `h₀`
  have hh0 : cornerStar N θ h₀ = 0 := by
    rw [cornerStar_congr (θ' := fun _ _ => 0)]
    · simp [cornerStar]
    · intro f _ j hj
      simp [hθ, show ∃ a, N.faceVertex f a = h₀ from ⟨j, hj⟩]
  -- at the free vertices
  have hfree : ∀ v ∈ Finset.univ.filter (fun v => v ≠ h₀ ∧ N.adjB h₀ v = false), cornerStar N θ v = 2 * π := by
    intro v hv
    have hv' := (Finset.mem_filter.1 hv).2
    have e := hF v hv
    rw [angleExcess_eq_cornerStar] at e
    rw [cornerStar_congr (θ' := N.angle q)]
    · linarith
    intro f hf j hj
    have hno : ¬∃ a, N.faceVertex f a = h₀ := by
      rintro ⟨a, ha⟩
      have hja : a ≠ j := by
        rintro rfl
        exact hv'.1 (hj.symm.trans ha)
      have := adjB_corners hN hf hja
      rw [ha, hj, hv'.2] at this
      exact Bool.noConfusion this
    simp [hθ, hno]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N.V))
    (fun v => v ≠ h₀ ∧ N.adjB h₀ v = false) (fun v => cornerStar N θ v)
  rw [nonfree_eq hN hL0 h6, Finset.sum_insert hnot, Finset.sum_image hinj, Finset.sum_congr rfl hfree,
    Finset.sum_const, nsmul_eq_mul, hh0, zero_add, htot] at hsplit
  have hdisk : ((N.faces.filter fun f => ¬∃ a, N.faceVertex f a = h₀).length : ℝ) =
      2 * ((Finset.univ.filter fun v => v ≠ h₀ ∧ N.adjB h₀ v = false).card : ℝ) + 4 := by
    exact_mod_cast length_disk_faces hP h6
  rw [hdisk] at hsplit
  linear_combination hsplit

/-! ## (V5) -/

/-- (V5): a prime six-net whose cone points are more than 1 apart in the flat metric has at least five vertices; at
four vertices every degree is 3, and the ends of an edge are cone points at flat distance 1. -/
theorem five_le_V (hP : N.IsPrimeSixNet) {s : ℝ} (hs : 1 < s) (hsep : N.FlatConeSeparated s) : 5 ≤ N.V := by
  rcases V_eq_four_or_six_le hP with h4 | h6
  · exfalso
    obtain ⟨hN, hC, hL, hE, -, -⟩ := isPrimeSixNet_parts hP
    have hdeg : ∀ v, N.deg v ≠ 6 := by
      intro v hv
      have hsum := sum_six_sub_deg hN hE
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hv] at hsum
      have hle : ∑ w ∈ Finset.univ.erase v, (6 - (N.deg w : ℤ)) ≤ (Finset.univ.erase v).card • (3 : ℤ) :=
        Finset.sum_le_card_nsmul _ _ _ fun w _ => by have := three_le_deg hN hC hL w; omega
      have hc : (Finset.univ.erase v).card = 3 := by
        simp only [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
        omega
      rw [hc] at hle
      have e1 : ((6 : ℕ) : ℤ) = 6 := by norm_num
      have e2 : (3 : ℕ) • (3 : ℤ) = 9 := by norm_num
      linarith
    obtain ⟨⟨x, y⟩, hxy⟩ := List.exists_mem_of_ne_nil _ (linkArcs_ne_nil (hL ⟨0, by omega⟩))
    have hadj : N.graph.Adj ⟨0, by omega⟩ x := (graph_adj_iff_adjB N _ x).2
      ⟨(ne_of_mem_linkArcs hN hxy).1, (adjB_of_dedge (dedges_of_mem_linkArcs hxy).1).1⟩
    have h1 := hsep _ x hadj.ne (hdeg _) (hdeg x)
    rw [flatEDist_vtx_of_adj hadj, ENNReal.ofReal_le_one] at h1
    linarith
  · omega

end

end FixedSep.FlatMargins
