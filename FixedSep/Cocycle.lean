import FixedSep.ChartLink

/-!
# Closed edge functions are coboundaries (blueprint node C0.5, first part)

G1 spec `notes/g1-specs/2026-10-18-fixedsep-conjugate.md` (APPROVE WITH FIXES; the fixes in its §7: two controls in
the checker v2 and the wording on the containing chart). The cochain complex of the net and `H¹ = 0`, which gives
the imaginary constants that glue the local conjugates in `FixedSep/Conjugate.lean`.

* The coboundary `bdMat` (edges × vertices, `(bdMat a)(x, y) = a y − a x`) and the incidence `incMat` (faces × edges,
  the signed sum around a face, with the sign `dsgn` of a directed edge); `incMat bdMat = 0` (`incMat_mulVec_bdMat`).
* On a connected net the kernel of `bdMat` is the constants (`ker_bdMat_le`); if moreover every link is a cycle, a
  face function that agrees across every edge is constant (`eq_of_dual`), so the kernel of the transpose of `incMat`
  is the constants too (`ker_incMat_transpose_le`). With Euler's formula `E = V + F − 2`, rank–nullity makes the
  kernel of `incMat` the range of `bdMat` (`ker_incMat_eq_range_bdMat`).
* `exists_potential`: on a closed oriented net that is connected, with every link a cycle and `V − E + F = 2`, an
  antisymmetric edge function that sums to `0` around every face is `a y − a x` for some `a`.
-/

section Cocycle

/-! ## C0.5a: closed edge functions on a sphere-like net are coboundaries ($H^1 = 0$, by rank–nullity and Euler's formula) -/

set_option autoImplicit false

open Matrix

namespace FixedSep

/-- The sign of the directed edge `d` on the edge `e`: `1` along it, `-1` against it. -/
def dsgn {V : ℕ} (d e : Fin V × Fin V) : ℝ :=
  if d = e then 1 else if (d.2, d.1) = e then -1 else 0

end FixedSep

namespace Net

/-- The coboundary on vertex functions: `(δ a) (x, y) = a y - a x` on the edge `(x, y)`. -/
def bdMat (N : Net) : Matrix {e // e ∈ N.edges} (Fin N.V) ℝ :=
  fun e w => (if e.1.2 = w then 1 else 0) - (if e.1.1 = w then 1 else 0)

/-- The coboundary on edge functions: the signed sum around the face. -/
def incMat (N : Net) : Matrix {f // f ∈ N.faces} {e // e ∈ N.edges} ℝ :=
  fun f e => FixedSep.dsgn (f.1.1, f.1.2.1) e.1 + FixedSep.dsgn (f.1.2.1, f.1.2.2) e.1 +
    FixedSep.dsgn (f.1.2.2, f.1.1) e.1

end Net

namespace FixedSep

open Net

variable {N : Net}

theorem edgeOf_idem (d : Fin N.V × Fin N.V) : N.edgeOf (N.edgeOf d) = N.edgeOf d := by
  rcases edgeOf_eq_or d with h | h
  · rw [h]
    exact h
  · rw [h, edgeOf_swap]
    exact h

theorem edgeOf_of_mem_edges {e : Fin N.V × Fin N.V} (he : e ∈ N.edges) : N.edgeOf e = e := by
  obtain ⟨d, -, rfl⟩ := mem_edges.1 he
  exact edgeOf_idem d

theorem edgeOf_mem_edges {d : Fin N.V × Fin N.V} (hd : d ∈ N.dedges) : N.edgeOf d ∈ N.edges :=
  mem_edges.2 ⟨d, hd, rfl⟩

theorem mem_dedges_of_mem {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    {d : Fin N.V × Fin N.V} (hd : d ∈ [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]) :
    d ∈ N.dedges :=
  List.mem_flatMap.2 ⟨f, hf, hd⟩

theorem dsgn_eq_zero {V : ℕ} {d e : Fin V × Fin V} (h1 : d ≠ e) (h2 : (d.2, d.1) ≠ e) :
    dsgn d e = 0 := by
  simp [dsgn, h1, h2]

theorem dsgn_eq_zero_of_not_mem {V : ℕ} {L : List (Fin V × Fin V)} {d e : Fin V × Fin V}
    (hd : d ∈ L) (h1 : e ∉ L) (h2 : (e.2, e.1) ∉ L) : dsgn d e = 0 := by
  refine dsgn_eq_zero (fun h => h1 (h ▸ hd)) (fun h => h2 ?_)
  rw [← h]
  exact hd

/-- Against the sign of one directed edge, an antisymmetric function summed over the edges. -/
theorem sum_dsgn_mul (hN : N.ClosedOriented) (c : Fin N.V → Fin N.V → ℝ)
    (hc : ∀ x y, (x, y) ∈ N.dedges → c y x = -c x y) {d : Fin N.V × Fin N.V}
    (hd : d ∈ N.dedges) :
    ∑ e : {e // e ∈ N.edges}, dsgn d e.1 * c e.1.1 e.1.2 = c d.1 d.2 := by
  rw [Finset.sum_eq_single ⟨N.edgeOf d, edgeOf_mem_edges hd⟩]
  · have hne := fst_ne_snd_of_mem_dedges hN hd
    rcases edgeOf_eq_or d with h | h
    · simp only [h, dsgn, if_true, one_mul]
    · have hd' : d ≠ (d.2, d.1) := fun h' => hne (congrArg Prod.fst h')
      simp only [h, dsgn, hd', if_false, if_true, neg_one_mul]
      obtain ⟨x, y⟩ := d
      rw [hc x y hd, neg_neg]
  · intro e _ he
    refine (mul_eq_zero_of_left (dsgn_eq_zero ?_ ?_) _)
    · intro h
      apply he
      apply Subtype.ext
      calc e.1 = N.edgeOf e.1 := (edgeOf_of_mem_edges e.2).symm
        _ = N.edgeOf d := by rw [h]
    · intro h
      apply he
      apply Subtype.ext
      calc e.1 = N.edgeOf e.1 := (edgeOf_of_mem_edges e.2).symm
        _ = N.edgeOf (d.2, d.1) := by rw [h]
        _ = N.edgeOf d := edgeOf_swap d
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem incMat_mulVec (hN : N.ClosedOriented) (c : Fin N.V → Fin N.V → ℝ)
    (hc : ∀ x y, (x, y) ∈ N.dedges → c y x = -c x y) (f : {f // f ∈ N.faces}) :
    (N.incMat *ᵥ fun e => c e.1.1 e.1.2) f =
      c f.1.1 f.1.2.1 + c f.1.2.1 f.1.2.2 + c f.1.2.2 f.1.1 := by
  simp only [mulVec, dotProduct, incMat, add_mul, Finset.sum_add_distrib]
  rw [sum_dsgn_mul hN c hc (mem_dedges_of_mem f.2 (by simp)),
    sum_dsgn_mul hN c hc (mem_dedges_of_mem f.2 (by simp)),
    sum_dsgn_mul hN c hc (mem_dedges_of_mem f.2 (by simp))]

theorem bdMat_mulVec (a : Fin N.V → ℝ) (e : {e // e ∈ N.edges}) :
    (N.bdMat *ᵥ a) e = a e.1.2 - a e.1.1 := by
  simp [mulVec, dotProduct, bdMat, sub_mul, Finset.sum_sub_distrib]

theorem incMat_mulVec_bdMat (hN : N.ClosedOriented) (a : Fin N.V → ℝ) :
    N.incMat *ᵥ (N.bdMat *ᵥ a) = 0 := by
  have h : N.bdMat *ᵥ a = fun e => (fun x y => a y - a x) e.1.1 e.1.2 :=
    funext (bdMat_mulVec a)
  ext f
  rw [h]
  refine (incMat_mulVec hN (fun x y => a y - a x) (fun x y _ => by ring) f).trans ?_
  simp only [Pi.zero_apply]
  ring

/-- The three directed edges of a face. -/
abbrev fedges {V : ℕ} (f : Fin V × Fin V × Fin V) : List (Fin V × Fin V) :=
  [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]

/-- Under connectedness, a vertex function with zero coboundary is constant. -/
theorem eq_of_bdMat_mulVec_eq_zero (hC : N.connectedB = true) {a : Fin N.V → ℝ}
    (ha : N.bdMat *ᵥ a = 0) (x y : Fin N.V) : a x = a y := by
  have hd : ∀ d ∈ N.dedges, a d.1 = a d.2 := by
    intro d hd
    have h0 := congrFun ha ⟨N.edgeOf d, edgeOf_mem_edges hd⟩
    rw [bdMat_mulVec, Pi.zero_apply] at h0
    rcases edgeOf_eq_or d with h | h <;> simp only [h] at h0 <;> linarith
  have hadj : ∀ u w, N.adjB u w = true → a u = a w := by
    intro u w huw
    unfold Net.adjB at huw
    rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at huw
    rcases huw with h | h
    · exact hd _ h
    · exact (hd _ h).symm
  have hs := eq_univ_of_adj_closed hC (s := Finset.univ.filter fun w => a w = a x) ⟨x, by simp⟩
    (fun u w hu huw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [← hadj u w huw, hu])
  have hy : y ∈ Finset.univ.filter fun w => a w = a x := by
    rw [hs]
    exact Finset.mem_univ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
  exact hy.symm

/-- A face does not run along an edge both ways. -/
theorem not_mem_swap {f : Fin N.V × Fin N.V × Fin N.V}
    (h : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) {x y : Fin N.V}
    (hxy : (x, y) ∈ fedges f) : (y, x) ∉ fedges f := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  simp only [fedges, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hxy ⊢
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind

theorem incMat_eq_zero (f : {f // f ∈ N.faces}) (e : {e // e ∈ N.edges})
    (h1 : e.1 ∉ fedges f.1) (h2 : (e.1.2, e.1.1) ∉ fedges f.1) : N.incMat f e = 0 := by
  simp only [Net.incMat]
  rw [dsgn_eq_zero_of_not_mem (by simp) h1 h2, dsgn_eq_zero_of_not_mem (by simp) h1 h2,
    dsgn_eq_zero_of_not_mem (by simp) h1 h2]
  ring

theorem incMat_eq_one (hN : N.ClosedOriented) (f : {f // f ∈ N.faces}) (e : {e // e ∈ N.edges})
    (h : e.1 ∈ fedges f.1) : N.incMat f e = 1 := by
  obtain ⟨⟨a, b, c⟩, hf⟩ := f
  obtain ⟨⟨x, y⟩, he⟩ := e
  obtain ⟨h1, h2, h3⟩ := (closedOriented_parts hN).2.2 _ hf
  simp only at h1 h2 h3 h ⊢
  simp only [Net.incMat, dsgn]
  simp only [fedges, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Prod.ext_iff, h1, h2, h3, h1.symm, h2.symm, h3.symm]

theorem incMat_eq_neg_one (hN : N.ClosedOriented) (f : {f // f ∈ N.faces})
    (e : {e // e ∈ N.edges}) (h : (e.1.2, e.1.1) ∈ fedges f.1) : N.incMat f e = -1 := by
  obtain ⟨⟨a, b, c⟩, hf⟩ := f
  obtain ⟨⟨x, y⟩, he⟩ := e
  obtain ⟨h1, h2, h3⟩ := (closedOriented_parts hN).2.2 _ hf
  simp only at h1 h2 h3 h ⊢
  simp only [Net.incMat, dsgn]
  simp only [fedges, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Prod.ext_iff, h1, h2, h3, h1.symm, h2.symm, h3.symm]

/-- The transposed coboundary: the difference across an edge. -/
theorem incMat_transpose_mulVec (hN : N.ClosedOriented) (φ : {f // f ∈ N.faces} → ℝ)
    (e : {e // e ∈ N.edges}) {f₁ f₂ : {f // f ∈ N.faces}} (h1 : e.1 ∈ fedges f₁.1)
    (h2 : (e.1.2, e.1.1) ∈ fedges f₂.1) : (N.incMatᵀ *ᵥ φ) e = φ f₁ - φ f₂ := by
  have hne : f₁ ≠ f₂ := by
    rintro rfl
    exact not_mem_swap ((closedOriented_parts hN).2.2 _ f₁.2) h1 h2
  simp only [mulVec, dotProduct, transpose_apply]
  rw [Finset.sum_eq_add f₁ f₂ hne, incMat_eq_one hN f₁ e h1, incMat_eq_neg_one hN f₂ e h2]
  · ring
  · intro g _ hg
    rw [incMat_eq_zero g e, zero_mul]
    · intro hg1
      exact hg.1 (Subtype.ext (face_eq_of_dedge hN g.2 f₁.2 hg1 h1))
    · intro hg2
      exact hg.2 (Subtype.ext (face_eq_of_dedge hN g.2 f₂.2 hg2 h2))
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The face at `w` with the directed edge `(w, w_k)` also has `(w_{k+1}, w)`. -/
theorem exists_face_lv (hN : N.ClosedOriented) {w : Fin N.V} (hL : N.linkCycleB w = true)
    (k : ℕ) : ∃ f ∈ N.faces, (w, N.lv w k) ∈ fedges f ∧ (N.lv w (k + 1), w) ∈ fedges f := by
  rcases (mem_linkArcs_iff hN).1 (lv_arc hN hL k) with h | h | h
  · exact ⟨_, h, by simp, by simp⟩
  · exact ⟨_, h, by simp, by simp⟩
  · exact ⟨_, h, by simp, by simp⟩

/-- A face at `w` has a directed edge `(w, w_k)`. -/
theorem exists_lv_of_face (hN : N.ClosedOriented) {w : Fin N.V} (hL : N.linkCycleB w = true)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hw : w = f.1 ∨ w = f.2.1 ∨ w = f.2.2) :
    ∃ k, (w, N.lv w k) ∈ fedges f := by
  obtain ⟨a, b, c⟩ := f
  simp only at hw
  rcases hw with h | h | h
  · have harc : (b, c) ∈ N.linkArcs w := (mem_linkArcs_iff hN).2 (Or.inl (by rw [h]; exact hf))
    obtain ⟨k, -, hk, -⟩ := exists_lv_of_mem hN hL harc
    exact ⟨k, by rw [hk, h]; simp⟩
  · have harc : (c, a) ∈ N.linkArcs w :=
      (mem_linkArcs_iff hN).2 (Or.inr (Or.inl (by rw [h]; exact hf)))
    obtain ⟨k, -, hk, -⟩ := exists_lv_of_mem hN hL harc
    exact ⟨k, by rw [hk, h]; simp⟩
  · have harc : (a, b) ∈ N.linkArcs w :=
      (mem_linkArcs_iff hN).2 (Or.inr (Or.inr (by rw [h]; exact hf)))
    obtain ⟨k, -, hk, -⟩ := exists_lv_of_mem hN hL harc
    exact ⟨k, by rw [hk, h]; simp⟩

theorem mem_verts_of_mem_fedges {f : Fin N.V × Fin N.V × Fin N.V} {x y : Fin N.V}
    (h : (x, y) ∈ fedges f) :
    (x = f.1 ∨ x = f.2.1 ∨ x = f.2.2) ∧ (y = f.1 ∨ y = f.2.1 ∨ y = f.2.2) := by
  obtain ⟨a, b, c⟩ := f
  simp only [fedges, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h ⊢
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

section Dual

variable {φ : {f // f ∈ N.faces} → ℝ}
  (hφ : ∀ f g : {f // f ∈ N.faces}, ∀ x y, (x, y) ∈ fedges f.1 → (y, x) ∈ fedges g.1 → φ f = φ g)
include hφ

/-- Around the link of `w`, the value is that of the face with `(w, w_0)`. -/
theorem eq_of_face_lv (hN : N.ClosedOriented) {w : Fin N.V} (hL : N.linkCycleB w = true)
    {f₀ : {f // f ∈ N.faces}} (h₀ : (w, N.lv w 0) ∈ fedges f₀.1) :
    ∀ k, ∀ f : {f // f ∈ N.faces}, (w, N.lv w k) ∈ fedges f.1 → φ f = φ f₀
  | 0, f, hf => by rw [Subtype.ext (face_eq_of_dedge hN f.2 f₀.2 hf h₀)]
  | k + 1, f, hf => by
    obtain ⟨g, hg, hg1, hg2⟩ := exists_face_lv hN hL k
    rw [← eq_of_face_lv hN hL h₀ k ⟨g, hg⟩ hg1]
    exact hφ f ⟨g, hg⟩ w (N.lv w (k + 1)) hf hg2

/-- All faces at a vertex carry the same value. -/
theorem eq_of_mem_star (hN : N.ClosedOriented) {w : Fin N.V} (hL : N.linkCycleB w = true)
    (f g : {f // f ∈ N.faces}) (hf : w = f.1.1 ∨ w = f.1.2.1 ∨ w = f.1.2.2)
    (hg : w = g.1.1 ∨ w = g.1.2.1 ∨ w = g.1.2.2) : φ f = φ g := by
  obtain ⟨f₀, hf₀, h₀, -⟩ := exists_face_lv hN hL 0
  obtain ⟨j, hj⟩ := exists_lv_of_face hN hL f.2 hf
  obtain ⟨k, hk⟩ := exists_lv_of_face hN hL g.2 hg
  rw [eq_of_face_lv hφ hN hL (f₀ := ⟨f₀, hf₀⟩) h₀ j f hj,
    eq_of_face_lv hφ hN hL (f₀ := ⟨f₀, hf₀⟩) h₀ k g hk]

/-- **Dual connectivity.** A face function that agrees across every edge is constant. -/
theorem eq_of_dual (hN : N.ClosedOriented) (hC : N.connectedB = true)
    (hL : ∀ w, N.linkCycleB w = true) (f g : {f // f ∈ N.faces}) : φ f = φ g := by
  have hs := eq_univ_of_adj_closed hC
    (s := Finset.univ.filter fun w => ∀ h : {f // f ∈ N.faces},
      (w = h.1.1 ∨ w = h.1.2.1 ∨ w = h.1.2.2) → φ h = φ f)
    ⟨f.1.1, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h hh
      exact eq_of_mem_star hφ hN (hL _) h f hh (Or.inl rfl)⟩
    (fun u w hu huw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      intro h hh
      have hd : (u, w) ∈ N.dedges ∨ (w, u) ∈ N.dedges := by
        unfold Net.adjB at huw
        rwa [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at huw
      obtain ⟨h₁, hu₁, hw₁⟩ : ∃ h₁ : {f // f ∈ N.faces},
          (u = h₁.1.1 ∨ u = h₁.1.2.1 ∨ u = h₁.1.2.2) ∧
            (w = h₁.1.1 ∨ w = h₁.1.2.1 ∨ w = h₁.1.2.2) := by
        rcases hd with hd | hd
        · obtain ⟨f₁, hf₁, h₁⟩ := List.mem_flatMap.1 hd
          exact ⟨⟨f₁, hf₁⟩, (mem_verts_of_mem_fedges h₁).1, (mem_verts_of_mem_fedges h₁).2⟩
        · obtain ⟨f₁, hf₁, h₁⟩ := List.mem_flatMap.1 hd
          exact ⟨⟨f₁, hf₁⟩, (mem_verts_of_mem_fedges h₁).2, (mem_verts_of_mem_fedges h₁).1⟩
      rw [eq_of_mem_star hφ hN (hL w) h h₁ hh hw₁]
      exact hu h₁ hu₁)
  have hg : g.1.1 ∈ Finset.univ.filter fun w => ∀ h : {f // f ∈ N.faces},
      (w = h.1.1 ∨ w = h.1.2.1 ∨ w = h.1.2.2) → φ h = φ f := by
    rw [hs]
    exact Finset.mem_univ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
  exact (hg g (Or.inl rfl)).symm

end Dual

/-! ## Ranks -/

theorem card_edges_type : Fintype.card {e // e ∈ N.edges} = N.edges.length := by
  rw [← Fintype.card_fin N.edges.length]
  exact (Fintype.card_congr (List.Nodup.getEquiv _ (List.nodup_dedup _))).symm

theorem faces_nodup (hN : N.ClosedOriented) : N.faces.Nodup := by
  refine (faces_pairwise_disjoint hN).imp fun {f g} h hfg => ?_
  subst hfg
  exact h List.mem_cons_self List.mem_cons_self

theorem card_faces_type (hN : N.ClosedOriented) :
    Fintype.card {f // f ∈ N.faces} = N.faces.length := by
  rw [← Fintype.card_fin N.faces.length]
  exact (Fintype.card_congr (List.Nodup.getEquiv _ (faces_nodup hN))).symm

theorem finrank_span_one_le {ι : Type*} [Fintype ι] :
    Module.finrank ℝ (Submodule.span ℝ {fun _ : ι => (1 : ℝ)}) ≤ 1 := by
  have := finrank_span_le_card (R := ℝ) ({fun _ : ι => (1 : ℝ)} : Set (ι → ℝ))
  simpa using this

theorem ker_bdMat_le (hC : N.connectedB = true) :
    LinearMap.ker N.bdMat.mulVecLin ≤ Submodule.span ℝ {fun _ => (1 : ℝ)} := by
  intro a ha
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha
  rw [Submodule.mem_span_singleton]
  by_cases hV : 0 < N.V
  · refine ⟨a ⟨0, hV⟩, funext fun x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    exact eq_of_bdMat_mulVec_eq_zero hC ha _ x
  · exact ⟨0, funext fun x => absurd x.pos hV⟩

theorem ker_incMat_transpose_le (hN : N.ClosedOriented) (hC : N.connectedB = true)
    (hL : ∀ w, N.linkCycleB w = true) :
    LinearMap.ker N.incMatᵀ.mulVecLin ≤ Submodule.span ℝ {fun _ => (1 : ℝ)} := by
  intro φ hφ
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hφ
  have hagree : ∀ f g : {f // f ∈ N.faces}, ∀ x y, (x, y) ∈ fedges f.1 → (y, x) ∈ fedges g.1 →
      φ f = φ g := by
    intro f g x y hf hg
    have hxy : (x, y) ∈ N.dedges := mem_dedges_of_mem f.2 hf
    have h0 := congrFun hφ ⟨N.edgeOf (x, y), edgeOf_mem_edges hxy⟩
    rw [Pi.zero_apply] at h0
    rcases edgeOf_eq_or (x, y) with h | h
    · rw [incMat_transpose_mulVec hN φ _ (f₁ := f) (f₂ := g)
        (by show N.edgeOf (x, y) ∈ fedges f.1; rw [h]; exact hf)
        (by show ((N.edgeOf (x, y)).2, (N.edgeOf (x, y)).1) ∈ fedges g.1; rw [h]; exact hg)] at h0
      linarith
    · rw [incMat_transpose_mulVec hN φ _ (f₁ := g) (f₂ := f)
        (by show N.edgeOf (x, y) ∈ fedges g.1; rw [h]; exact hg)
        (by show ((N.edgeOf (x, y)).2, (N.edgeOf (x, y)).1) ∈ fedges f.1; rw [h]; exact hf)] at h0
      linarith
  rw [Submodule.mem_span_singleton]
  by_cases hF : Nonempty {f // f ∈ N.faces}
  · obtain ⟨f₀⟩ := hF
    refine ⟨φ f₀, funext fun f => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    exact eq_of_dual hagree hN hC hL f₀ f
  · exact ⟨0, funext fun f => absurd ⟨f⟩ hF⟩

/-- **`H¹ = 0`.** On a closed oriented connected net with cyclic links and `V − E + F = 2`, the
closed edge functions are the coboundaries. -/
theorem ker_incMat_eq_range_bdMat (hN : N.ClosedOriented) (hC : N.connectedB = true)
    (hL : ∀ w, N.linkCycleB w = true) (hE : N.eulerB = true) :
    LinearMap.ker N.incMat.mulVecLin = LinearMap.range N.bdMat.mulVecLin := by
  have hle : LinearMap.range N.bdMat.mulVecLin ≤ LinearMap.ker N.incMat.mulVecLin := by
    rintro _ ⟨a, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    exact incMat_mulVec_bdMat hN a
  have h1 := LinearMap.finrank_range_add_finrank_ker N.bdMat.mulVecLin
  rw [Module.finrank_fin_fun] at h1
  have h2 := (Submodule.finrank_mono (ker_bdMat_le hC)).trans finrank_span_one_le
  have h3 := LinearMap.finrank_range_add_finrank_ker N.incMatᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, card_faces_type hN] at h3
  have h4 := (Submodule.finrank_mono (ker_incMat_transpose_le hN hC hL)).trans finrank_span_one_le
  have h5 : Module.finrank ℝ (LinearMap.range N.incMatᵀ.mulVecLin) =
      Module.finrank ℝ (LinearMap.range N.incMat.mulVecLin) := Matrix.rank_transpose N.incMat
  have h6 := LinearMap.finrank_range_add_finrank_ker N.incMat.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, card_edges_type] at h6
  have hE' : N.V + N.faces.length = N.edges.length + 2 := by simpa [Net.eulerB] using hE
  have h7 := Submodule.finrank_mono hle
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- **The potential.** An edge function, antisymmetric on the directed edges and summing to zero
around every face, is the difference of a vertex function. -/
theorem exists_potential (hN : N.ClosedOriented) (hC : N.connectedB = true)
    (hL : ∀ w, N.linkCycleB w = true) (hE : N.eulerB = true) (c : Fin N.V → Fin N.V → ℝ)
    (hc : ∀ x y, (x, y) ∈ N.dedges → c y x = -c x y)
    (hcyc : ∀ f ∈ N.faces, c f.1 f.2.1 + c f.2.1 f.2.2 + c f.2.2 f.1 = 0) :
    ∃ a : Fin N.V → ℝ, ∀ x y, (x, y) ∈ N.dedges → c x y = a y - a x := by
  have hmem : (fun e : {e // e ∈ N.edges} => c e.1.1 e.1.2) ∈
      LinearMap.ker N.incMat.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext f
    rw [incMat_mulVec hN c hc f, hcyc f.1 f.2, Pi.zero_apply]
  rw [ker_incMat_eq_range_bdMat hN hC hL hE] at hmem
  obtain ⟨a, ha⟩ := hmem
  rw [Matrix.mulVecLin_apply] at ha
  refine ⟨a, fun x y hxy => ?_⟩
  have h0 := congrFun ha ⟨N.edgeOf (x, y), edgeOf_mem_edges hxy⟩
  rw [bdMat_mulVec] at h0
  rcases edgeOf_eq_or (x, y) with h | h <;> simp only [h] at h0
  · exact h0.symm
  · have := hc x y hxy
    linarith

end FixedSep

end Cocycle
