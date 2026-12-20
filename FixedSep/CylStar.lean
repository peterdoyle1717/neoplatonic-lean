import FixedSep.FaceCount
import FixedSep.LongCyl

/-!
# The star of a lattice chart vertex of degree 6

B3, Lemma T (ii): G1 spec `notes/g1-specs/2026-10-30-fixedsep-thincyl.md`. At `P` interior to a lattice chart `φ` with
`deg (φ P) = 6`, the faces and the edges at `φ P` are indexed by `Fin 6`.
-/

set_option autoImplicit false

namespace FixedSep.Topo

noncomputable section

open FixedSep Net Fin.NatCast Seam LatChart LatDev LatBand LongCyl

variable {N : Net}

theorem eq_of_rotAt (hN : N.ClosedOriented) {v : Fin N.V} {f g : Fin N.V × Fin N.V × Fin N.V}
    (hf : f ∈ N.faces) (hg : g ∈ N.faces) {x y y' : Fin N.V} (h1 : N.rotAt v f = some (x, y))
    (h2 : N.rotAt v g = some (x, y')) : f = g :=
  face_eq_of_dedge hN hf hg (corners_of_rotAt hN hf h1).2.2.2.2.1 (corners_of_rotAt hN hg h2).2.2.2.2.1

/-- The six faces at `φ P`, the `j`-th spanned by `φ P`, `φ (P + ustep j)`, `φ (P + ustep (j + 1))`. -/
structure IsStar (N : Net) (φ : ℤ × ℤ → Fin N.V) (P : ℤ × ℤ)
    (F : Fin 6 → Fin N.V × Fin N.V × Fin N.V) : Prop where
  mem : ∀ j, F j ∈ N.faces
  rot : ∀ j, N.rotAt (φ P) (F j) = some (φ (P + ustep j), φ (P + ustep (j + 1)))
  all : ∀ f ∈ N.faces, IsCornerOf (φ P) f → ∃ j, f = F j
  inj : ∀ j j', φ (P + ustep j) = φ (P + ustep j') → j = j'
  ne : ∀ j, φ P ≠ φ (P + ustep j)

section Star

variable {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace} {P : ℤ × ℤ}

theorem exists_face_star (hN : N.ClosedOriented) (hφ : IsLatChart N φ 𝓡) (hP : P ∈ latInt 𝓡)
    (j : Fin 6) : ∃ f ∈ N.faces, N.rotAt (φ P) f = some (φ (P + ustep j), φ (P + ustep (j + 1))) := by
  obtain ⟨f, hf, hr⟩ := List.mem_filterMap.1 (star_arc hN hφ hP j)
  exact ⟨f, hf, hr⟩

theorem link_star (h : N.IsTriSurface) (hφ : IsLatChart N φ 𝓡) (hP : P ∈ latInt 𝓡)
    (h6 : N.deg (φ P) = 6) {x y : Fin N.V} (hxy : (x, y) ∈ N.linkArcs (φ P)) :
    ∃ j : Fin 6, x = φ (P + ustep j) ∧ y = φ (P + ustep (j + 1)) := by
  obtain ⟨k, -, hx, -⟩ := exists_lv_of_mem h.1 (h.2.1 _) hxy
  obtain ⟨k₀, -, hk⟩ := exists_lv_eq h.1 hφ hP (h.2.1 _)
  have e : N.lv (φ P) k = N.lv (φ P) (k₀ + (k + 5 * k₀)) := by
    rw [lv_eq_lv_iff h.1 (h.2.1 _), h6]
    omega
  refine ⟨((k + 5 * k₀ : ℕ) : Fin 6), ?_, ?_⟩
  · rw [← hx, e, hk]
  · rw [← linkNext_eq_of_mem h.1 hxy, ← hx, e, hk]
    exact linkNext_eq_of_mem h.1 (star_arc h.1 hφ hP _)

theorem exists_isStar (h : N.IsTriSurface) (hφ : IsLatChart N φ 𝓡) (hP : P ∈ latInt 𝓡)
    (h6 : N.deg (φ P) = 6) : ∃ F, IsStar N φ P F := by
  choose F hF hFr using exists_face_star h.1 hφ hP
  refine ⟨F, ⟨hF, hFr, fun f hf hc => ?_, fun j j' e => ?_, fun j => ?_⟩⟩
  · obtain ⟨⟨x, y⟩, hr⟩ := exists_rotAt_of_corner hc
    obtain ⟨j, rfl, rfl⟩ := link_star h hφ hP h6 (List.mem_filterMap.2 ⟨f, hf, hr⟩)
    exact ⟨j, eq_of_rotAt h.1 hf (hF j) hr (hFr j)⟩
  · obtain ⟨k₀, -, hk⟩ := exists_lv_eq h.1 hφ hP (h.2.1 _)
    have e1 := hk j
    have e2 := hk j'
    simp only [Fin.cast_val_eq_self] at e1 e2
    have h' := (lv_eq_lv_iff h.1 (h.2.1 (φ P)) (k₀ + j) (k₀ + j')).1 (by rw [e1, e2, e])
    rw [h6] at h'
    have := j.isLt
    have := j'.isLt
    exact Fin.ext (by omega)
  · exact (corners_of_rotAt h.1 (hF j) (hFr j)).1

end Star

section IsStar

variable {φ : ℤ × ℤ → Fin N.V} {P : ℤ × ℤ} {F : Fin 6 → Fin N.V × Fin N.V × Fin N.V}

theorem IsStar.corner_iff (hN : N.ClosedOriented) (hS : IsStar N φ P F) (j : Fin 6) (w : Fin N.V) :
    IsCornerOf w (F j) ↔ φ P = w ∨ φ (P + ustep j) = w ∨ φ (P + ustep (j + 1)) = w :=
  (corners_of_rotAt hN (hS.mem j) (hS.rot j)).2.2.2.1 w

theorem IsStar.face_injective (hS : IsStar N φ P F) : Function.Injective F := by
  intro j j' e
  have h := hS.rot j
  rw [e, hS.rot j'] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact (hS.inj _ _ h.1).symm

theorem IsStar.corner_center (hN : N.ClosedOriented) (hS : IsStar N φ P F) (j : Fin 6) :
    IsCornerOf (φ P) (F j) :=
  (hS.corner_iff hN j _).2 (Or.inl rfl)

theorem IsStar.corner_left (hN : N.ClosedOriented) (hS : IsStar N φ P F) (j : Fin 6) :
    IsCornerOf (φ (P + ustep j)) (F j) :=
  (hS.corner_iff hN j _).2 (Or.inr (Or.inl rfl))

theorem IsStar.corner_right (hN : N.ClosedOriented) (hS : IsStar N φ P F) (j : Fin 6) :
    IsCornerOf (φ (P + ustep (j + 1))) (F j) :=
  (hS.corner_iff hN j _).2 (Or.inr (Or.inr rfl))

/-- The faces at the edge from `φ P` to `φ (P + ustep j)` are `F (j - 1)` and `F j`. -/
theorem IsStar.eq_of_edge (hN : N.ClosedOriented) (hS : IsStar N φ P F) {j : Fin 6}
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (h0 : IsCornerOf (φ P) f)
    (h1 : IsCornerOf (φ (P + ustep j)) f) : f = F (j - 1) ∨ f = F j := by
  obtain ⟨k, rfl⟩ := hS.all f hf h0
  rcases (hS.corner_iff hN k _).1 h1 with e | e | e
  · exact absurd e (hS.ne j)
  · exact Or.inr (by rw [hS.inj _ _ e])
  · left
    rw [← hS.inj _ _ e, add_sub_cancel_right]

theorem IsStar.card_faces (hN : N.ClosedOriented) (hS : IsStar N φ P F)
    {X : Finset (Fin N.V × Fin N.V × Fin N.V)} (hX : X ⊆ N.faces.toFinset) :
    (X.filter fun f => IsCornerOf (φ P) f).card = (Finset.univ.filter fun j => F j ∈ X).card := by
  classical
  rw [← Finset.card_image_of_injective _ hS.face_injective]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hfX, hc⟩
    obtain ⟨j, rfl⟩ := hS.all f (List.mem_toFinset.1 (hX hfX)) hc
    exact ⟨j, hfX, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨hj, hS.corner_center hN j⟩

/-- The edge from `φ P` to `φ (P + ustep j)`. -/
def starEdge (N : Net) (φ : ℤ × ℤ → Fin N.V) (P : ℤ × ℤ) (j : Fin 6) : Fin N.V × Fin N.V :=
  N.edgeOf (φ P, φ (P + ustep j))

theorem IsStar.starEdge_mem (hN : N.ClosedOriented) (hS : IsStar N φ P F) (j : Fin 6) :
    starEdge N φ P j ∈ N.edges :=
  edgeOf_mem_of_corners (hS.mem j) (hS.corner_center hN j) (hS.corner_left hN j) (hS.ne j)

theorem IsStar.starEdge_inj (hS : IsStar N φ P F) : Function.Injective (starEdge N φ P) := by
  intro j j' e
  rcases eq_or_eq_swap_of_edgeOf_eq e with h | h
  · simp only [Prod.mk.injEq] at h
    exact (hS.inj _ _ h.2).symm
  · simp only [Prod.mk.injEq] at h
    exact absurd h.1 (hS.ne j)

/-- The edges at `φ P` are the six `starEdge`s. -/
theorem IsStar.edges_at (hN : N.ClosedOriented) (hS : IsStar N φ P F) (h6 : N.deg (φ P) = 6) :
    N.edges.toFinset.filter (fun e => e.1 = φ P ∨ e.2 = φ P) =
      Finset.univ.image (starEdge N φ P) := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 he
    exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 (hS.starEdge_mem hN j), at_edgeOf _ _⟩
  · rw [card_edges_at, h6, Finset.card_image_of_injective _ hS.starEdge_inj]
    simp

theorem IsStar.mem_eX (hN : N.ClosedOriented) (hS : IsStar N φ P F)
    {X : Finset (Fin N.V × Fin N.V × Fin N.V)} (hX : X ⊆ N.faces.toFinset) (j : Fin 6) :
    starEdge N φ P j ∈ eX N X ↔ F (j - 1) ∈ X ∨ F j ∈ X := by
  unfold eX starEdge
  rw [Finset.mem_filter]
  simp only [onFace_edgeOf_iff]
  constructor
  · rintro ⟨-, f, hfX, h0, h1⟩
    rcases hS.eq_of_edge hN (List.mem_toFinset.1 (hX hfX)) h0 h1 with rfl | rfl
    · exact Or.inl hfX
    · exact Or.inr hfX
  · intro h
    refine ⟨List.mem_toFinset.2 (hS.starEdge_mem hN j), ?_⟩
    rcases h with h | h
    · refine ⟨_, h, hS.corner_center hN _, ?_⟩
      have := hS.corner_right hN (j - 1)
      rwa [sub_add_cancel] at this
    · exact ⟨_, h, hS.corner_center hN _, hS.corner_left hN _⟩

theorem IsStar.card_edges (hN : N.ClosedOriented) (hS : IsStar N φ P F) (h6 : N.deg (φ P) = 6)
    {X : Finset (Fin N.V × Fin N.V × Fin N.V)} (hX : X ⊆ N.faces.toFinset) :
    ((eX N X).filter fun e => e.1 = φ P ∨ e.2 = φ P).card =
      (Finset.univ.filter fun j => F (j - 1) ∈ X ∨ F j ∈ X).card := by
  classical
  rw [← Finset.card_image_of_injective _ hS.starEdge_inj]
  congr 1
  have hsub : eX N X ⊆ N.edges.toFinset := Finset.filter_subset _ _
  ext e
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨heX, hat⟩
    have he : e ∈ N.edges.toFinset.filter (fun e => e.1 = φ P ∨ e.2 = φ P) :=
      Finset.mem_filter.2 ⟨hsub heX, hat⟩
    rw [hS.edges_at hN h6] at he
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 he
    exact ⟨j, (hS.mem_eX hN hX j).1 heX, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(hS.mem_eX hN hX j).2 hj, at_edgeOf _ _⟩

end IsStar

end

end FixedSep.Topo
