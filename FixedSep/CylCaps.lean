import FixedSep.CylLevel

/-!
# Lemma J: the two caps of a long cylinder (vertex-class form)

B3, Lemma T (ii): G1 spec `notes/g1-specs/2026-10-30-fixedsep-thincyl.md`; informal proof
`notes/b3-cylinder/lemma-T-ii.md` §6. The annulus is the closed star of the levels `[L₀ + 7M, L₁ − 7M]`; its boundary
lies on the bottom and top rows; the side of the bottom row away from the annulus carries curvature `6`, and so does the
far side of the top row.
-/

set_option autoImplicit false

namespace FixedSep.Topo

noncomputable section

open FixedSep Net Fin.NatCast Seam LatChart LatDev LatBand LongCyl Sweep

variable {N : Net}

/-- The hypotheses of Lemma J. -/
structure CylJ (N : Net) (σ : ℤ × ℤ → Fin N.V) (c : ℤ × ℤ) (L₀ L₁ : ℤ) : Prop where
  tri : N.IsTriSurface
  cyl : IsCyl N σ c L₀ L₁
  hH : c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 + 12 * cStep c ≤ L₁ - L₀
  long : 17 * cStep c ≤ L₁ - L₀

/-- The band `W`: levels `[L₀ + 6M, L₁ − 6M]`. -/
abbrev bandW (σ : ℤ × ℤ → Fin N.V) (c : ℤ × ℤ) (L₀ L₁ : ℤ) : Finset (Fin N.V) :=
  levSet σ c (L₀ + 6 * cStep c) (L₁ - 6 * cStep c)

/-- The interior levels `[L₀ + 7M, L₁ − 7M]`. -/
abbrev bandI (σ : ℤ × ℤ → Fin N.V) (c : ℤ × ℤ) (L₀ L₁ : ℤ) : Finset (Fin N.V) :=
  levSet σ c (L₀ + 7 * cStep c) (L₁ - 7 * cStep c)

/-- The bottom row: levels `[L₀ + 6M, L₀ + 7M − 1]`. -/
abbrev rowB (σ : ℤ × ℤ → Fin N.V) (c : ℤ × ℤ) (L₀ : ℤ) : Finset (Fin N.V) :=
  levSet σ c (L₀ + 6 * cStep c) (L₀ + 7 * cStep c - 1)

/-- The top row: levels `[L₁ − 7M + 1, L₁ − 6M]`. -/
abbrev rowT (σ : ℤ × ℤ → Fin N.V) (c : ℤ × ℤ) (L₁ : ℤ) : Finset (Fin N.V) :=
  levSet σ c (L₁ - 7 * cStep c + 1) (L₁ - 6 * cStep c)

/-- The annulus: the faces with a corner in `bandI`. -/
def annulus (N : Net) (σ : ℤ × ℤ → Fin N.V) (c : ℤ × ℤ) (L₀ L₁ : ℤ) :
    Finset (Fin N.V × Fin N.V × Fin N.V) := by
  classical
  exact N.faces.toFinset.filter fun f => ∃ v ∈ bandI σ c L₀ L₁, IsCornerOf v f

/-- `β₀`: the edges of `∂A` starting on the bottom row. -/
def betaB (N : Net) (σ : ℤ × ℤ → Fin N.V) (c : ℤ × ℤ) (L₀ L₁ : ℤ) : Finset (Fin N.V × Fin N.V) := by
  classical
  exact (faceBdry N (annulus N σ c L₀ L₁)).filter fun e => e.1 ∈ rowB σ c L₀

/-- The cap `S₀`: a face set bounded by `β₀` and disjoint from the annulus. -/
structure IsCap (N : Net) (σ : ℤ × ℤ → Fin N.V) (c : ℤ × ℤ) (L₀ L₁ : ℤ)
    (S : Finset (Fin N.V × Fin N.V × Fin N.V)) : Prop where
  sub : S ⊆ N.faces.toFinset
  bd : faceBdry N S = betaB N σ c L₀ L₁
  disj : ∀ f ∈ annulus N σ c L₀ L₁, f ∉ S

/-- The other cap `S₁`: the faces in neither `S₀` nor the annulus. -/
def capT (N : Net) (σ : ℤ × ℤ → Fin N.V) (c : ℤ × ℤ) (L₀ L₁ : ℤ)
    (S : Finset (Fin N.V × Fin N.V × Fin N.V)) : Finset (Fin N.V × Fin N.V × Fin N.V) :=
  N.faces.toFinset \ (S ∪ annulus N σ c L₀ L₁)

/-- The vertices off `W` with a face in `S`. -/
def cls (N : Net) (σ : ℤ × ℤ → Fin N.V) (c : ℤ × ℤ) (L₀ L₁ : ℤ)
    (S : Finset (Fin N.V × Fin N.V × Fin N.V)) : Finset (Fin N.V) := by
  classical
  exact Finset.univ.filter fun v => v ∉ bandW σ c L₀ L₁ ∧ ∃ f ∈ S, IsCornerOf v f

/-- The faces at a vertex of `I` have all their corners in `I` or in `W`. -/
def IsSep (N : Net) (I W : Finset (Fin N.V)) : Prop :=
  ∀ u ∈ I, ∀ g ∈ N.faces, IsCornerOf u g → ∀ v, IsCornerOf v g → v ∈ I ∨ v ∈ W

/-- `κ(I) := Σ_{v ∈ I} (6 − deg v)`. -/
def kappa (N : Net) (I : Finset (Fin N.V)) : ℤ := ∑ v ∈ I, (6 - (N.deg v : ℤ))

theorem IsSep.star_step {I W : Finset (Fin N.V)} (hI : IsSep N I W) (hN : N.ClosedOriented)
    {φ : ℤ × ℤ → Fin N.V} {P : ℤ × ℤ} {F : Fin 6 → Fin N.V × Fin N.V × Fin N.V}
    (hS : IsStar N φ P F) (j : Fin 6) :
    (φ P ∈ I → φ (P + ustep j) ∉ W → φ (P + ustep j) ∈ I) ∧
      (φ (P + ustep j) ∈ I → φ P ∉ W → φ P ∈ I) :=
  ⟨fun h1 h2 =>
    (hI _ h1 _ (hS.mem j) (hS.corner_center hN j) _ (hS.corner_left hN j)).resolve_right h2,
    fun h1 h2 =>
    (hI _ h1 _ (hS.mem j) (hS.corner_left hN j) _ (hS.corner_center hN j)).resolve_right h2⟩

/-- `∂` of the complement. -/
theorem bdry_compl (hN : N.ClosedOriented) {X : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hX : X ⊆ N.faces.toFinset) : faceBdry N (N.faces.toFinset \ X) = faceBdry N X := by
  ext e
  constructor <;> intro he
  · have he' : e ∈ N.edges := List.mem_toFinset.1 (bdry_subset _ he)
    obtain ⟨f, g, hf, hg, hfg, h1f, h2f, h1g, h2g⟩ := exists_two_faces hN he'
    rw [mem_bdry_iff hN Finset.sdiff_subset he' hf hg hfg h1f h2f h1g h2g] at he
    rw [mem_bdry_iff hN hX he' hf hg hfg h1f h2f h1g h2g]
    simp only [Finset.mem_sdiff, List.mem_toFinset, hf, hg, true_and] at he
    tauto
  · have he' : e ∈ N.edges := List.mem_toFinset.1 (bdry_subset _ he)
    obtain ⟨f, g, hf, hg, hfg, h1f, h2f, h1g, h2g⟩ := exists_two_faces hN he'
    rw [mem_bdry_iff hN hX he' hf hg hfg h1f h2f h1g h2g] at he
    rw [mem_bdry_iff hN Finset.sdiff_subset he' hf hg hfg h1f h2f h1g h2g]
    simp only [Finset.mem_sdiff, List.mem_toFinset, hf, hg, true_and]
    tauto

section
variable {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ}

theorem mem_annulus {f : Fin N.V × Fin N.V × Fin N.V} :
    f ∈ annulus N σ c L₀ L₁ ↔ f ∈ N.faces ∧ ∃ v ∈ bandI σ c L₀ L₁, IsCornerOf v f := by
  unfold annulus
  simp

theorem annulus_subset : annulus N σ c L₀ L₁ ⊆ N.faces.toFinset := by
  intro f hf
  exact List.mem_toFinset.2 (mem_annulus.1 hf).1

theorem mem_betaB {e : Fin N.V × Fin N.V} :
    e ∈ betaB N σ c L₀ L₁ ↔ e ∈ faceBdry N (annulus N σ c L₀ L₁) ∧ e.1 ∈ rowB σ c L₀ := by
  unfold betaB
  simp

theorem mem_capT {S : Finset (Fin N.V × Fin N.V × Fin N.V)} {f : Fin N.V × Fin N.V × Fin N.V} :
    f ∈ capT N σ c L₀ L₁ S ↔ f ∈ N.faces ∧ f ∉ S ∧ f ∉ annulus N σ c L₀ L₁ := by
  unfold capT
  simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, not_or]

theorem mem_cls {S : Finset (Fin N.V × Fin N.V × Fin N.V)} {v : Fin N.V} :
    v ∈ cls N σ c L₀ L₁ S ↔ v ∉ bandW σ c L₀ L₁ ∧ ∃ f ∈ S, IsCornerOf v f := by
  unfold cls
  simp

theorem lev_mono {x y x' y' : ℤ} (hx : x' ≤ x) (hy : y ≤ y') : levSet σ c x y ⊆ levSet σ c x' y' := by
  intro v hv
  obtain ⟨R, h1, h2, rfl⟩ := mem_lev.1 hv
  exact mem_lev_self (by linarith) (by linarith)

end

namespace CylJ

variable {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ}

theorem M_pos (hJ : CylJ N σ c L₀ L₁) : 0 < cStep c := cStep_pos hJ.cyl.ne

theorem exists_star (hJ : CylJ N σ c L₀ L₁) {R : ℤ × ℤ} (hR : cylIn c L₀ L₁ 1 R) : ∃ F, IsStar N σ R F :=
  exists_isStar hJ.tri hJ.cyl.chart (mem_latInt_cylFaces hR) (hJ.cyl.deg_in hR)

theorem mem_levSet_deep_iff (hJ : CylJ N σ c L₀ L₁) {x y : ℤ} (hx : L₀ + 2 * cStep c ≤ x)
    (hy : y ≤ L₁ - 2 * cStep c) {Q : ℤ × ℤ} (hQ1 : L₀ + 2 * cStep c ≤ cH c Q)
    (hQ2 : cH c Q ≤ L₁ - 2 * cStep c) : σ Q ∈ levSet σ c x y ↔ x ≤ cH c Q ∧ cH c Q ≤ y :=
  mem_lev_iff hJ.tri hJ.cyl hJ.hH hx hy ⟨hQ1, hQ2⟩

theorem lev_disj (hJ : CylJ N σ c L₀ L₁) {x y x' y' : ℤ} (hx : L₀ + 2 * cStep c ≤ x)
    (hy' : y' ≤ L₁ - 2 * cStep c) (hyx : y < x') {v : Fin N.V} (h1 : v ∈ levSet σ c x y)
    (h2 : v ∈ levSet σ c x' y') : False := by
  obtain ⟨R, a1, a2, rfl⟩ := mem_lev.1 h1
  obtain ⟨R', b1, b2, e⟩ := mem_lev.1 h2
  have := (cyl_sub_eq hJ.tri hJ.cyl hJ.hH (R := R') (R' := R) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ e).1
  linarith

theorem deg_W (hJ : CylJ N σ c L₀ L₁) {v : Fin N.V} (hv : v ∈ bandW σ c L₀ L₁) : N.deg v = 6 := by
  obtain ⟨R, h1, h2, rfl⟩ := mem_lev.1 hv
  have hM := hJ.M_pos
  exact hJ.cyl.deg_in ⟨by linarith, by linarith⟩

theorem rowB_W (hJ : CylJ N σ c L₀ L₁) : rowB σ c L₀ ⊆ bandW σ c L₀ L₁ :=
  lev_mono le_rfl (by linarith [hJ.long, hJ.M_pos])

theorem rowT_W (hJ : CylJ N σ c L₀ L₁) : rowT σ c L₁ ⊆ bandW σ c L₀ L₁ :=
  lev_mono (by linarith [hJ.long, hJ.M_pos]) le_rfl

theorem bandI_W (hJ : CylJ N σ c L₀ L₁) : bandI σ c L₀ L₁ ⊆ bandW σ c L₀ L₁ :=
  lev_mono (by linarith [hJ.M_pos]) (by linarith [hJ.M_pos])

theorem B_not_T (hJ : CylJ N σ c L₀ L₁) {v : Fin N.V} (h1 : v ∈ rowB σ c L₀) (h2 : v ∈ rowT σ c L₁) :
    False :=
  hJ.lev_disj (by linarith [hJ.M_pos]) (by linarith [hJ.M_pos]) (by linarith [hJ.long, hJ.M_pos]) h1 h2

theorem B_not_I (hJ : CylJ N σ c L₀ L₁) {v : Fin N.V} (h1 : v ∈ rowB σ c L₀)
    (h2 : v ∈ bandI σ c L₀ L₁) : False :=
  hJ.lev_disj (by linarith [hJ.M_pos]) (by linarith [hJ.M_pos]) (by linarith) h1 h2

theorem I_not_T (hJ : CylJ N σ c L₀ L₁) {v : Fin N.V} (h1 : v ∈ bandI σ c L₀ L₁)
    (h2 : v ∈ rowT σ c L₁) : False :=
  hJ.lev_disj (by linarith [hJ.M_pos]) (by linarith [hJ.M_pos]) (by linarith) h1 h2

theorem W_split (_hJ : CylJ N σ c L₀ L₁) {v : Fin N.V} (hv : v ∈ bandW σ c L₀ L₁) :
    v ∈ rowB σ c L₀ ∨ v ∈ bandI σ c L₀ L₁ ∨ v ∈ rowT σ c L₁ := by
  obtain ⟨R, h1, h2, rfl⟩ := mem_lev.1 hv
  by_cases a : cH c R ≤ L₀ + 7 * cStep c - 1
  · exact Or.inl (mem_lev_self h1 a)
  · by_cases b : cH c R ≤ L₁ - 7 * cStep c
    · exact Or.inr (Or.inl (mem_lev_self (by omega) b))
    · exact Or.inr (Or.inr (mem_lev_self (by omega) h2))

/-- The corners of an annulus face lie in `W`. -/
theorem corner_W (hJ : CylJ N σ c L₀ L₁) {f : Fin N.V × Fin N.V × Fin N.V} {w : Fin N.V}
    (hf : f ∈ annulus N σ c L₀ L₁) (hw : IsCornerOf w f) : w ∈ bandW σ c L₀ L₁ := by
  obtain ⟨hf', v, hv, hvf⟩ := mem_annulus.1 hf
  obtain ⟨R, h1, h2, rfl⟩ := mem_lev.1 hv
  have hM := hJ.M_pos
  obtain ⟨F, hF⟩ := hJ.exists_star (R := R) ⟨by linarith, by linarith⟩
  obtain ⟨j, rfl⟩ := hF.all f hf' hvf
  rcases (hF.corner_iff hJ.tri.1 j w).1 hw with rfl | rfl | rfl
  · exact mem_lev_self (by linarith) (by linarith)
  · have := abs_le.1 (abs_cH_ustep_le c j)
    exact mem_lev_self (by rw [cH_add]; linarith) (by rw [cH_add]; linarith)
  · have := abs_le.1 (abs_cH_ustep_le c (j + 1))
    exact mem_lev_self (by rw [cH_add]; linarith) (by rw [cH_add]; linarith)

/-- (P1) An edge of `∂A` has both ends in the bottom row or both in the top row. -/
theorem bdry_ends (hJ : CylJ N σ c L₀ L₁) {e : Fin N.V × Fin N.V}
    (he : e ∈ faceBdry N (annulus N σ c L₀ L₁)) :
    (e.1 ∈ rowB σ c L₀ ∧ e.2 ∈ rowB σ c L₀) ∨ (e.1 ∈ rowT σ c L₁ ∧ e.2 ∈ rowT σ c L₁) := by
  have hN := hJ.tri.1
  have hM := hJ.M_pos
  have hL := hJ.long
  have he' : e ∈ N.edges := List.mem_toFinset.1 (bdry_subset _ he)
  have hne : e.1 ≠ e.2 := (lt_of_mem_edges hN he').ne
  obtain ⟨f, g, hf, hg, hfg, h1f, h2f, h1g, h2g⟩ := exists_two_faces hN he'
  rw [mem_bdry_iff hN annulus_subset he' hf hg hfg h1f h2f h1g h2g] at he
  have key : ∀ {f g : Fin N.V × Fin N.V × Fin N.V}, f ∈ N.faces → g ∈ N.faces → IsCornerOf e.1 f →
      IsCornerOf e.2 f → IsCornerOf e.1 g → IsCornerOf e.2 g → f ∈ annulus N σ c L₀ L₁ →
      g ∉ annulus N σ c L₀ L₁ →
      (e.1 ∈ rowB σ c L₀ ∧ e.2 ∈ rowB σ c L₀) ∨ (e.1 ∈ rowT σ c L₁ ∧ e.2 ∈ rowT σ c L₁) := by
    intro f g hf hg h1f h2f h1g h2g hfA hgA
    have hnot : ∀ w, IsCornerOf w g → w ∉ bandI σ c L₀ L₁ := fun w hw hwI =>
      hgA (mem_annulus.2 ⟨hg, w, hwI, hw⟩)
    obtain ⟨-, v, hv, hvf⟩ := mem_annulus.1 hfA
    obtain ⟨R, r1, r2, rfl⟩ := mem_lev.1 hv
    obtain ⟨F, hF⟩ := hJ.exists_star (R := R) ⟨by linarith, by linarith⟩
    obtain ⟨j, rfl⟩ := hF.all f hf hvf
    have tX := abs_le.1 (abs_cH_ustep_le c j)
    have tY := abs_le.1 (abs_cH_ustep_le c (j + 1))
    have tXY := abs_le.1 (abs_cH_ustep_le c (j + 1 + 1))
    have eX : cH c (R + ustep j) = cH c R + cH c (ustep j) := cH_add _ _ _
    have eY : cH c (R + ustep (j + 1)) = cH c R + cH c (ustep (j + 1)) := cH_add _ _ _
    have eXY : cH c (ustep (j + 1)) = cH c (ustep j) + cH c (ustep (j + 1 + 1)) := by
      rw [← cH_add, ustep_add_two]
    have c1 := (hF.corner_iff hN j e.1).1 h1f
    have c2 := (hF.corner_iff hN j e.2).1 h2f
    have hR1 : σ R ≠ e.1 := fun h => hnot _ h1g (h ▸ hv)
    have hR2 : σ R ≠ e.2 := fun h => hnot _ h2g (h ▸ hv)
    have hXY : (σ (R + ustep j) = e.1 ∧ σ (R + ustep (j + 1)) = e.2) ∨
        (σ (R + ustep j) = e.2 ∧ σ (R + ustep (j + 1)) = e.1) := by
      rcases c1 with h | h | h
      · exact absurd h hR1
      · rcases c2 with h' | h' | h'
        · exact absurd h' hR2
        · exact absurd (h.symm.trans h') hne
        · exact Or.inl ⟨h, h'⟩
      · rcases c2 with h' | h' | h'
        · exact absurd h' hR2
        · exact Or.inr ⟨h', h⟩
        · exact absurd (h.symm.trans h') hne
    have hXn : σ (R + ustep j) ∉ bandI σ c L₀ L₁ := by
      rcases hXY with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact hnot _ h1g
      · exact hnot _ h2g
    have hYn : σ (R + ustep (j + 1)) ∉ bandI σ c L₀ L₁ := by
      rcases hXY with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
      · exact hnot _ h2g
      · exact hnot _ h1g
    rw [hJ.mem_levSet_deep_iff (by linarith) (by linarith) (by linarith) (by linarith)] at hXn hYn
    by_cases hlow : cH c (R + ustep j) < L₀ + 7 * cStep c
    · have hYlow : cH c (R + ustep (j + 1)) < L₀ + 7 * cStep c := by
        by_contra hc
        rw [not_lt] at hc
        exact hYn ⟨hc, by linarith⟩
      have hXB : σ (R + ustep j) ∈ rowB σ c L₀ := mem_lev_self (by linarith) (by linarith)
      have hYB : σ (R + ustep (j + 1)) ∈ rowB σ c L₀ := mem_lev_self (by linarith) (by linarith)
      left
      rcases hXY with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [← h, ← h']
        exact ⟨hXB, hYB⟩
      · rw [← h, ← h']
        exact ⟨hYB, hXB⟩
    · have hXhigh : L₁ - 7 * cStep c < cH c (R + ustep j) := by
        by_contra hc
        rw [not_lt] at hc
        exact hXn ⟨by linarith, hc⟩
      have hYhigh : L₁ - 7 * cStep c < cH c (R + ustep (j + 1)) := by
        by_contra hc
        rw [not_lt] at hc
        exact hYn ⟨by linarith, hc⟩
      have hXT : σ (R + ustep j) ∈ rowT σ c L₁ := mem_lev_self (by linarith) (by linarith)
      have hYT : σ (R + ustep (j + 1)) ∈ rowT σ c L₁ := mem_lev_self (by linarith) (by linarith)
      right
      rcases hXY with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [← h, ← h']
        exact ⟨hXT, hYT⟩
      · rw [← h, ← h']
        exact ⟨hYT, hXT⟩
  by_cases hfA : f ∈ annulus N σ c L₀ L₁
  · exact key hf hg h1f h2f h1g h2g hfA (fun hgA => he ⟨fun _ => hgA, fun _ => hfA⟩)
  · have hgA : g ∈ annulus N σ c L₀ L₁ := by
      by_contra hgA
      exact he ⟨fun h => absurd h hfA, fun h => absurd h hgA⟩
    exact key hg hf h1g h2g h1f h2f hgA hfA

theorem betaB_ends (hJ : CylJ N σ c L₀ L₁) {e : Fin N.V × Fin N.V} (he : e ∈ betaB N σ c L₀ L₁) :
    e.1 ∈ rowB σ c L₀ ∧ e.2 ∈ rowB σ c L₀ := by
  obtain ⟨he, h1⟩ := mem_betaB.1 he
  rcases hJ.bdry_ends he with h | h
  · exact h
  · exact (hJ.B_not_T h1 h.1).elim

theorem betaB_even (hJ : CylJ N σ c L₀ L₁) (v : Fin N.V) :
    Even ((betaB N σ c L₀ L₁).filter fun e => e.1 = v ∨ e.2 = v).card := by
  classical
  by_cases hv : v ∈ rowB σ c L₀
  · have e : (betaB N σ c L₀ L₁).filter (fun e => e.1 = v ∨ e.2 = v) =
        (faceBdry N (annulus N σ c L₀ L₁)).filter (fun e => e.1 = v ∨ e.2 = v) := by
      ext e
      simp only [Finset.mem_filter, mem_betaB]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, h2⟩
        rcases hJ.bdry_ends h1 with h | h
        · exact h.1
        · exfalso
          rcases h2 with rfl | rfl
          · exact hJ.B_not_T hv h.1
          · exact hJ.B_not_T hv h.2
    rw [e]
    exact bdry_even hJ.tri.1 annulus_subset v
  · have e : (betaB N σ c L₀ L₁).filter (fun e => e.1 = v ∨ e.2 = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he hev
      have h := hJ.betaB_ends he
      rcases hev with rfl | rfl
      · exact hv h.1
      · exact hv h.2
    rw [e]
    simp

/-- At a vertex of `bandI` the faces lie on one side of any face set bounded by `β₀`. -/
theorem side_const_I (hJ : CylJ N σ c L₀ L₁) {X : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hX : X ⊆ N.faces.toFinset) (hXb : faceBdry N X = betaB N σ c L₀ L₁) {v : Fin N.V}
    (hv : v ∈ bandI σ c L₀ L₁) {f g : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (hg : g ∈ N.faces) (hvf : IsCornerOf v f) (hvg : IsCornerOf v g) : f ∈ X ↔ g ∈ X := by
  refine mem_iff_of_not_bdry_at hJ.tri.1 (hJ.tri.2.1 v) hX (fun e he hev => ?_) hf hg hvf hvg
  rw [hXb] at he
  have h := hJ.betaB_ends he
  rcases hev with rfl | rfl
  · exact hJ.B_not_I h.1 hv
  · exact hJ.B_not_I h.2 hv

/-- (P3) The annulus lies on one side of `β₀`: it is connected through `bandI` (zigzags). -/
theorem annulus_side (hJ : CylJ N σ c L₀ L₁) {X : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hX : X ⊆ N.faces.toFinset) (hXb : faceBdry N X = betaB N σ c L₀ L₁) :
    ∃ f₀ ∈ annulus N σ c L₀ L₁, ∀ f ∈ annulus N σ c L₀ L₁, (f ∈ X ↔ f₀ ∈ X) := by
  have hN := hJ.tri.1
  have hM := hJ.M_pos
  have hL := hJ.long
  obtain ⟨w₀, hw₀, -⟩ := hJ.cyl.bot
  obtain ⟨i, hi⟩ := exists_ustep_cH_eq c
  set R₀ : ℤ × ℤ := w₀ + (7 : ℤ) • ustep i with hR₀
  have hlev : cH c R₀ = L₀ + 7 * cStep c := by rw [hR₀, cH_add, cH_zsmul, hw₀, hi]
  obtain ⟨F₀, hF₀⟩ := hJ.exists_star (R := R₀) ⟨by linarith, by linarith⟩
  have hR₀I : σ R₀ ∈ bandI σ c L₀ L₁ := mem_lev_self (by linarith) (by linarith)
  have hf₀A : F₀ 0 ∈ annulus N σ c L₀ L₁ :=
    mem_annulus.2 ⟨hF₀.mem 0, _, hR₀I, hF₀.corner_center hN 0⟩
  refine ⟨F₀ 0, hf₀A, ?_⟩
  let Q : ℤ × ℤ → Prop := fun R => ∀ f ∈ N.faces, IsCornerOf (σ R) f → (f ∈ X ↔ F₀ 0 ∈ X)
  have hall : ∀ R, L₀ + 7 * cStep c ≤ cH c R → cH c R ≤ L₁ - 7 * cStep c → Q R := by
    intro R h1 h2
    refine band_all (lo := L₀ + 7 * cStep c) (hi := L₁ - 7 * cStep c) (by linarith) Q ?_
      ⟨hlev.ge, by linarith⟩ ⟨h1, h2⟩ ?_
    · intro P j p1 p2 p3 p4 hQP f hf hc
      obtain ⟨F, hF⟩ := hJ.exists_star (R := P) ⟨by linarith, by linarith⟩
      have hj := hQP (F j) (hF.mem j) (hF.corner_center hN j)
      rw [← hj]
      exact hJ.side_const_I hX hXb (mem_lev_self p3 p4) hf (hF.mem j) hc (hF.corner_left hN j)
    · intro f hf hc
      exact hJ.side_const_I hX hXb hR₀I hf (hF₀.mem 0) hc (hF₀.corner_center hN 0)
  intro f hf
  obtain ⟨hf', v, hv, hvf⟩ := mem_annulus.1 hf
  obtain ⟨R, h1, h2, rfl⟩ := mem_lev.1 hv
  exact hall R h1 h2 f hf' hvf

/-- Lemma Z gives the cap `S₀`. -/
theorem exists_cap (hJ : CylJ N σ c L₀ L₁) (hC : N.connectedB = true) (hE : N.eulerB = true) :
    ∃ S, IsCap N σ c L₀ L₁ S := by
  have hN := hJ.tri.1
  have hsub : betaB N σ c L₀ L₁ ⊆ N.edges.toFinset := fun e he =>
    bdry_subset _ (mem_betaB.1 he).1
  obtain ⟨X, hX, hXb⟩ := exists_bdry_eq hN hJ.tri.2.1 hC hE hsub hJ.betaB_even
  obtain ⟨f₀, -, hside⟩ := hJ.annulus_side hX hXb
  by_cases h0 : f₀ ∈ X
  · refine ⟨N.faces.toFinset \ X, ⟨Finset.sdiff_subset, by rw [bdry_compl hN hX, hXb], ?_⟩⟩
    intro f hf hfS
    exact (Finset.mem_sdiff.1 hfS).2 ((hside f hf).2 h0)
  · exact ⟨X, ⟨hX, hXb, fun f hf hfX => h0 ((hside f hf).1 hfX)⟩⟩

/-- (Q0) Off the bottom row, `S₀` is all or nothing around a vertex. -/
theorem const0 (hJ : CylJ N σ c L₀ L₁) {S : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hS : IsCap N σ c L₀ L₁ S) {v : Fin N.V} (hv : v ∉ rowB σ c L₀)
    {f g : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hg : g ∈ N.faces) (hvf : IsCornerOf v f)
    (hvg : IsCornerOf v g) : f ∈ S ↔ g ∈ S := by
  refine mem_iff_of_not_bdry_at hJ.tri.1 (hJ.tri.2.1 v) hS.sub (fun e he hev => ?_) hf hg hvf hvg
  rw [hS.bd] at he
  have h := hJ.betaB_ends he
  rcases hev with rfl | rfl
  · exact hv h.1
  · exact hv h.2

/-- (Q1) Off the top row, `S₁` is all or nothing around a vertex. -/
theorem const1 (hJ : CylJ N σ c L₀ L₁) {S : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hS : IsCap N σ c L₀ L₁ S) {v : Fin N.V} (hv : v ∉ rowT σ c L₁)
    {f g : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hg : g ∈ N.faces) (hvf : IsCornerOf v f)
    (hvg : IsCornerOf v g) : f ∈ capT N σ c L₀ L₁ S ↔ g ∈ capT N σ c L₀ L₁ S := by
  have hN := hJ.tri.1
  refine iff_at_of_local hN (hJ.tri.2.1 v) (· ∈ capT N σ c L₀ L₁ S) ?_ hf hg hvf hvg
  intro k k' hk hk' hkk' b hvb hvk hbk hvk' hbk'
  have he := edgeOf_mem_of_corners hk hvk hbk hvb
  have c1 := (onFace_edgeOf_iff v b k).2 ⟨hvk, hbk⟩
  have c2 := (onFace_edgeOf_iff v b k').2 ⟨hvk', hbk'⟩
  have hA := mem_bdry_iff (X := annulus N σ c L₀ L₁) hN annulus_subset he hk hk' hkk' c1.1 c1.2 c2.1 c2.2
  have hSb := mem_bdry_iff hN hS.sub he hk hk' hkk' c1.1 c1.2 c2.1 c2.2
  simp only [mem_capT, hk, hk', true_and]
  by_cases heA : N.edgeOf (v, b) ∈ faceBdry N (annulus N σ c L₀ L₁)
  · have hB : N.edgeOf (v, b) ∈ betaB N σ c L₀ L₁ := by
      refine mem_betaB.2 ⟨heA, ?_⟩
      rcases hJ.bdry_ends heA with h | h
      · exact h.1
      · exfalso
        rcases at_edgeOf v b with e | e
        · rw [e] at h
          exact hv h.1
        · rw [e] at h
          exact hv h.2
    rw [← hS.bd] at hB
    have n1 := hA.1 heA
    have n2 := hSb.1 hB
    constructor
    · rintro ⟨a1, a2⟩
      have b1 : k' ∈ annulus N σ c L₀ L₁ := by
        by_contra h
        exact n1 ⟨fun h' => (a2 h').elim, fun h' => (h h').elim⟩
      have b2 : k' ∈ S := by
        by_contra h
        exact n2 ⟨fun h' => (a1 h').elim, fun h' => (h h').elim⟩
      exact (hS.disj k' b1 b2).elim
    · rintro ⟨a1, a2⟩
      have b1 : k ∈ annulus N σ c L₀ L₁ := by
        by_contra h
        exact n1 ⟨fun h' => (h h').elim, fun h' => (a2 h').elim⟩
      have b2 : k ∈ S := by
        by_contra h
        exact n2 ⟨fun h' => (h h').elim, fun h' => (a1 h').elim⟩
      exact (hS.disj k b1 b2).elim
  · have e1 : k ∈ annulus N σ c L₀ L₁ ↔ k' ∈ annulus N σ c L₀ L₁ := by
      by_contra h
      exact heA (hA.2 h)
    have e2 : k ∈ S ↔ k' ∈ S := by
      by_contra h
      have hb := hSb.2 h
      rw [hS.bd] at hb
      exact heA (mem_betaB.1 hb).1
    rw [e1, e2]

/-- A vertex of the bottom row meets the annulus. -/
theorem rowB_annulus (hJ : CylJ N σ c L₀ L₁) {v : Fin N.V} (hv : v ∈ rowB σ c L₀) :
    ∃ g ∈ N.faces, IsCornerOf v g ∧ g ∈ annulus N σ c L₀ L₁ := by
  have hN := hJ.tri.1
  have hM := hJ.M_pos
  have hL := hJ.long
  obtain ⟨R, h1, h2, rfl⟩ := mem_lev.1 hv
  obtain ⟨i, hi⟩ := exists_ustep_cH_eq c
  obtain ⟨F, hF⟩ := hJ.exists_star (R := R) ⟨by linarith, by linarith⟩
  refine ⟨F i, hF.mem i, hF.corner_center hN i, mem_annulus.2 ⟨hF.mem i, _, ?_, hF.corner_left hN i⟩⟩
  exact mem_lev_self (by rw [cH_add]; linarith) (by rw [cH_add]; linarith)

/-- A vertex of the top row meets the annulus. -/
theorem rowT_annulus (hJ : CylJ N σ c L₀ L₁) {v : Fin N.V} (hv : v ∈ rowT σ c L₁) :
    ∃ g ∈ N.faces, IsCornerOf v g ∧ g ∈ annulus N σ c L₀ L₁ := by
  have hN := hJ.tri.1
  have hM := hJ.M_pos
  have hL := hJ.long
  obtain ⟨R, h1, h2, rfl⟩ := mem_lev.1 hv
  obtain ⟨i, hi⟩ := exists_ustep_cH_eq c
  have hi3 : cH c (ustep (i + 3)) = -cStep c := by rw [ustep_add_three, cH_neg_right, hi]
  obtain ⟨F, hF⟩ := hJ.exists_star (R := R) ⟨by linarith, by linarith⟩
  refine ⟨F (i + 3), hF.mem _, hF.corner_center hN _,
    mem_annulus.2 ⟨hF.mem _, _, ?_, hF.corner_left hN _⟩⟩
  exact mem_lev_self (by rw [cH_add]; linarith) (by rw [cH_add]; linarith)

/-- (P-c) No face of `S₁` at the bottom row. -/
theorem rowB_not_capT (hJ : CylJ N σ c L₀ L₁) {S : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hS : IsCap N σ c L₀ L₁ S) {v : Fin N.V} (hv : v ∈ rowB σ c L₀)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hvf : IsCornerOf v f) :
    f ∉ capT N σ c L₀ L₁ S := by
  obtain ⟨g, hg, hvg, hgA⟩ := hJ.rowB_annulus hv
  rw [hJ.const1 hS (fun h => hJ.B_not_T hv h) hf hg hvf hvg, mem_capT]
  exact fun h => h.2.2 hgA

/-- No face of `S₀` at the top row. -/
theorem rowT_not_cap (hJ : CylJ N σ c L₀ L₁) {S : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hS : IsCap N σ c L₀ L₁ S) {v : Fin N.V} (hv : v ∈ rowT σ c L₁)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hvf : IsCornerOf v f) : f ∉ S := by
  obtain ⟨g, hg, hvg, hgA⟩ := hJ.rowT_annulus hv
  rw [hJ.const0 hS (fun h => hJ.B_not_T h hv) hf hg hvf hvg]
  exact hS.disj g hgA

/-- At a vertex of `cls S₀` every face is in `S₀`. -/
theorem cls0_all (hJ : CylJ N σ c L₀ L₁) {S : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hS : IsCap N σ c L₀ L₁ S) {v : Fin N.V} (hv : v ∈ cls N σ c L₀ L₁ S)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hvf : IsCornerOf v f) : f ∈ S := by
  obtain ⟨hvW, g, hgS, hvg⟩ := mem_cls.1 hv
  have hg : g ∈ N.faces := List.mem_toFinset.1 (hS.sub hgS)
  exact (hJ.const0 hS (fun h => hvW (hJ.rowB_W h)) hf hg hvf hvg).2 hgS

/-- At a vertex of `cls S₁` every face is in `S₁`. -/
theorem cls1_all (hJ : CylJ N σ c L₀ L₁) {S : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hS : IsCap N σ c L₀ L₁ S) {v : Fin N.V} (hv : v ∈ cls N σ c L₀ L₁ (capT N σ c L₀ L₁ S))
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hvf : IsCornerOf v f) :
    f ∈ capT N σ c L₀ L₁ S := by
  obtain ⟨hvW, g, hgS, hvg⟩ := mem_cls.1 hv
  have hg : g ∈ N.faces := (mem_capT.1 hgS).1
  exact (hJ.const1 hS (fun h => hvW (hJ.rowT_W h)) hf hg hvf hvg).2 hgS

/-- Every vertex is in `W`, `cls S₀` or `cls S₁`. -/
theorem cover_cls (hJ : CylJ N σ c L₀ L₁) {S : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (_hS : IsCap N σ c L₀ L₁ S) (v : Fin N.V) :
    v ∈ bandW σ c L₀ L₁ ∨ v ∈ cls N σ c L₀ L₁ S ∨ v ∈ cls N σ c L₀ L₁ (capT N σ c L₀ L₁ S) := by
  classical
  by_cases hvW : v ∈ bandW σ c L₀ L₁
  · exact Or.inl hvW
  have hpos : 0 < (N.faces.toFinset.filter fun f => IsCornerOf v f).card := by
    rw [card_faces_at hJ.tri.1]
    linarith [hJ.tri.2.2 v]
  obtain ⟨f, hf⟩ := Finset.card_pos.1 hpos
  obtain ⟨hf, hvf⟩ := Finset.mem_filter.1 hf
  have hf' : f ∈ N.faces := List.mem_toFinset.1 hf
  have hfA : f ∉ annulus N σ c L₀ L₁ := fun h => hvW (hJ.corner_W h hvf)
  by_cases hfS : f ∈ S
  · exact Or.inr (Or.inl (mem_cls.2 ⟨hvW, f, hfS, hvf⟩))
  · exact Or.inr (Or.inr (mem_cls.2 ⟨hvW, f, mem_capT.2 ⟨hf', hfS, hfA⟩, hvf⟩))

theorem cls_disj (hJ : CylJ N σ c L₀ L₁) {S : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hS : IsCap N σ c L₀ L₁ S) :
    Disjoint (cls N σ c L₀ L₁ S) (cls N σ c L₀ L₁ (capT N σ c L₀ L₁ S)) := by
  rw [Finset.disjoint_left]
  intro v h0 h1
  obtain ⟨-, g, hgS, hvg⟩ := mem_cls.1 h1
  have hg := mem_capT.1 hgS
  exact hg.2.1 (hJ.cls0_all hS h0 hg.1 hvg)

/-- Separation: a face at a vertex of `cls S₀` has its corners in `cls S₀` or in `W`. -/
theorem sep0 (hJ : CylJ N σ c L₀ L₁) {S : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hS : IsCap N σ c L₀ L₁ S) {u : Fin N.V} (hu : u ∈ cls N σ c L₀ L₁ S)
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) (hug : IsCornerOf u g) {v : Fin N.V}
    (hvg : IsCornerOf v g) : v ∈ cls N σ c L₀ L₁ S ∨ v ∈ bandW σ c L₀ L₁ := by
  by_cases hvW : v ∈ bandW σ c L₀ L₁
  · exact Or.inr hvW
  · exact Or.inl (mem_cls.2 ⟨hvW, g, hJ.cls0_all hS hu hg hug, hvg⟩)

theorem sep1 (hJ : CylJ N σ c L₀ L₁) {S : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hS : IsCap N σ c L₀ L₁ S) {u : Fin N.V} (hu : u ∈ cls N σ c L₀ L₁ (capT N σ c L₀ L₁ S))
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) (hug : IsCornerOf u g) {v : Fin N.V}
    (hvg : IsCornerOf v g) :
    v ∈ cls N σ c L₀ L₁ (capT N σ c L₀ L₁ S) ∨ v ∈ bandW σ c L₀ L₁ := by
  by_cases hvW : v ∈ bandW σ c L₀ L₁
  · exact Or.inr hvW
  · exact Or.inl (mem_cls.2 ⟨hvW, g, hJ.cls1_all hS hu hg hug, hvg⟩)

theorem isSep0 (hJ : CylJ N σ c L₀ L₁) {S : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hS : IsCap N σ c L₀ L₁ S) : IsSep N (cls N σ c L₀ L₁ S) (bandW σ c L₀ L₁) :=
  fun _ hu _ hg hug _ hvg => hJ.sep0 hS hu hg hug hvg

theorem isSep1 (hJ : CylJ N σ c L₀ L₁) {S : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hS : IsCap N σ c L₀ L₁ S) :
    IsSep N (cls N σ c L₀ L₁ (capT N σ c L₀ L₁ S)) (bandW σ c L₀ L₁) :=
  fun _ hu _ hg hug _ hvg => hJ.sep1 hS hu hg hug hvg

/-- Along a lattice ray through `cylIn 1`, membership in a separated class is constant until `W`. -/
theorem chain (hJ : CylJ N σ c L₀ L₁) {I W : Finset (Fin N.V)} (hI : IsSep N I W) (P₀ : ℤ × ℤ)
    (k : Fin 6) (n : ℕ) (hc : ∀ j : ℕ, 1 ≤ j → j ≤ n → cylIn c L₀ L₁ 1 (P₀ + (j : ℤ) • ustep k))
    (hW : ∀ j : ℕ, j ≤ n → σ (P₀ + (j : ℤ) • ustep k) ∉ W) :
    σ P₀ ∈ I ↔ σ (P₀ + (n : ℤ) • ustep k) ∈ I := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih (fun j h1 h2 => hc j h1 (by omega)) (fun j h => hW j (by omega))]
    obtain ⟨F, hF⟩ := hJ.exists_star (hc (n + 1) (by omega) le_rfl)
    have e : P₀ + ((n + 1 : ℕ) : ℤ) • ustep k + ustep (k + 3) = P₀ + (n : ℤ) • ustep k := by
      rw [ustep_add_three]
      ext <;> simp <;> ring
    have h := hI.star_step hJ.tri.1 hF (k + 3)
    rw [e] at h
    exact ⟨fun h1 => h.2 h1 (hW _ le_rfl), fun h1 => h.1 h1 (hW _ (by omega))⟩

/-- A vertex sharing a face with a vertex of `W` has degree 6. -/
theorem deg_of_adj_W (hJ : CylJ N σ c L₀ L₁) {x y : Fin N.V} {g : Fin N.V × Fin N.V × Fin N.V}
    (hg : g ∈ N.faces) (hxg : IsCornerOf x g) (hyg : IsCornerOf y g) (hx : x ∈ bandW σ c L₀ L₁) :
    N.deg y = 6 := by
  have hM := hJ.M_pos
  have hL := hJ.long
  obtain ⟨Q, h1, h2, rfl⟩ := mem_lev.1 hx
  obtain ⟨F, hF⟩ := hJ.exists_star (R := Q) ⟨by linarith, by linarith⟩
  obtain ⟨j, rfl⟩ := hF.all g hg hxg
  obtain ⟨a1, a2⟩ := abs_le.1 (abs_cH_ustep_le c j)
  obtain ⟨b1, b2⟩ := abs_le.1 (abs_cH_ustep_le c (j + 1))
  rcases (hF.corner_iff hJ.tri.1 j y).1 hyg with e | e | e <;> rw [← e]
  · exact hJ.cyl.deg_in ⟨by linarith, by linarith⟩
  · exact hJ.cyl.deg_in ⟨by rw [cH_add]; linarith, by rw [cH_add]; linarith⟩
  · exact hJ.cyl.deg_in ⟨by rw [cH_add]; linarith, by rw [cH_add]; linarith⟩

/-- (J6) A cone point at the bottom level lies in `cls S₀`: the margin path. -/
theorem bot_mem_cls (hJ : CylJ N σ c L₀ L₁) {S : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hS : IsCap N σ c L₀ L₁ S) {w : ℤ × ℤ} (hw : cH c w = L₀) (hd : N.deg (σ w) ≠ 6) :
    σ w ∈ cls N σ c L₀ L₁ S := by
  have hN := hJ.tri.1
  have hM := hJ.M_pos
  have hM1 : 1 ≤ cStep c := by omega
  have hL := hJ.long
  obtain ⟨i, hi⟩ := exists_ustep_cH_eq c
  obtain ⟨-, hb, -, -, -, h4⟩ := delta_pattern hi
  obtain ⟨b1, b2⟩ := abs_le.1 (abs_cH_ustep_le c (i + 1))
  have hlev : ∀ j : ℤ, cH c (w + j • ustep i) = L₀ + j * cStep c := fun j => by
    rw [cH_add, cH_zsmul, hw, hi]
  have hcyl : ∀ j : ℕ, 1 ≤ j → j ≤ 6 → cylIn c L₀ L₁ 1 (w + (j : ℤ) • ustep i) := by
    intro j h1 h2
    have h1' : (1 : ℤ) ≤ j := by exact_mod_cast h1
    have h2' : (j : ℤ) ≤ 6 := by exact_mod_cast h2
    exact ⟨by rw [hlev]; nlinarith, by rw [hlev]; nlinarith⟩
  have hW : ∀ j : ℕ, j ≤ 5 → σ (w + (j : ℤ) • ustep i) ∉ bandW σ c L₀ L₁ := by
    intro j hj hmem
    rcases Nat.lt_or_ge j 2 with h | h
    · interval_cases j
      · simp only [Nat.cast_zero, zero_smul, add_zero] at hmem
        exact hd (hJ.deg_W hmem)
      · obtain ⟨F, hF⟩ := hJ.exists_star (hcyl 1 le_rfl (by norm_num))
        have e : w + ((1 : ℕ) : ℤ) • ustep i + ustep (i + 3) = w := by
          rw [ustep_add_three]
          ext <;> simp
        have := hJ.deg_of_adj_W (hF.mem (i + 3)) (hF.corner_center hN _) (hF.corner_left hN _) hmem
        rw [e] at this
        exact hd this
    · have h2' : (2 : ℤ) ≤ j := by exact_mod_cast h
      have h5' : (j : ℤ) ≤ 5 := by exact_mod_cast hj
      have := (hJ.mem_levSet_deep_iff (x := L₀ + 6 * cStep c) (y := L₁ - 6 * cStep c) (Q := w + (j : ℤ) • ustep i)
        (by linarith) (by linarith) (by rw [hlev]; nlinarith) (by rw [hlev]; nlinarith)).1 hmem
      rw [hlev] at this
      nlinarith [this.1]
  obtain ⟨F, hF⟩ := hJ.exists_star (hcyl 6 (by norm_num) le_rfl)
  have e5 : w + ((6 : ℕ) : ℤ) • ustep i + ustep (i + 3) = w + ((5 : ℕ) : ℤ) • ustep i := by
    rw [ustep_add_three]
    ext <;> simp <;> ring
  have h34 : i + 3 + 1 = i + 4 := by fin_cases i <;> rfl
  have h6 : cH c (w + ((6 : ℕ) : ℤ) • ustep i) = L₀ + 6 * cStep c := by rw [hlev]; push_cast; ring
  have h6B : σ (w + ((6 : ℕ) : ℤ) • ustep i) ∈ rowB σ c L₀ :=
    mem_lev_self (by linarith) (by linarith)
  have hGA : F (i + 3) ∉ annulus N σ c L₀ L₁ := by
    intro hA
    obtain ⟨-, v, hv, hvG⟩ := mem_annulus.1 hA
    rcases (hF.corner_iff hN (i + 3) v).1 hvG with e | e | e <;> rw [← e] at hv
    · exact hJ.B_not_I h6B hv
    · rw [e5] at hv
      exact hW 5 le_rfl (hJ.bandI_W hv)
    · rw [h34] at hv
      have hQ : cH c (w + ((6 : ℕ) : ℤ) • ustep i + ustep (i + 4)) =
          L₀ + 6 * cStep c - cH c (ustep (i + 1)) := by
        rw [cH_add, h6, h4]; ring
      have := (hJ.mem_levSet_deep_iff (x := L₀ + 7 * cStep c) (y := L₁ - 7 * cStep c) (by linarith) (by linarith)
        (by rw [hQ]; linarith) (by rw [hQ]; linarith)).1 hv
      rw [hQ] at this
      linarith [this.1]
  have hGS : F (i + 3) ∈ S := by
    by_contra hn
    exact hJ.rowB_not_capT hS h6B (hF.mem (i + 3)) (hF.corner_center hN (i + 3))
      (mem_capT.2 ⟨hF.mem (i + 3), hn, hGA⟩)
  have h5 : σ (w + ((5 : ℕ) : ℤ) • ustep i) ∈ cls N σ c L₀ L₁ S := by
    refine mem_cls.2 ⟨hW 5 le_rfl, F (i + 3), hGS, ?_⟩
    rw [← e5]
    exact hF.corner_left hN _
  exact (hJ.chain (hJ.isSep0 hS) w i 5 (fun j h1 h2 => hcyl j h1 (by omega)) hW).2 h5

/-- A cone point at the top level lies in `cls S₁`. -/
theorem top_mem_cls (hJ : CylJ N σ c L₀ L₁) {S : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hS : IsCap N σ c L₀ L₁ S) {w : ℤ × ℤ} (hw : cH c w = L₁) (hd : N.deg (σ w) ≠ 6) :
    σ w ∈ cls N σ c L₀ L₁ (capT N σ c L₀ L₁ S) := by
  have hN := hJ.tri.1
  have hM := hJ.M_pos
  have hM1 : 1 ≤ cStep c := by omega
  have hL := hJ.long
  obtain ⟨i, hi⟩ := exists_ustep_cH_eq c
  obtain ⟨-, hb, -, -, h3, -⟩ := delta_pattern hi
  obtain ⟨b1, b2⟩ := abs_le.1 (abs_cH_ustep_le c (i + 1))
  have hlev : ∀ j : ℤ, cH c (w + j • ustep (i + 3)) = L₁ - j * cStep c := fun j => by
    rw [cH_add, cH_zsmul, hw, h3]; ring
  have hcyl : ∀ j : ℕ, 1 ≤ j → j ≤ 6 → cylIn c L₀ L₁ 1 (w + (j : ℤ) • ustep (i + 3)) := by
    intro j h1 h2
    have h1' : (1 : ℤ) ≤ j := by exact_mod_cast h1
    have h2' : (j : ℤ) ≤ 6 := by exact_mod_cast h2
    exact ⟨by rw [hlev]; nlinarith, by rw [hlev]; nlinarith⟩
  have hW : ∀ j : ℕ, j ≤ 5 → σ (w + (j : ℤ) • ustep (i + 3)) ∉ bandW σ c L₀ L₁ := by
    intro j hj hmem
    rcases Nat.lt_or_ge j 2 with h | h
    · interval_cases j
      · simp only [Nat.cast_zero, zero_smul, add_zero] at hmem
        exact hd (hJ.deg_W hmem)
      · obtain ⟨F, hF⟩ := hJ.exists_star (hcyl 1 le_rfl (by norm_num))
        have e : w + ((1 : ℕ) : ℤ) • ustep (i + 3) + ustep (i + 3 + 3) = w := by
          rw [ustep_add_three (i + 3)]
          ext <;> simp
        have := hJ.deg_of_adj_W (hF.mem (i + 3 + 3)) (hF.corner_center hN _) (hF.corner_left hN _)
          hmem
        rw [e] at this
        exact hd this
    · have h2' : (2 : ℤ) ≤ j := by exact_mod_cast h
      have h5' : (j : ℤ) ≤ 5 := by exact_mod_cast hj
      have := (hJ.mem_levSet_deep_iff (x := L₀ + 6 * cStep c) (y := L₁ - 6 * cStep c)
        (Q := w + (j : ℤ) • ustep (i + 3)) (by linarith) (by linarith) (by rw [hlev]; nlinarith)
        (by rw [hlev]; nlinarith)).1 hmem
      rw [hlev] at this
      nlinarith [this.2]
  obtain ⟨F, hF⟩ := hJ.exists_star (hcyl 6 (by norm_num) le_rfl)
  have e5 : w + ((6 : ℕ) : ℤ) • ustep (i + 3) + ustep (i + 3 + 3) =
      w + ((5 : ℕ) : ℤ) • ustep (i + 3) := by
    rw [ustep_add_three (i + 3)]
    ext <;> simp <;> ring
  have h61 : i + 3 + 3 + 1 = i + 1 := by fin_cases i <;> rfl
  have h6 : cH c (w + ((6 : ℕ) : ℤ) • ustep (i + 3)) = L₁ - 6 * cStep c := by
    rw [hlev]; push_cast; ring
  have h6T : σ (w + ((6 : ℕ) : ℤ) • ustep (i + 3)) ∈ rowT σ c L₁ :=
    mem_lev_self (by linarith) (by linarith)
  have hGA : F (i + 3 + 3) ∉ annulus N σ c L₀ L₁ := by
    intro hA
    obtain ⟨-, v, hv, hvG⟩ := mem_annulus.1 hA
    rcases (hF.corner_iff hN (i + 3 + 3) v).1 hvG with e | e | e <;> rw [← e] at hv
    · exact hJ.I_not_T hv h6T
    · rw [e5] at hv
      exact hW 5 le_rfl (hJ.bandI_W hv)
    · rw [h61] at hv
      have hQ : cH c (w + ((6 : ℕ) : ℤ) • ustep (i + 3) + ustep (i + 1)) =
          L₁ - 6 * cStep c + cH c (ustep (i + 1)) := by
        rw [cH_add, h6]
      have := (hJ.mem_levSet_deep_iff (x := L₀ + 7 * cStep c) (y := L₁ - 7 * cStep c) (by linarith) (by linarith)
        (by rw [hQ]; linarith) (by rw [hQ]; linarith)).1 hv
      rw [hQ] at this
      linarith [this.2]
  have hGS : F (i + 3 + 3) ∈ capT N σ c L₀ L₁ S :=
    mem_capT.2 ⟨hF.mem _, hJ.rowT_not_cap hS h6T (hF.mem _) (hF.corner_center hN _), hGA⟩
  have h5 : σ (w + ((5 : ℕ) : ℤ) • ustep (i + 3)) ∈ cls N σ c L₀ L₁ (capT N σ c L₀ L₁ S) := by
    refine mem_cls.2 ⟨hW 5 le_rfl, F (i + 3 + 3), hGS, ?_⟩
    rw [← e5]
    exact hF.corner_left hN _
  exact (hJ.chain (hJ.isSep1 hS) w (i + 3) 5 (fun j h1 h2 => hcyl j h1 (by omega)) hW).2 h5

/-- (J5) The count at a vertex of the bottom row: `2 f − 3 a = [p] + [q] − 7`. -/
theorem rowB_local (hJ : CylJ N σ c L₀ L₁) {S : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hS : IsCap N σ c L₀ L₁ S) {i : Fin 6} (hi : cH c (ustep i) = cStep c) {v : Fin N.V}
    (hv : v ∈ rowB σ c L₀) :
    2 * ((S.filter fun f => IsCornerOf v f).card : ℤ) -
        3 * (((eX N S).filter fun e => e.1 = v ∨ e.2 = v).card : ℤ) =
      (if v ∈ levSet σ c (L₀ + 7 * cStep c - cH c (ustep (i - 1))) (L₀ + 7 * cStep c - 1) then 1 else 0) +
        (if v ∈ levSet σ c (L₀ + 7 * cStep c - cH c (ustep (i + 1))) (L₀ + 7 * cStep c - 1) then 1 else 0) -
          7 := by
  have hN := hJ.tri.1
  have hM := hJ.M_pos
  have hL := hJ.long
  obtain ⟨ha, hb, hab, h2, h3, h4⟩ := delta_pattern hi
  obtain ⟨R, h1R, h2R, rfl⟩ := mem_lev.1 hv
  obtain ⟨F, hF⟩ := hJ.exists_star (R := R) ⟨by linarith, by linarith⟩
  have key : ∀ i j : Fin 6, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 ∨ j = i - 1 := by
    decide
  have bd : ∀ (i : Fin 6) (p q : Bool), botD i p q i = true ∧ botD i p q (i + 1) = q ∧
      botD i p q (i + 2) = false ∧ botD i p q (i + 3) = false ∧ botD i p q (i + 4) = false ∧
      botD i p q (i - 1) = p := by
    decide
  -- which neighbours of `σ R` lie in `bandI`
  have hD : ∀ j, σ (R + ustep j) ∈ bandI σ c L₀ L₁ ↔
      botD i (decide (L₀ + 7 * cStep c - cH c (ustep (i - 1)) ≤ cH c R))
        (decide (L₀ + 7 * cStep c - cH c (ustep (i + 1)) ≤ cH c R)) j = true := by
    intro j
    obtain ⟨d1, d2⟩ := abs_le.1 (abs_cH_ustep_le c j)
    refine (hJ.mem_levSet_deep_iff (x := L₀ + 7 * cStep c) (y := L₁ - 7 * cStep c) (Q := R + ustep j)
      (by linarith) (by linarith) (by rw [cH_add]; linarith) (by rw [cH_add]; linarith)).trans ?_
    rw [cH_add]
    rcases key i j with e | rfl | rfl | rfl | rfl | rfl
    · rw [e, (bd i _ _).1, hi]
      exact ⟨fun _ => rfl, fun _ => ⟨by linarith, by linarith⟩⟩
    · rw [(bd i _ _).2.1, decide_eq_true_iff]
      exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith⟩⟩
    · rw [(bd i _ _).2.2.1, h2]
      exact ⟨fun h => by exfalso; linarith [h.1], fun h => absurd h (by decide)⟩
    · rw [(bd i _ _).2.2.2.1, h3]
      exact ⟨fun h => by exfalso; linarith [h.1], fun h => absurd h (by decide)⟩
    · rw [(bd i _ _).2.2.2.2.1, h4]
      exact ⟨fun h => by exfalso; linarith [h.1], fun h => absurd h (by decide)⟩
    · rw [(bd i _ _).2.2.2.2.2, decide_eq_true_iff]
      exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith⟩⟩
  have hR : σ R ∉ bandI σ c L₀ L₁ := fun h => hJ.B_not_I hv h
  -- the faces of `S` at `σ R` are the star's faces off the annulus
  have hFS : ∀ j, F j ∈ S ↔
      ¬(botD i (decide (L₀ + 7 * cStep c - cH c (ustep (i - 1)) ≤ cH c R))
          (decide (L₀ + 7 * cStep c - cH c (ustep (i + 1)) ≤ cH c R)) j = true ∨
        botD i (decide (L₀ + 7 * cStep c - cH c (ustep (i - 1)) ≤ cH c R))
          (decide (L₀ + 7 * cStep c - cH c (ustep (i + 1)) ≤ cH c R)) (j + 1) = true) := by
    intro j
    rw [← hD j, ← hD (j + 1)]
    constructor
    · intro hjS hA
      apply hS.disj (F j) _ hjS
      rcases hA with h | h
      · exact mem_annulus.2 ⟨hF.mem j, _, h, hF.corner_left hN j⟩
      · exact mem_annulus.2 ⟨hF.mem j, _, h, hF.corner_right hN j⟩
    · intro hn
      by_contra hjS
      apply hJ.rowB_not_capT hS hv (hF.mem j) (hF.corner_center hN j)
      refine mem_capT.2 ⟨hF.mem j, hjS, fun hA => hn ?_⟩
      obtain ⟨-, u, hu, huF⟩ := mem_annulus.1 hA
      rcases (hF.corner_iff hN j u).1 huF with e | e | e <;> rw [← e] at hu
      · exact (hR hu).elim
      · exact Or.inl hu
      · exact Or.inr hu
  have hf := hF.card_faces hN hS.sub
  rw [Finset.filter_congr (fun j _ => hFS j)] at hf
  have he := hF.card_edges hN (hJ.cyl.deg_in ⟨by linarith, by linarith⟩) hS.sub
  simp only [hFS, sub_add_cancel] at he
  have ep : ∀ x : ℤ, 0 ≤ x → x ≤ cStep c →
      (if σ R ∈ levSet σ c (L₀ + 7 * cStep c - x) (L₀ + 7 * cStep c - 1) then (1 : ℤ) else 0) =
        ((decide (L₀ + 7 * cStep c - x ≤ cH c R)).toNat : ℤ) := by
    intro x hx0 hx1
    have hm := hJ.mem_levSet_deep_iff (x := L₀ + 7 * cStep c - x) (y := L₀ + 7 * cStep c - 1) (Q := R)
      (by linarith) (by linarith) (by linarith) (by linarith)
    by_cases h : L₀ + 7 * cStep c - x ≤ cH c R
    · rw [if_pos (hm.2 ⟨h, h2R⟩), decide_eq_true h]
      simp
    · rw [if_neg (fun hmm => h (hm.1 hmm).1), decide_eq_false h]
      simp
  rw [hf, he, ep _ ha (by linarith), ep _ hb (by linarith)]
  have := bot_count i (decide (L₀ + 7 * cStep c - cH c (ustep (i - 1)) ≤ cH c R))
    (decide (L₀ + 7 * cStep c - cH c (ustep (i + 1)) ≤ cH c R))
  omega

/-- (J5) `6 ∣ κ(cls S₀)`: the Gauss–Bonnet count on `S₀`. -/
theorem kappa0_dvd (hJ : CylJ N σ c L₀ L₁) {S : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hS : IsCap N σ c L₀ L₁ S) : (6 : ℤ) ∣ kappa N (cls N σ c L₀ L₁ S) := by
  have hN := hJ.tri.1
  have hM := hJ.M_pos
  have hL := hJ.long
  obtain ⟨i, hi⟩ := exists_ustep_cH_eq c
  obtain ⟨ha, hb, hab, -, -, -⟩ := delta_pattern hi
  have hgb := gb_count hN hS.sub
  have hdisj : Disjoint (cls N σ c L₀ L₁ S) (rowB σ c L₀) :=
    Finset.disjoint_left.2 fun v h1 h2 => (mem_cls.1 h1).1 (hJ.rowB_W h2)
  have hzero : ∀ v ∉ cls N σ c L₀ L₁ S ∪ rowB σ c L₀,
      2 * ((S.filter fun f => IsCornerOf v f).card : ℤ) -
        3 * (((eX N S).filter fun e => e.1 = v ∨ e.2 = v).card : ℤ) = 0 := by
    intro v hv
    rw [Finset.mem_union, not_or] at hv
    have hnone : ∀ f ∈ S, ¬IsCornerOf v f := by
      intro f hfS hvf
      have hf : f ∈ N.faces := List.mem_toFinset.1 (hS.sub hfS)
      rcases hJ.cover_cls hS v with hW | h0 | h1
      · rcases hJ.W_split hW with hB | hI | hT
        · exact hv.2 hB
        · exact hS.disj f (mem_annulus.2 ⟨hf, v, hI, hvf⟩) hfS
        · exact hJ.rowT_not_cap hS hT hf hvf hfS
      · exact hv.1 h0
      · exact (mem_capT.1 (hJ.cls1_all hS h1 hf hvf)).2.1 hfS
    obtain ⟨e1, e2⟩ := gb_outside (N := N) hnone
    rw [e1, e2]
    simp
  have hin : ∀ v ∈ cls N σ c L₀ L₁ S,
      2 * ((S.filter fun f => IsCornerOf v f).card : ℤ) -
        3 * (((eX N S).filter fun e => e.1 = v ∨ e.2 = v).card : ℤ) = -(N.deg v : ℤ) := by
    intro v hv
    obtain ⟨e1, e2⟩ := gb_inside hN hS.sub (fun f hf hvf => hJ.cls0_all hS hv hf hvf)
    rw [e1, e2]
    ring
  -- the bottom row's total: translate by `ustep (i - 1)` and split the row
  have hcnt : ((levSet σ c (L₀ + 7 * cStep c - cH c (ustep (i - 1))) (L₀ + 7 * cStep c - 1)).card : ℤ) +
      ((levSet σ c (L₀ + 7 * cStep c - cH c (ustep (i + 1))) (L₀ + 7 * cStep c - 1)).card : ℤ) =
      ((rowB σ c L₀).card : ℤ) := by
    have hsplit : (rowB σ c L₀).card =
        (levSet σ c (L₀ + 6 * cStep c) (L₀ + 7 * cStep c - cH c (ustep (i - 1)) - 1)).card +
          (levSet σ c (L₀ + 7 * cStep c - cH c (ustep (i - 1)) - 1 + 1) (L₀ + 7 * cStep c - 1)).card :=
      card_lev_split hJ.tri hJ.cyl hJ.hH (by linarith) (by linarith) (by linarith) (by linarith)
    have hshift := card_lev_shift hJ.tri hJ.cyl hJ.hH (ustep (i - 1)) (x := L₀ + 6 * cStep c)
      (y := L₀ + 7 * cStep c - cH c (ustep (i - 1)) - 1) (by linarith) (by linarith) (by linarith)
      (by linarith)
    rw [sub_add_cancel] at hsplit
    rw [show L₀ + 6 * cStep c + cH c (ustep (i - 1)) = L₀ + 7 * cStep c - cH c (ustep (i + 1)) by
        linarith,
      show L₀ + 7 * cStep c - cH c (ustep (i - 1)) - 1 + cH c (ustep (i - 1)) = L₀ + 7 * cStep c - 1 by
        ring] at hshift
    omega
  have hrow : ∑ v ∈ rowB σ c L₀, (2 * ((S.filter fun f => IsCornerOf v f).card : ℤ) -
        3 * (((eX N S).filter fun e => e.1 = v ∨ e.2 = v).card : ℤ)) =
      -6 * ((rowB σ c L₀).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun v hv => hJ.rowB_local hS hi hv)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const,
      nsmul_eq_mul, Finset.filter_mem_eq_inter]
    rw [Finset.inter_eq_right.2 (lev_mono (by linarith) le_rfl),
      Finset.inter_eq_right.2 (lev_mono (by linarith) le_rfl)]
    linarith
  have hsum : ∑ v, (2 * ((S.filter fun f => IsCornerOf v f).card : ℤ) -
      3 * (((eX N S).filter fun e => e.1 = v ∨ e.2 = v).card : ℤ)) =
      ∑ v ∈ cls N σ c L₀ L₁ S, (-(N.deg v : ℤ)) + -6 * ((rowB σ c L₀).card : ℤ) := by
    rw [← Finset.sum_subset (Finset.subset_univ (cls N σ c L₀ L₁ S ∪ rowB σ c L₀))
      (fun v _ hv => hzero v hv), Finset.sum_union hdisj, ← hrow]
    congr 1
    exact Finset.sum_congr rfl hin
  rw [hsum, Finset.sum_neg_distrib] at hgb
  refine ⟨((cls N σ c L₀ L₁ S).card : ℤ) - ((eX N S).card : ℤ) + (S.card : ℤ) +
    ((rowB σ c L₀).card : ℤ), ?_⟩
  unfold kappa
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

/-- (J7) `κ(cls S₀) = κ(cls S₁) = 6`. -/
theorem kappa_eq (hJ : CylJ N σ c L₀ L₁) (hdeg : ∀ v, N.deg v ≤ 6) (hE : N.eulerB = true)
    {S : Finset (Fin N.V × Fin N.V × Fin N.V)} (hS : IsCap N σ c L₀ L₁ S) :
    kappa N (cls N σ c L₀ L₁ S) = 6 ∧ kappa N (cls N σ c L₀ L₁ (capT N σ c L₀ L₁ S)) = 6 := by
  have hsum := sum_six_sub_deg hJ.tri.1 hE
  have hU : (Finset.univ : Finset (Fin N.V)) = bandW σ c L₀ L₁ ∪
      (cls N σ c L₀ L₁ S ∪ cls N σ c L₀ L₁ (capT N σ c L₀ L₁ S)) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    exact hJ.cover_cls hS v
  have hd1 : Disjoint (bandW σ c L₀ L₁)
      (cls N σ c L₀ L₁ S ∪ cls N σ c L₀ L₁ (capT N σ c L₀ L₁ S)) := by
    rw [Finset.disjoint_left]
    intro v hv h
    rcases Finset.mem_union.1 h with h | h <;> exact (mem_cls.1 h).1 hv
  rw [hU, Finset.sum_union hd1, Finset.sum_union (hJ.cls_disj hS)] at hsum
  have hW0 : ∑ v ∈ bandW σ c L₀ L₁, (6 - (N.deg v : ℤ)) = 0 :=
    Finset.sum_eq_zero fun v hv => by rw [hJ.deg_W hv]; norm_num
  have hnn : ∀ v, 0 ≤ 6 - (N.deg v : ℤ) := fun v => by have := hdeg v; omega
  have hpos : ∀ {I : Finset (Fin N.V)} {v : Fin N.V}, v ∈ I → N.deg v ≠ 6 → 1 ≤ kappa N I := by
    intro I v hv hd
    have h1 : 6 - (N.deg v : ℤ) ≤ ∑ u ∈ I, (6 - (N.deg u : ℤ)) :=
      Finset.single_le_sum (f := fun u => 6 - (N.deg u : ℤ)) (fun u _ => hnn u) hv
    have h2 := hdeg v
    have h3 : (N.deg v : ℤ) ≤ 5 := by omega
    unfold kappa
    linarith
  obtain ⟨w₀, hw₀, hd₀⟩ := hJ.cyl.bot
  obtain ⟨w₁, hw₁, hd₁⟩ := hJ.cyl.top
  have k0 := hpos (hJ.bot_mem_cls hS hw₀ hd₀) hd₀
  have k1 := hpos (hJ.top_mem_cls hS hw₁ hd₁) hd₁
  obtain ⟨d, hd⟩ := hJ.kappa0_dvd hS
  unfold kappa at k0 k1 hd ⊢
  constructor <;> omega

/-- **Lemma J** (vertex form). Off the band `W` the vertices split into two separated classes of
curvature 6 each, holding the cone points at the bottom and at the top level. -/
theorem lemmaJ (hJ : CylJ N σ c L₀ L₁) (hdeg : ∀ v, N.deg v ≤ 6) (hC : N.connectedB = true)
    (hE : N.eulerB = true) :
    ∃ I₀ I₁ : Finset (Fin N.V),
      (∀ v, v ∈ bandW σ c L₀ L₁ ∨ v ∈ I₀ ∨ v ∈ I₁) ∧ Disjoint I₀ I₁ ∧
      Disjoint I₀ (bandW σ c L₀ L₁) ∧ Disjoint I₁ (bandW σ c L₀ L₁) ∧
      IsSep N I₀ (bandW σ c L₀ L₁) ∧ IsSep N I₁ (bandW σ c L₀ L₁) ∧
      kappa N I₀ = 6 ∧ kappa N I₁ = 6 ∧
      (∀ w, cH c w = L₀ → N.deg (σ w) ≠ 6 → σ w ∈ I₀) ∧
      (∀ w, cH c w = L₁ → N.deg (σ w) ≠ 6 → σ w ∈ I₁) := by
  obtain ⟨S, hS⟩ := hJ.exists_cap hC hE
  obtain ⟨k0, k1⟩ := hJ.kappa_eq hdeg hE hS
  exact ⟨cls N σ c L₀ L₁ S, cls N σ c L₀ L₁ (capT N σ c L₀ L₁ S), hJ.cover_cls hS, hJ.cls_disj hS,
    Finset.disjoint_left.2 fun _ h hW => (mem_cls.1 h).1 hW,
    Finset.disjoint_left.2 fun _ h hW => (mem_cls.1 h).1 hW,
    hJ.isSep0 hS, hJ.isSep1 hS, k0, k1, fun _ hw hd => hJ.bot_mem_cls hS hw hd,
    fun _ hw hd => hJ.top_mem_cls hS hw hd⟩

end CylJ

end

end FixedSep.Topo
