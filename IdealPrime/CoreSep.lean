import IdealPrime.CoreHom

/-!
# The variational core, packet C12a: no loops, no double edges off `vinf`

G1 spec `notes/g1-specs/2026-11-07-idealprime-core-c12a.md` with its verdict. A loop or a double edge with ends
`≠ vinf` carries a divergence-free antisymmetric side function (`dip`), a coboundary by C11's `exact_cycle`; the faces
reachable from one side without crossing the cut (`reach`) and their complement both have `χ₂ = 2` (`chi2_add`,
`chi2_two`, with C11's `chi2_le`), share exactly the cycle's labels and have one boundary side per cycle edge. On the
side without `vinf` the labels off the cycle are flat (`hflat`), and the angle count (`angle_P`) gives `θ_a = −π`
(loop) or `θ_a + θ_b = 0` (double edge). Exports `no_loop` and `no_double_off`; the hypotheses `hstr`, `hflat` come
from `Adm` and `kkt` in C13.
-/

set_option linter.unusedSectionVars false

namespace IdealPrime.Core

open IdealPrime Finset Real

namespace ITri

variable {N : Net} {lab : Z2 → Fin N.V} {vinf : Fin N.V} (T : ITri N lab vinf)

/-- The dipole of `s`: `+1` on `s`, `−1` on `opp s`. -/
def dip (s : Side N.faces.length) (t : Side N.faces.length) : ℚ :=
  (if t = s then 1 else 0) - (if t = T.opp s then 1 else 0)

/-- A dual step across a side off the cut. -/
def Cross (Cut : Side N.faces.length → Prop) (f g : Fin N.faces.length) : Prop :=
  ∃ t : Side N.faces.length, t.1 = f ∧ (T.opp t).1 = g ∧ ¬ Cut t

/-- The faces reachable from `f₀` without crossing the cut. -/
noncomputable def reach (Cut : Side N.faces.length → Prop) (f₀ : Fin N.faces.length) : Finset (Fin N.faces.length) := by
  classical exact univ.filter (Relation.ReflTransGen (T.Cross Cut) f₀)

/-- The sides of `K` leaving `K`. -/
def bnd (K : Finset (Fin N.faces.length)) : Finset (Side N.faces.length) :=
  univ.filter fun t => t.1 ∈ K ∧ (T.opp t).1 ∉ K

/-- The angle at `v` of the corners in `K`. -/
noncomputable def θK (u : Fin N.V → ℝ) (K : Finset (Fin N.faces.length)) (v : Fin N.V) : ℝ :=
  ∑ c ∈ univ.filter (fun c : Side N.faces.length => c.1 ∈ K ∧ T.vert c = v), T.ang u c

theorem dip_anti (s t : Side N.faces.length) : T.dip s (T.opp t) = -T.dip s t := by
  unfold dip
  have h1 : (T.opp t = s) ↔ (t = T.opp s) := ⟨fun h => by rw [← h, T.opp_opp], fun h => by rw [h, T.opp_opp]⟩
  have h2 : (T.opp t = T.opp s) ↔ (t = s) := ⟨fun h => by rw [← T.opp_opp t, h, T.opp_opp], fun h => by rw [h]⟩
  simp only [h1, h2]; ring

theorem dvg_dip (s : Side N.faces.length) (v : Fin N.V) :
    T.dvg (T.dip s) v = (if T.vert s = v then 1 else 0) - (if T.vert (s.1, s.2 + 1) = v then 1 else 0) := by
  unfold dvg dip
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [mem_filter, mem_univ, true_and, T.vert_opp0]

theorem mem_reach {Cut : Side N.faces.length → Prop} {f₀ f : Fin N.faces.length} :
    f ∈ T.reach Cut f₀ ↔ Relation.ReflTransGen (T.Cross Cut) f₀ f := by
  unfold reach; simp

theorem mem_verts_iff {K : Finset (Fin N.faces.length)} {x : Fin N.V} :
    x ∈ T.verts K ↔ ∃ c : Side N.faces.length, c.1 ∈ K ∧ T.vert c = x := by
  simp [verts]

/-! ## Counting -/

theorem card_sides_in (K : Finset (Fin N.faces.length)) :
    #(univ.filter fun s : Side N.faces.length => s.1 ∈ K) = 3 * #K := by
  have : (univ.filter fun s : Side N.faces.length => s.1 ∈ K) = K ×ˢ univ := by ext s; simp
  rw [this, card_product, card_univ, Fintype.card_fin, mul_comm]

theorem card_in_bnd (K : Finset (Fin N.faces.length)) :
    #(univ.filter fun t : Side N.faces.length => t.1 ∉ K ∧ (T.opp t).1 ∈ K) = #(T.bnd K) := by
  refine Finset.card_nbij' T.opp T.opp ?_ ?_ ?_ ?_
  · intro t ht; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, bnd, T.opp_opp] at ht ⊢
    exact ⟨ht.2, ht.1⟩
  · intro t ht; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, bnd, T.opp_opp] at ht ⊢
    exact ⟨ht.2, ht.1⟩
  · intro t _; exact T.opp_opp t
  · intro t _; exact T.opp_opp t

theorem card_touch (K : Finset (Fin N.faces.length)) : #(T.touch K) = 3 * #K + #(T.bnd K) := by
  have : T.touch K = (univ.filter fun s : Side N.faces.length => s.1 ∈ K) ∪
      (univ.filter fun t : Side N.faces.length => t.1 ∉ K ∧ (T.opp t).1 ∈ K) := by
    ext s; simp only [touch, mem_filter, mem_univ, true_and, mem_union]; tauto
  rw [this, card_union_of_disjoint, card_sides_in, card_in_bnd]
  exact disjoint_filter.2 fun s _ h1 h2 => h2.1 h1

theorem card_bnd_compl (K : Finset (Fin N.faces.length)) : #(T.bnd Kᶜ) = #(T.bnd K) := by
  have : T.bnd Kᶜ = univ.filter fun t : Side N.faces.length => t.1 ∉ K ∧ (T.opp t).1 ∈ K := by
    ext t; simp [bnd]
  rw [this, card_in_bnd]

theorem verts_union (hsurj : ∀ v, ∃ c, T.vert c = v) (K : Finset (Fin N.faces.length)) :
    T.verts K ∪ T.verts Kᶜ = univ := by
  rw [eq_univ_iff_forall]; intro v
  obtain ⟨c, rfl⟩ := hsurj v
  rw [mem_union, T.mem_verts_iff, T.mem_verts_iff]
  by_cases h : c.1 ∈ K
  · exact Or.inl ⟨c, h, rfl⟩
  · exact Or.inr ⟨c, by simpa using h, rfl⟩

/-- The exact count: `χ₂ K + χ₂ Kᶜ = 4 + 2 #(shared labels) − 2 #(boundary)`. -/
theorem chi2_add (hsurj : ∀ v, ∃ c, T.vert c = v) (hcount : N.faces.length + 4 = 2 * N.V)
    (K : Finset (Fin N.faces.length)) :
    T.chi2 K + T.chi2 Kᶜ = 4 + 2 * (#(T.verts K ∩ T.verts Kᶜ) : ℤ) - 2 * #(T.bnd K) := by
  have h1 := card_union_add_card_inter (T.verts K) (T.verts Kᶜ)
  rw [T.verts_union hsurj, card_univ, Fintype.card_fin] at h1
  have h2 := card_compl K
  rw [Fintype.card_fin] at h2
  have hK : #K ≤ N.faces.length := by simpa using card_le_univ K
  have h3 := T.card_touch K
  have h4 := T.card_touch Kᶜ
  rw [T.card_bnd_compl] at h4
  unfold chi2
  push_cast [h2, hK]
  omega

/-- Both sides of a separation have `χ₂ = 2`, share exactly `P`, and have `#P` boundary sides. -/
theorem chi2_two (hsurj : ∀ v, ∃ c, T.vert c = v) (hcount : N.faces.length + 4 = 2 * N.V)
    {K : Finset (Fin N.faces.length)} {P : Finset (Fin N.V)} (hK : ∃ f, f ∉ K) (hK' : ∃ f, f ∈ K)
    (hS : T.SkelConn K) (hS' : T.SkelConn Kᶜ) (hP : P ⊆ T.verts K ∩ T.verts Kᶜ) (hb : #(T.bnd K) ≤ #P) :
    T.chi2 K = 2 ∧ T.chi2 Kᶜ = 2 ∧ T.verts K ∩ T.verts Kᶜ = P ∧ #(T.bnd K) = #P := by
  have e1 := T.chi2_le K hK hS
  obtain ⟨f, hf⟩ := hK'
  have e2 := T.chi2_le Kᶜ ⟨f, by simpa using hf⟩ hS'
  have e3 := T.chi2_add hsurj hcount K
  have e4 := card_le_card hP
  have hI : #(T.verts K ∩ T.verts Kᶜ) ≤ #P := by omega
  refine ⟨by omega, by omega, (eq_of_subset_of_card_le hP hI).symm, by omega⟩

/-! ## Connectivity -/

theorem step_symm {K : Finset (Fin N.faces.length)} {a b : Fin N.V} (h : T.Step K a b) :
    Relation.ReflTransGen (T.Step K) b a := by
  obtain ⟨s, hs, rfl, rfl⟩ := h
  exact T.step_face hs (s.2 + 1) s.2

theorem conn_symm {K : Finset (Fin N.faces.length)} {a b : Fin N.V} (h : Relation.ReflTransGen (T.Step K) a b) :
    Relation.ReflTransGen (T.Step K) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih => exact (T.step_symm hst).trans ih

/-- Across the cut only: a divergence-free antisymmetric `z` supported on the cut, nonzero at `s`, separates. -/
theorem separate (hsurj : ∀ v, ∃ c, T.vert c = v) (hcount : N.faces.length + 4 = 2 * N.V)
    {z : Side N.faces.length → ℚ} (hanti : ∀ s, z (T.opp s) = -z s) (hdiv : ∀ v, T.dvg z v = 0)
    {Cut : Side N.faces.length → Prop} (hz0 : ∀ t, ¬ Cut t → z t = 0) {s : Side N.faces.length} (hzs : z s ≠ 0) :
    (T.opp s).1 ∉ T.reach Cut s.1 := by
  obtain ⟨w, hw⟩ := T.exact_cycle hsurj hcount hanti hdiv
  have hc : ∀ f, Relation.ReflTransGen (T.Cross Cut) s.1 f → w f = w s.1 := by
    intro f hf
    induction hf with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨t, rfl, rfl, ht⟩ := hst
      have := hw t; rw [hz0 t ht] at this; linarith
  intro h
  have := hc _ (T.mem_reach.1 h)
  exact hzs (by rw [hw s, this, sub_self])

theorem bnd_reach_cut {Cut : Side N.faces.length → Prop} {f₀ : Fin N.faces.length} {t : Side N.faces.length}
    (ht : t ∈ T.bnd (T.reach Cut f₀)) : Cut t := by
  simp only [bnd, mem_filter, mem_univ, true_and, T.mem_reach] at ht
  by_contra hc
  exact ht.2 (ht.1.tail ⟨t, rfl, rfl, hc⟩)

theorem skel_reach (Cut : Side N.faces.length → Prop) (f₀ : Fin N.faces.length) : T.SkelConn (T.reach Cut f₀) := by
  set D := T.reach Cut f₀
  have H : ∀ f, Relation.ReflTransGen (T.Cross Cut) f₀ f →
      Relation.ReflTransGen (T.Step D) (T.vert (f₀, 0)) (T.vert (f, 0)) := by
    intro f hf
    induction hf with
    | refl => exact .refl
    | @tail g h hg hst ih =>
      have hh := hg.tail hst
      obtain ⟨t, rfl, rfl, -⟩ := hst
      refine (ih.trans (T.step_face (T.mem_reach.2 hg) 0 (t.2 + 1))).trans ?_
      rw [← T.vert_opp0 t]
      exact T.step_face (T.mem_reach.2 hh) (T.opp t).2 0
  intro x hx y hy
  obtain ⟨c, hc, rfl⟩ := T.mem_verts_iff.1 hx
  obtain ⟨d, hd, rfl⟩ := T.mem_verts_iff.1 hy
  have hc' := H _ (T.mem_reach.1 hc)
  have hd' := H _ (T.mem_reach.1 hd)
  exact ((T.step_face hc c.2 0).trans (T.conn_symm hc')).trans (hd'.trans (T.step_face hd 0 d.2))

/-- The complement of a set whose boundary lies on the cut is skeleton-connected if the cut sides on it are
connected to a base label `p`. -/
theorem skel_compl {Cut : Side N.faces.length → Prop} (hCut : ∀ t, Cut (T.opp t) ↔ Cut t)
    {D : Finset (Fin N.faces.length)} (hD : ∀ t ∈ T.bnd D, Cut t) {f₀ : Fin N.faces.length} (hf₀ : f₀ ∈ D)
    {p : Fin N.V} (hcutP : ∀ t, Cut t → t.1 ∉ D → Relation.ReflTransGen (T.Step Dᶜ) p (T.vert t)) :
    T.SkelConn Dᶜ := by
  have Q : ∀ g, g ∈ D ∨ Relation.ReflTransGen (T.Step Dᶜ) p (T.vert (g, 0)) := by
    intro g
    refine Relation.ReflTransGen.head_induction_on (motive := fun g _ =>
      g ∈ D ∨ Relation.ReflTransGen (T.Step Dᶜ) p (T.vert (g, 0))) (T.conn g f₀) (Or.inl hf₀) ?_
    intro a c hac _ hc
    by_cases ha : a ∈ D
    · exact Or.inl ha
    right
    obtain ⟨i, j, h⟩ := hac
    have ha' : a ∈ Dᶜ := by simpa using ha
    by_cases hcD : c ∈ D
    · have hb : (c, j) ∈ T.bnd D := by
        simp only [bnd, mem_filter, mem_univ, true_and]
        refine ⟨hcD, ?_⟩
        rw [← h, T.opp_opp]; exact ha
      have hcut : Cut (a, i) := by
        have := (hCut (c, j)).2 (hD _ hb)
        rwa [← h, T.opp_opp] at this
      exact (hcutP _ hcut ha).trans (T.step_face ha' i 0)
    · have hc' := hc.resolve_left hcD
      have hcc : c ∈ Dᶜ := by simpa using hcD
      have e : T.vert (c, j) = T.vert (a, i + 1) := by rw [← h]; exact T.vert_opp0 (a, i)
      have := hc'.trans (T.step_face hcc 0 j)
      rw [e] at this
      exact this.trans (T.step_face ha' (i + 1) 0)
  intro x hx y hy
  obtain ⟨c, hc, rfl⟩ := T.mem_verts_iff.1 hx
  obtain ⟨d, hd, rfl⟩ := T.mem_verts_iff.1 hy
  have hc' := (Q c.1).resolve_left (by simpa using hc)
  have hd' := (Q d.1).resolve_left (by simpa using hd)
  exact ((T.step_face hc c.2 0).trans (T.conn_symm hc')).trans (hd'.trans (T.step_face hd 0 d.2))

/-! ## Angles -/

theorem ang_pos {u : Fin N.V → ℝ} {c : Side N.faces.length} (h : T.Strict u c.1) : 0 < T.ang u c := by
  have e := T.ang_rot u c.1 (c.2 + 1)
  rw [f3_add12] at e
  have h3 := T.strict_rot h (c.2 + 1)
  rw [f3_add12] at h3
  rw [e]
  exact ((triIneq_iff _ _ _).1 h3).angOpp_pos

theorem hrest_of_inter {G : Finset (Fin N.faces.length)} {P : Finset (Fin N.V)} (hI : T.verts G ∩ T.verts Gᶜ = P) :
    ∀ v ∈ T.verts G, v ∉ P → ∀ c : Side N.faces.length, T.vert c = v → c.1 ∈ G := by
  intro v hv hvP c hc
  by_contra hn
  exact hvP (hI ▸ mem_inter.2 ⟨hv, T.mem_verts_iff.2 ⟨c, by simpa using hn, hc⟩⟩)

/-- Gauss–Bonnet on a `vinf`-free side with `χ₂ = 2` whose labels off `P` have all their corners in it. -/
theorem angle_P {u : Fin N.V → ℝ} (hstr : ∀ f, T.IsOff f → T.Strict u f)
    (hflat : ∀ v, v ≠ vinf → T.nSpoke v = 0 → T.Θ u v = 2 * π)
    {G : Finset (Fin N.faces.length)} {P : Finset (Fin N.V)} (hvinf : vinf ∉ T.verts G) (hPG : P ⊆ T.verts G)
    (hch : T.chi2 G = 2) (hrest : ∀ v ∈ T.verts G, v ∉ P → ∀ c : Side N.faces.length, T.vert c = v → c.1 ∈ G) :
    ∑ v ∈ P, T.θK u G v = π * (2 * #P - #(T.bnd G) - 2) := by
  classical
  have hoff : ∀ f ∈ G, T.IsOff f := fun f hf i h => hvinf (T.mem_verts_iff.2 ⟨(f, i), hf, h⟩)
  -- the angle sum
  have hsum : ∑ c ∈ univ.filter (fun c : Side N.faces.length => c.1 ∈ G), T.ang u c = π * #G := by
    have : (univ.filter fun c : Side N.faces.length => c.1 ∈ G) = G ×ˢ univ := by ext c; simp
    rw [this, sum_product, Finset.sum_congr rfl fun f hf => T.ang_sum (hstr f (hoff f hf)), sum_const, nsmul_eq_mul,
      mul_comm]
  have hfib : ∑ v ∈ T.verts G, T.θK u G v =
      ∑ c ∈ univ.filter (fun c : Side N.faces.length => c.1 ∈ G), T.ang u c := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := T.vert) (t := T.verts G)
      (fun c hc => T.mem_verts_iff.2 ⟨c, (mem_filter.1 hc).2, rfl⟩)]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold θK; rw [filter_filter]
  -- the labels off `P`
  have hflat' : ∀ v ∈ T.verts G \ P, T.θK u G v = 2 * π := by
    intro v hv
    obtain ⟨hvG, hvP⟩ := mem_sdiff.1 hv
    have hvi : v ≠ vinf := fun h => hvinf (h ▸ hvG)
    have hk : T.nSpoke v = 0 := by
      unfold nSpoke
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro t - ⟨⟨-, ht⟩, hv'⟩
      exact hvinf (T.mem_verts_iff.2 ⟨(t.1, t.2 + 1), hrest v hvG hvP t hv', ht⟩)
    rw [← hflat v hvi hk]
    unfold θK Θ
    congr 1; ext c
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hoff _ h1, h2⟩
    · rintro ⟨-, h2⟩; exact ⟨hrest v hvG hvP c h2, h2⟩
  have hsplit := sum_sdiff hPG (f := T.θK u G)
  rw [Finset.sum_congr rfl hflat', sum_const, nsmul_eq_mul, hfib, hsum] at hsplit
  have hcard : (#(T.verts G \ P) : ℝ) = #(T.verts G) - #P := by
    rw [card_sdiff_of_subset hPG, Nat.cast_sub (card_le_card hPG)]
  have hG : (#G : ℤ) = 2 * #(T.verts G) - #(T.bnd G) - 2 := by
    have := T.card_touch G; unfold chi2 at hch; push_cast [this] at hch; linarith
  have hGr : (#G : ℝ) = 2 * #(T.verts G) - #(T.bnd G) - 2 := by exact_mod_cast hG
  rw [hcard] at hsplit
  rw [hGr] at hsplit
  linarith

/-- After a separation: on the side without `vinf`, the angles at `P` sum to `π (2#P − #bnd − 2)`. -/
theorem gb_side (hsurj : ∀ v, ∃ c, T.vert c = v) {u : Fin N.V → ℝ} (hstr : ∀ f, T.IsOff f → T.Strict u f)
    (hflat : ∀ v, v ≠ vinf → T.nSpoke v = 0 → T.Θ u v = 2 * π)
    {K : Finset (Fin N.faces.length)} {P : Finset (Fin N.V)} (hc1 : T.chi2 K = 2) (hc2 : T.chi2 Kᶜ = 2)
    (hI : T.verts K ∩ T.verts Kᶜ = P) (hvP : vinf ∉ P) :
    ∃ G : Finset (Fin N.faces.length), P ⊆ T.verts G ∧ (∀ f ∈ G, T.IsOff f) ∧
      ∑ v ∈ P, T.θK u G v = π * (2 * #P - #(T.bnd K) - 2) := by
  have hPK : P ⊆ T.verts K := hI ▸ inter_subset_left
  have hPK' : P ⊆ T.verts Kᶜ := hI ▸ inter_subset_right
  have hoff : ∀ G : Finset (Fin N.faces.length), vinf ∉ T.verts G → ∀ f ∈ G, T.IsOff f :=
    fun G hG f hf i h => hG (T.mem_verts_iff.2 ⟨(f, i), hf, h⟩)
  have hu := T.verts_union hsurj K
  by_cases hv : vinf ∈ T.verts K
  · have hv' : vinf ∉ T.verts Kᶜ := fun h => hvP (hI ▸ mem_inter.2 ⟨hv, h⟩)
    have hI' : T.verts Kᶜ ∩ T.verts Kᶜᶜ = P := by rw [compl_compl, inter_comm, hI]
    refine ⟨Kᶜ, hPK', hoff _ hv', ?_⟩
    rw [T.angle_P hstr hflat hv' hPK' hc2 (T.hrest_of_inter hI'), T.card_bnd_compl]
  · refine ⟨K, hPK, hoff _ hv, ?_⟩
    exact T.angle_P hstr hflat hv hPK hc1 (T.hrest_of_inter hI)

theorem θK_nonneg (u : Fin N.V → ℝ) (G : Finset (Fin N.faces.length)) (v : Fin N.V) : 0 ≤ T.θK u G v :=
  sum_nonneg fun c _ => T.ang_nonneg u c

theorem θK_pos {u : Fin N.V → ℝ} (hstr : ∀ f, T.IsOff f → T.Strict u f) {G : Finset (Fin N.faces.length)}
    (hoff : ∀ f ∈ G, T.IsOff f) {v : Fin N.V} (hv : v ∈ T.verts G) : 0 < T.θK u G v := by
  obtain ⟨c, hc, rfl⟩ := T.mem_verts_iff.1 hv
  unfold θK
  exact lt_of_lt_of_le (T.ang_pos (hstr _ (hoff _ hc)))
    (single_le_sum (fun c _ => T.ang_nonneg u c) (by simp [hc]))

theorem opp_eq_iff {s t : Side N.faces.length} : T.opp t = s ↔ t = T.opp s :=
  ⟨fun h => by rw [← h, T.opp_opp], fun h => by rw [h, T.opp_opp]⟩

theorem dip_self (s : Side N.faces.length) : T.dip s s = 1 := by
  unfold dip; rw [if_pos rfl, if_neg (T.opp_ne s).symm]; ring

theorem dip_of_ne {s t : Side N.faces.length} (h1 : t ≠ s) (h2 : t ≠ T.opp s) : T.dip s t = 0 := by
  unfold dip; rw [if_neg h1, if_neg h2]; ring

/-- **No loops off `vinf`.** -/
theorem no_loop_off (hsurj : ∀ v, ∃ c, T.vert c = v) (hcount : N.faces.length + 4 = 2 * N.V)
    {u : Fin N.V → ℝ} (hstr : ∀ f, T.IsOff f → T.Strict u f)
    (hflat : ∀ v, v ≠ vinf → T.nSpoke v = 0 → T.Θ u v = 2 * π)
    (s : Side N.faces.length) (hs : T.vert s ≠ vinf) : T.vert (s.1, s.2 + 1) ≠ T.vert s := by
  classical
  intro hl
  set Cut : Side N.faces.length → Prop := fun t => t = s ∨ t = T.opp s with hCutd
  have hsep := T.separate hsurj hcount (z := T.dip s) (T.dip_anti s)
    (fun v => by rw [T.dvg_dip, hl, sub_self]) (Cut := Cut)
    (fun t ht => T.dip_of_ne (fun h => ht (Or.inl h)) (fun h => ht (Or.inr h))) (by rw [T.dip_self]; norm_num)
  set D := T.reach Cut s.1
  have hf₀ : s.1 ∈ D := T.mem_reach.2 .refl
  have hCut : ∀ t, Cut (T.opp t) ↔ Cut t := by
    intro t; simp only [hCutd, T.opp_eq_iff, T.opp_opp]; tauto
  have hbnd : T.bnd D ⊆ {s} := by
    intro t ht
    rcases T.bnd_reach_cut ht with h | h
    · exact mem_singleton.2 h
    · simp only [bnd, mem_filter, mem_univ, true_and] at ht
      exact absurd (h ▸ ht.1) hsep
  have hS' := T.skel_compl hCut (fun t ht => T.bnd_reach_cut ht) hf₀ (p := T.vert s) (by
    rintro t (rfl | rfl) -
    · exact .refl
    · rw [T.vert_opp0, hl])
  have hP : ({T.vert s} : Finset (Fin N.V)) ⊆ T.verts D ∩ T.verts Dᶜ := by
    rw [singleton_subset_iff, mem_inter]
    exact ⟨T.mem_verts_iff.2 ⟨s, hf₀, rfl⟩, T.mem_verts_iff.2 ⟨T.opp s, by simpa using hsep, by rw [T.vert_opp0, hl]⟩⟩
  obtain ⟨hc1, hc2, hI, hb⟩ := T.chi2_two hsurj hcount ⟨_, hsep⟩ ⟨_, hf₀⟩ (T.skel_reach Cut s.1) hS' hP
    (by simpa using card_le_card hbnd)
  obtain ⟨G, -, -, hG⟩ := T.gb_side hsurj hstr hflat hc1 hc2 hI (by simpa using hs.symm)
  rw [sum_singleton, hb, card_singleton] at hG
  have := T.θK_nonneg u G (T.vert s)
  norm_num at hG; linarith [pi_pos]

/-- **No loops.** -/
theorem no_loop (hsurj : ∀ v, ∃ c, T.vert c = v) (hcount : N.faces.length + 4 = 2 * N.V)
    {u : Fin N.V → ℝ} (hstr : ∀ f, T.IsOff f → T.Strict u f)
    (hflat : ∀ v, v ≠ vinf → T.nSpoke v = 0 → T.Θ u v = 2 * π)
    (s : Side N.faces.length) : T.vert (s.1, s.2 + 1) ≠ T.vert s := by
  by_cases hs : T.vert s = vinf
  · intro h
    exact fin3_ne_add1 s.2 (T.oneInf s.1 s.2 (s.2 + 1) hs (h.trans hs))
  · exact T.no_loop_off hsurj hcount hstr hflat s hs

theorem dvg_sub (z z' : Side N.faces.length → ℚ) (v : Fin N.V) :
    T.dvg (fun t => z t - z' t) v = T.dvg z v - T.dvg z' v := by
  unfold dvg; rw [sum_sub_distrib]

/-- **No double edges off `vinf`.** -/
theorem no_double_off (hsurj : ∀ v, ∃ c, T.vert c = v) (hcount : N.faces.length + 4 = 2 * N.V)
    {u : Fin N.V → ℝ} (hstr : ∀ f, T.IsOff f → T.Strict u f)
    (hflat : ∀ v, v ≠ vinf → T.nSpoke v = 0 → T.Θ u v = 2 * π)
    {s s' : Side N.faces.length} (hss' : s ≠ s') (ha : T.vert s = T.vert s')
    (hb : T.vert (s.1, s.2 + 1) = T.vert (s'.1, s'.2 + 1)) (hav : T.vert s ≠ vinf)
    (hbv : T.vert (s.1, s.2 + 1) ≠ vinf) : False := by
  classical
  set a := T.vert s with had
  set b := T.vert (s.1, s.2 + 1) with hbd
  have hab : a ≠ b := (T.no_loop hsurj hcount hstr hflat s).symm
  have hos : T.vert (T.opp s) = b := T.vert_opp0 s
  have hos' : T.vert (T.opp s') = b := by rw [T.vert_opp0 s', ← hb]
  have h1 : s ≠ T.opp s' := fun h => hab (by rw [had, h, hos'])
  set Cut : Side N.faces.length → Prop := fun t => t = s ∨ t = T.opp s ∨ t = s' ∨ t = T.opp s' with hCutd
  have hz0 : ∀ t, ¬ Cut t → T.dip s t - T.dip s' t = 0 := by
    intro t ht
    simp only [hCutd, not_or] at ht
    rw [T.dip_of_ne ht.1 ht.2.1, T.dip_of_ne ht.2.2.1 ht.2.2.2, sub_self]
  have hzs : T.dip s s - T.dip s' s ≠ 0 := by
    rw [T.dip_self, T.dip_of_ne hss' h1]; norm_num
  have hsep := T.separate hsurj hcount (z := fun t => T.dip s t - T.dip s' t)
    (fun t => by simp only [T.dip_anti]; ring)
    (fun v => by rw [T.dvg_sub, T.dvg_dip, T.dvg_dip, ← ha, ← hb]; ring) (Cut := Cut) hz0 hzs
  set D := T.reach Cut s.1
  have hf₀ : s.1 ∈ D := T.mem_reach.2 .refl
  have hCut : ∀ t, Cut (T.opp t) ↔ Cut t := by
    intro t; simp only [hCutd, T.opp_eq_iff, T.opp_opp]; tauto
  have hbD : ∀ t ∈ T.bnd D, t.1 ∈ D ∧ (T.opp t).1 ∉ D := fun t ht => by
    simpa only [bnd, mem_filter, mem_univ, true_and] using ht
  have hbnd : T.bnd D ⊆ {s} ∪ (T.bnd D).filter (fun t => t = s' ∨ t = T.opp s') := by
    intro t ht
    rcases T.bnd_reach_cut ht with h | h | h | h
    · exact mem_union_left _ (mem_singleton.2 h)
    · exact absurd (h ▸ (hbD t ht).1) hsep
    · exact mem_union_right _ (mem_filter.2 ⟨ht, Or.inl h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨ht, Or.inr h⟩)
  have hone : #((T.bnd D).filter (fun t => t = s' ∨ t = T.opp s')) ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    simp only [mem_filter] at hx hy
    rcases hx with ⟨hx, rfl | rfl⟩ <;> rcases hy with ⟨hy, rfl | rfl⟩
    · rfl
    · exact absurd (hbD _ hy).1 (hbD _ hx).2
    · exact absurd (by simpa only [T.opp_opp] using (hbD _ hy).1) ((hbD _ hx).2)
    · rfl
  have hb2 : #(T.bnd D) ≤ #({a, b} : Finset (Fin N.V)) := by
    rw [card_pair hab]
    have := (card_le_card hbnd).trans (card_union_le _ _)
    rw [card_singleton] at this; omega
  have hDc : (T.opp s).1 ∈ Dᶜ := by simpa using hsep
  have hab' : Relation.ReflTransGen (T.Step Dᶜ) a b := by
    have := T.step_face hDc ((T.opp s).2 + 1) (T.opp s).2
    rw [T.vert_opp1, show T.vert ((T.opp s).1, (T.opp s).2) = b from hos] at this; exact this
  have hS' := T.skel_compl hCut (fun t ht => T.bnd_reach_cut ht) hf₀ (p := a) (by
    rintro t (rfl | rfl | rfl | rfl) -
    · exact .refl
    · rw [hos]; exact hab'
    · rw [← ha]
    · rw [hos']; exact hab')
  have hP : ({a, b} : Finset (Fin N.V)) ⊆ T.verts D ∩ T.verts Dᶜ := by
    intro v hv
    rw [mem_insert, mem_singleton] at hv
    rw [mem_inter]
    rcases hv with rfl | rfl
    · exact ⟨T.mem_verts_iff.2 ⟨s, hf₀, rfl⟩, T.mem_verts_iff.2 ⟨((T.opp s).1, (T.opp s).2 + 1), hDc, T.vert_opp1 s⟩⟩
    · exact ⟨T.mem_verts_iff.2 ⟨(s.1, s.2 + 1), hf₀, rfl⟩, T.mem_verts_iff.2 ⟨T.opp s, hDc, hos⟩⟩
  obtain ⟨hc1, hc2, hI, hbP⟩ := T.chi2_two hsurj hcount ⟨_, hsep⟩ ⟨_, hf₀⟩ (T.skel_reach Cut s.1) hS' hP hb2
  have hvP : vinf ∉ ({a, b} : Finset (Fin N.V)) := by
    rw [mem_insert, mem_singleton, not_or]; exact ⟨fun h => hav h.symm, fun h => hbv h.symm⟩
  obtain ⟨G, hPG, hoff, hG⟩ := T.gb_side hsurj hstr hflat hc1 hc2 hI hvP
  rw [sum_pair hab, hbP, card_pair hab] at hG
  have := T.θK_pos hstr hoff (hPG (mem_insert_self a {b}))
  have := T.θK_nonneg u G b
  norm_num at hG; linarith

end ITri

end IdealPrime.Core
