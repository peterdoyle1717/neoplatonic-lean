import IdealPrime.CoreElim

/-!
# The variational core, packet C11: the homology of the sphere

G1 spec `notes/g1-specs/2026-11-07-idealprime-core-c11.md` with its verdicts. The chain complex of a face set `K`:
faces of `K` → edge representatives touching `K` (`rK`, one side of each pair `{s, opp s}` by `sideKey`) → labels of
`K`'s corners, with `∂ ∘ δ = 0` (`bd_cobd`). Under a connected skeleton (`SkelConn`) the boundary's range holds the
sum-zero label functions (`ker_sum_le`). (L2) `chi2_le`: a proper face set with connected skeleton has
`2#verts − #touch + 2#K ≤ 2`. (L1) `exact_cycle`: on the sphere (`F + 4 = 2V`, every label occurring) an
antisymmetric divergence-free side function is `w s.1 − w (opp s).1`.
-/

set_option linter.unusedSectionVars false

namespace IdealPrime.Core

open IdealPrime Finset

/-- An injective numbering of the sides. -/
def sideKey {F : ℕ} (s : Side F) : ℕ := 3 * s.1.val + s.2.val

theorem sideKey_inj {F : ℕ} : Function.Injective (sideKey (F := F)) := by
  intro s t h
  simp only [sideKey] at h
  have h1 : s.1.val = t.1.val := by omega
  have h2 : s.2.val = t.2.val := by omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- The sum of the entries, as a linear map. -/
def sumL (ι : Type*) [Fintype ι] : (ι → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

theorem finrank_ker_sumL (ι : Type*) [Fintype ι] (i₀ : ι) :
    Module.finrank ℚ (LinearMap.ker (sumL ι)) + 1 = Fintype.card ι := by
  classical
  have hr : LinearMap.range (sumL ι) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c; exact ⟨Pi.single i₀ c, by simp [sumL]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (sumL ι)
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h
  omega

namespace ITri

variable {N : Net} {lab : Z2 → Fin N.V} {vinf : Fin N.V} (T : ITri N lab vinf)

/-- `s` represents the edge `{s, opp s}`. -/
def Rep (s : Side N.faces.length) : Prop := sideKey s < sideKey (T.opp s)

instance (s) : Decidable (T.Rep s) := by unfold Rep; infer_instance

theorem rep_opp (s : Side N.faces.length) : T.Rep (T.opp s) ↔ ¬ T.Rep s := by
  have hne : sideKey s ≠ sideKey (T.opp s) := fun h => T.opp_ne s (sideKey_inj h).symm
  simp only [Rep, T.opp_opp]; omega

/-- The faces' sides touching `K`. -/
def touch (K : Finset (Fin N.faces.length)) : Finset (Side N.faces.length) :=
  univ.filter fun s => s.1 ∈ K ∨ (T.opp s).1 ∈ K

/-- The representatives touching `K`. -/
def rK (K : Finset (Fin N.faces.length)) : Finset (Side N.faces.length) := (T.touch K).filter T.Rep

/-- The labels of the corners of `K`. -/
def verts (K : Finset (Fin N.faces.length)) : Finset (Fin N.V) :=
  (univ.filter fun c : Side N.faces.length => c.1 ∈ K).image T.vert

/-- Twice the Euler characteristic of the closure of `K`. -/
def chi2 (K : Finset (Fin N.faces.length)) : ℤ := 2 * #(T.verts K) - #(T.touch K) + 2 * #K

/-- A step along a side of a face of `K`, from its start to its end. -/
def Step (K : Finset (Fin N.faces.length)) (a b : Fin N.V) : Prop :=
  ∃ s : Side N.faces.length, s.1 ∈ K ∧ T.vert s = a ∧ T.vert (s.1, s.2 + 1) = b

/-- The 1-skeleton of `K`'s closure is connected. -/
def SkelConn (K : Finset (Fin N.faces.length)) : Prop :=
  ∀ x ∈ T.verts K, ∀ y ∈ T.verts K, Relation.ReflTransGen (T.Step K) x y

/-- The divergence of a side function at `v`. -/
def dvg (z : Side N.faces.length → ℚ) (v : Fin N.V) : ℚ := ∑ s ∈ univ.filter (fun s => T.vert s = v), z s

theorem mem_touch_opp {K : Finset (Fin N.faces.length)} {s : Side N.faces.length} :
    T.opp s ∈ T.touch K ↔ s ∈ T.touch K := by
  simp only [touch, mem_filter, mem_univ, true_and, T.opp_opp]; tauto

/-- Half the touching sides are representatives. -/
theorem two_rK (K : Finset (Fin N.faces.length)) : 2 * #(T.rK K) = #(T.touch K) := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := T.touch K) T.Rep
  have h2 : #((T.touch K).filter fun s => ¬ T.Rep s) = #(T.rK K) := by
    refine Finset.card_nbij' T.opp T.opp ?_ ?_ ?_ ?_
    · intro s hs
      simp only [coe_filter, Set.mem_setOf_eq, rK] at hs ⊢
      exact ⟨T.mem_touch_opp.2 hs.1, (T.rep_opp s).2 hs.2⟩
    · intro s hs
      simp only [coe_filter, Set.mem_setOf_eq, rK] at hs ⊢
      exact ⟨T.mem_touch_opp.2 hs.1, fun h => ((T.rep_opp s).1 h) hs.2⟩
    · intro s _; exact T.opp_opp s
    · intro s _; exact T.opp_opp s
  simp only [rK] at h2 ⊢
  omega

/-- Extension by zero. -/
def ext (K : Finset (Fin N.faces.length)) (w : K → ℚ) (f : Fin N.faces.length) : ℚ :=
  if h : f ∈ K then w ⟨f, h⟩ else 0

/-- The coboundary from faces of `K` to the representatives touching `K`. -/
def cobdK (K : Finset (Fin N.faces.length)) : (K → ℚ) →ₗ[ℚ] (T.rK K → ℚ) where
  toFun w r := ext K w r.1.1 - ext K w (T.opp r.1).1
  map_add' a b := by funext r; simp only [ext, Pi.add_apply]; split_ifs <;> ring
  map_smul' c a := by funext r; simp only [ext, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- The boundary from representatives to labels: end minus start. -/
def bdK (K : Finset (Fin N.faces.length)) : (T.rK K → ℚ) →ₗ[ℚ] (T.verts K → ℚ) where
  toFun z v := ∑ r, z r * ((if T.vert (T.opp r.1) = v.1 then 1 else 0) - (if T.vert r.1 = v.1 then 1 else 0))
  map_add' a b := by funext v; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]


theorem sum_opp (h : Side N.faces.length → ℚ) : ∑ s, h (T.opp s) = ∑ s, h s :=
  Fintype.sum_equiv (Function.Involutive.toPerm _ T.opp_opp) _ _ (fun _ => rfl)

theorem sum_shift (g : Fin N.faces.length → ℚ) (v : Fin N.V) :
    ∑ s : Side N.faces.length, g s.1 * (if T.vert (T.opp s) = v then 1 else 0) =
      ∑ s : Side N.faces.length, g s.1 * (if T.vert s = v then 1 else 0) := by
  simp only [T.vert_opp0]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)

/-- `∂ ∘ δ = 0`. -/
theorem bd_cobd (K : Finset (Fin N.faces.length)) (w : K → ℚ) : T.bdK K (T.cobdK K w) = 0 := by
  classical
  funext v
  set g : Side N.faces.length → ℚ := fun s => (ext K w s.1 - ext K w (T.opp s).1) *
    ((if T.vert (T.opp s) = v.1 then 1 else 0) - (if T.vert s = v.1 then 1 else 0)) with hg
  show ∑ r : T.rK K, g r.1 = 0
  rw [Finset.sum_coe_sort (T.rK K) g]
  have h1 : ∑ r ∈ T.rK K, g r = ∑ r ∈ univ.filter T.Rep, g r := by
    refine Finset.sum_subset (fun s hs => ?_) (fun s hs hs' => ?_)
    · simp only [rK, mem_filter] at hs; simp [hs.2]
    · simp only [rK, touch, mem_filter, mem_univ, true_and] at hs hs'
      have h0 : ¬ (s.1 ∈ K ∨ (T.opp s).1 ∈ K) := fun h => hs' ⟨h, hs⟩
      push Not at h0
      simp [hg, ext, h0.1, h0.2]
  have h2 : ∑ r ∈ univ.filter (fun s => ¬ T.Rep s), g r = ∑ r ∈ univ.filter T.Rep, g r := by
    refine Finset.sum_nbij' T.opp T.opp ?_ ?_ ?_ ?_ ?_
    · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact (T.rep_opp s).2 hs
    · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs ⊢
      exact fun h => ((T.rep_opp s).1 h) hs
    · intro s _; exact T.opp_opp s
    · intro s _; exact T.opp_opp s
    · intro s _; simp only [hg, T.opp_opp]; ring
  have h3 : ∑ s, g s = 0 := by
    set a : Side N.faces.length → ℚ := fun s => ext K w s.1 * (if T.vert (T.opp s) = v.1 then 1 else 0)
    set b : Side N.faces.length → ℚ := fun s => ext K w s.1 * (if T.vert s = v.1 then 1 else 0)
    have hgab : ∀ s, g s = a s - b s - b (T.opp s) + a (T.opp s) := by
      intro s; simp only [hg, a, b, T.opp_opp]; ring
    simp only [hgab, Finset.sum_add_distrib, Finset.sum_sub_distrib, T.sum_opp a, T.sum_opp b]
    have : ∑ s, a s = ∑ s, b s := T.sum_shift _ v.1
    rw [this]; ring
  have h4 := Finset.sum_filter_add_sum_filter_not univ T.Rep g
  rw [h1]; linarith


theorem bdK_single (K : Finset (Fin N.faces.length)) (r : T.rK K) :
    T.bdK K (Pi.single r 1) = fun v => (if T.vert (T.opp r.1) = v.1 then 1 else 0) - (if T.vert r.1 = v.1 then 1 else 0) := by
  classical
  funext v
  simp only [bdK, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', mem_univ, if_true]

theorem mem_verts {K : Finset (Fin N.faces.length)} {c : Side N.faces.length} (h : c.1 ∈ K) : T.vert c ∈ T.verts K :=
  Finset.mem_image.2 ⟨c, by simp [h], rfl⟩

/-- A skeleton step lies in the range of the boundary. -/
theorem step_mem (K : Finset (Fin N.faces.length)) {s : Side N.faces.length} (hs : s.1 ∈ K) :
    Pi.single (⟨T.vert (s.1, s.2 + 1), T.mem_verts hs⟩ : T.verts K) (1 : ℚ) -
      Pi.single (⟨T.vert s, T.mem_verts hs⟩ : T.verts K) 1 ∈ LinearMap.range (T.bdK K) := by
  classical
  have ht : s ∈ T.touch K := by simp [touch, hs]
  by_cases hr : T.Rep s
  · refine ⟨Pi.single ⟨s, by simp [rK, ht, hr]⟩ 1, ?_⟩
    rw [T.bdK_single]; funext v
    simp only [Pi.sub_apply, Pi.single_apply, T.vert_opp0, Subtype.ext_iff]
    congr 1 <;> exact if_congr eq_comm rfl rfl
  · have hr' : T.Rep (T.opp s) := (T.rep_opp s).2 hr
    have ht' : T.opp s ∈ T.touch K := T.mem_touch_opp.2 ht
    refine ⟨-Pi.single ⟨T.opp s, by simp only [rK, mem_filter]; exact ⟨ht', hr'⟩⟩ 1, ?_⟩
    rw [map_neg, T.bdK_single]; funext v
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.single_apply, T.opp_opp, T.vert_opp0, Subtype.ext_iff]
    rw [neg_sub]
    congr 1 <;> exact if_congr eq_comm rfl rfl

/-- The corners of a face of `K` reach one another. -/
theorem step_face {K : Finset (Fin N.faces.length)} {f : Fin N.faces.length} (hf : f ∈ K) (i j : Fin 3) :
    Relation.ReflTransGen (T.Step K) (T.vert (f, i)) (T.vert (f, j)) := by
  have st : ∀ k : Fin 3, Relation.ReflTransGen (T.Step K) (T.vert (f, k)) (T.vert (f, k + 1)) :=
    fun k => Relation.ReflTransGen.single ⟨(f, k), hf, rfl, rfl⟩
  have : j = i ∨ j = i + 1 ∨ j = i + 1 + 1 := by fin_cases i <;> fin_cases j <;> decide
  rcases this with rfl | rfl | rfl
  · exact .refl
  · exact st i
  · exact (st i).trans (st (i + 1))

theorem step_conn (f g : Fin N.faces.length) :
    Relation.ReflTransGen (T.Step univ) (T.vert (f, 0)) (T.vert (g, 0)) := by
  induction T.conn f g with
  | refl => exact .refl
  | @tail b g _ hst ih =>
    obtain ⟨i, j, h⟩ := hst
    have e : T.vert (b, i + 1) = T.vert (g, j) := by rw [← h]; exact (T.vert_opp0 (b, i)).symm
    exact ih.trans ((T.step_face (mem_univ _) 0 (i + 1)).trans (e ▸ T.step_face (mem_univ _) j 0))

/-- The whole skeleton is connected. -/
theorem skelConn_univ : T.SkelConn univ := by
  intro x hx y hy
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hy
  exact ((T.step_face (mem_univ _) c.2 0).trans (T.step_conn c.1 d.1)).trans (T.step_face (mem_univ _) 0 d.2)

/-- Under `SkelConn`, the range of the boundary holds every function on the labels with sum `0`. -/
theorem ker_sum_le (K : Finset (Fin N.faces.length)) (hS : T.SkelConn K) :
    LinearMap.ker (sumL (T.verts K)) ≤ LinearMap.range (T.bdK K) := by
  classical
  intro x hx
  rcases isEmpty_or_nonempty (T.verts K) with he | hne
  · have : x = 0 := funext fun v => (he.false v).elim
    rw [this]; exact Submodule.zero_mem _
  obtain ⟨v₀⟩ := hne
  have hx0 : ∑ v, x v = 0 := hx
  have hstep : ∀ v : T.verts K, Pi.single v (1 : ℚ) - Pi.single v₀ 1 ∈ LinearMap.range (T.bdK K) := by
    intro v
    have hp := hS v₀.1 v₀.2 v.1 v.2
    suffices H : ∀ b, Relation.ReflTransGen (fun a b => ∃ s : Side N.faces.length, s.1 ∈ K ∧ T.vert s = a ∧
        T.vert (s.1, s.2 + 1) = b) v₀.1 b → ∀ hb : b ∈ T.verts K,
        Pi.single (⟨b, hb⟩ : T.verts K) (1 : ℚ) - Pi.single v₀ 1 ∈ LinearMap.range (T.bdK K) from H v.1 hp v.2
    intro b hb
    induction hb with
    | refl => intro _; simp
    | tail _ hst ih =>
      obtain ⟨s, hs, rfl, rfl⟩ := hst
      intro _
      have := Submodule.add_mem _ (T.step_mem K hs) (ih (T.mem_verts hs))
      simpa using this
  have hx' : x = ∑ v, x v • (Pi.single v (1 : ℚ) - Pi.single v₀ 1) := by
    funext u
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, mul_sub, mul_ite,
      mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, mem_univ, if_true]
    by_cases hu : u = v₀
    · subst hu; simp only [if_true]; rw [hx0, sub_zero]
    · simp [hu]
  rw [hx']
  exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (hstep v)

/-- A face function with equal values across every side is constant. -/
theorem const_of_sides (e : Fin N.faces.length → ℚ) (he : ∀ s, e s.1 = e (T.opp s).1) (f g : Fin N.faces.length) :
    e f = e g := by
  induction T.conn f g with
  | refl => rfl
  | tail _ hst ih => obtain ⟨i, j, h⟩ := hst; rw [ih, he (_, i), h]

theorem ext_sides {K : Finset (Fin N.faces.length)} {w : K → ℚ} (hw : T.cobdK K w = 0) (s : Side N.faces.length) :
    ext K w s.1 = ext K w (T.opp s).1 := by
  classical
  have hr : ∀ r ∈ T.rK K, ext K w r.1 = ext K w (T.opp r).1 := by
    intro r hr
    have := congrFun hw ⟨r, hr⟩
    simp only [cobdK, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    linarith
  by_cases ht : s ∈ T.touch K
  · by_cases hR : T.Rep s
    · exact hr s (by simp [rK, ht, hR])
    · have := hr (T.opp s) (by simp only [rK, mem_filter]; exact ⟨T.mem_touch_opp.2 ht, (T.rep_opp s).2 hR⟩)
      rw [T.opp_opp] at this; exact this.symm
  · simp only [touch, mem_filter, mem_univ, true_and, not_or] at ht
    simp [ext, ht.1, ht.2]

theorem card_fun (K : Finset (Fin N.faces.length)) : Module.finrank ℚ (K → ℚ) = #K := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- **(L2)** A proper face set whose closure has a connected skeleton has `χ ≤ 1`. -/
theorem chi2_le (K : Finset (Fin N.faces.length)) (hK : ∃ f, f ∉ K) (hS : T.SkelConn K) : T.chi2 K ≤ 2 := by
  classical
  obtain ⟨g, hg⟩ := hK
  have hinj : LinearMap.ker (T.cobdK K) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    funext f
    have h1 := T.const_of_sides _ (T.ext_sides hw) f.1 g
    simp only [ext, f.2, dif_pos, hg, dif_neg, not_false_eq_true] at h1
    exact h1
  have hle : LinearMap.range (T.cobdK K) ≤ LinearMap.ker (T.bdK K) :=
    LinearMap.range_le_ker_iff.2 (LinearMap.ext fun w => T.bd_cobd K w)
  have hA := LinearMap.finrank_range_add_finrank_ker (T.cobdK K)
  have hB := LinearMap.finrank_range_add_finrank_ker (T.bdK K)
  rw [hinj, finrank_bot, card_fun] at hA
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hB
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_mono (T.ker_sum_le K hS)
  have hR := T.two_rK K
  rcases isEmpty_or_nonempty (T.verts K) with he | hne
  · have hK0 : K = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf; exact he.false ⟨_, T.mem_verts (c := (f, 0)) hf⟩
    subst hK0
    have : T.touch ∅ = ∅ := by simp [touch]
    have h' : T.verts ∅ = ∅ := by simp [verts]
    simp [chi2, this, h']
  obtain ⟨v₀⟩ := hne
  have h3 := finrank_ker_sumL (T.verts K) v₀
  rw [Fintype.card_coe] at h3
  simp only [chi2]
  omega

/-- **(L1)** On a sphere (`F + 4 = 2V`, every label occurring), every cycle is the coboundary of a face function. -/
theorem exact_cycle (hsurj : ∀ v, ∃ c, T.vert c = v) (hcount : N.faces.length + 4 = 2 * N.V)
    {z : Side N.faces.length → ℚ} (hanti : ∀ s, z (T.opp s) = -z s) (hdiv : ∀ v, T.dvg z v = 0) :
    ∃ w : Fin N.faces.length → ℚ, ∀ s, z s = w s.1 - w (T.opp s).1 := by
  classical
  set K : Finset (Fin N.faces.length) := univ
  have hV : T.verts K = univ := by
    rw [Finset.eq_univ_iff_forall]; intro v
    obtain ⟨c, rfl⟩ := hsurj v; exact T.mem_verts (mem_univ _)
  have hT : T.touch K = univ := by simp [touch, K]
  have hle : LinearMap.range (T.cobdK K) ≤ LinearMap.ker (T.bdK K) :=
    LinearMap.range_le_ker_iff.2 (LinearMap.ext fun w => T.bd_cobd K w)
  have hkerA : LinearMap.ker (T.cobdK K) ≤ Submodule.span ℚ {fun _ => 1} := by
    intro w hw
    rw [Submodule.mem_span_singleton]
    rcases isEmpty_or_nonempty K with he | hne
    · exact ⟨0, funext fun f => (he.false f).elim⟩
    obtain ⟨f₀⟩ := hne
    refine ⟨w f₀, funext fun f => ?_⟩
    have h1 := T.const_of_sides _ (T.ext_sides (LinearMap.mem_ker.1 hw)) f.1 f₀.1
    simp only [ext, f.2, f₀.2, dif_pos] at h1
    simp [h1]
  have hk1 : Module.finrank ℚ (LinearMap.ker (T.cobdK K)) ≤ 1 := by
    have := (Submodule.finrank_mono hkerA).trans (finrank_span_le_card ({fun _ => 1} : Set (K → ℚ)))
    simpa using this
  have hA := LinearMap.finrank_range_add_finrank_ker (T.cobdK K)
  have hB := LinearMap.finrank_range_add_finrank_ker (T.bdK K)
  rw [card_fun] at hA
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hB
  have hS : T.SkelConn K := T.skelConn_univ
  have h2 := Submodule.finrank_mono (T.ker_sum_le K hS)
  have hR := T.two_rK K
  rw [hT] at hR
  have hcard : #(univ : Finset (Side N.faces.length)) = 3 * N.faces.length := by
    simp [Finset.card_univ, Fintype.card_prod, mul_comm]
  obtain ⟨c₀⟩ : Nonempty (T.verts K) := by
    obtain ⟨c, _⟩ := hsurj ⟨0, by omega⟩
    exact ⟨⟨_, T.mem_verts (c := c) (mem_univ _)⟩⟩
  have h3 := finrank_ker_sumL (T.verts K) c₀
  rw [Fintype.card_coe] at h3
  have hVc : #(T.verts K) = N.V := by rw [hV, Finset.card_univ, Fintype.card_fin]
  have hK : #K = N.faces.length := by simp [K]
  have heq : LinearMap.range (T.cobdK K) = LinearMap.ker (T.bdK K) :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  set z' : T.rK K → ℚ := fun r => z r.1
  have hz' : z' ∈ LinearMap.ker (T.bdK K) := by
    rw [LinearMap.mem_ker]; funext v
    set h : Side N.faces.length → ℚ := fun s => z s * (if T.vert s = v.1 then 1 else 0) with hh
    have hd : ∑ s, h s = 0 := by
      have := hdiv v.1
      simp only [dvg, Finset.sum_filter] at this
      rw [← this]; refine Finset.sum_congr rfl fun s _ => ?_
      simp only [hh]; split_ifs <;> ring
    simp only [bdK, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, z']
    rw [Finset.sum_coe_sort (T.rK K) (fun r => z r * ((if T.vert (T.opp r) = v.1 then 1 else 0) -
      (if T.vert r = v.1 then 1 else 0)))]
    have hrK : T.rK K = univ.filter T.Rep := by simp [rK, hT]
    have e1 : ∀ r, z r * ((if T.vert (T.opp r) = v.1 then 1 else 0) - (if T.vert r = v.1 then 1 else 0)) =
        -h (T.opp r) - h r := by intro r; simp only [hh, hanti]; ring
    simp only [hrK, e1, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have h2 : ∑ r ∈ univ.filter T.Rep, h (T.opp r) = ∑ r ∈ univ.filter (fun s => ¬ T.Rep s), h r := by
      refine Finset.sum_nbij' T.opp T.opp ?_ ?_ ?_ ?_ ?_
      · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs ⊢
        exact fun h' => ((T.rep_opp s).1 h') hs
      · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact (T.rep_opp s).2 hs
      · intro s _; exact T.opp_opp s
      · intro s _; exact T.opp_opp s
      · intro s _; rfl
    have h4 := Finset.sum_filter_add_sum_filter_not univ T.Rep h
    rw [h2]; linarith
  rw [← heq] at hz'
  obtain ⟨w', hw'⟩ := hz'
  refine ⟨fun f => w' ⟨f, mem_univ f⟩, fun s => ?_⟩
  have key : ∀ r, T.Rep r → z r = w' ⟨r.1, mem_univ _⟩ - w' ⟨(T.opp r).1, mem_univ _⟩ := by
    intro r hr
    have := congrFun hw' ⟨r, by simp [rK, hT, hr]⟩
    simp only [cobdK, LinearMap.coe_mk, AddHom.coe_mk, ext, z'] at this
    rw [dif_pos (show r.1 ∈ K from mem_univ _), dif_pos (show (T.opp r).1 ∈ K from mem_univ _)] at this
    exact this.symm
  by_cases hr : T.Rep s
  · exact key s hr
  · have := key (T.opp s) ((T.rep_opp s).2 hr)
    rw [hanti, T.opp_opp] at this
    simp only
    linarith

end ITri

end IdealPrime.Core
