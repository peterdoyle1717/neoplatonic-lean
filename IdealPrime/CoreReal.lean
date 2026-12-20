import IdealPrime.CoreNet
import IdealPrime.AsmWitness
import IdealPrime.FirstProof

set_option linter.unusedSectionVars false

/-!
# The variational core, packet C13b: realizable coordinates, and the two theorems

G1 spec `notes/g1-specs/2026-11-07-idealprime-core-c13.md` (C13b). A constrained minimum of the energy with its
first-order conditions (`minimizer`, `kkt`) gives `Realizable N`, field by field (`nonempty_realizable`): the net
`T.tstar` (C13a), the lift `rlift` of a triple by its unique face (`tri_inj`), lengths and angles by `elen_tri` and
`cornerAng_tri`, the angle and cusp sums by `angSum_tstar` and `cuspLen_tstar`, gluing and the Delaunay condition at the
opposite side (a reversed match is `opp`, by `side_inj`). Then `realizableExistence`, and with the assembly
(`realizableAssembly`) `rivinExistence` and `idealPrime`, with no hypothesis.
-/

namespace IdealPrime.Core

open IdealPrime FixedSep Finset Real Fin.NatCast

namespace ITri

variable {N : Net} {lab : Z2 → Fin N.V} {vinf : Fin N.V} (T : ITri N lab vinf)

/-- The lifts of face `f`. -/
def flift (f : Fin N.faces.length) : Z2 × Z2 × Z2 := (T.lift f 0, T.lift f 1, T.lift f 2)

/-- The lift of a triple: that of its face, arbitrary off `T*`. -/
noncomputable def rlift (t : Fin N.V × Fin N.V × Fin N.V) : Z2 × Z2 × Z2 :=
  if h : ∃ f, T.tri f = t then T.flift h.choose else (0, 0, 0)

theorem rot3_flift (f : Fin N.faces.length) (i : ℕ) :
    rot3^[i] (T.flift f) = (T.lift f (i : Fin 3), T.lift f ((i : Fin 3) + 1), T.lift f ((i : Fin 3) + 2)) :=
  rot3_iter (T.lift f) i

theorem sum3 {M : Type*} [AddCommMonoid M] (φ : ℕ → M) : ((List.range 3).map φ).sum = ∑ i : Fin 3, φ i := by
  simp [List.range_succ, Fin.sum_univ_three, add_assoc]

theorem offInf_tri (f : Fin N.faces.length) : OffInf vinf (T.tri f) ↔ T.IsOff f := by
  unfold OffInf IsOff tri
  constructor
  · rintro ⟨h0, h1, h2⟩ i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro h; exact ⟨h 0, h 1, h 2⟩

section inj

variable (hinj : ∀ s s' : Side N.faces.length, T.vert s = T.vert s' →
    T.vert (s.1, s.2 + 1) = T.vert (s'.1, s'.2 + 1) → s = s')
include hinj

theorem rlift_tri (f : Fin N.faces.length) : T.rlift (T.tri f) = T.flift f := by
  have h : ∃ f', T.tri f' = T.tri f := ⟨f, rfl⟩
  rw [rlift, dif_pos h, T.tri_inj hinj h.choose_spec]

theorem elen_tri (u : Fin N.V → ℝ) (f : Fin N.faces.length) (i : ℕ) :
    elen u T.rlift (T.tri f) i = T.len u (f, (i : Fin 3)) := by
  unfold elen; rw [T.rlift_tri hinj, rot3_flift, rot3_tri]; rfl

theorem cornerAng_tri (u : Fin N.V → ℝ) (f : Fin N.faces.length) (i : ℕ) :
    cornerAng u T.rlift (T.tri f) i = T.ang u (f, (i : Fin 3)) := by
  unfold cornerAng ang triAng angOpp
  rw [T.elen_tri hinj, T.elen_tri hinj, T.elen_tri hinj, T.exp_x, T.exp_x, T.exp_x]
  push_cast
  congr 1; ring

theorem angSum_tstar (u : Fin N.V → ℝ) (v : Fin N.V) : angSum T.tstar u T.rlift vinf v = T.Θ u v := by
  classical
  unfold angSum Θ
  rw [tstar, List.map_ofFn, List.sum_ofFn, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun f _ => ?_
  simp only [Function.comp, T.offInf_tri, sum3, rot3_tri, T.cornerAng_tri hinj, Fin.cast_val_eq_self]
  by_cases hf : T.IsOff f
  · simp [hf]
  · simp [hf]

theorem cuspLen_tstar (v : Fin N.V) : cuspLen T.tstar T.rlift v =
    ∑ c ∈ univ.filter (fun c : Side N.faces.length => lab (T.lift c.1 c.2) = v),
      cornerLen (T.lift c.1 c.2) (T.lift c.1 (c.2 + 1)) (T.lift c.1 (c.2 + 2)) := by
  classical
  unfold cuspLen
  rw [tstar, List.map_ofFn, List.sum_ofFn, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun f _ => ?_
  simp only [Function.comp, sum3, rot3_tri, T.rlift_tri hinj, rot3_flift, Fin.cast_val_eq_self]
  rfl

end inj

theorem adjInf_tstar (v : Fin N.V) :
    AdjInf T.tstar vinf v ↔ ∃ s : Side N.faces.length, T.vert s = v ∧ T.vert (s.1, s.2 + 1) = vinf := by
  unfold AdjInf
  constructor
  · rintro ⟨t, ht, i, h1, h2⟩
    obtain ⟨f, rfl⟩ := T.mem_tstar.1 ht
    rw [rot3_tri] at h1 h2
    exact ⟨(f, i), h1, h2⟩
  · rintro ⟨⟨f, j⟩, h1, h2⟩
    refine ⟨T.tri f, T.mem_tstar.2 ⟨f, rfl⟩, j.val, ?_⟩
    rw [rot3_tri, Fin.cast_val_eq_self]
    exact ⟨h1, h2⟩

theorem fin3_ne_succ (i : Fin 3) : i ≠ i + 1 := by fin_cases i <;> decide

/-- **Realizable coordinates from a constrained minimum** satisfying the first-order conditions. -/
theorem nonempty_realizable {d₀ : Fin N.V × Fin N.V} (hP : N.IsPrimeSixNet) (hd₀ : d₀ ∈ N.dedges)
    {T : ITri N (IdealPrime.lab N d₀) vinf} {u : Fin N.V → ℝ} (hu0 : u vinf = 0) (hA : T.Adm u 1)
    (hm : PairMin (IdealPrime.lab N d₀) vinf u 1) (hLD : T.LD u)
    (hk : ∀ v, v ≠ vinf → (T.nSpoke v = 0 → T.Θ u v = 2 * π) ∧ (0 < T.nSpoke v → T.Θ u v ≤ π * (2 - T.nSpoke v))) :
    Nonempty (Realizable N) := by
  classical
  obtain ⟨hN, -, -, -, -, -⟩ := isPrimeSixNet_parts hP
  have h4 := four_le_of_closedOriented hN
  have hFV := faces_add_four hP
  obtain ⟨horb, hsurj⟩ := vertexOrb_prime T hP hd₀
  have hinj : ∀ s s' : Side N.faces.length, T.vert s = T.vert s' →
      T.vert (s.1, s.2 + 1) = T.vert (s'.1, s'.2 + 1) → s = s' :=
    fun _ _ ha hb => T.side_inj hP hd₀ hu0 hA hm hk ha hb
  have hloop := T.no_loop hsurj hFV hA.1 (fun v hv => (hk v hv).1)
  -- a reversed match is the opposite side
  have hrev : ∀ (f₁ f₂ : Fin N.faces.length) (i j : ℕ), (rot3^[j] (T.tri f₂)).1 = (rot3^[i] (T.tri f₁)).2.1 →
      (rot3^[j] (T.tri f₂)).2.1 = (rot3^[i] (T.tri f₁)).1 → (f₂, (j : Fin 3)) = T.opp (f₁, (i : Fin 3)) := by
    intro f₁ f₂ i j h1 h2
    rw [rot3_tri, rot3_tri] at h1 h2
    simp only at h1 h2
    exact hinj _ _ (h1.trans (T.vert_opp0 (f₁, (i : Fin 3))).symm) (h2.trans (T.vert_opp1 (f₁, (i : Fin 3))).symm)
  refine ⟨{
    lab := IdealPrime.lab N d₀
    farey := fareyLabelling hN hd₀
    T := T.tstar
    closed := T.closedOriented hinj hloop hsurj h4
    sphere := T.sphereLike hinj hloop hsurj h4 hFV horb
    lift := T.rlift
    isLift := ?_
    glue := ?_
    cusp := ?_
    vinf := vinf
    u := u
    unitInf := ?_
    tri := ?_
    flat := ?_
    convex := ?_
    delaunay := ?_ }⟩
  · intro t ht
    obtain ⟨f, rfl⟩ := T.mem_tstar.1 ht
    rw [T.rlift_tri hinj]
    exact ⟨T.prim f 0, T.prim f 1, T.prim f 2, rfl, rfl, rfl, T.ccw f 0, T.ccw f 1, T.ccw f 2⟩
  · intro t₁ ht₁ t₂ ht₂ i j h1 h2
    obtain ⟨f₁, rfl⟩ := T.mem_tstar.1 ht₁
    obtain ⟨f₂, rfl⟩ := T.mem_tstar.1 ht₂
    have hs := hrev f₁ f₂ i j h1 h2
    refine ⟨T.deck (f₁, i), T.deck_isDeck _, ?_⟩
    rw [T.rlift_tri hinj, T.rlift_tri hinj, rot3_flift, rot3_flift]
    simp only
    rw [show f₂ = (T.opp (f₁, (i : Fin 3))).1 from congrArg Prod.fst hs,
      show (j : Fin 3) = (T.opp (f₁, (i : Fin 3))).2 from congrArg Prod.snd hs]
    exact ⟨Or.inl (T.deck_fst _), Or.inr (T.deck_snd _)⟩
  · intro v
    rw [T.cuspLen_tstar hinj]
    exact T.cusp v
  · intro t ht i h
    obtain ⟨f, rfl⟩ := T.mem_tstar.1 ht
    rw [T.elen_tri hinj]
    rw [rot3_tri] at h
    rcases h with h | h
    · have hsp : T.IsSpoke (T.opp (f, (i : Fin 3))) := by
        refine ⟨?_, ?_⟩
        · rw [T.vert_opp0]
          exact fun h' => fin3_ne_succ _ (T.oneInf f _ _ h h')
        · rw [T.vert_opp1]; exact h
      rw [← T.len_opp' u]
      exact hA.2 _ hsp
    · refine hA.2 _ ⟨fun h' => fin3_ne_succ _ (T.oneInf f _ _ h' h), h⟩
  · intro t ht hoff i
    obtain ⟨f, rfl⟩ := T.mem_tstar.1 ht
    have := T.tri3_rot (hA.1 f ((T.offInf_tri f).1 hoff)) (i : Fin 3)
    rw [T.elen_tri hinj, T.elen_tri hinj, T.elen_tri hinj]
    push_cast
    linarith [this.2.2.2.2.1]
  · intro v hv hadj
    rw [T.angSum_tstar hinj]
    refine (hk v hv).1 ?_
    by_contra h0
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
    simp only [mem_filter, mem_univ, true_and] at hs
    exact hadj ((T.adjInf_tstar v).2 ⟨s, hs.2, hs.1.2⟩)
  · intro v hadj
    obtain ⟨s, hs1, hs2⟩ := (T.adjInf_tstar v).1 hadj
    have hv : v ≠ vinf := fun h => hloop s (hs2.trans (h ▸ hs1).symm)
    have hpos : 0 < T.nSpoke v := Finset.card_pos.2 ⟨s, by simp only [mem_filter, mem_univ, true_and]; exact ⟨⟨hs1 ▸ hv, hs2⟩, hs1⟩⟩
    rw [T.angSum_tstar hinj]
    have h1 : (1 : ℝ) ≤ T.nSpoke v := by exact_mod_cast hpos
    nlinarith [(hk v hv).2 hpos, pi_pos]
  · intro t₁ ht₁ t₂ ht₂ ho₁ ho₂ i j h1 h2
    obtain ⟨f₁, rfl⟩ := T.mem_tstar.1 ht₁
    obtain ⟨f₂, rfl⟩ := T.mem_tstar.1 ht₂
    have hs := hrev f₁ f₂ i j h1 h2
    have ho₂' : T.IsOff (T.opp (f₁, (i : Fin 3))).1 := by
      rw [← congrArg Prod.fst hs]; exact (T.offInf_tri f₂).1 ho₂
    rw [T.cornerAng_tri hinj, T.cornerAng_tri hinj]
    push_cast
    rw [show f₂ = (T.opp (f₁, (i : Fin 3))).1 from congrArg Prod.fst hs,
      show (j : Fin 3) = (T.opp (f₁, (i : Fin 3))).2 from congrArg Prod.snd hs]
    exact hLD (f₁, i) ((T.offInf_tri f₁).1 ho₁) ho₂'

end ITri

end IdealPrime.Core

namespace IdealPrime

open FixedSep Core

/-- **The variational core**: every prime 6-net has realizable coordinates. -/
theorem realizableExistence : RealizableExistence := by
  intro N hP
  obtain ⟨hN, -, -, -, -, -⟩ := isPrimeSixNet_parts hP
  have hV : 0 < N.V := by have := four_le_of_closedOriented hN; omega
  obtain ⟨f, hf, -⟩ := exists_face_of_closedOriented hN ⟨0, hV⟩
  have hd₀ : (f.1, f.2.1) ∈ N.dedges := List.mem_flatMap.2 ⟨f, hf, by simp⟩
  obtain ⟨T, u, hu0, hA, hm, hLD, hmin⟩ := minimizer hP hd₀ ⟨0, hV⟩
  exact ITri.nonempty_realizable hP hd₀ hu0 hA hm hLD fun v hv => ITri.kkt hP hd₀ hu0 hA hm hLD hmin hv

/-- **Rivin's existence theorem** for prime 6-nets, with no hypothesis. -/
theorem rivinExistence : RivinExistence := rivinExistence_of_core realizableExistence realizableAssembly

/-- **The ideal prime theorem**, with no hypothesis. -/
theorem idealPrime : IdealPrimeTarget := idealPrime_first rivinExistence

end IdealPrime

