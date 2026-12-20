import IdealPrime.CoreKKT
import IdealPrime.CoreOrb

/-!
# The variational core, packet C10 (second part): eliminating the spokes, the first-order conditions

G1 spec `notes/g1-specs/2026-11-07-idealprime-core-c10.md` with its verdict. The general flip (`flip_vert`,
`flip_x_other`, `flip_len_gj`, ...: C5's `offFlip` lemmas with `hnew` explicit). The spoke flip at a spoke
`s = v → vinf` with far neighbour `w ≠ v` (`hfg_spoke`, `hnew_spoke`): the new off face `g = (a, v, w)`
(`spFlip_isOff`), the energy change `2 triF(g) − 2π x(diagonal)` (`spFlip_energy`), spokes carried by `ψ`
(`spFlip_spoke`, `spFlip_spoke_back`, `spFlip_nSpoke`), the new face flat when the spokes have length `1`
(`spFlip_degenerate`, Ptolemy) and strict with energy change `≤ ε t` along `u_t` (`spFlip_line`, C10's (G)). Such a
spoke exists by the vertex orbits (`exists_good_spoke`); iterated, the spokes at `v` are eliminated
(`eliminate`). At a minimizer with a spoke at `v` and one elsewhere, `c_v ≥ 0` (`coef_nonneg`). With the first
part: `kkt`.
-/

set_option linter.unusedSectionVars false

namespace IdealPrime.Core

open IdealPrime FixedSep Real Finset Filter Topology

namespace ITri

variable {N : Net} {lab : Z2 → Fin N.V} {vinf : Fin N.V} (T : ITri N lab vinf)

theorem vert_add3' (c : Side N.faces.length) : T.vert (c.1, c.2 + 2 + 1) = T.vert c := by
  rw [f3_add21]

/-- The third corner of a face with a `vinf` corner is off `vinf`. -/
theorem vert_ne_inf {f : Fin N.faces.length} {i k : Fin 3} (hi : T.vert (f, i) = vinf) (hk : k ≠ i) :
    T.vert (f, k) ≠ vinf := fun h => hk (T.oneInf f k i h hi)

/-! ### The general flip (C5's `offFlip` lemmas, with `hnew` explicit) -/

section gflip

variable {s : Side N.faces.length} (hfg : (T.opp s).1 ≠ s.1)
  (hnew : ¬ (lab (T.lift s.1 (s.2 + 2)) = vinf ∧ lab (T.lift (T.opp s).1 ((T.opp s).2 + 2)) = vinf))
include hfg

theorem flip_vert {y : Side N.faces.length} (h3 : y ≠ ((T.opp s).1, (T.opp s).2 + 2)) (h4 : y ≠ (s.1, s.2 + 2)) :
    (T.flip s hfg hnew).vert y = T.vert (T.fPsi s y) ∧
      (T.flip s hfg hnew).vert (y.1, y.2 + 1) = T.vert ((T.fPsi s y).1, (T.fPsi s y).2 + 1) := by
  obtain ⟨t1, t2⟩ := T.transport hfg h3 h4
  have hM := T.fM_isDeck (s := s) y
  simp only [vert, flip_lift, t1, t2, hM.2 _ (T.prim _ _)]
  trivial

theorem flip_x {u : Fin N.V → ℝ} {y : Side N.faces.length} (h3 : y ≠ ((T.opp s).1, (T.opp s).2 + 2))
    (h4 : y ≠ (s.1, s.2 + 2)) : (T.flip s hfg hnew).x u y = T.x u (T.fPsi s y) := by
  unfold x; rw [T.flip_len_outer hfg _ u h3 h4]

theorem flip_vert_other {h : Fin N.faces.length} (h1 : h ≠ s.1) (h2 : h ≠ (T.opp s).1) (k : Fin 3) :
    (T.flip s hfg hnew).vert (h, k) = T.vert (h, k) := by
  simp only [vert, flip_lift, T.fLift_other h1 h2]

theorem flip_len_other (u : Fin N.V → ℝ) {h : Fin N.faces.length} (h1 : h ≠ s.1) (h2 : h ≠ (T.opp s).1)
    (k : Fin 3) : (T.flip s hfg hnew).len u (h, k) = T.len u (h, k) := by
  simp only [len, st, en, flip_lift, T.fLift_other h1 h2]

theorem flip_x_other (u : Fin N.V → ℝ) {h : Fin N.faces.length} (h1 : h ≠ s.1) (h2 : h ≠ (T.opp s).1)
    (k : Fin 3) : (T.flip s hfg hnew).x u (h, k) = T.x u (h, k) := by
  unfold x; rw [T.flip_len_other hfg hnew u h1 h2]

theorem flip_faceF_other (u : Fin N.V → ℝ) {h : Fin N.faces.length} (h1 : h ≠ s.1) (h2 : h ≠ (T.opp s).1) :
    (T.flip s hfg hnew).faceF u h = T.faceF u h := by
  unfold faceF; simp only [T.flip_x_other hfg hnew u h1 h2]

theorem flip_vert_fi : (T.flip s hfg hnew).vert s = T.vert ((T.opp s).1, (T.opp s).2 + 2) := by
  simp only [vert, flip_lift, T.fLift_fi hfg, T.fD_lab]

theorem flip_vert_f {k : Fin 3} (hk : k ≠ s.2) : (T.flip s hfg hnew).vert (s.1, k) = T.vert (s.1, k) := by
  simp only [vert, flip_lift, T.fLift_f hfg hk]

theorem flip_vert_gj : (T.flip s hfg hnew).vert (T.opp s) = T.vert (s.1, s.2 + 2) := by
  simp only [vert, flip_lift, T.fLift_gj hfg, T.fX_lab]

theorem flip_vert_g {k : Fin 3} (hk : k ≠ (T.opp s).2) :
    (T.flip s hfg hnew).vert ((T.opp s).1, k) = T.vert ((T.opp s).1, k) := by
  simp only [vert, flip_lift, T.fLift_g hfg hk]

theorem flip_len_gj (u : Fin N.V → ℝ) : (T.flip s hfg hnew).len u (T.opp s) = T.len u (s.1, s.2 + 2) := by
  rw [T.flip_len_outer hfg _ u (T.d4 hfg).symm (T.d6 hfg), T.psi_opp hfg]

theorem flip_len_g1 (u : Fin N.V → ℝ) :
    (T.flip s hfg hnew).len u ((T.opp s).1, (T.opp s).2 + 1) = T.len u ((T.opp s).1, (T.opp s).2 + 1) := by
  rw [T.flip_len_outer hfg _ u (T.g1_ne3 hfg) (T.g1_ne4 hfg), T.psi_g1 hfg]

theorem flip_len_g2 (u : Fin N.V → ℝ) :
    (T.flip s hfg hnew).len u ((T.opp s).1, (T.opp s).2 + 2) = (T.flip s hfg hnew).len u (s.1, s.2 + 2) := by
  rw [← (T.flip s hfg hnew).len_opp' u (s.1, s.2 + 2), flip_opp, T.fOpp_f2 hfg]

end gflip

section spokeflip

variable {s : Side N.faces.length} (hs : T.IsSpoke s)
include hs

theorem spoke_g0 : T.vert (T.opp s) = vinf := by rw [T.vert_opp]; exact hs.2

theorem spoke_f2 : T.vert (s.1, s.2 + 2) ≠ vinf := T.vert_ne_inf hs.2 (fin3_add1_ne_add2 _).symm

theorem spoke_g2 : T.vert ((T.opp s).1, (T.opp s).2 + 2) ≠ vinf := T.vert_ne_inf (T.spoke_g0 hs) (fin3_ne_add2 _).symm

theorem hnew_spoke : ¬ (lab (T.lift s.1 (s.2 + 2)) = vinf ∧ lab (T.lift (T.opp s).1 ((T.opp s).2 + 2)) = vinf) :=
  fun h => T.spoke_f2 hs h.1

/-- The two faces at a spoke differ unless its far neighbour is its own label. -/
theorem hfg_spoke (hw : T.vert ((T.opp s).1, (T.opp s).2 + 2) ≠ T.vert s) : (T.opp s).1 ≠ s.1 := by
  intro h
  have h0 := T.spoke_g0 hs
  have hj : (T.opp s).2 = s.2 + 1 := T.oneInf s.1 _ _ (by rw [← h]; exact h0) hs.2
  apply hw
  have : ((T.opp s).1, (T.opp s).2 + 2) = (s.1, s.2) := by
    rw [h, hj, fin3_add12]
  rw [this]

variable (hfg : (T.opp s).1 ≠ s.1)
include hfg

/-- The new off face is `g = (a, v, w)`; `f = (w, vinf, a)` still meets `vinf`. -/
theorem spFlip_isOff (h : Fin N.faces.length) :
    (T.flip s hfg (T.hnew_spoke hs)).IsOff h ↔ T.IsOff h ∨ h = (T.opp s).1 := by
  by_cases h1 : h = s.1
  · subst h1
    have n1 : ¬ (T.flip s hfg (T.hnew_spoke hs)).IsOff s.1 := fun hh => hh (s.2 + 1) (by
      rw [T.flip_vert_f hfg _ (fin3_ne_add1 _).symm]; exact hs.2)
    have n2 : ¬ T.IsOff s.1 := fun hh => hh (s.2 + 1) hs.2
    exact ⟨fun hh => (n1 hh).elim, fun hh => hh.elim (fun h' => (n2 h').elim) fun h' => (hfg h'.symm).elim⟩
  by_cases h2 : h = (T.opp s).1
  · subst h2
    refine ⟨fun _ => Or.inr rfl, fun _ k => ?_⟩
    rcases fin3_cases3 (T.opp s).2 k with rfl | rfl | rfl
    · rw [Prod.mk.eta, T.flip_vert_gj hfg]; exact T.spoke_f2 hs
    · rw [T.flip_vert_g hfg _ (fin3_ne_add1 _).symm, T.vert_opp1]; exact hs.1
    · rw [T.flip_vert_g hfg _ (fin3_ne_add2 _).symm]; exact T.spoke_g2 hs
  simp only [IsOff, T.flip_vert_other hfg _ h1 h2, h2, or_false]

theorem spFlip_sum_faces (u : Fin N.V → ℝ) :
    ∑ h ∈ univ.filter (T.flip s hfg (T.hnew_spoke hs)).IsOff, (T.flip s hfg (T.hnew_spoke hs)).faceF u h =
      ∑ h ∈ univ.filter T.IsOff, T.faceF u h + (T.flip s hfg (T.hnew_spoke hs)).faceF u (T.opp s).1 := by
  have hg : ¬ T.IsOff (T.opp s).1 := fun hh => hh (T.opp s).2 (T.spoke_g0 hs)
  have hfil : univ.filter (T.flip s hfg (T.hnew_spoke hs)).IsOff = insert (T.opp s).1 (univ.filter T.IsOff) := by
    ext h; simp only [mem_filter, mem_univ, true_and, mem_insert, T.spFlip_isOff hs hfg h]; tauto
  rw [hfil, Finset.sum_insert (by simpa using hg), add_comm]
  congr 1
  refine Finset.sum_congr rfl fun h hh => ?_
  have hh' := (mem_filter.1 hh).2
  exact T.flip_faceF_other hfg _ u (fun e => (e ▸ hh') (s.2 + 1) hs.2)
    (fun e => hg (e ▸ hh'))

theorem spFlip_sum_sides (u : Fin N.V → ℝ) :
    ∑ y ∈ univ.filter (T.flip s hfg (T.hnew_spoke hs)).IsOffSide, (T.flip s hfg (T.hnew_spoke hs)).x u y =
      ∑ y ∈ univ.filter T.IsOffSide, T.x u y + 2 * (T.flip s hfg (T.hnew_spoke hs)).x u (s.1, s.2 + 2) := by
  set T' := T.flip s hfg (T.hnew_spoke hs)
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (T.fPsi s)]
  have key : ∑ z, ((if T'.IsOffSide (T.fPsi s z) then T'.x u (T.fPsi s z) else 0) -
      (if T.IsOffSide z then T.x u z else 0)) = 2 * T'.x u (s.1, s.2 + 2) := by
    rw [Finset.sum_eq_add_of_mem s (T.opp s) (mem_univ _) (mem_univ _) (T.d2 hfg)]
    · have o1 : T'.IsOffSide ((T.opp s).1, (T.opp s).2 + 2) := by
        refine ⟨?_, ?_⟩
        · rw [T.flip_vert_g hfg _ (fin3_ne2 _)]; exact T.spoke_g2 hs
        · simp only; rw [f3_add21, Prod.mk.eta, T.flip_vert_gj hfg]; exact T.spoke_f2 hs
      have o2 : T'.IsOffSide (s.1, s.2 + 2) := by
        refine ⟨?_, ?_⟩
        · rw [T.flip_vert_f hfg _ (fin3_ne2 _)]; exact T.spoke_f2 hs
        · simp only; rw [f3_add21, Prod.mk.eta, T.flip_vert_fi hfg]; exact T.spoke_g2 hs
      have o3 : ¬ T.IsOffSide s := fun h => h.2 hs.2
      have o4 : ¬ T.IsOffSide (T.opp s) := fun h => h.1 (T.spoke_g0 hs)
      rw [T.psi_s hfg, T.psi_opp hfg, if_pos o1, if_pos o2, if_neg o3, if_neg o4]
      have : T'.x u ((T.opp s).1, (T.opp s).2 + 2) = T'.x u (s.1, s.2 + 2) := by
        unfold x; rw [T.flip_len_g2 hfg]
      rw [this]; ring
    · intro z _ hz
      have h3 : T.fPsi s z ≠ ((T.opp s).1, (T.opp s).2 + 2) := fun e => hz.1 (by
        rw [← T.psi_psi hfg z, e, T.psi_g2 hfg])
      have h4 : T.fPsi s z ≠ (s.1, s.2 + 2) := fun e => hz.2 (by
        rw [← T.psi_psi hfg z, e, T.psi_f2 hfg])
      obtain ⟨v1, v2⟩ := T.flip_vert hfg (T.hnew_spoke hs) h3 h4
      rw [T.psi_psi hfg] at v1 v2
      have hx := T.flip_x hfg (T.hnew_spoke hs) (u := u) h3 h4
      rw [T.psi_psi hfg] at hx
      have : T'.IsOffSide (T.fPsi s z) ↔ T.IsOffSide z := by unfold IsOffSide; rw [v1, v2]
      by_cases hz' : T.IsOffSide z
      · rw [if_pos (this.2 hz'), if_pos hz', hx, sub_self]
      · rw [if_neg (fun h => hz' (this.1 h)), if_neg hz', sub_self]
  rw [Finset.sum_sub_distrib] at key; linarith

/-- **(energy)** The spoke flip adds `2 triF(g) − 2π x(diagonal)`. -/
theorem spFlip_energy (u : Fin N.V → ℝ) :
    (T.flip s hfg (T.hnew_spoke hs)).energy u = T.energy u +
      2 * (T.flip s hfg (T.hnew_spoke hs)).faceF u (T.opp s).1 -
      2 * π * (T.flip s hfg (T.hnew_spoke hs)).x u ((T.opp s).1, (T.opp s).2 + 2) := by
  have : (T.flip s hfg (T.hnew_spoke hs)).x u ((T.opp s).1, (T.opp s).2 + 2) =
      (T.flip s hfg (T.hnew_spoke hs)).x u (s.1, s.2 + 2) := by unfold x; rw [T.flip_len_g2 hfg]
  unfold energy
  rw [T.spFlip_sum_faces hs hfg, T.spFlip_sum_sides hs hfg, this]; ring

/-- **(spokes)** A spoke of the flipped triangulation is an outer side, carried by `ψ` to a spoke of `T`. -/
theorem spFlip_spoke {y : Side N.faces.length} (hy : (T.flip s hfg (T.hnew_spoke hs)).IsSpoke y) :
    y ≠ ((T.opp s).1, (T.opp s).2 + 2) ∧ y ≠ (s.1, s.2 + 2) ∧ T.IsSpoke (T.fPsi s y) ∧
      (T.flip s hfg (T.hnew_spoke hs)).vert y = T.vert (T.fPsi s y) := by
  have h3 : y ≠ ((T.opp s).1, (T.opp s).2 + 2) := by
    rintro rfl
    have := hy.2; simp only at this
    rw [f3_add21, Prod.mk.eta, T.flip_vert_gj hfg] at this; exact T.spoke_f2 hs this
  have h4 : y ≠ (s.1, s.2 + 2) := by
    rintro rfl
    have := hy.2; simp only at this
    rw [f3_add21, Prod.mk.eta, T.flip_vert_fi hfg] at this; exact T.spoke_g2 hs this
  obtain ⟨v1, v2⟩ := T.flip_vert hfg (T.hnew_spoke hs) h3 h4
  refine ⟨h3, h4, ?_, v1⟩
  unfold IsSpoke at hy ⊢; rw [v1, v2] at hy; exact hy

theorem spFlip_spoke_back {z : Side N.faces.length} (hz : T.IsSpoke z) (hzs : z ≠ s) :
    (T.flip s hfg (T.hnew_spoke hs)).IsSpoke (T.fPsi s z) ∧
      (T.flip s hfg (T.hnew_spoke hs)).vert (T.fPsi s z) = T.vert z := by
  have h3 : T.fPsi s z ≠ ((T.opp s).1, (T.opp s).2 + 2) := fun e => hzs (by
    rw [← T.psi_psi hfg z, e, T.psi_g2 hfg])
  have h4 : T.fPsi s z ≠ (s.1, s.2 + 2) := fun e => by
    have : z = T.opp s := by rw [← T.psi_psi hfg z, e, T.psi_f2 hfg]
    exact hz.1 (this ▸ T.spoke_g0 hs)
  obtain ⟨v1, v2⟩ := T.flip_vert hfg (T.hnew_spoke hs) h3 h4
  rw [T.psi_psi hfg] at v1 v2
  exact ⟨by unfold IsSpoke; rw [v1, v2]; exact hz, v1⟩

theorem spFlip_len_spoke (u : Fin N.V → ℝ) {y : Side N.faces.length}
    (hy : (T.flip s hfg (T.hnew_spoke hs)).IsSpoke y) :
    (T.flip s hfg (T.hnew_spoke hs)).len u y = T.len u (T.fPsi s y) := by
  obtain ⟨h3, h4, -⟩ := T.spFlip_spoke hs hfg hy
  exact T.flip_len_outer hfg _ u h3 h4

/-- The spoke count at `v` drops. -/
theorem spFlip_nSpoke : (T.flip s hfg (T.hnew_spoke hs)).nSpoke (T.vert s) < T.nSpoke (T.vert s) := by
  have hmem : s ∈ univ.filter (fun y => T.IsSpoke y ∧ T.vert y = T.vert s) := by simp [hs]
  have hle : (T.flip s hfg (T.hnew_spoke hs)).nSpoke (T.vert s) ≤
      ((univ.filter (fun y => T.IsSpoke y ∧ T.vert y = T.vert s)).erase s).card := by
    unfold nSpoke
    refine Finset.card_le_card_of_injOn (T.fPsi s) (fun y hy => ?_) (T.fPsi s).injective.injOn
    obtain ⟨hy1, hy2⟩ := (mem_filter.1 hy).2
    obtain ⟨h3, -, hsp, hv⟩ := T.spFlip_spoke hs hfg hy1
    refine mem_erase.2 ⟨fun e => h3 ?_, mem_filter.2 ⟨mem_univ _, hsp, hv ▸ hy2⟩⟩
    rw [← T.psi_psi hfg y, e, T.psi_s hfg]
  rw [card_erase_of_mem hmem] at hle
  have e : T.nSpoke (T.vert s) = (univ.filter (fun y => T.IsSpoke y ∧ T.vert y = T.vert s)).card := rfl
  have := card_pos.2 ⟨s, hmem⟩
  rw [e]; omega

/-- **(degenerate)** With all spokes of length `1`, the new off face is flat: its diagonal is the sum. -/
theorem spFlip_degenerate {u : Fin N.V → ℝ} (hlen : ∀ y, T.IsSpoke y → T.len u y = 1) :
    (T.flip s hfg (T.hnew_spoke hs)).len u ((T.opp s).1, (T.opp s).2 + 2) =
      (T.flip s hfg (T.hnew_spoke hs)).len u (T.opp s) +
      (T.flip s hfg (T.hnew_spoke hs)).len u ((T.opp s).1, (T.opp s).2 + 1) := by
  have hP := T.flip_len_diag hfg (T.hnew_spoke hs) u
  have l1 : T.len u (s.1, s.2 + 1) = 1 := by
    rw [← T.len_opp' u (s.1, s.2 + 1)]
    refine hlen _ ⟨?_, ?_⟩
    · rw [T.vert_opp]; simp only; rw [fin3_add11]; exact T.spoke_f2 hs
    · rw [T.vert_opp1]; exact hs.2
  have l2 : T.len u ((T.opp s).1, (T.opp s).2 + 2) = 1 :=
    hlen _ ⟨T.spoke_g2 hs, by simp only; rw [f3_add21, Prod.mk.eta]; exact T.spoke_g0 hs⟩
  rw [hlen s hs, l1, l2] at hP
  rw [T.flip_len_g2 hfg, T.flip_len_gj hfg, T.flip_len_g1 hfg]; linarith

/-- **(slopes)** Along `u_t = u + t e_v`, the new face is strict for small `t > 0`, and the energy change
`2 triF − 2π x(diagonal)` is at most `ε t`. -/
theorem spFlip_line {u : Fin N.V → ℝ} (hw : T.vert ((T.opp s).1, (T.opp s).2 + 2) ≠ T.vert s)
    (hlen : ∀ y, T.IsSpoke y → T.len u y = 1) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), (T.flip s hfg (T.hnew_spoke hs)).Strict
        (u + t • (Pi.single (T.vert s) 1 : Fin N.V → ℝ)) (T.opp s).1) ∧
      ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        2 * (T.flip s hfg (T.hnew_spoke hs)).faceF (u + t • (Pi.single (T.vert s) 1 : Fin N.V → ℝ)) (T.opp s).1 -
          2 * π * (T.flip s hfg (T.hnew_spoke hs)).x (u + t • (Pi.single (T.vert s) 1 : Fin N.V → ℝ))
            ((T.opp s).1, (T.opp s).2 + 2) ≤ ε * t := by
  set T' := T.flip s hfg (T.hnew_spoke hs) with hT'
  set e : Fin N.V → ℝ := Pi.single (T.vert s) 1 with he
  set d := e (T.vert (s.1, s.2 + 2))
  have e1 : e (T.vert s) = 1 := Pi.single_eq_same _ _
  have e0 : e (T.vert ((T.opp s).1, (T.opp s).2 + 2)) = 0 := Pi.single_eq_of_ne hw _
  have hd : 0 ≤ d ∧ d ≤ 1 := by
    simp only [d, he, Pi.single_apply]; split_ifs <;> norm_num
  have l1 : ∀ t : ℝ, T'.x (u + t • e) (T.opp s) = T'.x u (T.opp s) + t * ((d + 1) / 2) := fun t => by
    rw [T'.x_line, hT', T.flip_vert_gj hfg, T.flip_vert_g hfg _ (fin3_ne_add1 _).symm, T.vert_opp1, e1]
  have l2 : ∀ t : ℝ, T'.x (u + t • e) ((T.opp s).1, (T.opp s).2 + 1) =
      T'.x u ((T.opp s).1, (T.opp s).2 + 1) + t * ((1 + 0) / 2) := fun t => by
    rw [T'.x_line]; simp only
    rw [fin3_add11, hT', T.flip_vert_g hfg _ (fin3_ne_add1 _).symm, T.flip_vert_g hfg _ (fin3_ne_add2 _).symm,
      T.vert_opp1, e1, e0]
  have l3 : ∀ t : ℝ, T'.x (u + t • e) ((T.opp s).1, (T.opp s).2 + 2) =
      T'.x u ((T.opp s).1, (T.opp s).2 + 2) + t * ((0 + d) / 2) := fun t => by
    rw [T'.x_line]; simp only
    rw [f3_add21, Prod.mk.eta, hT', T.flip_vert_g hfg _ (fin3_ne_add2 _).symm, T.flip_vert_gj hfg, e0]
  have hdeg : exp (T'.x u ((T.opp s).1, (T.opp s).2 + 2)) =
      exp (T'.x u (T.opp s)) + exp (T'.x u ((T.opp s).1, (T.opp s).2 + 1)) := by
    rw [T'.exp_x, T'.exp_x, T'.exp_x, hT']; exact T.spFlip_degenerate hs hfg hlen
  have hκ : exp (T'.x u ((T.opp s).1, (T.opp s).2 + 2)) * ((0 + d) / 2) <
      exp (T'.x u (T.opp s)) * ((d + 1) / 2) + exp (T'.x u ((T.opp s).1, (T.opp s).2 + 1)) * ((1 + 0) / 2) := by
    rw [hdeg]
    have := exp_pos (T'.x u (T.opp s)); have := exp_pos (T'.x u ((T.opp s).1, (T.opp s).2 + 1))
    nlinarith [hd.1, hd.2]
  refine ⟨?_, fun ε hε => ?_⟩
  · filter_upwards [deg_face_strict hdeg hκ] with t ht
    apply T'.strict_of_rot (T.opp s).2
    rw [Prod.mk.eta, l1, l2, l3]; exact ht
  · filter_upwards [deg_face_small hdeg hκ hε] with t ht
    rw [T'.faceF_rot _ _ (T.opp s).2, Prod.mk.eta, l1, l2, l3]; exact ht

end spokeflip

section good
variable {d₀ : Fin N.V × Fin N.V} (T : ITri N (IdealPrime.lab N d₀) vinf) (hN : N.ClosedOriented)
  (hd₀ : d₀ ∈ N.dedges) (hL : ∀ w, N.linkCycleB w = true)
include hN hd₀ hL

/-- **(E)** If `v` and some other label carry spokes, some spoke at `v` has its far neighbour `w ≠ v`. -/
theorem exists_good_spoke {v : Fin N.V} (h1 : ∃ y, T.IsSpoke y ∧ T.vert y = v)
    (h2 : ∃ y, T.IsSpoke y ∧ T.vert y ≠ v) :
    ∃ s, T.IsSpoke s ∧ T.vert s = v ∧ T.vert ((T.opp s).1, (T.opp s).2 + 2) ≠ v := by
  by_contra hno
  push Not at hno
  obtain ⟨y₁, hy₁, hv₁⟩ := h1
  obtain ⟨y₂, hy₂, hv₂⟩ := h2
  have hvi : v ≠ vinf := hv₁ ▸ hy₁.1
  -- corners at `vinf` whose spoke `(c.1, c.2+2)` is at `v` are carried by `σ` to such corners
  have step : ∀ c : Side N.faces.length, T.vert c = vinf → T.vert (c.1, c.2 + 2) = v →
      T.vert (T.sig c) = vinf ∧ T.vert ((T.sig c).1, (T.sig c).2 + 2) = v := by
    intro c hc hq
    refine ⟨by rw [T.vert_sig]; exact hc, ?_⟩
    have hsp : T.IsSpoke (c.1, c.2 + 2) := ⟨hq ▸ hvi, by simp only; rw [f3_add21]; exact hc⟩
    have := hno _ hsp hq
    rwa [T.sig_apply, prevS, fin3_sub1]
  have orb : ∀ n : ℕ, T.vert ((T.sig ^ n) (y₁.1, y₁.2 + 1)) = vinf ∧
      T.vert (((T.sig ^ n) (y₁.1, y₁.2 + 1)).1, ((T.sig ^ n) (y₁.1, y₁.2 + 1)).2 + 2) = v := by
    intro n
    induction n with
    | zero => exact ⟨hy₁.2, by simp only [pow_zero, Equiv.Perm.one_apply]; rw [fin3_add12, Prod.mk.eta]; exact hv₁⟩
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact step _ ih.1 ih.2
  have hsc : T.sig.SameCycle (y₁.1, y₁.2 + 1) (y₂.1, y₂.2 + 1) :=
    (T.vertexOrb hN hd₀ hL _ _).2 (hy₁.2.trans hy₂.2.symm)
  obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
  have := (orb n).2
  rw [hn] at this; simp only at this
  rw [fin3_add12, Prod.mk.eta] at this
  exact hv₂ this

/-- **(I)** The spokes at `v` are eliminated, one flip at a time, at an energy cost `o(t)` along `u_t`. -/
theorem eliminate (u : Fin N.V → ℝ) (v : Fin N.V) :
    ∀ (n : ℕ) (U : ITri N (IdealPrime.lab N d₀) vinf), U.nSpoke v = n →
      (∀ y, U.IsSpoke y → U.len u y = 1) → (∃ y, U.IsSpoke y ∧ U.vert y ≠ v) →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ f, U.IsOff f → U.Strict (u + t • (Pi.single v 1 : Fin N.V → ℝ)) f) →
      ∀ ε > 0, ∃ U' : ITri N (IdealPrime.lab N d₀) vinf, U'.nSpoke v = 0 ∧
        (∀ y, U'.IsSpoke y → U'.len u y = 1) ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ f, U'.IsOff f → U'.Strict (u + t • (Pi.single v 1 : Fin N.V → ℝ)) f) ∧
          U'.energy (u + t • (Pi.single v 1 : Fin N.V → ℝ)) ≤
            U.energy (u + t • (Pi.single v 1 : Fin N.V → ℝ)) + ε * t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hn hlen hoth hS ε hε
  by_cases h0 : n = 0
  · refine ⟨U, hn.trans h0, hlen, ?_⟩
    filter_upwards [hS, self_mem_nhdsWithin] with t ht htpos
    exact ⟨ht, by have : 0 < ε * t := mul_pos hε htpos; linarith⟩
  obtain ⟨y₀, hy₀⟩ : (univ.filter fun y => U.IsSpoke y ∧ U.vert y = v).Nonempty :=
    card_pos.1 (by change 0 < U.nSpoke v; omega)
  obtain ⟨s, hs, hsv, hw⟩ := U.exists_good_spoke hN hd₀ hL ⟨y₀, (mem_filter.1 hy₀).2⟩ hoth
  subst hsv
  have hfg := U.hfg_spoke hs hw
  set U₁ := U.flip s hfg (U.hnew_spoke hs) with hU₁
  have hn₁ : U₁.nSpoke (U.vert s) < n := hn ▸ U.spFlip_nSpoke hs hfg
  have hlen₁ : ∀ y, U₁.IsSpoke y → U₁.len u y = 1 := fun y hy => by
    rw [hU₁, U.spFlip_len_spoke hs hfg u hy]; exact hlen _ (U.spFlip_spoke hs hfg hy).2.2.1
  have hoth₁ : ∃ y, U₁.IsSpoke y ∧ U₁.vert y ≠ U.vert s := by
    obtain ⟨y, hy, hyv⟩ := hoth
    obtain ⟨b1, b2⟩ := U.spFlip_spoke_back hs hfg hy (fun e => hyv (e ▸ rfl))
    exact ⟨_, b1, b2 ▸ hyv⟩
  obtain ⟨hstr, hsmall⟩ := U.spFlip_line hs hfg hw hlen
  have hS₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ f, U₁.IsOff f →
      U₁.Strict (u + t • (Pi.single (U.vert s) 1 : Fin N.V → ℝ)) f := by
    filter_upwards [hS, hstr] with t ht hg f hf
    by_cases h2 : f = (U.opp s).1
    · rw [h2]; exact hg
    have hf' := ((U.spFlip_isOff hs hfg f).1 hf).resolve_right h2
    have h1 : f ≠ s.1 := fun e => (e ▸ hf') (s.2 + 1) hs.2
    have := ht f hf'
    unfold Strict at this ⊢
    rw [hU₁, U.flip_x_other hfg _ _ h1 h2, U.flip_x_other hfg _ _ h1 h2, U.flip_x_other hfg _ _ h1 h2]
    exact this
  obtain ⟨U', h0', hlen', hev⟩ := ih _ hn₁ U₁ rfl hlen₁ hoth₁ hS₁ (ε / 2) (by linarith)
  refine ⟨U', h0', hlen', ?_⟩
  filter_upwards [hev, hsmall (ε / 2) (by linarith)] with t ht hG
  refine ⟨ht.1, ?_⟩
  have hE := U.spFlip_energy hs hfg (u + t • (Pi.single (U.vert s) 1 : Fin N.V → ℝ))
  rw [← hU₁] at hE
  linarith [ht.2]

omit hN hd₀ hL in
theorem vert_ne_of_nSpoke {U : ITri N (IdealPrime.lab N d₀) vinf} {v : Fin N.V} (h0 : U.nSpoke v = 0)
    {y : Side N.faces.length} (hy : U.IsSpoke y) : U.vert y ≠ v := by
  intro hyv
  have : y ∈ univ.filter (fun s => U.IsSpoke s ∧ U.vert s = v) := mem_filter.2 ⟨mem_univ _, hy, hyv⟩
  unfold nSpoke at h0; rw [Finset.card_eq_zero] at h0; rw [h0] at this; simp at this

/-- **(B2)** A spoke at `v` and one elsewhere: `c_v ≥ 0`. -/
theorem coef_nonneg (hF : FareyLabelling N (IdealPrime.lab N d₀)) {u : Fin N.V → ℝ} (hu0 : u vinf = 0)
    (hA : T.Adm u 1) (hm : PairMin (IdealPrime.lab N d₀) vinf u 1)
    (hmin : ∀ (T' : ITri N (IdealPrime.lab N d₀) vinf) (u' : Fin N.V → ℝ), u' vinf = 0 → T'.Adm u' 1 →
      PairMin (IdealPrime.lab N d₀) vinf u' 1 → T.energy u ≤ T'.energy u')
    {v : Fin N.V} (hv : v ≠ vinf) (hoth : ∃ y, T.IsSpoke y ∧ T.vert y ≠ v) : 0 ≤ T.coef u v := by
  set e : Fin N.V → ℝ := Pi.single v 1 with he
  by_contra hc
  push Not at hc
  set ε := -T.coef u v / 2 with hε
  obtain ⟨U', h0', hlen', hev⟩ := eliminate hN hd₀ hL u v _ T rfl hA.2 hoth
    (nhdsWithin_le_nhds (T.eventually_strict hA.1 e)) ε (by rw [hε]; linarith)
  have hcmp : ∀ᶠ t in 𝓝[>] (0 : ℝ), -ε ≤ t⁻¹ • (T.energy (u + (0 + t) • e) - T.energy (u + (0 : ℝ) • e)) := by
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
    have htpos' : (0 : ℝ) < t := htpos
    have hadm : U'.Adm (u + t • e) 1 := ⟨ht.1, fun y hy => by
      rw [U'.len_ut_spoke u hv hy (vert_ne_of_nSpoke h0' hy)]; exact hlen' y hy⟩
    have hpm : PairMin (IdealPrime.lab N d₀) vinf (u + t • e) 1 := by
      intro P Z hP hZ hPv hZv
      have h1 := hm P Z hP hZ hPv hZv
      rw [ut_apply]
      split_ifs
      · refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (abs_nonneg _))
      · rwa [add_zero]
    have hE := hmin U' (u + t • e) (by rw [ut_apply, if_neg hv.symm, hu0, add_zero]) hadm hpm
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [le_inv_mul_iff₀ htpos']; linarith [ht.2]
  have hc' := ge_of_tendsto (T.hasDerivAt_energy hF hA.1 hv).tendsto_slope_zero_right hcmp
  rw [hε] at hc'; linarith

end good

omit T in
/-- `F + 4 = 2V` on a prime six-net (FixedSep's `FlatMargins.length_faces`, whose module is not imported here). -/
theorem faces_add_four (hP : N.IsPrimeSixNet) : N.faces.length + 4 = 2 * N.V := by
  obtain ⟨hN, -, -, hE, -, -⟩ := isPrimeSixNet_parts hP
  have h1 := length_dedges (N := N)
  have h2 := length_dedges_eq hN
  unfold Net.eulerB at hE
  simp only [beq_iff_eq] at hE
  omega

/-- **C10, the first-order conditions** at a minimizer: no spoke at `v` gives `Θ_v = 2π`, and `k_v > 0` spokes
give `Θ_v ≤ π (2 − k_v)`. -/
theorem kkt {d₀ : Fin N.V × Fin N.V} (hP : N.IsPrimeSixNet) (hd₀ : d₀ ∈ N.dedges)
    {T : ITri N (IdealPrime.lab N d₀) vinf} {u : Fin N.V → ℝ} (hu0 : u vinf = 0) (hA : T.Adm u 1)
    (hm : PairMin (IdealPrime.lab N d₀) vinf u 1) (hLD : T.LD u)
    (hmin : ∀ (T' : ITri N (IdealPrime.lab N d₀) vinf) (u' : Fin N.V → ℝ), u' vinf = 0 → T'.Adm u' 1 →
      PairMin (IdealPrime.lab N d₀) vinf u' 1 → T.energy u ≤ T'.energy u')
    {v : Fin N.V} (hv : v ≠ vinf) :
    (T.nSpoke v = 0 → T.Θ u v = 2 * π) ∧ (0 < T.nSpoke v → T.Θ u v ≤ π * (2 - T.nSpoke v)) := by
  obtain ⟨hN, hC, hL, -⟩ := isPrimeSixNet_parts hP
  have hF := fareyLabelling hN hd₀
  have hFL := faces_add_four hP
  obtain ⟨c, -⟩ := T.exists_corner (v := v) (by have := three_le_deg hN hC hL v; omega)
  have hmin' : ∀ u', u' vinf = 0 → T.Adm u' 1 → PairMin (IdealPrime.lab N d₀) vinf u' 1 →
      T.energy u ≤ T.energy u' := fun u' => hmin T u'
  have hc := T.coef_eq_spoke hF u hv
  refine ⟨fun h0 => ?_, fun hpos => ?_⟩
  · have := T.coef_eq_zero hF hu0 hA hLD hm c.1 hmin' hv h0
    rw [hc, h0] at this; push_cast at this; linarith
  · by_cases hall : ∀ s, T.IsSpoke s → T.vert s = v
    · exact (T.not_all_spokes hF hFL hu0 hA hLD hm c.1 hmin' hv hpos hall).elim
    push Not at hall
    have := T.coef_nonneg hN hd₀ hL hF hu0 hA hm hmin hv hall
    rw [hc] at this; linarith

end ITri

end IdealPrime.Core
