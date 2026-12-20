import IdealPrime.CoreCoerce
import IdealPrime.CoreStart

/-!
# The variational core, packet C9: the minimizer

G1 spec `notes/g1-specs/2026-11-06-idealprime-core-c9.md` with its verdict. Over the normalized admissible pairs
(`u vinf = 0`, off faces strict, spokes of length `1`, `PairMin` at `1`) the energy attains its minimum at a locally
Delaunay pair: `minimizer`. At a fixed triangulation, coercivity (C8) and the `PairMin` lower bounds make the
sublevel sets of the closure compact (`attain`); the closure is weakly admissible (`Weak`, `WAdm`) and LD. The
repair (`repair`): a maximal flat side lies against a `vinf` face (R1, `exists_flat_inf`), and C5's `offFlip` of it
keeps the energy, the spokes (Ptolemy) and LD and removes one off face (R2, `rep_energy`, `rep_spoke`, `rep_LD`,
`rep_card`). Types `data = (opp, vert, determinants)` determine energy, `Adm` and LD (`data_energy`, `data_adm`,
`data_LD`), and by C7 there are finitely many (`data_finite`). The start `ofNet'` is good at `0` (`ofNet'_good`).
-/

set_option linter.unusedSectionVars false

namespace IdealPrime.Core

open IdealPrime FixedSep Real Finset

theorem angOpp_flat {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : angOpp (b + c) b c = π := by
  unfold angOpp
  have : (b ^ 2 + c ^ 2 - (b + c) ^ 2) / (2 * b * c) = -1 := by field_simp; ring
  rw [this, arccos_neg_one]

theorem angOpp_eq_zero {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : b ≤ c + a) (h2 : c ≤ a + b)
    (h : angOpp a b c = 0) : b = c + a ∨ c = a + b := by
  unfold angOpp at h
  have h3 := arccos_eq_zero.1 h
  rw [le_div_iff₀ (by positivity)] at h3
  rcases le_total c b with h4 | h4
  · left; nlinarith
  · right; nlinarith

namespace ITri

variable {N : Net} {lab : Z2 → Fin N.V} {vinf : Fin N.V} (T : ITri N lab vinf)

/-- Face `f` satisfies the weak triangle inequalities. -/
def Weak (u : Fin N.V → ℝ) (f : Fin N.faces.length) : Prop :=
  ∀ i, T.len u (f, i) ≤ T.len u (f, i + 1) + T.len u (f, i + 2)

/-- Weak admissibility: off faces weak, spokes of length `r`. -/
def WAdm (u : Fin N.V → ℝ) (r : ℝ) : Prop :=
  (∀ f, T.IsOff f → T.Weak u f) ∧ ∀ s, T.IsSpoke s → T.len u s = r

/-- A flat side: its face is off and it is as long as the other two sides together. -/
def Flat (u : Fin N.V → ℝ) (s : Side N.faces.length) : Prop :=
  T.IsOff s.1 ∧ T.len u s = T.len u (s.1, s.2 + 1) + T.len u (s.1, s.2 + 2)

theorem weak_of_strict {u : Fin N.V → ℝ} {f : Fin N.faces.length} (h : T.Strict u f) : T.Weak u f :=
  fun i => (T.tri3_rot h i).2.2.2.1.le

theorem wAdm_of_adm {u : Fin N.V → ℝ} {r : ℝ} (h : T.Adm u r) : T.WAdm u r :=
  ⟨fun f hf => T.weak_of_strict (h.1 f hf), h.2⟩

theorem exists_flat {u : Fin N.V → ℝ} {f : Fin N.faces.length} (hf : T.IsOff f) (hW : T.Weak u f)
    (hn : ¬ T.Strict u f) : ∃ i, T.Flat u (f, i) := by
  by_contra hc
  push Not at hc
  have l : ∀ i, T.len u (f, i) < T.len u (f, i + 1) + T.len u (f, i + 2) := fun i =>
    lt_of_le_of_ne (hW i) (fun e => hc i ⟨hf, e⟩)
  have l1 := l 1; have l2 := l 2
  simp only [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at l1 l2
  exact hn (T.strict_of_tri3 0 ⟨T.len_pos _ _, T.len_pos _ _, T.len_pos _ _, l 0, l1, l2⟩)

/-- **R1**: a flat side of maximal length lies on an off face whose partner face is not off. -/
theorem exists_flat_inf {u : Fin N.V → ℝ} {r : ℝ} (hW : T.WAdm u r) (hLD : T.LD u) {f : Fin N.faces.length}
    (hf : T.IsOff f) (hn : ¬ T.Strict u f) : ∃ s, T.Flat u s ∧ ¬ T.IsOff (T.opp s).1 := by
  classical
  obtain ⟨i, hi⟩ := T.exists_flat hf (hW.1 f hf) hn
  have hne : (univ.filter fun s => T.Flat u s).Nonempty := ⟨(f, i), by simp [hi]⟩
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image _ (fun s => T.len u s) hne
  rw [mem_filter] at hs
  refine ⟨s, hs.2, fun hg => ?_⟩
  have h1 : T.ang u (s.1, s.2 + 2) = π := by
    rw [T.ang_rot', Prod.mk.eta, hs.2.2]; exact angOpp_flat (T.len_pos _ _) (T.len_pos _ _)
  have h2 := hLD s hs.2.1 hg
  have h3 : 0 ≤ T.ang u ((T.opp s).1, (T.opp s).2 + 2) := by
    rw [T.ang_rot']; exact arccos_nonneg _
  have h0 : T.ang u ((T.opp s).1, (T.opp s).2 + 2) = 0 := by linarith
  rw [T.ang_rot', Prod.mk.eta, T.len_opp'] at h0
  have hW1 := hW.1 _ hg ((T.opp s).2 + 1)
  have hW2 := hW.1 _ hg ((T.opp s).2 + 2)
  rw [fin3_add11, fin3_add12, Prod.mk.eta, T.len_opp'] at hW1
  rw [fin3_add21, fin3_add22, Prod.mk.eta, T.len_opp'] at hW2
  have mem : ∀ y, T.Flat u y → T.len u y ≤ T.len u s := fun y hy => hmax y (by simp [hy])
  rcases angOpp_eq_zero (T.len_pos _ _) (T.len_pos _ _) (T.len_pos _ _) hW1 hW2 h0 with h | h
  · have hy : T.Flat u ((T.opp s).1, (T.opp s).2 + 1) := by
      refine ⟨hg, ?_⟩; simp only; rw [fin3_add11, fin3_add12, Prod.mk.eta, T.len_opp', h]
    have := mem _ hy; rw [h] at this; linarith [T.len_pos u ((T.opp s).1, (T.opp s).2 + 2)]
  · have hy : T.Flat u ((T.opp s).1, (T.opp s).2 + 2) := by
      refine ⟨hg, ?_⟩; simp only; rw [fin3_add21, fin3_add22, Prod.mk.eta, T.len_opp', h]
    have := mem _ hy; rw [h] at this; linarith [T.len_pos u ((T.opp s).1, (T.opp s).2 + 1)]

/-! ## R2: the flip of a flat side against a `vinf` face -/

section repair

variable {s : Side N.faces.length} (hfg : (T.opp s).1 ≠ s.1) (hf : T.IsOff s.1) (hg : ¬ T.IsOff (T.opp s).1)
include hfg hf hg

theorem rep_isOff (h : Fin N.faces.length) :
    (T.offFlip s hfg hf).IsOff h ↔ h ≠ s.1 ∧ h ≠ (T.opp s).1 ∧ T.IsOff h := by
  have hP := T.inf_corner hf hg
  by_cases h1 : h = s.1
  · subst h1
    simp only [ne_eq, not_true_eq_false, false_and, iff_false]
    intro H; exact H s.2 (by rw [Prod.mk.eta, T.offFlip_vert_fi hfg hf, hP])
  by_cases h2 : h = (T.opp s).1
  · subst h2
    simp only [ne_eq, not_true_eq_false, false_and, and_false, iff_false]
    intro H; exact H ((T.opp s).2 + 2) (by rw [T.offFlip_vert_g hfg hf (fin3_ne2 _), hP])
  simp only [IsOff, T.offFlip_vert_other hfg hf h1 h2]
  exact ⟨fun H => ⟨h1, h2, H⟩, fun H => H.2.2⟩

theorem rep_card : #(univ.filter (T.offFlip s hfg hf).IsOff) < #(univ.filter T.IsOff) := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨s.1, by simpa using hf, ?_⟩
    simp only [Finset.mem_filter, mem_univ, true_and, T.rep_isOff hfg hf hg]; simp
  · intro h; simp only [Finset.mem_filter, mem_univ, true_and, T.rep_isOff hfg hf hg]; exact fun H => H.2.2

theorem rep_ang_other (u : Fin N.V → ℝ) {h : Fin N.faces.length} (h1 : h ≠ s.1) (h2 : h ≠ (T.opp s).1)
    (k : Fin 3) : (T.offFlip s hfg hf).ang u (h, k) = T.ang u (h, k) := by
  unfold ang; simp only [T.offFlip_x_other hfg hf u h1 h2]

theorem rep_weak {u : Fin N.V → ℝ} (hW : ∀ f, T.IsOff f → T.Weak u f) (h : Fin N.faces.length)
    (hh : (T.offFlip s hfg hf).IsOff h) : (T.offFlip s hfg hf).Weak u h := by
  obtain ⟨h1, h2, h3⟩ := (T.rep_isOff hfg hf hg h).1 hh
  intro i; simp only [T.offFlip_len_other hfg hf u h1 h2]; exact hW h h3 i

theorem rep_LD {u : Fin N.V → ℝ} (hLD : T.LD u) : (T.offFlip s hfg hf).LD u := by
  intro y hy hy'
  obtain ⟨a1, a2, a3⟩ := (T.rep_isOff hfg hf hg _).1 hy
  obtain ⟨b1, b2, b3⟩ := (T.rep_isOff hfg hf hg _).1 hy'
  have other : ∀ w : Side N.faces.length, w.1 ≠ s.1 → w.1 ≠ (T.opp s).1 → T.fPsi s w = w := fun w w1 w2 =>
    T.psi_other hfg (fun e => w1 (by rw [e])) (fun e => w2 (by rw [e])) (fun e => w2 (by rw [e]))
      (fun e => w1 (by rw [e]))
  have hopp : (T.offFlip s hfg hf).opp y = T.opp y := by
    have e1 : (T.offFlip s hfg hf).opp y = T.fPsi s (T.opp y) := by
      rw [offFlip_opp]; unfold fOpp; rw [other y a1 a2]
    have e2 := other _ b1 b2
    rw [e1] at e2 ⊢
    rw [T.psi_psi hfg] at e2; exact e2.symm
  rw [hopp] at b1 b2 b3 ⊢
  rw [T.rep_ang_other hfg hf hg u a1 a2, T.rep_ang_other hfg hf hg u b1 b2]
  exact hLD y a3 b3

theorem rep_spoke {u : Fin N.V → ℝ} {r : ℝ} (hsp : ∀ y, T.IsSpoke y → T.len u y = r) (hfl : T.Flat u s)
    (y : Side N.faces.length) (hy : (T.offFlip s hfg hf).IsSpoke y) : (T.offFlip s hfg hf).len u y = r := by
  have hP := T.inf_corner hf hg
  set T' := T.offFlip s hfg hf
  -- the two old spokes of the `vinf` face
  have sp1 : T.len u ((T.opp s).1, (T.opp s).2 + 1) = r := hsp _ ⟨by rw [T.vert_opp1]; exact hf _,
    by simp only; rw [fin3_add11]; exact hP⟩
  have sp2 : T.len u ((T.opp s).1, (T.opp s).2 + 2) = r := by
    rw [← T.len_opp']
    refine hsp _ ⟨?_, ?_⟩
    · rw [T.vert_opp0]; simp only; rw [fin3_add21, Prod.mk.eta, T.vert_opp0]; exact hf _
    · rw [T.vert_opp1]; exact hP
  obtain ⟨h, k⟩ := y
  by_cases h1 : h = s.1
  · subst h1
    rcases fin3_cases3 s.2 k with e | e | e <;> subst e
    · exact absurd (by rw [Prod.mk.eta, T.offFlip_vert_fi hfg hf, hP]) hy.1
    · exfalso; apply hf (s.2 + 2)
      have := hy.2; simp only at this; rw [fin3_add11, T.offFlip_vert_f hfg hf (fin3_ne2 _)] at this
      exact this
    · have hpt := T.offFlip_ptolemy hfg hf u
      rw [sp1, sp2, ← add_mul, ← hfl.2] at hpt
      have := T.len_pos u s
      exact mul_left_cancel₀ this.ne' hpt
  by_cases h2 : h = (T.opp s).1
  · subst h2
    rcases fin3_cases3 (T.opp s).2 k with e | e | e <;> subst e
    · exfalso
      have := hy.2; simp only at this
      rw [T.offFlip_vert_g hfg hf (fin3_ne1 _), T.vert_opp1] at this; exact hf _ this
    · rw [T.offFlip_len_g1 hfg hf, sp1]
    · exact absurd (by rw [T.offFlip_vert_g hfg hf (fin3_ne2 _), hP]) hy.1
  rw [T.offFlip_len_other hfg hf u h1 h2]
  refine hsp _ ⟨?_, ?_⟩
  · have := hy.1; rwa [T.offFlip_vert_other hfg hf h1 h2] at this
  · have := hy.2; simp only at this; rwa [T.offFlip_vert_other hfg hf h1 h2] at this


theorem rep_sum_faces (u : Fin N.V → ℝ) :
    ∑ h ∈ univ.filter (T.offFlip s hfg hf).IsOff, (T.offFlip s hfg hf).faceF u h =
      ∑ h ∈ univ.filter T.IsOff, T.faceF u h - T.faceF u s.1 := by
  classical
  have hfil : univ.filter (T.offFlip s hfg hf).IsOff = (univ.filter T.IsOff).erase s.1 := by
    ext h
    simp only [mem_filter, mem_univ, true_and, mem_erase, T.rep_isOff hfg hf hg]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, fun e => hg (by rw [← e]; exact h3), h3⟩
  rw [hfil, ← Finset.add_sum_erase _ _ (by simpa using hf : s.1 ∈ univ.filter T.IsOff)]
  have : ∀ h ∈ (univ.filter T.IsOff).erase s.1, (T.offFlip s hfg hf).faceF u h = T.faceF u h := by
    intro h hh
    obtain ⟨h1, h3⟩ := mem_erase.1 hh
    exact T.offFlip_faceF_other hfg hf u h1 (fun e => hg (by rw [← e]; simpa using h3))
  rw [Finset.sum_congr rfl this]; ring

theorem rep_sum_sides (u : Fin N.V → ℝ) :
    ∑ y ∈ univ.filter (T.offFlip s hfg hf).IsOffSide, (T.offFlip s hfg hf).x u y =
      ∑ y ∈ univ.filter T.IsOffSide, T.x u y - 2 * T.x u s := by
  classical
  have hP := T.inf_corner hf hg
  set T' := T.offFlip s hfg hf
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (T.fPsi s)]
  have key : ∑ z, ((if T'.IsOffSide (T.fPsi s z) then T'.x u (T.fPsi s z) else 0) -
      (if T.IsOffSide z then T.x u z else 0)) = - 2 * T.x u s := by
    rw [Finset.sum_eq_add_of_mem s (T.opp s) (mem_univ _) (mem_univ _) (T.d2 hfg)]
    · have o1 : ¬ T'.IsOffSide ((T.opp s).1, (T.opp s).2 + 2) := fun H =>
        H.1 (by rw [T.offFlip_vert_g hfg hf (fin3_ne2 _), hP])
      have o2 : ¬ T'.IsOffSide (s.1, s.2 + 2) := fun H => H.2 (by
        simp only; rw [f3_add21, Prod.mk.eta, T.offFlip_vert_fi hfg hf, hP])
      have o3 : T.IsOffSide s := T.isOffSide_of_isOff hf s.2
      have o4 : T.IsOffSide (T.opp s) := ⟨by rw [T.vert_opp0]; exact hf _, by rw [T.vert_opp1]; exact hf _⟩
      rw [T.psi_s hfg, T.psi_opp hfg, if_neg o1, if_neg o2, if_pos o3, if_pos o4]
      have : T.x u (T.opp s) = T.x u s := by unfold x; rw [T.len_opp']
      rw [this]; ring
    · intro z _ hz
      have h3 : T.fPsi s z ≠ ((T.opp s).1, (T.opp s).2 + 2) := fun e => hz.1 (by
        rw [← T.psi_psi hfg z, e, T.psi_g2 hfg])
      have h4 : T.fPsi s z ≠ (s.1, s.2 + 2) := fun e => hz.2 (by
        rw [← T.psi_psi hfg z, e, T.psi_f2 hfg])
      obtain ⟨v1, v2⟩ := T.offFlip_vert hfg hf h3 h4
      rw [T.psi_psi hfg] at v1 v2
      have hx := T.offFlip_x hfg hf (u := u) h3 h4
      rw [T.psi_psi hfg] at hx
      have : T'.IsOffSide (T.fPsi s z) ↔ T.IsOffSide z := by unfold IsOffSide; rw [v1, v2]
      by_cases hz' : T.IsOffSide z
      · rw [if_pos (this.2 hz'), if_pos hz', hx, sub_self]
      · rw [if_neg (fun h => hz' (this.1 h)), if_neg hz', sub_self]
  rw [Finset.sum_sub_distrib] at key; linarith

/-- **R2 keeps the energy**: the flat face contributes `2 triF = 2π x s`, the two lost off sides `−π · 2 x s`. -/
theorem rep_energy (u : Fin N.V → ℝ) (hfl : T.Flat u s) : (T.offFlip s hfg hf).energy u = T.energy u := by
  have hF : T.faceF u s.1 = π * T.x u s := by
    rw [T.faceF_f hfg u, triF_degenerate]
    · rfl
    · rw [exp_log (T.len_pos _ _), exp_log (T.len_pos _ _), exp_log (T.len_pos _ _)]; exact hfl.2
  unfold energy
  rw [T.rep_sum_faces hfg hf hg u, T.rep_sum_sides hfg hf hg u, hF]; ring

end repair

/-- **The repair** (R1 and R2, iterated): a weakly admissible, locally Delaunay pair becomes admissible with the
same energy. -/
theorem repair {u : Fin N.V → ℝ} {r : ℝ} (hW : T.WAdm u r) (hLD : T.LD u) :
    ∃ T' : ITri N lab vinf, T'.Adm u r ∧ T'.energy u = T.energy u := by
  classical
  suffices H : ∀ n, ∀ U : ITri N lab vinf, #(univ.filter U.IsOff) = n → U.WAdm u r → U.LD u →
      ∃ T' : ITri N lab vinf, T'.Adm u r ∧ T'.energy u = U.energy u from H _ T rfl hW hLD
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hn hU hL
  by_cases hS : ∀ f, U.IsOff f → U.Strict u f
  · exact ⟨U, ⟨hS, hU.2⟩, rfl⟩
  push Not at hS
  obtain ⟨f, hf, hn'⟩ := hS
  obtain ⟨s, hs, hg⟩ := U.exists_flat_inf hU hL hf hn'
  have hfg : (U.opp s).1 ≠ s.1 := fun e => hg (by rw [e]; exact hs.1)
  obtain ⟨T', h1, h2⟩ := ih _ (hn ▸ U.rep_card hfg hs.1 hg) _ rfl
    ⟨U.rep_weak hfg hs.1 hg hU.1, U.rep_spoke hfg hs.1 hg hU.2 hs⟩ (U.rep_LD hfg hs.1 hg hL)
  exact ⟨T', h1, h2.trans (U.rep_energy hfg hs.1 hg u hs)⟩

/-! ## Types -/

/-- The type of `T`: pairing, corner labels, side determinants. -/
def data : (Side N.faces.length → Side N.faces.length) × (Side N.faces.length → Fin N.V) ×
    (Side N.faces.length → ℤ) := (T.opp, T.vert, fun y => det2 (T.st y) (T.en y))

theorem len_data (u : Fin N.V → ℝ) (y : Side N.faces.length) :
    T.len u y = |((T.data.2.2 y : ℤ) : ℝ)| * exp ((u (T.vert y) + u (T.vert (y.1, y.2 + 1))) / 2) := rfl

section congr

variable {T} {T' : ITri N lab vinf} (h : T.data = T'.data)
include h

theorem data_opp : T.opp = T'.opp := congrArg Prod.fst h
theorem data_vert : T.vert = T'.vert := congrArg (fun d => d.2.1) h
theorem data_len (u : Fin N.V → ℝ) (y : Side N.faces.length) : T.len u y = T'.len u y := by
  rw [len_data, len_data, data_vert h, show T.data.2.2 = T'.data.2.2 from congrArg (fun d => d.2.2) h]
theorem data_x (u : Fin N.V → ℝ) (y : Side N.faces.length) : T.x u y = T'.x u y := by
  unfold x; rw [data_len h]
theorem data_ang (u : Fin N.V → ℝ) (y : Side N.faces.length) : T.ang u y = T'.ang u y := by
  unfold ang; simp only [data_x h]
theorem data_isOff (f : Fin N.faces.length) : T.IsOff f ↔ T'.IsOff f := by
  unfold IsOff; rw [data_vert h]
theorem data_isOffSide (y : Side N.faces.length) : T.IsOffSide y ↔ T'.IsOffSide y := by
  unfold IsOffSide; rw [data_vert h]
theorem data_isSpoke (y : Side N.faces.length) : T.IsSpoke y ↔ T'.IsSpoke y := by
  unfold IsSpoke; rw [data_vert h]

theorem data_energy : T.energy = T'.energy := by
  classical
  funext u
  unfold energy faceF
  rw [Finset.filter_congr (fun f _ => data_isOff h f), Finset.filter_congr (fun y _ => data_isOffSide h y)]
  simp only [data_x h]

theorem data_adm (u : Fin N.V → ℝ) (r : ℝ) : T.Adm u r ↔ T'.Adm u r := by
  unfold Adm Strict; simp only [data_isOff h, data_x h, data_isSpoke h, data_len h]

theorem data_LD (u : Fin N.V → ℝ) : T.LD u ↔ T'.LD u := by
  unfold LD; simp only [data_opp h, data_isOff h, data_ang h]

end congr

/-- The minimization set at a fixed triangulation. -/
def Good (u : Fin N.V → ℝ) : Prop := u vinf = 0 ∧ T.Adm u 1 ∧ PairMin lab vinf u 1 ∧ T.LD u

theorem data_good {T' : ITri N lab vinf} (h : T.data = T'.data) (u : Fin N.V → ℝ) : T.Good u ↔ T'.Good u := by
  unfold Good; rw [data_adm h, data_LD h]

/-! ## Attainment at a fixed triangulation -/

theorem exists_corner {v : Fin N.V} (hv : 0 < N.deg v) : ∃ c : Side N.faces.length, T.vert c = v := by
  classical
  by_contra h
  push Not at h
  have h0 := T.cusp v
  rw [Finset.filter_false_of_mem (p := fun c : Side N.faces.length => lab (T.lift c.1 c.2) = v)
    (fun c _ => h c), Finset.sum_empty] at h0
  have : (0 : ℚ) < N.deg v := by exact_mod_cast hv
  linarith

theorem pairMin_lower {u : Fin N.V → ℝ} (hm : PairMin lab vinf u 1) {P Z : Z2} (hP : Primitive P) (hZ : Primitive Z)
    (h1 : lab P = vinf) (h2 : lab Z ≠ vinf) : -2 * Real.log |(det2 P Z : ℝ)| ≤ u (lab Z) := by
  have h := hm P Z hP hZ h1 h2
  have hd : 0 < |(det2 P Z : ℝ)| := by
    by_contra hc; have : |(det2 P Z : ℝ)| = 0 := le_antisymm (not_lt.1 hc) (abs_nonneg _)
    rw [this, zero_mul] at h; linarith
  have := Real.log_le_log one_pos h
  rw [Real.log_one, Real.log_mul hd.ne' (exp_pos _).ne', Real.log_exp] at this
  linarith

theorem continuous_len (y : Side N.faces.length) : Continuous fun u : Fin N.V → ℝ => T.len u y := by
  unfold len; fun_prop

theorem continuous_ang (y : Side N.faces.length) : Continuous fun u : Fin N.V → ℝ => T.ang u y := by
  unfold ang
  exact continuous_triAng_of (T.continuous_x _) (T.continuous_x _) (T.continuous_x _)

/-- **Attainment**: at a fixed triangulation the energy has a minimizer over the closure of the minimization set,
and the minimizer is weakly admissible and locally Delaunay. -/
theorem attain (hF : FareyLabelling N lab) (hdeg : ∀ v, 0 < N.deg v) (hne : ∃ u, T.Good u) :
    ∃ w : Fin N.V → ℝ, w vinf = 0 ∧ PairMin lab vinf w 1 ∧ T.WAdm w 1 ∧ T.LD w ∧
      ∀ u, T.Good u → T.energy w ≤ T.energy u := by
  classical
  obtain ⟨C, hC⟩ := T.coercive hF (hdeg vinf)
  obtain ⟨u₀, hu₀⟩ := hne
  set G := {u : Fin N.V → ℝ | T.Good u}
  set c := T.energy u₀
  have cl : ∀ {p : (Fin N.V → ℝ) → Prop}, IsClosed {u | p u} → (∀ u, T.Good u → p u) →
      ∀ u ∈ closure G, p u := fun hp h u hu => closure_minimal (fun u hu => h u hu) hp hu
  -- the properties on the closure
  have c0 : ∀ u ∈ closure G, u vinf = 0 :=
    cl (isClosed_eq (continuous_apply _) continuous_const) fun u hu => hu.1
  have c1 : ∀ u ∈ closure G, PairMin lab vinf u 1 := fun u hu P Z hP hZ h1 h2 =>
    cl (p := fun u => 1 ≤ |(det2 P Z : ℝ)| * exp (u (lab Z) / 2))
      (isClosed_le continuous_const (by fun_prop)) (fun u hu => hu.2.2.1 P Z hP hZ h1 h2) u hu
  have c2 : ∀ u ∈ closure G, T.WAdm u 1 := fun u hu => ⟨fun f hf i =>
    cl (p := fun u => T.len u (f, i) ≤ T.len u (f, i + 1) + T.len u (f, i + 2))
      (isClosed_le (T.continuous_len _) ((T.continuous_len _).add (T.continuous_len _)))
      (fun u hu => T.weak_of_strict (hu.2.1.1 f hf) i) u hu,
    fun y hy => cl (p := fun u => T.len u y = 1) (isClosed_eq (T.continuous_len _) continuous_const)
      (fun u hu => hu.2.1.2 y hy) u hu⟩
  have c3 : ∀ u ∈ closure G, T.LD u := fun u hu y h1 h2 =>
    cl (p := fun u => T.ang u (y.1, y.2 + 2) + T.ang u ((T.opp y).1, (T.opp y).2 + 2) ≤ π)
      (isClosed_le ((T.continuous_ang _).add (T.continuous_ang _)) continuous_const)
      (fun u hu => hu.2.2.2 y h1 h2) u hu
  have c4 : ∀ u ∈ closure G, 2 * π * ∑ v ∈ univ.filter (· ≠ vinf), u v - C ≤ T.energy u :=
    cl (isClosed_le (by fun_prop) T.continuous_energy) fun u hu => hC u hu.1 hu.2.1
  -- the box
  choose cv hcv using fun v => T.exists_corner (hdeg v)
  set Z : Fin N.V → Z2 := fun v => T.lift (cv v).1 (cv v).2
  have hZp : ∀ v, Primitive (Z v) := fun v => T.prim _ _
  have hZl : ∀ v, lab (Z v) = v := fun v => hcv v
  set ℓ : Fin N.V → ℝ := fun v => abs (2 * Real.log |(det2 (Z vinf) (Z v) : ℝ)|)
  have low : ∀ u ∈ closure G, ∀ v, -ℓ v ≤ u v := by
    intro u hu v
    by_cases hv : v = vinf
    · rw [hv, c0 u hu]; exact neg_nonpos.2 (abs_nonneg _)
    have := pairMin_lower (c1 u hu) (hZp vinf) (hZp v) (hZl vinf) (by rw [hZl]; exact hv)
    rw [hZl] at this
    have := le_abs_self (2 * Real.log |(det2 (Z vinf) (Z v) : ℝ)|); simp only [ℓ]; linarith
  set Λ := ∑ v, ℓ v
  have hℓ : ∀ v, 0 ≤ ℓ v := fun v => abs_nonneg _
  have hΛ : ∀ v, ℓ v ≤ Λ := fun v => Finset.single_le_sum (fun v _ => hℓ v) (mem_univ v)
  set M := |c + C| / (2 * π) + Λ
  set K := closure G ∩ {u | T.energy u ≤ c}
  have hbox : K ⊆ Set.pi Set.univ fun _ => Set.Icc (-M) M := by
    rintro u ⟨hu, hE⟩ v -
    have hl := low u hu
    have hM : 0 ≤ |c + C| / (2 * π) := div_nonneg (abs_nonneg _) (by positivity)
    refine ⟨by linarith [hl v, hΛ v], ?_⟩
    by_cases hv : v = vinf
    · rw [hv, c0 u hu]; linarith [hℓ vinf, hΛ vinf]
    have hs := c4 u hu
    have hmem : v ∈ univ.filter (· ≠ vinf) := by simp [hv]
    rw [← Finset.add_sum_erase _ _ hmem] at hs
    have hrest : -Λ ≤ ∑ w ∈ (univ.filter (· ≠ vinf)).erase v, u w := by
      have e1 : ∑ w ∈ (univ.filter (· ≠ vinf)).erase v, ℓ w ≤ Λ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ => hℓ w)
      have e2 : ∑ w ∈ (univ.filter (· ≠ vinf)).erase v, -ℓ w ≤ ∑ w ∈ (univ.filter (· ≠ vinf)).erase v, u w :=
        Finset.sum_le_sum fun w _ => hl w
      rw [Finset.sum_neg_distrib] at e2; linarith
    have h2π : 0 < 2 * π := by positivity
    have h3 : u v + ∑ w ∈ (univ.filter (· ≠ vinf)).erase v, u w ≤ (c + C) / (2 * π) := by
      have hE' : T.energy u ≤ c := hE
      rw [le_div_iff₀ h2π]; linarith
    linarith [le_abs_self (c + C), div_le_div_of_nonneg_right (le_abs_self (c + C)) h2π.le]
  have hKc : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
      (isClosed_closure.inter (isClosed_le T.continuous_energy continuous_const)) hbox
  have hK0 : u₀ ∈ K := ⟨subset_closure hu₀, show T.energy u₀ ≤ c from le_rfl⟩
  obtain ⟨w, hw, hmin⟩ := hKc.exists_isMinOn ⟨u₀, hK0⟩ T.continuous_energy.continuousOn
  refine ⟨w, c0 w hw.1, c1 w hw.1, c2 w hw.1, c3 w hw.1, fun u hu => ?_⟩
  by_cases hE : T.energy u ≤ c
  · exact hmin ⟨subset_closure hu, hE⟩
  · exact (hmin hK0).trans (le_of_lt (not_le.1 hE))

/-! ## Finitely many types -/

theorem data_finite {d₀ : Fin N.V × Fin N.V} (hN : N.ClosedOriented) (hd₀ : d₀ ∈ N.dedges) (vinf : Fin N.V) :
    {d | ∃ T : ITri N (IdealPrime.lab N d₀) vinf, (∃ u, T.Good u) ∧ T.data = d}.Finite := by
  refine ((Set.toFinite (Set.univ : Set (Side N.faces.length → Side N.faces.length))).prod
    ((Set.toFinite (Set.univ : Set (Side N.faces.length → Fin N.V))).prod
      (Set.Finite.pi' (t := fun _ => Set.Icc (1 : ℤ) (K₀ N)) fun _ => Set.finite_Icc _ _))).subset ?_
  rintro d ⟨T, ⟨u, hu⟩, rfl⟩
  refine ⟨Set.mem_univ _, Set.mem_univ _, fun y => ⟨?_, ?_⟩⟩
  · have := T.ccw y.1 y.2; show 1 ≤ det2 (T.lift y.1 y.2) (T.lift y.1 (y.2 + 1)); omega
  · exact det_bound T hN hd₀ hu.1 one_pos hu.2.1 hu.2.2.2 hu.2.2.1 y

end ITri

/-! ## The start -/

section start

variable {N : Net} {d₀ : Fin N.V × Fin N.V} (hN : N.ClosedOriented) (hd₀ : d₀ ∈ N.dedges) (hC : N.connectedB = true)
  (hL : ∀ w, N.linkCycleB w = true)
include hN hd₀ hC hL

theorem ofNet'_len (vinf : Fin N.V) (y : Side N.faces.length) : (ofNet' hN hd₀ hC hL vinf).len 0 y = 1 := by
  unfold ITri.len; rw [ofNet'_det]; simp

/-- **The start is good**: all lengths are `1` at `u = 0`, every angle is `π/3`. -/
theorem ofNet'_good (hdeg : ∀ v, 0 < N.deg v) (vinf : Fin N.V) : (ofNet' hN hd₀ hC hL vinf).Good 0 := by
  set T := ofNet' hN hd₀ hC hL vinf
  have h1 := ofNet'_len hN hd₀ hC hL vinf
  refine ⟨rfl, ⟨fun f _ => T.strict_of_tri3 0 (by rw [h1, h1, h1]; norm_num [Tri3]), fun y _ => h1 y⟩,
    fun P Z hP hZ hPl hZl => ?_, fun s _ _ => ?_⟩
  · obtain ⟨c, -⟩ := T.exists_corner (hdeg vinf)
    have hd : det2 P Z ≠ 0 := fun h => by
      rcases Primitive.peq_of_det2_eq_zero hP hZ h with e | e
      · exact hZl (by rw [← e, hPl])
      · exact hZl (by rw [← neg_neg Z, ← e, T.lab_neg c hP, hPl])
    have : (1 : ℝ) ≤ |(det2 P Z : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hd
    simpa using this
  · rw [T.ang_rot', T.ang_rot', h1, h1, h1, h1, h1, h1]
    have : angOpp 1 1 1 ≤ π / 2 := by unfold angOpp; exact arccos_le_pi_div_two.2 (by norm_num)
    linarith

end start

/-- **C9, the minimizer**: over the normalized admissible pairs (`u vinf = 0`, off faces strict, spokes `1`,
`PairMin` at `1`), the energy attains its minimum at a locally Delaunay pair. -/
theorem minimizer {N : Net} (hP : N.IsPrimeSixNet) {d₀ : Fin N.V × Fin N.V} (hd₀ : d₀ ∈ N.dedges) (vinf : Fin N.V) :
    ∃ (T : ITri N (IdealPrime.lab N d₀) vinf) (u : Fin N.V → ℝ), u vinf = 0 ∧ T.Adm u 1 ∧
      PairMin (IdealPrime.lab N d₀) vinf u 1 ∧ T.LD u ∧
      ∀ (T' : ITri N (IdealPrime.lab N d₀) vinf) (u' : Fin N.V → ℝ), u' vinf = 0 → T'.Adm u' 1 →
        PairMin (IdealPrime.lab N d₀) vinf u' 1 → T.energy u ≤ T'.energy u' := by
  classical
  obtain ⟨hN, hC, hL, -⟩ := isPrimeSixNet_parts hP
  have hF := fareyLabelling hN hd₀
  have hdeg : ∀ v, 0 < N.deg v := fun v => by have := three_le_deg hN hC hL v; omega
  set S := {d | ∃ T : ITri N (IdealPrime.lab N d₀) vinf, (∃ u, T.Good u) ∧ T.data = d}
  have hS : S.Finite := ITri.data_finite hN hd₀ vinf
  haveI : Nonempty (ITri N (IdealPrime.lab N d₀) vinf) := ⟨ofNet' hN hd₀ hC hL vinf⟩
  have rep : ∀ d ∈ S, ∃ T : ITri N (IdealPrime.lab N d₀) vinf, (∃ u, T.Good u) ∧ T.data = d := fun d hd => hd
  choose! Tr hTr using rep
  have att : ∀ d ∈ S, ∃ w : Fin N.V → ℝ, w vinf = 0 ∧ PairMin (IdealPrime.lab N d₀) vinf w 1 ∧ (Tr d).WAdm w 1 ∧
      (Tr d).LD w ∧ ∀ u, (Tr d).Good u → (Tr d).energy w ≤ (Tr d).energy u :=
    fun d hd => (Tr d).attain hF hdeg (hTr d hd).1
  choose! W hW using att
  have hne : (ofNet' hN hd₀ hC hL vinf).data ∈ S :=
    ⟨_, ⟨0, ofNet'_good hN hd₀ hC hL hdeg vinf⟩, rfl⟩
  obtain ⟨d, hdS, hmin⟩ := hS.toFinset.exists_min_image (fun d => (Tr d).energy (W d)) ⟨_, hS.mem_toFinset.2 hne⟩
  rw [Set.Finite.mem_toFinset] at hdS
  obtain ⟨w0, w1, w2, w3, -⟩ := hW d hdS
  obtain ⟨T₁, hA₁, hE₁⟩ := (Tr d).repair w2 w3
  obtain ⟨T₂, hA₂, hL₂, hE₂, -⟩ := T₁.descent hA₁
  refine ⟨T₂, W d, w0, hA₂, w1, hL₂, fun T' u' h0 hA hm => ?_⟩
  obtain ⟨T₃, hA₃, hL₃, hE₃, -⟩ := T'.descent hA
  have hd' : T₃.data ∈ S := ⟨T₃, ⟨u', h0, hA₃, hm, hL₃⟩, rfl⟩
  have hD := (hTr _ hd').2
  have hg : (Tr T₃.data).Good u' := ((Tr T₃.data).data_good hD u').2 ⟨h0, hA₃, hm, hL₃⟩
  calc T₂.energy (W d) ≤ T₁.energy (W d) := hE₂
    _ = (Tr d).energy (W d) := hE₁
    _ ≤ (Tr T₃.data).energy (W T₃.data) := hmin _ (hS.mem_toFinset.2 hd')
    _ ≤ (Tr T₃.data).energy u' := (hW _ hd').2.2.2.2 u' hg
    _ = T₃.energy u' := by rw [ITri.data_energy hD]
    _ ≤ T'.energy u' := hE₃

end IdealPrime.Core
