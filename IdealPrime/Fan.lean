import IdealPrime.Walk

/-!
# The fan at a Farey point, and the arm comparison (IdealPrime step 3b)

Turning about the first point `X` of a placed face crosses edges at `X` one after another. Along `X`'s
horocycle the fan coordinate `s Z = det2 Y₀ Z / det2 X Z` (`det2 X Y₀ = 1`) of the far edge decreases strictly;
by pigeonhole a corner of `T` recurs, so the faces are periodic under a deck transformation `G` fixing `X` up to
sign, which shifts `s` by a constant `τ < 0`. Hence every Farey point `W` off `X` is, after a power of `G`, in the
closed arc opposite `X` of some placed face at `X` (`fan`). The cusp condition is not used. With `walk`, this gives
the arm comparison (`arm`). G1 spec `notes/g1-specs/2026-11-05-idealprime-arm.md`, items 7, 8 and fix 5.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests Matrix

/-- The fan coordinate at `X`: the position of `Z` along `X`'s horocycle (with `det2 X Y₀ = 1`). -/
noncomputable def fanCoord (X Y₀ Z : Z2) : ℝ := (det2 Y₀ Z : ℝ) / det2 X Z

theorem PEq.trans {X Y Z : Z2} (h1 : PEq X Y) (h2 : PEq Y Z) : PEq X Z := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · left; simp

theorem fanCoord_peq (X Y₀ : Z2) {Z Z' : Z2} (h : PEq Z Z') : fanCoord X Y₀ Z = fanCoord X Y₀ Z' := by
  rcases h with rfl | rfl
  · rfl
  · simp only [fanCoord, det2_neg_right, Int.cast_neg, neg_div_neg_eq]

theorem det2_fan {X Y₀ Z₁ Z₂ : Z2} (hXY : det2 X Y₀ = 1) (h1 : det2 X Z₁ ≠ 0) (h2 : det2 X Z₂ ≠ 0) :
    (det2 Z₁ Z₂ : ℝ) = det2 X Z₁ * det2 X Z₂ * (fanCoord X Y₀ Z₂ - fanCoord X Y₀ Z₁) := by
  have h1' : (det2 X Z₁ : ℝ) ≠ 0 := by exact_mod_cast h1
  have h2' : (det2 X Z₂ : ℝ) ≠ 0 := by exact_mod_cast h2
  have hpl : det2 Z₁ Z₂ * det2 X Y₀ = det2 X Z₁ * det2 Y₀ Z₂ - det2 X Z₂ * det2 Y₀ Z₁ := by
    simp only [det2]; ring
  rw [hXY, mul_one] at hpl
  simp only [fanCoord]
  rw [hpl]; push_cast; field_simp

/-- The side of `W` against `BC` in fan coordinates. -/
theorem side_fan {X Y₀ B C W : Z2} (hXY : det2 X Y₀ = 1) (hB : det2 X B ≠ 0) (hC : det2 X C ≠ 0)
    (hW : det2 X W ≠ 0) :
    (side B C W : ℝ) = ((det2 X B : ℝ) * det2 X C * det2 X W) ^ 2 *
      ((fanCoord X Y₀ W - fanCoord X Y₀ B) * (fanCoord X Y₀ C - fanCoord X Y₀ W) *
        (fanCoord X Y₀ C - fanCoord X Y₀ B)) := by
  simp only [side, Int.cast_mul]
  rw [det2_fan hXY hB hW, det2_fan hXY hW hC, det2_fan hXY hB hC]; ring

/-- A deck transformation fixing `X` up to sign shifts the fan coordinate by a constant. -/
theorem fan_shift {X Y₀ : Z2} (hXY : det2 X Y₀ = 1) {G : Matrix (Fin 2) (Fin 2) ℤ} (hG : G.det = 1)
    (hGX : PEq (G *ᵥ X) X) : ∃ τ : ℝ, ∀ Z, det2 X Z ≠ 0 →
      det2 X (G *ᵥ Z) ≠ 0 ∧ fanCoord X Y₀ (G *ᵥ Z) = fanCoord X Y₀ Z + τ := by
  set Y₁ := G.adjugate *ᵥ Y₀
  have hY : G *ᵥ Y₁ = Y₀ := mulVec_adjugate hG Y₀
  have e1 : ∀ Z, det2 Y₀ (G *ᵥ Z) = det2 Y₁ Z := fun Z => by rw [← hY, det2_deck hG]
  -- `V` parallel to `X`: `det2 V Z = det2 V Y₀ * det2 X Z`
  have par : ∀ V Z : Z2, det2 X V = 0 → det2 V Z = det2 V Y₀ * det2 X Z := fun V Z hV => by
    have hpl : det2 X V * det2 Z Y₀ - det2 X Z * det2 V Y₀ + det2 X Y₀ * det2 V Z = 0 := by
      simp only [det2]; ring
    rw [hV, hXY] at hpl; linarith
  rcases hGX with h | h
  · refine ⟨det2 Y₁ Y₀, fun Z hZ => ?_⟩
    have e2 : det2 X (G *ᵥ Z) = det2 X Z := by rw [← det2_deck hG X Z, h]
    have hX1 : det2 X Y₁ = 1 := by rw [← det2_deck hG, h, hY, hXY]
    have hV := par (Y₁ - Y₀) Z (by simp only [det2] at hX1 hXY ⊢; simp; linarith)
    have hV' : det2 Y₁ Z = det2 Y₀ Z + det2 Y₁ Y₀ * det2 X Z := by
      have h0 : det2 (Y₁ - Y₀) Y₀ = det2 Y₁ Y₀ := by simp [det2]; ring
      rw [h0] at hV; simp only [det2] at hV ⊢; simp at hV; linarith
    refine ⟨by rw [e2]; exact hZ, ?_⟩
    have hZ' : (det2 X Z : ℝ) ≠ 0 := by exact_mod_cast hZ
    simp only [fanCoord, e1, e2, hV']; push_cast; field_simp
  · refine ⟨-det2 Y₁ Y₀, fun Z hZ => ?_⟩
    have e2 : det2 X (G *ᵥ Z) = -det2 X Z := by
      have := det2_deck hG X Z; rw [h, det2_neg_left] at this; linarith
    have hX1 : det2 X Y₁ = -1 := by
      have := det2_deck hG X Y₁; rw [h, hY, det2_neg_left, hXY] at this; linarith
    have hV := par (Y₁ + Y₀) Z (by simp only [det2] at hX1 hXY ⊢; simp; linarith)
    have hV' : det2 Y₁ Z = -det2 Y₀ Z + det2 Y₁ Y₀ * det2 X Z := by
      have h0 : det2 (Y₁ + Y₀) Y₀ = det2 Y₁ Y₀ := by simp [det2]; ring
      rw [h0] at hV; simp only [det2] at hV ⊢; simp at hV; linarith
    refine ⟨by rw [e2]; exact neg_ne_zero.2 hZ, ?_⟩
    have hZ' : (det2 X Z : ℝ) ≠ 0 := by exact_mod_cast hZ
    simp only [fanCoord, e1, e2, hV']; push_cast; field_simp; ring

theorem exists_Y0 {X : Z2} (hX : Primitive X) : ∃ Y₀ : Z2, det2 X Y₀ = 1 := by
  rw [primitive_iff] at hX
  obtain ⟨u, v, huv⟩ := hX
  exact ⟨![-v, u], by simp [det2]; linarith⟩

theorem rot3_iter_three_mul {α : Type*} (t : α × α × α) (k : ℕ) : rot3^[3 * k] t = t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply]
    exact (congrArg _ (rot3_rot3_rot3 t)).trans ih

theorem rot3_iter_mod {α : Type*} (t : α × α × α) (i : ℕ) : rot3^[i] t = rot3^[i % 3] t := by
  conv_lhs => rw [← Nat.mod_add_div i 3]
  rw [Function.iterate_add_apply, rot3_iter_three_mul]

/-- From a value in `(b n, b 0]` of a sequence, a step containing it. -/
theorem find_step (b : ℕ → ℝ) {n : ℕ} {x : ℝ} (h0 : x ≤ b 0)
    (hn : b n < x) : ∃ l, l < n ∧ b (l + 1) < x ∧ x ≤ b l := by
  have hex : ∃ l, b (l + 1) < x := by
    rcases n with _ | n
    · exact absurd h0 (not_le.2 hn)
    · exact ⟨n, hn⟩
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · rcases n with _ | n
    · exact absurd h0 (not_le.2 hn)
    · have := Nat.find_min' hex hn; omega
  · rcases h : Nat.find hex with _ | l
    · exact h0
    · have := Nat.find_min hex (show l < Nat.find hex by omega)
      push Not at this; exact this

variable {N : Net} {R : RivinWitness N}

theorem TFace.move_pts (F : TFace R) (H : Matrix (Fin 2) (Fin 2) ℤ) (hH : IsDeck R.lab H) :
    (F.move H hH).pts = (H *ᵥ F.pts.1, H *ᵥ F.pts.2.1, H *ᵥ F.pts.2.2) := by
  simp only [TFace.pts, TFace.move, TFace.lft, Matrix.mulVec_mulVec]

/-- The next face turning about the first point. -/
noncomputable def TFace.turn (F : TFace R) : TFace R := Classical.choose F.rot.rot.neighbor

theorem TFace.turn_spec (F : TFace R) : PEq F.turn.pts.1 F.pts.1 ∧ PEq F.turn.pts.2.1 F.pts.2.2 := by
  obtain ⟨-, -, h1, h2⟩ := Classical.choose_spec F.rot.rot.neighbor
  have e1 : PEq F.rot.rot.pts.2.1 F.pts.1 := by rw [TFace.pts_rot_rot]; exact PEq.refl _
  have e2 : PEq F.rot.rot.pts.1 F.pts.2.2 := by rw [TFace.pts_rot_rot]; exact PEq.refl _
  exact ⟨h1.trans e1, h2.trans e2⟩

/-- A placed face at `X`: its far edge has nonzero determinants against `X`, and descends along `X`'s
horocycle. -/
theorem fan_face {X Y₀ : Z2} (hXY : det2 X Y₀ = 1) (F : TFace R) (hF : PEq F.pts.1 X) :
    det2 X F.pts.2.1 ≠ 0 ∧ det2 X F.pts.2.2 ≠ 0 ∧ fanCoord X Y₀ F.pts.2.2 < fanCoord X Y₀ F.pts.2.1 := by
  obtain ⟨c1, c2, c3⟩ := F.ccw
  have hprod : det2 X F.pts.2.1 * det2 X F.pts.2.2 < 0 := by
    rcases hF with h | h <;> rw [h] at c1 c3
    · rw [det2_comm] at c3; nlinarith
    · rw [det2_neg_left] at c1; rw [det2_neg_right, det2_comm] at c3; nlinarith
  have hB : det2 X F.pts.2.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod; exact lt_irrefl _ hprod
  have hC : det2 X F.pts.2.2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hprod; exact lt_irrefl _ hprod
  refine ⟨hB, hC, ?_⟩
  have e := det2_fan hXY hB hC
  have hp : ((det2 X F.pts.2.1 : ℤ) : ℝ) * (det2 X F.pts.2.2 : ℝ) < 0 := by exact_mod_cast hprod
  have c2' : (0 : ℝ) < (det2 F.pts.2.1 F.pts.2.2 : ℝ) := by exact_mod_cast c2
  nlinarith

/-- Powers of a deck transformation fixing `X` up to sign, with its shift. -/
theorem pow_shift {X Y₀ : Z2} {H : Matrix (Fin 2) (Fin 2) ℤ} (hH : IsDeck R.lab H) (hHX : PEq (H *ᵥ X) X)
    {σ : ℝ} (hσ : ∀ Z, det2 X Z ≠ 0 → det2 X (H *ᵥ Z) ≠ 0 ∧ fanCoord X Y₀ (H *ᵥ Z) = fanCoord X Y₀ Z + σ)
    (k : ℕ) : IsDeck R.lab (H ^ k) ∧ PEq (H ^ k *ᵥ X) X ∧ ∀ Z, det2 X Z ≠ 0 →
      det2 X (H ^ k *ᵥ Z) ≠ 0 ∧ fanCoord X Y₀ (H ^ k *ᵥ Z) = fanCoord X Y₀ Z + k * σ := by
  induction k with
  | zero => exact ⟨by simpa using IsDeck.one R.lab, by simp; exact PEq.refl X, fun Z hZ => by simp [hZ]⟩
  | succ k ih =>
    obtain ⟨d, p, sh⟩ := ih
    refine ⟨by rw [pow_succ]; exact d.mul hH, ?_, fun Z hZ => ?_⟩
    · rw [pow_succ, ← Matrix.mulVec_mulVec]; exact (hHX.mulVec _).trans p
    · rw [pow_succ, ← Matrix.mulVec_mulVec]
      obtain ⟨n1, e1⟩ := hσ Z hZ
      obtain ⟨n2, e2⟩ := sh _ n1
      refine ⟨n2, ?_⟩
      rw [e2, e1]; push_cast; ring

/-- **The fan.** Every Farey point `W` off `X` lies in the closed arc opposite `X` of some placed face at `X`. -/
theorem fan (F₀ : TFace R) {Y₀ W : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (hXW : det2 F₀.pts.1 W ≠ 0) :
    ∃ F : TFace R, PEq F.pts.1 F₀.pts.1 ∧ side F.pts.2.1 F.pts.2.2 W ≤ 0 := by
  set X := F₀.pts.1
  set s := fanCoord X Y₀
  set seq : ℕ → TFace R := fun j => TFace.turn^[j] F₀
  have seq_succ : ∀ j, seq (j + 1) = (seq j).turn := fun j => Function.iterate_succ_apply' _ _ _
  have hX : ∀ j, PEq (seq j).pts.1 X := by
    intro j; induction j with
    | zero => exact PEq.refl _
    | succ j ih => rw [seq_succ]; exact (seq j).turn_spec.1.trans ih
  set b : ℕ → ℝ := fun j => s (seq j).pts.2.1
  have hbC : ∀ j, b (j + 1) = s (seq j).pts.2.2 := fun j => by
    simp only [b, seq_succ]; exact fanCoord_peq _ _ (seq j).turn_spec.2
  have hb : ∀ j, b (j + 1) < b j := fun j => by
    rw [hbC]; exact (fan_face hXY (seq j) (hX j)).2.2
  have anti : StrictAnti b := strictAnti_nat_of_succ_lt hb
  -- a corner recurs
  obtain ⟨j₁, j₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun j => ((seq j).t, (⟨(seq j).i % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3)))
  simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
  obtain ⟨j, j', hjj, ht, hi⟩ : ∃ j j', j < j' ∧ (seq j).t = (seq j').t ∧ (seq j).i % 3 = (seq j').i % 3 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨j₁, j₂, h, heq.1, heq.2⟩
    · exact ⟨j₂, j₁, h, heq.1.symm, heq.2.symm⟩
  set G := (seq j').g * (seq j).g.adjugate
  have hGd : IsDeck R.lab G := (seq j').deck.mul (seq j).deck.adj
  have hlft : (seq j').lft = (seq j).lft := by
    simp only [TFace.lft]; rw [rot3_iter_mod, ← ht, ← hi, ← rot3_iter_mod]
  have hGB : G *ᵥ (seq j).pts.2.1 = (seq j').pts.2.1 := by
    simp only [G, TFace.pts, ← Matrix.mulVec_mulVec, adjugate_mulVec (seq j).deck.1, hlft]
  have hGA : G *ᵥ (seq j).pts.1 = (seq j').pts.1 := by
    simp only [G, TFace.pts, ← Matrix.mulVec_mulVec, adjugate_mulVec (seq j).deck.1, hlft]
  have hGX : PEq (G *ᵥ X) X := by
    have := ((hX j).symm.mulVec G); rw [hGA] at this; exact this.trans (hX j')
  obtain ⟨τ, hτ⟩ := fan_shift hXY hGd.1 hGX
  have hBj := (fan_face hXY (seq j) (hX j)).1
  have hτb : b j' = b j + τ := by
    simp only [b]; rw [← hGB]; exact (hτ _ hBj).2
  have hτ0 : τ < 0 := by have := anti hjj; linarith
  -- the inverse and its shift
  have hAd : IsDeck R.lab G.adjugate := hGd.adj
  have hAX : PEq (G.adjugate *ᵥ X) X := by
    have := hGX.mulVec G.adjugate; rw [adjugate_mulVec hGd.1] at this; exact this.symm
  obtain ⟨τ', hτ'⟩ := fan_shift hXY hAd.1 hAX
  have hτ'' : τ' = -τ := by
    obtain ⟨n1, e1⟩ := hτ' _ hBj
    obtain ⟨-, e2⟩ := hτ _ n1
    rw [mulVec_adjugate hGd.1, e1] at e2; linarith
  rw [hτ''] at hτ'
  -- the power of `G` that brings `s W` into `(b j', b j]`
  set m : ℤ := ⌊(b j - s W) / (-τ)⌋
  obtain ⟨H, hHd, hHX, hHs⟩ : ∃ H : Matrix (Fin 2) (Fin 2) ℤ, IsDeck R.lab H ∧ PEq (H *ᵥ X) X ∧
      ∀ Z, det2 X Z ≠ 0 → det2 X (H *ᵥ Z) ≠ 0 ∧ s (H *ᵥ Z) = s Z + m * τ := by
    rcases Int.eq_nat_or_neg m with ⟨k, hk | hk⟩
    · obtain ⟨d, p, sh⟩ := pow_shift hGd hGX hτ k
      exact ⟨G ^ k, d, p, fun Z hZ => by rw [hk]; push_cast; exact sh Z hZ⟩
    · obtain ⟨d, p, sh⟩ := pow_shift hAd hAX hτ' k
      refine ⟨G.adjugate ^ k, d, p, fun Z hZ => ?_⟩
      obtain ⟨n1, e1⟩ := sh Z hZ
      refine ⟨n1, ?_⟩
      rw [hk]; push_cast
      change fanCoord X Y₀ _ = fanCoord X Y₀ Z + _
      rw [e1]; ring
  set t' := s W - m * τ
  have hm1 : (m : ℝ) ≤ (b j - s W) / (-τ) := Int.floor_le _
  have hm2 : (b j - s W) / (-τ) < m + 1 := Int.lt_floor_add_one _
  have hnτ : 0 < -τ := by linarith
  have ht1 : t' ≤ b j := by
    have := (le_div_iff₀ hnτ).1 hm1; simp only [t']; nlinarith
  have ht2 : b j' < t' := by
    have := (div_lt_iff₀ hnτ).1 hm2; simp only [t']; rw [hτb]; nlinarith
  -- the step containing `t'`
  obtain ⟨l, hl, hl1, hl2⟩ := find_step (fun k => b (j + k)) (n := j' - j)
    (by simpa using ht1) (by show b (j + (j' - j)) < t'; rw [Nat.add_sub_cancel' hjj.le]; exact ht2)
  set F := (seq (j + l)).move H hHd
  have hFp := (seq (j + l)).move_pts H hHd
  have hfl := fan_face hXY (seq (j + l)) (hX (j + l))
  refine ⟨F, ?_, ?_⟩
  · rw [hFp]; exact ((hX (j + l)).mulVec H).trans hHX
  · obtain ⟨nB, eB⟩ := hHs _ hfl.1
    obtain ⟨nC, eC⟩ := hHs _ hfl.2.1
    have hsd := side_fan hXY nB nC hXW
    have qB : H *ᵥ (seq (j + l)).pts.2.1 = F.pts.2.1 := by rw [hFp]
    have qC : H *ᵥ (seq (j + l)).pts.2.2 = F.pts.2.2 := by rw [hFp]
    rw [qB, qC] at hsd; rw [qB] at eB; rw [qC] at eC
    have eC' : s F.pts.2.2 = b (j + l + 1) + m * τ := by rw [eC, hbC]
    have eB' : s F.pts.2.1 = b (j + l) + m * τ := eB
    have hl1' : b (j + l + 1) < t' := hl1
    have h1 : s W - s F.pts.2.1 ≤ 0 := by simp only [t'] at hl2; rw [eB']; linarith
    have h2 : s F.pts.2.2 - s W < 0 := by simp only [t'] at hl1'; rw [eC']; linarith
    have h3 : s F.pts.2.2 - s F.pts.2.1 < 0 := by linarith
    have : (side F.pts.2.1 F.pts.2.2 W : ℝ) ≤ 0 := by
      rw [hsd]
      apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      have := mul_nonneg_of_nonpos_of_nonpos h1 h2.le
      nlinarith
    exact_mod_cast this

/-- At a vertex of a placed face the development is that vertex. -/
theorem vertex_le (F : TFace R) {W : Z2} (hW : Primitive W) (hWC : det2 F.pts.2.2 W = 0) (q : Fin N.V) :
    -mink (R.vec (R.lab W)) (R.vec q) ≤ -mink (F.dev W) (R.vec q) := by
  obtain ⟨-, c2, c3⟩ := F.ccw
  obtain ⟨-, -, pC⟩ := F.primitive
  have hpeq : PEq W F.pts.2.2 := (pC.peq_of_det2_eq_zero hW hWC).symm
  have hdev : F.dev W = F.vecs.2.2 := by
    simp only [TFace.dev]
    rw [dev_peq _ _ _ (PEq.refl _) (PEq.refl _) (PEq.refl _) hpeq]
    exact dev_at_C _ _ _ c2.ne' c3.ne'
  have hlab : R.lab W = F.labs.2.2 := by
    rw [hpeq.lab R.farey.neg]; exact F.lab_pts.2.2
  rw [hdev, hlab]; rfl

/-- **The arm comparison.** For a Farey point `W` off `X`, a placed face at `X` whose opposite arc holds `W`,
and whose development of `W` is no farther (in `-mink` against every vertex) than the vertex labelled by `W`. -/
theorem arm (hH : HingeCmp R) (F₀ : TFace R) {W : Z2} (hW : Primitive W)
    (hXW : det2 F₀.pts.1 W ≠ 0) :
    ∃ F : TFace R, PEq F.pts.1 F₀.pts.1 ∧ side F.pts.2.1 F.pts.2.2 W ≤ 0 ∧
      ∀ q, -mink (R.vec (R.lab W)) (R.vec q) ≤ -mink (F.dev W) (R.vec q) := by
  obtain ⟨Y₀, hY⟩ := exists_Y0 F₀.primitive.1
  obtain ⟨F, hFX, hFW⟩ := fan F₀ hY hXW
  refine ⟨F, hFX, hFW, ?_⟩
  obtain ⟨c1, c2, c3⟩ := F.ccw
  rcases hFW.lt_or_eq with hlt | heq
  · have hp : F.rot.pts.1 = F.pts.2.1 ∧ F.rot.pts.2.1 = F.pts.2.2 := by rw [F.pts_rot]; exact ⟨rfl, rfl⟩
    have e : side F.pts.2.1 F.pts.2.2 F.pts.1 =
        det2 F.pts.1 F.pts.2.1 * det2 F.pts.2.2 F.pts.1 * det2 F.pts.2.1 F.pts.2.2 := by
      simp only [side, det2]; ring
    have hGX : 0 < side F.rot.pts.1 F.rot.pts.2.1 F.pts.1 := by
      rw [hp.1, hp.2, e]; exact mul_pos (mul_pos c1 c3) c2
    have hGW : side F.rot.pts.1 F.rot.pts.2.1 W < 0 := by rw [hp.1, hp.2]; exact hlt
    obtain ⟨F', hle, hX', hW', -⟩ := cross_edge hH F.rot hGX hGW
    intro q
    have h1 := walk hH hW _ F' le_rfl hX' hW' q
    have h2 := hle q
    rw [F.dev_rot'] at h2
    exact h1.trans h2
  · rw [side_eq] at heq
    have hprod : det2 F.pts.2.1 W * det2 F.pts.2.2 W = 0 := by
      rcases mul_eq_zero.1 heq with h | h
      · exact neg_eq_zero.1 h
      · exact absurd h c2.ne'
    intro q
    rcases mul_eq_zero.1 hprod with h | h
    · have hr : F.rot.rot.pts.2.2 = F.pts.2.1 := by rw [F.pts_rot_rot]
      rw [← hr] at h
      have := vertex_le F.rot.rot hW h q
      rwa [F.rot.dev_rot', F.dev_rot'] at this
    · exact vertex_le F hW h q

end IdealPrime
