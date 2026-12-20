import FixedSep.LatChart

/-!
# Lattice development (C4c, part 2a): the lattice chart of an embedded cone-free flat disc
-/

set_option autoImplicit false

namespace FixedSep.LatDev

noncomputable section

open FixedSep Net Complex Fin.NatCast Seam LatChart
open scoped Real

variable {N : Net}

/-! ## Rays and quadrants -/

/-- The straight successor: the vertex after `b` on the ray through `a` and `b`, three link steps
on from `a` in the link of `b`. -/
def strNext (N : Net) (a b : Fin N.V) : Fin N.V := N.linkIter b a 3

/-- The ray from `x₀` through its `k`-th link vertex. -/
def devRay (N : Net) (x₀ : Fin N.V) (k : ℕ) : ℕ → Fin N.V
  | 0 => x₀
  | 1 => N.lv x₀ k
  | n + 2 => strNext N (devRay N x₀ k n) (devRay N x₀ k (n + 1))

/-- The development of the quadrant between the rays `k` and `k + 1`: `devQuad a b` is the vertex
`a` steps along ray `k` and `b` steps along ray `k + 1`. -/
def devQuad (N : Net) (x₀ : Fin N.V) (k : ℕ) : ℕ → ℕ → Fin N.V
  | a, 0 => devRay N x₀ k a
  | 0, b + 1 => devRay N x₀ (k + 1) (b + 1)
  | a + 1, b + 1 => N.linkNext (devQuad N x₀ k a (b + 1)) (devQuad N x₀ k (a + 1) b)

variable {x₀ : Fin N.V} {k : ℕ}

theorem devQuad_zero_right (a : ℕ) : devQuad N x₀ k a 0 = devRay N x₀ k a := by
  cases a <;> simp [devQuad]

theorem devQuad_zero_left (b : ℕ) : devQuad N x₀ k 0 b = devRay N x₀ (k + 1) b := by
  cases b <;> simp [devQuad, devRay]

theorem devQuad_succ_succ (a b : ℕ) :
    devQuad N x₀ k (a + 1) (b + 1) =
      N.linkNext (devQuad N x₀ k a (b + 1)) (devQuad N x₀ k (a + 1) b) := by
  simp [devQuad]

/-- The up face of the quadrant at `(a, b)` is a face of the net. -/
def QUp (N : Net) (q : ℕ → ℕ → Fin N.V) (a b : ℕ) : Prop :=
  (q (a + 1) b, q a (b + 1)) ∈ N.linkArcs (q a b)

/-- The down face of the quadrant at `(a, b)` is a face of the net. -/
def QDown (N : Net) (q : ℕ → ℕ → Fin N.V) (a b : ℕ) : Prop :=
  (q (a + 1) (b + 1), q a (b + 1)) ∈ N.linkArcs (q (a + 1) b)

/-! ## The quadrant lemma -/

theorem arc_next (hN : N.ClosedOriented) {v x y : Fin N.V} (h : (x, y) ∈ N.linkArcs v) :
    (y, N.linkNext v y) ∈ N.linkArcs v := by
  obtain ⟨z, hz⟩ := exists_linkArcs_of_end hN h
  rw [linkNext_eq_of_mem hN hz]
  exact hz

theorem qDown_of_qUp (hN : N.ClosedOriented) {q : ℕ → ℕ → Fin N.V} {a b : ℕ}
    (hq : q (a + 1) (b + 1) = N.linkNext (q a (b + 1)) (q (a + 1) b)) (h : QUp N q a b) :
    QDown N q a b := by
  have h1 := (mem_linkArcs_rotate hN).1 h
  have h2 := (mem_linkArcs_rotate hN).1 h1
  have h3 := arc_next hN h2
  rw [← hq] at h3
  exact (mem_linkArcs_rotate hN).1 h3

/-- Five consecutive arcs at a degree-six vertex close up. -/
theorem arc_close (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (h6 : N.deg v = 6) {y₀ y₁ y₂ y₃ y₄ y₅ : Fin N.V} (h0 : (y₀, y₁) ∈ N.linkArcs v)
    (h1 : (y₁, y₂) ∈ N.linkArcs v) (h2 : (y₂, y₃) ∈ N.linkArcs v) (h3 : (y₃, y₄) ∈ N.linkArcs v)
    (h4 : (y₄, y₅) ∈ N.linkArcs v) : (y₅, y₀) ∈ N.linkArcs v := by
  obtain ⟨t, -, e0, e1⟩ := exists_lv_of_mem hN hL h0
  have e2 : N.lv v (t + 2) = y₂ := by
    show N.linkNext v (N.lv v (t + 1)) = y₂
    rw [e1, linkNext_eq_of_mem hN h1]
  have e3 : N.lv v (t + 3) = y₃ := by
    show N.linkNext v (N.lv v (t + 2)) = y₃
    rw [e2, linkNext_eq_of_mem hN h2]
  have e4 : N.lv v (t + 4) = y₄ := by
    show N.linkNext v (N.lv v (t + 3)) = y₄
    rw [e3, linkNext_eq_of_mem hN h3]
  have e5 : N.lv v (t + 5) = y₅ := by
    show N.linkNext v (N.lv v (t + 4)) = y₅
    rw [e4, linkNext_eq_of_mem hN h4]
  have e6 : N.lv v (t + 6) = y₀ := by
    rw [← e0, show t + 6 = N.deg v + t by omega, lv_deg_add hN hL]
  have := lv_arc hN hL (t + 5)
  rwa [e5, e6] at this

theorem lv_add_three (v : Fin N.V) (t : ℕ) : N.linkIter v (N.lv v t) 3 = N.lv v (t + 3) := by
  unfold Net.lv
  rw [← linkIter_add]

/-- The corner of the quadrant: `(0, 0)`. -/
theorem qUp_zero_zero (h : N.IsTriSurface) : QUp N (devQuad N x₀ k) 0 0 := by
  have e1 : devQuad N x₀ k 1 0 = N.lv x₀ k := by rw [devQuad_zero_right]; rfl
  have e2 : devQuad N x₀ k 0 1 = N.lv x₀ (k + 1) := by rw [devQuad_zero_left]; rfl
  have e0 : devQuad N x₀ k 0 0 = x₀ := by rw [devQuad_zero_right]; rfl
  unfold QUp
  rw [e1, e2, e0]
  exact lv_arc h.1 (h.2.1 x₀) k

/-- Along ray `k + 1` the quadrant needs no degree: the ray turns three faces on its quadrant's
side. -/
theorem qUp_zero_succ (h : N.IsTriSurface) {b : ℕ} (hb : QUp N (devQuad N x₀ k) 0 b) :
    QUp N (devQuad N x₀ k) 0 (b + 1) := by
  have hL := h.2.1 (devQuad N x₀ k 0 (b + 1))
  have h1 := (mem_linkArcs_rotate h.1).1 ((mem_linkArcs_rotate h.1).1 hb)
  obtain ⟨t, -, e0, e1⟩ := exists_lv_of_mem h.1 hL h1
  have e2 : devQuad N x₀ k 1 (b + 1) = N.lv (devQuad N x₀ k 0 (b + 1)) (t + 2) := by
    rw [devQuad_succ_succ 0 b]
    show _ = N.linkNext _ (N.lv _ (t + 1))
    rw [e1]
  have e3 : devQuad N x₀ k 0 (b + 1 + 1) = N.lv (devQuad N x₀ k 0 (b + 1)) (t + 3) := by
    rw [← lv_add_three, e0]
    simp only [devQuad_zero_left]
    rfl
  unfold QUp
  rw [e2, e3, show t + 3 = t + 2 + 1 by omega]
  exact lv_arc h.1 hL (t + 2)

theorem qUp_zero (h : N.IsTriSurface) (b : ℕ) : QUp N (devQuad N x₀ k) 0 b := by
  induction b with
  | zero => exact qUp_zero_zero h
  | succ b ih => exact qUp_zero_succ h ih

/-- Along ray `k` the quadrant needs degree six: the ray turns three faces on the other side. -/
theorem qUp_succ_zero (h : N.IsTriSurface) {a : ℕ} (ha : QUp N (devQuad N x₀ k) a 0)
    (h6 : N.deg (devQuad N x₀ k (a + 1) 0) = 6) : QUp N (devQuad N x₀ k) (a + 1) 0 := by
  have hL := h.2.1 (devQuad N x₀ k (a + 1) 0)
  have hd := qDown_of_qUp h.1 (devQuad_succ_succ a 0) ha
  have h1 := (mem_linkArcs_rotate h.1).1 ha
  obtain ⟨t, -, e0, e1⟩ := exists_lv_of_mem h.1 hL hd
  have e2 : N.lv (devQuad N x₀ k (a + 1) 0) (t + 2) = devQuad N x₀ k a 0 := by
    show N.linkNext _ (N.lv _ (t + 1)) = _
    rw [e1, linkNext_eq_of_mem h.1 h1]
  have e5 : devQuad N x₀ k (a + 1 + 1) 0 = N.lv (devQuad N x₀ k (a + 1) 0) (t + 5) := by
    rw [show t + 5 = t + 2 + 3 by omega, ← lv_add_three, e2]
    simp only [devQuad_zero_right]
    rfl
  have e6 : N.lv (devQuad N x₀ k (a + 1) 0) (t + 6) = devQuad N x₀ k (a + 1) (0 + 1) := by
    rw [← e0, show t + 6 = N.deg (devQuad N x₀ k (a + 1) 0) + t by omega, lv_deg_add h.1 hL]
  unfold QUp
  rw [e5, ← e6, show t + 6 = t + 5 + 1 by omega]
  exact lv_arc h.1 hL (t + 5)

/-- Inside the quadrant: the sixth face at a degree-six vertex. -/
theorem qUp_succ_succ (h : N.IsTriSurface) {a b : ℕ} (h01 : QUp N (devQuad N x₀ k) a (b + 1))
    (h00 : QUp N (devQuad N x₀ k) a b) (h10 : QUp N (devQuad N x₀ k) (a + 1) b)
    (h6 : N.deg (devQuad N x₀ k (a + 1) (b + 1)) = 6) :
    QUp N (devQuad N x₀ k) (a + 1) (b + 1) := by
  set q := devQuad N x₀ k with hq
  have hN := h.1
  have d01 := qDown_of_qUp hN (by rw [hq, devQuad_succ_succ]) h01
  have d00 := qDown_of_qUp hN (by rw [hq, devQuad_succ_succ]) h00
  have d10 := qDown_of_qUp hN (by rw [hq, devQuad_succ_succ]) h10
  have f3 : (q a (b + 1 + 1), q a (b + 1)) ∈ N.linkArcs (q (a + 1) (b + 1)) :=
    (mem_linkArcs_rotate hN).1 h01
  have f4 : (q a (b + 1), q (a + 1) b) ∈ N.linkArcs (q (a + 1) (b + 1)) :=
    (mem_linkArcs_rotate hN).1 d00
  have f5 : (q (a + 1) b, q (a + 1 + 1) b) ∈ N.linkArcs (q (a + 1) (b + 1)) :=
    (mem_linkArcs_rotate hN).1 ((mem_linkArcs_rotate hN).1 h10)
  have f6 : (q (a + 1 + 1) b, q (a + 1 + 1) (b + 1)) ∈ N.linkArcs (q (a + 1) (b + 1)) :=
    (mem_linkArcs_rotate hN).1 ((mem_linkArcs_rotate hN).1 d10)
  exact arc_close hN (h.2.1 _) h6 d01 f3 f4 f5 f6

/-- **The quadrant lemma.** If the vertices of the box `[1, a] × [0, b]` of the quadrant have degree
six, the up face at `(a, b)` is a face of the net. -/
theorem qUp_of_deg (h : N.IsTriSurface) :
    ∀ a b : ℕ, (∀ a' ≤ a, ∀ b' ≤ b, 1 ≤ a' → N.deg (devQuad N x₀ k a' b') = 6) →
      QUp N (devQuad N x₀ k) a b := by
  intro a
  induction a with
  | zero => exact fun b _ => qUp_zero h b
  | succ a iha =>
    intro b
    induction b with
    | zero =>
      intro hd
      exact qUp_succ_zero h (iha 0 fun a' ha' b' hb' h1 => hd a' (by omega) b' hb' h1)
        (hd (a + 1) le_rfl 0 le_rfl (by omega))
    | succ b ihb =>
      intro hd
      exact qUp_succ_succ h (iha (b + 1) fun a' ha' b' hb' h1 => hd a' (by omega) b' hb' h1)
        (iha b fun a' ha' b' hb' h1 => hd a' (by omega) b' (by omega) h1)
        (ihb fun a' ha' b' hb' h1 => hd a' ha' b' (by omega) h1)
        (hd (a + 1) le_rfl (b + 1) le_rfl (by omega))

theorem qDown_of_deg (h : N.IsTriSurface) {a b : ℕ}
    (hd : ∀ a' ≤ a, ∀ b' ≤ b, 1 ≤ a' → N.deg (devQuad N x₀ k a' b') = 6) :
    QDown N (devQuad N x₀ k) a b :=
  qDown_of_qUp h.1 (devQuad_succ_succ a b) (qUp_of_deg h a b hd)

/-! ## Rays are periodic at a degree-six centre -/

theorem devRay_add_six (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) (k : ℕ) :
    devRay N x₀ (k + 6) = devRay N x₀ k := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ =>
      show N.lv x₀ (k + 6) = N.lv x₀ k
      rw [show k + 6 = N.deg x₀ + k by omega, lv_deg_add h.1 (h.2.1 x₀)]
    | n + 2, ih =>
      show strNext N _ _ = strNext N _ _
      rw [ih n (by omega), ih (n + 1) (by omega)]

theorem devQuad_add_six (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) (k : ℕ) :
    devQuad N x₀ (k + 6) = devQuad N x₀ k := by
  funext a b
  induction a generalizing b with
  | zero => rw [devQuad_zero_left, devQuad_zero_left, show k + 6 + 1 = k + 1 + 6 by omega,
      devRay_add_six h h6]
  | succ a iha =>
    induction b with
    | zero => rw [devQuad_zero_right, devQuad_zero_right, devRay_add_six h h6]
    | succ b ihb => rw [devQuad_succ_succ, devQuad_succ_succ, iha, ihb]

/-! ## The developed labelling of the lattice -/

/-- The lattice point `a · ustep j + b · ustep (j + 1)` of the `j`-th sector. -/
def secPt (j : Fin 6) (a b : ℕ) : ℤ × ℤ := (a : ℤ) • ustep j + (b : ℤ) • ustep (j + 1)

/-- **The developed labelling** about `x₀`: the sector from ray `j` (included) to ray `j + 1`
(excluded) is labelled by the quadrant between the rays `k₀ + j` and `k₀ + j + 1`. -/
def devLabel (N : Net) (x₀ : Fin N.V) (k₀ : ℕ) (u : ℤ × ℤ) : Fin N.V :=
  if 1 ≤ u.1 ∧ 0 ≤ u.2 then devQuad N x₀ k₀ u.1.toNat u.2.toNat
  else if u.1 ≤ 0 ∧ 1 ≤ u.1 + u.2 then devQuad N x₀ (k₀ + 1) (u.1 + u.2).toNat (-u.1).toNat
  else if 1 ≤ u.2 ∧ u.1 + u.2 ≤ 0 then devQuad N x₀ (k₀ + 2) u.2.toNat (-u.1 - u.2).toNat
  else if u.1 ≤ -1 ∧ u.2 ≤ 0 then devQuad N x₀ (k₀ + 3) (-u.1).toNat (-u.2).toNat
  else if 0 ≤ u.1 ∧ u.1 + u.2 ≤ -1 then devQuad N x₀ (k₀ + 4) (-u.1 - u.2).toNat u.1.toNat
  else if u.2 ≤ -1 ∧ 0 ≤ u.1 + u.2 then devQuad N x₀ (k₀ + 5) (-u.2).toNat (u.1 + u.2).toNat
  else x₀

variable {k₀ : ℕ}

theorem secPt_vals (a b : ℕ) :
    secPt 0 a b = ((a : ℤ), (b : ℤ)) ∧ secPt 1 a b = (-(b : ℤ), (a : ℤ) + b) ∧
      secPt 2 a b = (-(a : ℤ) - b, (a : ℤ)) ∧ secPt 3 a b = (-(a : ℤ), -(b : ℤ)) ∧
      secPt 4 a b = ((b : ℤ), -(a : ℤ) - b) ∧ secPt 5 a b = ((a : ℤ) + b, -(a : ℤ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [secPt, ustep] <;> ring

theorem devLabel_secPt_zero {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    devLabel N x₀ k₀ (secPt 0 a b) = devQuad N x₀ (k₀ + 0) a b := by
  rw [(secPt_vals a b).1]; unfold devLabel; dsimp only
  rw [if_pos (by omega)]; congr 1

theorem devLabel_secPt_one {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    devLabel N x₀ k₀ (secPt 1 a b) = devQuad N x₀ (k₀ + 1) a b := by
  rw [(secPt_vals a b).2.1]; unfold devLabel; dsimp only
  rw [if_neg (by omega), if_pos (by omega)]; congr 1 <;> omega

theorem devLabel_secPt_two {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    devLabel N x₀ k₀ (secPt 2 a b) = devQuad N x₀ (k₀ + 2) a b := by
  rw [(secPt_vals a b).2.2.1]; unfold devLabel; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega

theorem devLabel_secPt_three {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    devLabel N x₀ k₀ (secPt 3 a b) = devQuad N x₀ (k₀ + 3) a b := by
  rw [(secPt_vals a b).2.2.2.1]; unfold devLabel; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1 <;> omega

theorem devLabel_secPt_four {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    devLabel N x₀ k₀ (secPt 4 a b) = devQuad N x₀ (k₀ + 4) a b := by
  rw [(secPt_vals a b).2.2.2.2.1]; unfold devLabel; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega)]
  congr 1; omega

theorem devLabel_secPt_five {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    devLabel N x₀ k₀ (secPt 5 a b) = devQuad N x₀ (k₀ + 5) a b := by
  rw [(secPt_vals a b).2.2.2.2.2]; unfold devLabel; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega)]
  congr 1 <;> omega

theorem devLabel_secPt_pos (j : Fin 6) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    devLabel N x₀ k₀ (secPt j a b) = devQuad N x₀ (k₀ + (j : ℕ)) a b := by
  fin_cases j
  · exact devLabel_secPt_zero ha b
  · exact devLabel_secPt_one ha b
  · exact devLabel_secPt_two ha b
  · exact devLabel_secPt_three ha b
  · exact devLabel_secPt_four ha b
  · exact devLabel_secPt_five ha b

theorem secPt_zero_left (j : Fin 6) (b : ℕ) : secPt j 0 b = secPt (j + 1) b 0 := by
  simp [secPt]

theorem secPt_zero_zero (j : Fin 6) : secPt j 0 0 = 0 := by
  simp [secPt]

theorem devLabel_zero : devLabel N x₀ k₀ 0 = x₀ := by
  unfold devLabel
  simp

/-- On each closed sector the developed labelling is the development of its quadrant. -/
theorem devLabel_secPt (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) (j : Fin 6) (a b : ℕ) :
    devLabel N x₀ k₀ (secPt j a b) = devQuad N x₀ (k₀ + (j : ℕ)) a b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [secPt_zero_zero, devLabel_zero]
      exact (devQuad_zero_right (x₀ := x₀) (k := k₀ + (j : ℕ)) 0).symm
    · rw [secPt_zero_left, devLabel_secPt_pos (j + 1) hb 0, devQuad_zero_left, devQuad_zero_right,
        Fin.val_add_one]
      split_ifs with hj
      · subst hj
        show devRay N x₀ k₀ b = devRay N x₀ (k₀ + 6) b
        rw [devRay_add_six h h6]
      · rw [add_assoc]
  · exact devLabel_secPt_pos j ha b

/-! ## The faces of the quadrants -/

theorem secPt_succ_left (j : Fin 6) (a b : ℕ) : secPt j a b + ustep j = secPt j (a + 1) b := by
  simp only [secPt, Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel

theorem secPt_succ_right (j : Fin 6) (a b : ℕ) :
    secPt j a b + ustep (j + 1) = secPt j a (b + 1) := by
  simp only [secPt, Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel

theorem ustep_add_two (j : Fin 6) : ustep j + ustep (j + 1 + 1) = ustep (j + 1) := by
  fin_cases j <;> simp [ustep]

theorem secPt_down_corner (j : Fin 6) (a b : ℕ) :
    secPt j (a + 1) b + ustep (j + 1 + 1) = secPt j a (b + 1) := by
  rw [← secPt_succ_left, add_assoc, ustep_add_two, secPt_succ_right]

/-- The converse of `arc_corner`: an arc at any corner gives the arc at corner `0`. -/
theorem arc_zero_of_arc (hN : N.ClosedOriented) (φ : ℤ × ℤ → Fin N.V) {F : LatFace} (i : Fin 3)
    (h : (φ (corner F (i + 1)), φ (corner F (i + 2))) ∈ N.linkArcs (φ (corner F i))) :
    (φ F.2.1, φ F.2.2) ∈ N.linkArcs (φ F.1) := by
  fin_cases i
  · exact h
  · exact (mem_linkArcs_rotate hN).1 ((mem_linkArcs_rotate hN).1 h)
  · exact (mem_linkArcs_rotate hN).1 h

/-- The arc of the `j`-th sector face at `v` from the arc of the labels of its corners. -/
theorem arc_of_sector (hN : N.ClosedOriented) (φ : ℤ × ℤ → Fin N.V) (v : ℤ × ℤ) (j : Fin 6)
    (h : (φ (v + ustep j), φ (v + ustep (j + 1))) ∈ N.linkArcs (φ v)) :
    (φ (sector v j).1.2.1, φ (sector v j).1.2.2) ∈ N.linkArcs (φ (sector v j).1.1) := by
  obtain ⟨h0, h1, h2⟩ := corner_sector v j
  apply arc_zero_of_arc hN φ (sector v j).2
  rw [h0, h1, h2]
  exact h

/-- Every lattice face is the up or the down face of a quadrant square. -/
theorem exists_qFace {F : LatFace} (hF : IsLatFace F) : ∃ (j : Fin 6) (a b : ℕ),
    F = (sector (secPt j a b) j).1 ∨ F = (sector (secPt j (a + 1) b) (j + 1)).1 := by
  obtain ⟨p, r, rfl | rfl⟩ := hF
  · rcases le_or_gt 0 r with hr | hr <;> rcases le_or_gt 0 p with hp | hp
    · exact ⟨0, p.toNat, r.toNat, Or.inl (by
        simp [secPt, ustep, sector, upFace, downFace, Prod.ext_iff]; omega)⟩
    · rcases le_or_gt 0 (p + r) with hpr | hpr
      · exact ⟨1, (r + p).toNat, (-p - 1).toNat, Or.inr (by
          simp [secPt, ustep, sector, upFace, downFace, Prod.ext_iff]; omega)⟩
      · exact ⟨2, r.toNat, (-p - r - 1).toNat, Or.inl (by
          simp [secPt, ustep, sector, upFace, downFace, Prod.ext_iff]; omega)⟩
    · rcases le_or_gt 0 (p + r) with hpr | hpr
      · exact ⟨5, (-r - 1).toNat, (p + r).toNat, Or.inr (by
          simp [secPt, ustep, sector, upFace, downFace, Prod.ext_iff]; omega)⟩
      · exact ⟨4, (-p - r - 1).toNat, p.toNat, Or.inl (by
          simp [secPt, ustep, sector, upFace, downFace, Prod.ext_iff]; omega)⟩
    · exact ⟨3, (-p - 1).toNat, (-r - 1).toNat, Or.inr (by
        simp [secPt, ustep, sector, upFace, downFace, Prod.ext_iff]; omega)⟩
  · rcases le_or_gt 0 r with hr | hr <;> rcases le_or_gt 0 p with hp | hp
    · exact ⟨0, p.toNat, r.toNat, Or.inr (by
        simp [secPt, ustep, sector, upFace, downFace, Prod.ext_iff]; omega)⟩
    · rcases le_or_gt (-1) (p + r) with hpr | hpr
      · exact ⟨1, (r + p + 1).toNat, (-p - 1).toNat, Or.inl (by
          simp [secPt, ustep, sector, upFace, downFace, Prod.ext_iff]; omega)⟩
      · exact ⟨2, r.toNat, (-p - r - 2).toNat, Or.inr (by
          simp [secPt, ustep, sector, upFace, downFace, Prod.ext_iff]; omega)⟩
    · rcases le_or_gt (-1) (p + r) with hpr | hpr
      · exact ⟨5, (-r - 1).toNat, (p + r + 1).toNat, Or.inl (by
          simp [secPt, ustep, sector, upFace, downFace, Prod.ext_iff]; omega)⟩
      · exact ⟨4, (-p - r - 2).toNat, p.toNat, Or.inr (by
          simp [secPt, ustep, sector, upFace, downFace, Prod.ext_iff]; omega)⟩
    · exact ⟨3, (-p - 1).toNat, (-r - 1).toNat, Or.inl (by
        simp [secPt, ustep, sector, upFace, downFace, Prod.ext_iff]; omega)⟩

/-! ## Norms in the sectors -/

theorem sq_norm_add_mul_ω (x y : ℝ) : ‖(x : ℂ) + (y : ℂ) * ω‖ ^ 2 = x ^ 2 + x * y + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, ω_re, ω_im]
  linear_combination (y ^ 2 / 4) * sqrt3_mul_self

theorem latPt_natCast (a b : ℕ) : latPt a b = ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * ω := by
  simp [latPt]

theorem norm_latPt_le {a b : ℕ} {x y : ℝ} (hx : (a : ℝ) ≤ x) (hy : (b : ℝ) ≤ y) :
    ‖latPt a b‖ ≤ ‖(x : ℂ) + (y : ℂ) * ω‖ := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [latPt_natCast, sq_norm_add_mul_ω, sq_norm_add_mul_ω]
  nlinarith [mul_le_mul hx hy hb (by linarith), mul_le_mul hx hx ha (by linarith),
    mul_le_mul hy hy hb (by linarith)]

theorem latZ_secPt (j : Fin 6) (a b : ℕ) : latZ (secPt j a b) = ω ^ (j : ℕ) * latPt a b := by
  rw [secPt, latZ_add, latZ_zsmul, latZ_zsmul, latZ_ustep, latZ_ustep_succ, latPt]
  push_cast
  ring

theorem norm_latZ_secPt (j : Fin 6) (a b : ℕ) : ‖latZ (secPt j a b)‖ = ‖latPt a b‖ := by
  rw [latZ_secPt, norm_mul, norm_ω_pow, one_mul]

theorem sum_three_rot {M : Type*} [AddCommMonoid M] (g : Fin 3 → M) (k : Fin 3) :
    ∑ i, g i = g k + g (k + 1) + g (k + 2) := by
  rw [← Equiv.sum_comp (Equiv.addRight k) g, Fin.sum_univ_three]
  simp only [Equiv.coe_addRight, zero_add, add_comm (1 : Fin 3), add_comm (2 : Fin 3)]

/-- A point of the `j`-th sector face at `v`. -/
theorem eq_of_inLatFace_sector {v : ℤ × ℤ} {j : Fin 6} {z : ℂ}
    (hz : InLatFace (sector v j).1 z) : ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧
      z = latZ v + ω ^ (j : ℕ) * ((s : ℂ) + (t : ℂ) * ω) := by
  obtain ⟨l, hl0, hl1, rfl⟩ := hz
  obtain ⟨h0, h1, h2⟩ := corner_sector v j
  rw [sum_three_rot l (sector v j).2] at hl1
  refine ⟨l ((sector v j).2 + 1), l ((sector v j).2 + 2), hl0 _, hl0 _,
    by linarith [hl0 (sector v j).2], ?_⟩
  rw [sum_three_rot _ (sector v j).2, h0, h1, h2, latZ_add, latZ_add, latZ_ustep, latZ_ustep_succ]
  have e : (l (sector v j).2 : ℂ) = 1 - l ((sector v j).2 + 1) - l ((sector v j).2 + 2) := by
    have : l (sector v j).2 = 1 - l ((sector v j).2 + 1) - l ((sector v j).2 + 2) := by linarith
    rw [this]; push_cast; ring
  rw [e]
  ring

theorem ω_pow_fin_succ (j : Fin 6) : ω ^ ((j + 1 : Fin 6) : ℕ) = ω ^ ((j : ℕ) + 1) := by
  rw [← latZ_ustep, latZ_ustep_succ]

/-- The corner `secPt j a b` is the point of the up face nearest the centre. -/
theorem norm_le_of_inLatFace_up {j : Fin 6} {a b : ℕ} {z : ℂ}
    (hz : InLatFace (sector (secPt j a b) j).1 z) : ‖latPt a b‖ ≤ ‖z‖ := by
  obtain ⟨s, t, hs, ht, -, rfl⟩ := eq_of_inLatFace_sector hz
  have e : latZ (secPt j a b) + ω ^ (j : ℕ) * ((s : ℂ) + (t : ℂ) * ω) =
      ω ^ (j : ℕ) * ((((a : ℝ) + s : ℝ) : ℂ) + (((b : ℝ) + t : ℝ) : ℂ) * ω) := by
    rw [latZ_secPt, latPt_natCast]; push_cast; ring
  rw [e, norm_mul, norm_ω_pow, one_mul]
  exact norm_latPt_le (by linarith) (by linarith)

/-- The corner `secPt j a b` is no farther from the centre than any point of the down face. -/
theorem norm_le_of_inLatFace_down {j : Fin 6} {a b : ℕ} {z : ℂ}
    (hz : InLatFace (sector (secPt j (a + 1) b) (j + 1)).1 z) : ‖latPt a b‖ ≤ ‖z‖ := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := eq_of_inLatFace_sector hz
  have e : latZ (secPt j (a + 1) b) + ω ^ ((j + 1 : Fin 6) : ℕ) * ((s : ℂ) + (t : ℂ) * ω) =
      ω ^ (j : ℕ) * ((((a : ℝ) + 1 - t : ℝ) : ℂ) + (((b : ℝ) + s + t : ℝ) : ℂ) * ω) := by
    rw [ω_pow_fin_succ, latZ_secPt, latPt_natCast]
    push_cast
    linear_combination (ω ^ (j : ℕ) * (t : ℂ)) * ω_sq
  rw [e, norm_mul, norm_ω_pow, one_mul]
  exact norm_latPt_le (by linarith) (by linarith)

/-- **The arcs of the developed labelling.** If every lattice point of norm below `M` has a label
of degree six, every lattice face meeting the open disc of radius `M` is labelled by a face of
the net. -/
theorem devLabel_arc (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {M : ℝ}
    (hdeg : ∀ u : ℤ × ℤ, ‖latZ u‖ < M → N.deg (devLabel N x₀ k₀ u) = 6) {F : LatFace}
    (hF : IsLatFace F) {z : ℂ} (hz : InLatFace F z) (hzM : ‖z‖ < M) :
    (devLabel N x₀ k₀ F.2.1, devLabel N x₀ k₀ F.2.2) ∈ N.linkArcs (devLabel N x₀ k₀ F.1) := by
  obtain ⟨j, a, b, rfl | rfl⟩ := exists_qFace hF
  · have hn := norm_le_of_inLatFace_up hz
    have hd : ∀ a' ≤ a, ∀ b' ≤ b, 1 ≤ a' → N.deg (devQuad N x₀ (k₀ + (j : ℕ)) a' b') = 6 := by
      intro a' ha' b' hb' _
      rw [← devLabel_secPt h h6]
      refine hdeg _ (lt_of_le_of_lt ?_ hzM)
      rw [norm_latZ_secPt, latPt_natCast]
      exact (norm_latPt_le (Nat.cast_le.2 ha') (Nat.cast_le.2 hb')).trans hn
    apply arc_of_sector h.1
    rw [secPt_succ_left, secPt_succ_right, devLabel_secPt h h6, devLabel_secPt h h6,
      devLabel_secPt h h6]
    exact qUp_of_deg h a b hd
  · have hn := norm_le_of_inLatFace_down hz
    have hd : ∀ a' ≤ a, ∀ b' ≤ b, 1 ≤ a' → N.deg (devQuad N x₀ (k₀ + (j : ℕ)) a' b') = 6 := by
      intro a' ha' b' hb' _
      rw [← devLabel_secPt h h6]
      refine hdeg _ (lt_of_le_of_lt ?_ hzM)
      rw [norm_latZ_secPt, latPt_natCast]
      exact (norm_latPt_le (Nat.cast_le.2 ha') (Nat.cast_le.2 hb')).trans hn
    apply arc_of_sector h.1
    rw [secPt_succ_right, secPt_down_corner, devLabel_secPt h h6, devLabel_secPt h h6,
      devLabel_secPt h h6]
    exact qDown_of_deg h hd

/-! ## Faces along a ray -/

theorem exists_int_bracket (x m : ℝ) : ∃ ε > 0, ∃ k : ℤ, ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε →
    (k : ℝ) ≤ x + δ * m ∧ x + δ * m ≤ k + 1 := by
  rcases le_or_gt 0 m with hm | hm
  · have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one x
    refine ⟨(⌊x⌋ + 1 - x) / (m + 1), div_pos (by linarith) (by linarith), ⌊x⌋,
      fun δ hδ hδε => ⟨by nlinarith, ?_⟩⟩
    rw [le_div_iff₀ (by linarith)] at hδε
    nlinarith
  · have h1 := Int.le_ceil x
    have h2 := Int.ceil_lt_add_one x
    refine ⟨(x - (⌈x⌉ - 1)) / (1 - m), div_pos (by linarith) (by linarith), ⌈x⌉ - 1,
      fun δ hδ hδε => ⟨?_, ?_⟩⟩
    · rw [le_div_iff₀ (by linarith)] at hδε
      push_cast
      nlinarith
    · push_cast
      nlinarith

theorem crdA_ofReal_mul (δ : ℝ) (e : ℂ) : crdA ((δ : ℂ) * e) = δ * crdA e := by
  unfold crdA
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem crdB_ofReal_mul (δ : ℝ) (e : ℂ) : crdB ((δ : ℂ) * e) = δ * crdB e := by
  unfold crdB
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem inLatFace_of_rotW {F : LatFace} {z : ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t ≤ 1)
    (hz : z = ((1 - s - t : ℝ) : ℂ) * latZ F.1 + (s : ℂ) * latZ F.2.1 + (t : ℂ) * latZ F.2.2) :
    InLatFace F z := by
  refine ⟨rotW 0 s t, ?_, ?_, ?_⟩
  · intro i
    unfold rotW
    split_ifs <;> linarith
  · simp only [rotW, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · simp only [sum_rotW_mul]
    simpa using hz

theorem inLatFace_up {w : ℂ} {p r : ℤ} (hA : (p : ℝ) ≤ crdA w) (hB : (r : ℝ) ≤ crdB w)
    (hC : crdA w + crdB w ≤ p + r + 1) : InLatFace (upFace p r) w := by
  apply inLatFace_of_rotW (s := crdA w - p) (t := crdB w - r) (by linarith) (by linarith)
    (by linarith)
  simp only [upFace, latZ_eq]
  push_cast
  linear_combination eq_crd w

theorem inLatFace_down {w : ℂ} {p r : ℤ} (hA : crdA w ≤ p + 1) (hB : crdB w ≤ r + 1)
    (hC : (p : ℝ) + r + 1 ≤ crdA w + crdB w) : InLatFace (downFace p r) w := by
  apply inLatFace_of_rotW (s := crdA w + crdB w - p - r - 1) (t := p + 1 - crdA w)
    (by linarith) (by linarith) (by linarith)
  simp only [downFace, latZ_eq]
  push_cast
  linear_combination eq_crd w

/-- **Every ray starts in a face**: from any point, a short initial piece of the ray in any
direction lies in one closed lattice face. -/
theorem exists_face_ray (z e : ℂ) : ∃ ε > 0, ∃ F : LatFace, IsLatFace F ∧
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε → InLatFace F (z + (δ : ℂ) * e) := by
  obtain ⟨ε₁, hε₁, kA, hA⟩ := exists_int_bracket (crdA z) (crdA e)
  obtain ⟨ε₂, hε₂, kB, hB⟩ := exists_int_bracket (crdB z) (crdB e)
  obtain ⟨ε₃, hε₃, kC, hC⟩ := exists_int_bracket (crdA z + crdB z) (crdA e + crdB e)
  have hcA : ∀ δ : ℝ, crdA (z + (δ : ℂ) * e) = crdA z + δ * crdA e := fun δ => by
    rw [crdA_add, crdA_ofReal_mul]
  have hcB : ∀ δ : ℝ, crdB (z + (δ : ℂ) * e) = crdB z + δ * crdB e := fun δ => by
    rw [crdB_add, crdB_ofReal_mul]
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), ?_⟩
  have hb : ∀ δ : ℝ, 0 ≤ δ → δ ≤ min ε₁ (min ε₂ ε₃) →
      ((kA : ℝ) ≤ crdA z + δ * crdA e ∧ crdA z + δ * crdA e ≤ kA + 1) ∧
      ((kB : ℝ) ≤ crdB z + δ * crdB e ∧ crdB z + δ * crdB e ≤ kB + 1) ∧
      ((kC : ℝ) ≤ crdA z + crdB z + δ * (crdA e + crdB e) ∧
        crdA z + crdB z + δ * (crdA e + crdB e) ≤ kC + 1) := fun δ hδ hδε =>
    ⟨hA δ hδ (hδε.trans (min_le_left _ _)),
      hB δ hδ (hδε.trans ((min_le_right _ _).trans (min_le_left _ _))),
      hC δ hδ (hδε.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  rcases le_or_gt kC (kA + kB) with hk | hk
  · have hk' : (kC : ℝ) ≤ kA + kB := by exact_mod_cast hk
    refine ⟨upFace kA kB, ⟨kA, kB, Or.inl rfl⟩, fun δ hδ hδε => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hb δ hδ hδε
    have hm := mul_add δ (crdA e) (crdB e)
    exact inLatFace_up (by rw [hcA]; linarith) (by rw [hcB]; linarith)
      (by rw [hcA, hcB]; linarith)
  · have hk' : (kA : ℝ) + kB + 1 ≤ kC := by exact_mod_cast (show kA + kB + 1 ≤ kC by omega)
    refine ⟨downFace kA kB, ⟨kA, kB, Or.inr rfl⟩, fun δ hδ hδε => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hb δ hδ hδε
    have hm := mul_add δ (crdA e) (crdB e)
    exact inLatFace_down (by rw [hcA]; linarith) (by rw [hcB]; linarith)
      (by rw [hcA, hcB]; linarith)

/-! ## The chart is an isometry on each face of the region -/

theorem exists_sector_eq {F : LatFace} (hF : IsLatFace F) :
    ∃ (v : ℤ × ℤ) (j : Fin 6), F = (sector v j).1 := by
  obtain ⟨p, r, rfl | rfl⟩ := hF
  · exact ⟨(p, r), 0, by simp [sector]⟩
  · exact ⟨(p + 1, r), 1, by simp [sector]⟩

/-- **On a face of the region the chart is an isometry.** -/
theorem edist_latChart_of_face (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V}
    {𝓡 : Set LatFace} (hφ : IsLatChart N φ 𝓡) {F : LatFace} (hF : F ∈ 𝓡) {z₁ z₂ : ℂ}
    (h₁ : InLatFace F z₁) (h₂ : InLatFace F z₂) :
    edist (latChart hN φ z₁) (latChart hN φ z₂) = edist z₁ z₂ := by
  have hp₁ := latChart_pt hN φ (latDev_mem_surface hN hφ ⟨F, hF, h₁⟩)
  have hp₂ := latChart_pt hN φ (latDev_mem_surface hN hφ ⟨F, hF, h₂⟩)
  obtain ⟨hFl, harc⟩ := hφ F hF
  obtain ⟨v, j, rfl⟩ := exists_sector_eq hFl
  have hvj : (φ (v + ustep j), φ (v + ustep (j + 1))) ∈ N.linkArcs (φ v) := by
    have h := arc_corner hN φ harc (sector v j).2
    obtain ⟨c0, c1, c2⟩ := corner_sector v j
    rwa [c0, c1, c2] at h
  obtain ⟨n1, n2, n3⟩ := ne_of_mem_linkArcs hN hvj
  obtain ⟨g, hg, hge⟩ := exists_face_of_mem_linkArcs hN hvj
  have key : ∀ z, InLatFace (sector v j).1 z → ∃ u ∈ stdTri,
      z = latZ v + ω ^ (j : ℕ) * u ∧
      latDev φ z = N.faceMap (φ v, φ (v + ustep j), φ (v + ustep (j + 1))) u := by
    intro z hz
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := eq_of_inLatFace_sector hz
    have hu : (s : ℂ) + (t : ℂ) * ω ∈ stdTri :=
      mem_stdTri_iff_crd.2 (by rw [crdA_mk, crdB_mk]; exact ⟨hs, ht, hst⟩)
    exact ⟨_, hu, rfl, latDev_sector_faceMap φ v j hu⟩
  obtain ⟨u₁, hu₁, rfl, e₁⟩ := key z₁ h₁
  obtain ⟨u₂, hu₂, rfl, e₂⟩ := key z₂ h₂
  have hco : N.CoFacial (N.faceMap (φ v, φ (v + ustep j), φ (v + ustep (j + 1))) u₁)
      (N.faceMap (φ v, φ (v + ustep j), φ (v + ustep (j + 1))) u₂) :=
    ⟨g, hg, by rw [← hge]; exact faceMap_mem_faceSet _ hu₁,
      by rw [← hge]; exact faceMap_mem_faceSet _ hu₂⟩
  rw [FlatPt.edist_def, hp₁, hp₂, e₁, e₂, flatEDist_eq_edist hco,
    (faceMap_isometry (f := (φ v, φ (v + ustep j), φ (v + ustep (j + 1)))) n1 n2 n3).edist_eq,
    edist_dist u₁ u₂, edist_dist, dist_eq_norm, dist_eq_norm]
  congr 1
  rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, norm_ω_pow, one_mul]

/-! ## The chain lemma -/

/-- **Induction along `[0, 1]`.** If `P 0`, and about every `T ∈ [0, 1]` there is a window in which
`P` passes from any point at or before `T` to any point at or after `T`, then `P 1`. -/
theorem seg_induction {P : ℝ → Prop} (h0 : P 0)
    (hstep : ∀ T : ℝ, 0 ≤ T → T ≤ 1 → ∃ ε > 0, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₂ ≤ 1 →
      T - ε ≤ τ₁ → τ₁ ≤ T → T ≤ τ₂ → τ₂ ≤ T + ε → P τ₁ → P τ₂) : P 1 := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {τ | 0 ≤ τ ∧ τ ≤ 1 ∧ P τ} := ⟨_, rfl⟩
  have hmem : ∀ τ, τ ∈ S ↔ 0 ≤ τ ∧ τ ≤ 1 ∧ P τ := fun τ => by simp only [hS, Set.mem_setOf_eq]
  have h0S : (0 : ℝ) ∈ S := (hmem 0).2 ⟨le_rfl, zero_le_one, h0⟩
  have hbdd : BddAbove S := ⟨1, fun τ hτ => ((hmem τ).1 hτ).2.1⟩
  have hne : S.Nonempty := ⟨0, h0S⟩
  have hT0 : 0 ≤ sSup S := le_csSup hbdd h0S
  have hT1 : sSup S ≤ 1 := csSup_le hne fun τ hτ => ((hmem τ).1 hτ).2.1
  obtain ⟨ε, hε, hP⟩ := hstep (sSup S) hT0 hT1
  have hTS : P (sSup S) := by
    obtain ⟨τ, hτS, hτ⟩ := exists_lt_of_lt_csSup hne (show sSup S - ε < sSup S by linarith)
    obtain ⟨h1, -, h3⟩ := (hmem τ).1 hτS
    exact hP τ (sSup S) h1 hT1 hτ.le (le_csSup hbdd hτS) le_rfl (by linarith) h3
  rcases eq_or_lt_of_le hT1 with h | h
  · rw [← h]
    exact hTS
  · have h2 : min (sSup S + ε) 1 ∈ S := (hmem _).2 ⟨le_min (by linarith) zero_le_one,
      min_le_right _ _, hP (sSup S) _ hT0 (min_le_right _ _) (by linarith) le_rfl
        (le_min (by linarith) h.le) (min_le_left _ _) hTS⟩
    have h3 := le_csSup hbdd h2
    have h4 : sSup S < min (sSup S + ε) 1 := lt_min (by linarith) h
    linarith

/-- The point at parameter `τ` of the segment from `w` to `w'`. -/
def segPt (w w' : ℂ) (τ : ℝ) : ℂ := w + (τ : ℂ) * (w' - w)

theorem segPt_add_mul (w w' : ℂ) (τ δ : ℝ) :
    segPt w w' τ + (δ : ℂ) * (w' - w) = segPt w w' (τ + δ) := by
  unfold segPt
  push_cast
  ring

theorem segPt_add_mul_neg (w w' : ℂ) (τ δ : ℝ) :
    segPt w w' τ + (δ : ℂ) * -(w' - w) = segPt w w' (τ - δ) := by
  unfold segPt
  push_cast
  ring

theorem segPt_zero (w w' : ℂ) : segPt w w' 0 = w := by simp [segPt]

theorem segPt_one (w w' : ℂ) : segPt w w' 1 = w' := by simp [segPt]

theorem edist_segPt (w w' : ℂ) (τ₁ τ₂ : ℝ) :
    edist (segPt w w' τ₁) (segPt w w' τ₂) = ENNReal.ofReal (|τ₁ - τ₂| * ‖w' - w‖) := by
  rw [edist_dist, dist_eq_norm]
  congr 1
  unfold segPt
  rw [add_sub_add_left_eq_sub, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

/-- **The chain lemma.** If every lattice face containing two points of the segment from `w` to
`w'` lies in `𝓡`, the flat distance between the images of `w` and `w'` is at most `|w - w'|`. -/
theorem edist_latChart_le (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {w w' : ℂ}
    (hseg : ∀ F : LatFace, IsLatFace F → ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ < τ₂ → τ₂ ≤ 1 →
      InLatFace F (segPt w w' τ₁) → InLatFace F (segPt w w' τ₂) → F ∈ 𝓡) :
    edist (latChart hN φ w) (latChart hN φ w') ≤ edist w w' := by
  have hface : ∀ F : LatFace, IsLatFace F → ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ 1 →
      InLatFace F (segPt w w' τ₁) → InLatFace F (segPt w w' τ₂) →
      edist (latChart hN φ w) (latChart hN φ (segPt w w' τ₁)) ≤
        ENNReal.ofReal (τ₁ * ‖w' - w‖) →
      edist (latChart hN φ w) (latChart hN φ (segPt w w' τ₂)) ≤
        ENNReal.ofReal (τ₂ * ‖w' - w‖) := by
    intro F hF τ₁ τ₂ h1 h12 h2 hF1 hF2 hP
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact hP
    have hFR := hseg F hF τ₁ τ₂ h1 hlt h2 hF1 hF2
    calc edist (latChart hN φ w) (latChart hN φ (segPt w w' τ₂))
        ≤ edist (latChart hN φ w) (latChart hN φ (segPt w w' τ₁)) +
          edist (latChart hN φ (segPt w w' τ₁)) (latChart hN φ (segPt w w' τ₂)) :=
          edist_triangle _ _ _
      _ ≤ ENNReal.ofReal (τ₁ * ‖w' - w‖) + ENNReal.ofReal ((τ₂ - τ₁) * ‖w' - w‖) := by
          refine add_le_add hP (le_of_eq ?_)
          rw [edist_latChart_of_face hN hφ hFR hF1 hF2, edist_segPt, abs_sub_comm,
            abs_of_nonneg (by linarith)]
      _ = ENNReal.ofReal (τ₂ * ‖w' - w‖) := by
          rw [← ENNReal.ofReal_add (mul_nonneg h1 (norm_nonneg _))
            (mul_nonneg (by linarith) (norm_nonneg _))]
          congr 1
          ring
  have key := seg_induction (P := fun τ => edist (latChart hN φ w) (latChart hN φ (segPt w w' τ)) ≤
      ENNReal.ofReal (τ * ‖w' - w‖)) (by simp [segPt_zero]) (by
    intro T hT0 hT1
    obtain ⟨ε₁, hε₁, F₁, hF₁, hr₁⟩ := exists_face_ray (segPt w w' T) (-(w' - w))
    obtain ⟨ε₂, hε₂, F₂, hF₂, hr₂⟩ := exists_face_ray (segPt w w' T) (w' - w)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun τ₁ τ₂ h1 h2 h1T h1T' h2T h2T' hP => ?_⟩
    have hT₁ : InLatFace F₁ (segPt w w' T) := by
      have := hr₁ 0 le_rfl hε₁.le
      rwa [segPt_add_mul_neg, sub_zero] at this
    have hτ₁ : InLatFace F₁ (segPt w w' τ₁) := by
      have := hr₁ (T - τ₁) (by linarith) (by linarith [min_le_left ε₁ ε₂])
      have e : T - (T - τ₁) = τ₁ := by ring
      rwa [segPt_add_mul_neg, e] at this
    have hT₂ : InLatFace F₂ (segPt w w' T) := by
      have := hr₂ 0 le_rfl hε₂.le
      rwa [segPt_add_mul, add_zero] at this
    have hτ₂ : InLatFace F₂ (segPt w w' τ₂) := by
      have := hr₂ (τ₂ - T) (by linarith) (by linarith [min_le_right ε₁ ε₂])
      have e : T + (τ₂ - T) = τ₂ := by ring
      rwa [segPt_add_mul, e] at this
    exact hface F₂ hF₂ T τ₂ hT0 h2T h2 hT₂ hτ₂ (hface F₁ hF₁ τ₁ T h1 h1T' hT1 hτ₁ hT₁ hP))
  simp only [segPt_one, one_mul] at key
  rw [edist_dist w w', dist_eq_norm w w', norm_sub_rev w w']
  exact key

/-! ## The bootstrap: the developed labelling has degree six on the disc -/

theorem latDev_latZ (φ : ℤ × ℤ → Fin N.V) (v : ℤ × ℤ) : latDev φ (latZ v) = N.vtx (φ v) := by
  have h0 : (0 : ℂ) ∈ stdTri := subset_convexHull ℝ _ (by simp)
  have e := latDev_sector_faceMap φ v 0 h0
  rw [mul_zero, add_zero, faceMap_zero] at e
  exact e

/-- **Every lattice point goes to its label.** -/
theorem latChart_latZ_vtxPt (hN : N.ClosedOriented) (φ : ℤ × ℤ → Fin N.V) (v : ℤ × ℤ) :
    latChart hN φ (latZ v) = N.vtxPt hN (φ v) := by
  have hs : latDev φ (latZ v) ∈ N.surface := by
    rw [latDev_latZ]
    exact FixedSep.vtx_mem_surface hN (φ v)
  apply FlatPt.ext
  exact (latChart_pt hN φ hs).trans (latDev_latZ φ v)

/-- The squared norm of a lattice point. -/
def latQ (u : ℤ × ℤ) : ℕ := (u.1 ^ 2 + u.1 * u.2 + u.2 ^ 2).toNat

theorem latQ_cast (u : ℤ × ℤ) : ((latQ u : ℕ) : ℝ) = ‖latZ u‖ ^ 2 := by
  have h : 0 ≤ u.1 ^ 2 + u.1 * u.2 + u.2 ^ 2 := by
    nlinarith [sq_nonneg (u.1 + u.2), sq_nonneg u.1, sq_nonneg u.2]
  have e : ((latQ u : ℕ) : ℤ) = u.1 ^ 2 + u.1 * u.2 + u.2 ^ 2 := Int.toNat_of_nonneg h
  unfold latZ
  rw [norm_latPt_sq]
  exact_mod_cast e

theorem norm_segPt_zero (w' : ℂ) {τ : ℝ} (hτ : 0 ≤ τ) : ‖segPt 0 w' τ‖ = τ * ‖w'‖ := by
  unfold segPt
  rw [zero_add, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ]

theorem latZ_zero : latZ (0 : ℤ × ℤ) = 0 := by simp [latZ, latPt]

theorem norm_latZ_pos {u : ℤ × ℤ} (hu : u ≠ 0) : 0 < ‖latZ u‖ := by
  refine norm_pos_iff.2 fun e => hu ?_
  have h1 := crdA_latZ u
  have h2 := crdB_latZ u
  rw [e] at h1 h2
  have z1 : crdA 0 = 0 := by simp [crdA]
  have z2 : crdB 0 = 0 := by simp [crdB]
  rw [z1] at h1
  rw [z2] at h2
  exact Prod.ext (by exact_mod_cast h1.symm) (by exact_mod_cast h2.symm)

/-- **The bootstrap.** If the flat ball of radius `R` about the degree-six vertex `x₀` is
cone-free, every lattice point of norm `< R` has a label of degree six. -/
theorem deg_devLabel (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) (u : ℤ × ℤ) (hu : ‖latZ u‖ < R) : N.deg (devLabel N x₀ k₀ u) = 6 := by
  generalize hn : latQ u = n
  induction n using Nat.strong_induction_on generalizing u with
  | _ n ih =>
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [devLabel_zero]
    exact h6
  have hpos := norm_latZ_pos hu0
  have hdeg : ∀ u' : ℤ × ℤ, ‖latZ u'‖ < ‖latZ u‖ → N.deg (devLabel N x₀ k₀ u') = 6 := by
    intro u' hu'
    refine ih (latQ u') ?_ u' (hu'.trans hu) rfl
    rw [← hn]
    have h3 : ‖latZ u'‖ ^ 2 < ‖latZ u‖ ^ 2 := by nlinarith [norm_nonneg (latZ u')]
    have h4 : ((latQ u' : ℕ) : ℝ) < (latQ u : ℕ) := by rw [latQ_cast, latQ_cast]; exact h3
    exact_mod_cast h4
  have hφ : IsLatChart N (devLabel N x₀ k₀)
      {F | IsLatFace F ∧ ∃ z, InLatFace F z ∧ ‖z‖ < ‖latZ u‖} := by
    rintro F ⟨hF, z, hz, hzM⟩
    exact ⟨hF, devLabel_arc h h6 hdeg hF hz hzM⟩
  have hch := edist_latChart_le h.1 hφ (w := 0) (w' := latZ u) (by
    intro F hF τ₁ τ₂ h1 h12 h2 hF1 _
    have hτ : τ₁ < 1 := by linarith
    refine ⟨hF, _, hF1, ?_⟩
    rw [norm_segPt_zero _ h1]
    nlinarith [mul_pos (sub_pos.2 hτ) hpos])
  have e0 : latChart h.1 (devLabel N x₀ k₀) 0 = N.vtxPt h.1 x₀ := by
    have := latChart_latZ_vtxPt h.1 (devLabel N x₀ k₀) 0
    rwa [latZ_zero, devLabel_zero] at this
  rw [e0, latChart_latZ_vtxPt] at hch
  apply hcone
  calc edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 (devLabel N x₀ k₀ u)) ≤ edist (0 : ℂ) (latZ u) := hch
    _ = ENNReal.ofReal ‖latZ u‖ := by rw [edist_dist, dist_zero_left]
    _ < ENNReal.ofReal R :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith [norm_nonneg (latZ u)])).2 hu

/-! ## The disc: regions, the hop and the chart conclusions -/

/-- The lattice faces meeting the open disc of radius `R` about `0`. -/
def meetFaces (R : ℝ) : Set LatFace := {F | IsLatFace F ∧ ∃ z, InLatFace F z ∧ ‖z‖ < R}

/-- The lattice faces with all three corners in the open disc of radius `R` about `0`. -/
def discFaces (R : ℝ) : Set LatFace := {F | IsLatFace F ∧ ∀ i, ‖latZ (corner F i)‖ < R}

theorem inLatFace_corner (F : LatFace) (i : Fin 3) : InLatFace F (latZ (corner F i)) := by
  refine ⟨rotW i 0 0, ?_, ?_, ?_⟩
  · intro j
    unfold rotW
    split_ifs <;> norm_num
  · simp only [rotW, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · simp [sum_rotW_mul]

theorem discFaces_subset_meetFaces (R : ℝ) : discFaces R ⊆ meetFaces R :=
  fun F hF => ⟨hF.1, _, inLatFace_corner F 0, hF.2 0⟩

theorem isLatChart_mono {φ : ℤ × ℤ → Fin N.V} {𝓡 𝓢 : Set LatFace} (hφ : IsLatChart N φ 𝓡)
    (h : 𝓢 ⊆ 𝓡) : IsLatChart N φ 𝓢 :=
  fun F hF => hφ F (h hF)

theorem mem_latInt_meetFaces {R : ℝ} {v : ℤ × ℤ} (hv : ‖latZ v‖ < R) :
    v ∈ latInt (meetFaces R) := by
  intro j
  refine ⟨isLatFace_sector v j, latZ v, ?_, hv⟩
  have := inLatFace_corner (sector v j).1 (sector v j).2
  rwa [(corner_sector v j).1] at this

theorem norm_latZ_lt_of_mem_latInt {R : ℝ} {v : ℤ × ℤ} (hv : v ∈ latInt (discFaces R)) :
    ‖latZ v‖ < R := by
  have := (hv 0).2 (sector v 0).2
  rwa [(corner_sector v 0).1] at this

/-- **The hop at a degree-six vertex**: the opposite neighbours `v + ustep 3` and `v + ustep 0`
of an interior vertex labelled by a vertex of degree six have different labels. -/
theorem hop_of_deg_six (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {v : ℤ × ℤ} (hv : v ∈ latInt 𝓡) (h6 : N.deg (φ v) = 6) :
    φ (v + ustep 3) ≠ φ (v + ustep 0) := by
  obtain ⟨k₁, -, hk⟩ := exists_lv_eq h.1 hφ hv (h.2.1 _)
  intro e
  have e3 : N.lv (φ v) (k₁ + 3) = N.lv (φ v) (k₁ + 0) := by
    rw [hk, hk]
    simpa using e
  rw [lv_eq_lv_iff h.1 (h.2.1 _), h6] at e3
  omega

/-- The developed labelling is a lattice chart on the faces meeting the disc. -/
theorem isLatChart_meetFaces (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) : IsLatChart N (devLabel N x₀ k₀) (meetFaces R) := by
  rintro F ⟨hF, z, hz, hzR⟩
  exact ⟨hF, devLabel_arc h h6 (deg_devLabel h h6 hcone) hF hz hzR⟩

/-- Every lattice point of the disc is an interior vertex of the faces meeting the disc, with the
hop. -/
theorem good_devLabel (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) (v : ℤ × ℤ) (hv : ‖latZ v‖ < R) :
    v ∈ latInt (meetFaces R) ∧
      devLabel N x₀ k₀ (v + ustep 3) ≠ devLabel N x₀ k₀ (v + ustep 0) :=
  ⟨mem_latInt_meetFaces hv, hop_of_deg_six h (isLatChart_meetFaces h h6 hcone)
    (mem_latInt_meetFaces hv) (deg_devLabel h h6 hcone v hv)⟩

theorem norm_segPt_lt {w w' : ℂ} {R τ : ℝ} (hw : ‖w‖ < R) (hw' : ‖w'‖ < R) (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) : ‖segPt w w' τ‖ < R := by
  have e : segPt w w' τ = ((1 - τ : ℝ) : ℂ) * w + (τ : ℂ) * w' := by
    unfold segPt
    push_cast
    ring
  rw [e]
  calc ‖((1 - τ : ℝ) : ℂ) * w + (τ : ℂ) * w'‖
      ≤ ‖((1 - τ : ℝ) : ℂ) * w‖ + ‖(τ : ℂ) * w'‖ := norm_add_le _ _
    _ = (1 - τ) * ‖w‖ + τ * ‖w'‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg h0]
    _ < R := by
        rcases le_or_gt τ (1 / 2) with hτ | hτ
        · nlinarith [mul_pos (show (0 : ℝ) < 1 - τ by linarith) (sub_pos.2 hw),
            mul_nonneg h0 (sub_pos.2 hw').le]
        · nlinarith [mul_pos (show (0 : ℝ) < τ by linarith) (sub_pos.2 hw'),
            mul_nonneg (show (0 : ℝ) ≤ 1 - τ by linarith) (sub_pos.2 hw).le]

/-- **The chart is 1-Lipschitz on the disc.** -/
theorem edist_latChart_le_ball (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {w w' : ℂ} (hw : ‖w‖ < R) (hw' : ‖w'‖ < R) :
    edist (latChart h.1 (devLabel N x₀ k₀) w) (latChart h.1 (devLabel N x₀ k₀) w') ≤
      edist w w' :=
  edist_latChart_le h.1 (isLatChart_meetFaces h h6 hcone) fun _ hF _ _ h1 h12 h2 hF1 _ =>
    ⟨hF, _, hF1, norm_segPt_lt hw hw' h1 (h12.le.trans h2)⟩

theorem latChart_devLabel_zero (hN : N.ClosedOriented) :
    latChart hN (devLabel N x₀ k₀) 0 = N.vtxPt hN x₀ := by
  have := latChart_latZ_vtxPt hN (devLabel N x₀ k₀) 0
  rwa [latZ_zero, devLabel_zero] at this

/-- The flat distance from the centre is at most the plane distance. -/
theorem edist_vtxPt_latChart_le (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {w : ℂ} (hw : ‖w‖ < R) :
    edist (N.vtxPt h.1 x₀) (latChart h.1 (devLabel N x₀ k₀) w) ≤ ENNReal.ofReal ‖w‖ := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg w) hw
  have := edist_latChart_le_ball h h6 hcone (k₀ := k₀) (w := 0) (w' := w)
    (by rwa [norm_zero]) hw
  rwa [latChart_devLabel_zero, edist_dist, dist_zero_left] at this

theorem latZ_injective : Function.Injective latZ := by
  intro a b e
  have h1 := crdA_latZ a
  have h2 := crdB_latZ a
  rw [e, crdA_latZ] at h1
  rw [e, crdB_latZ] at h2
  exact Prod.ext (by exact_mod_cast h1.symm) (by exact_mod_cast h2.symm)

/-- **Injectivity on the vertices** from the embedded disc. -/
theorem injOn_devLabel (h : N.IsTriSurface) {R : ℝ}
    (hemb : Set.InjOn (latChart h.1 (devLabel N x₀ k₀)) (Metric.ball 0 R)) :
    Set.InjOn (devLabel N x₀ k₀) (latVerts (discFaces R)) := by
  rintro a ⟨F, ⟨-, hF⟩, i, rfl⟩ b ⟨G, ⟨-, hG⟩, j, rfl⟩ e
  apply latZ_injective
  apply hemb (mem_ball_zero_iff.2 (hF i)) (mem_ball_zero_iff.2 (hG j))
  rw [latChart_latZ_vtxPt, latChart_latZ_vtxPt, e]

/-! ## The covering radius and the chart domain -/

theorem sq_le_third {l s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hsl : s ≤ l) (htl : t ≤ l)
    (h : l + s + t = 1) : s ^ 2 + s * t + t ^ 2 ≤ 1 / 3 := by
  obtain rfl : l = 1 - s - t := by linarith
  rcases le_or_gt (1 - s - t) (2 / 3) with hl | hl
  · nlinarith [mul_nonneg (sub_nonneg.2 hsl) (sub_nonneg.2 htl),
      mul_nonneg (show (0 : ℝ) ≤ 3 * (1 - s - t) - 1 by linarith)
        (show (0 : ℝ) ≤ 2 - 3 * (1 - s - t) by linarith)]
  · nlinarith [mul_nonneg hs ht,
      mul_nonneg (add_nonneg hs ht) (show (0 : ℝ) ≤ 1 / 3 - (s + t) by linarith)]

theorem exists_sector_corner {F : LatFace} (hF : IsLatFace F) (k : Fin 3) :
    ∃ j : Fin 6, sector (corner F k) j = (F, k) := by
  obtain ⟨p, r, rfl | rfl⟩ := hF <;> fin_cases k
  · exact ⟨0, by simp [sector, upFace]⟩
  · exact ⟨2, by simp [sector, upFace]⟩
  · exact ⟨4, by simp [sector, upFace]⟩
  · exact ⟨1, by simp [sector, downFace]⟩
  · exact ⟨3, by simp [sector, downFace]⟩
  · exact ⟨5, by simp [sector, downFace]⟩

theorem sum_corner_sector (v : ℤ × ℤ) (j : Fin 6) {l : Fin 3 → ℝ} (hl : ∑ i, l i = 1) :
    ∑ i, (l i : ℂ) * latZ (corner (sector v j).1 i) = latZ v + ω ^ (j : ℕ) *
      ((l ((sector v j).2 + 1) : ℂ) + (l ((sector v j).2 + 2) : ℂ) * ω) := by
  obtain ⟨h0, h1, h2⟩ := corner_sector v j
  rw [sum_three_rot l (sector v j).2] at hl
  rw [sum_three_rot _ (sector v j).2, h0, h1, h2, latZ_add, latZ_add, latZ_ustep, latZ_ustep_succ]
  have e : (l (sector v j).2 : ℂ) = 1 - l ((sector v j).2 + 1) - l ((sector v j).2 + 2) := by
    have : l (sector v j).2 = 1 - l ((sector v j).2 + 1) - l ((sector v j).2 + 2) := by linarith
    rw [this]
    push_cast
    ring
  rw [e]
  ring

/-- A point of a closed lattice face is within `1/√3` of the corner of largest weight. -/
theorem exists_corner_near {F : LatFace} (hF : IsLatFace F) {w : ℂ} (hw : InLatFace F w) :
    ∃ k : Fin 3, ‖w - latZ (corner F k)‖ ^ 2 ≤ 1 / 3 := by
  obtain ⟨l, hl0, hl1, rfl⟩ := hw
  obtain ⟨k, hk⟩ := Finite.exists_max l
  refine ⟨k, ?_⟩
  obtain ⟨j, hj⟩ := exists_sector_corner hF k
  have e := sum_corner_sector (corner F k) j hl1
  simp only [hj] at e
  rw [e, add_sub_cancel_left, norm_mul, norm_ω_pow, one_mul, sq_norm_add_mul_ω]
  exact sq_le_third (hl0 _) (hl0 _) (hk _) (hk _) (by linarith [sum_three_rot l k])

/-- **The covering radius**: every point is within `√3/3 = 1/√3` of a lattice point. -/
theorem exists_latZ_near (w : ℂ) : ∃ v : ℤ × ℤ, ‖w - latZ v‖ ≤ √3 / 3 := by
  obtain ⟨ε, hε, F, hF, hFr⟩ := exists_face_ray w 1
  have hwF : InLatFace F w := by
    have := hFr 0 le_rfl hε.le
    rwa [Complex.ofReal_zero, zero_mul, add_zero] at this
  obtain ⟨k, hk⟩ := exists_corner_near hF hwF
  refine ⟨corner F k, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [div_pow, sqrt3_sq]
  linarith

theorem norm_corner_sector_le (v : ℤ × ℤ) (j : Fin 6) (i : Fin 3) :
    ‖latZ (corner (sector v j).1 i)‖ ≤ ‖latZ v‖ + 1 := by
  obtain ⟨h0, h1, h2⟩ := corner_sector v j
  have key : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  rcases key (sector v j).2 i with rfl | rfl | rfl
  · rw [h0]
    linarith
  · rw [h1, latZ_add, latZ_ustep]
    linarith [norm_add_le (latZ v) (ω ^ (j : ℕ)), norm_ω_pow (j : ℕ)]
  · rw [h2, latZ_add, latZ_ustep_succ]
    linarith [norm_add_le (latZ v) (ω ^ ((j : ℕ) + 1)), norm_ω_pow ((j : ℕ) + 1)]

/-- **The chart domain contains the disc of radius `ρ`** when `ρ + 1 + √3/3 ≤ R`. -/
theorem ball_subset_latDom {R ρ : ℝ} (hρ : ρ + 1 + √3 / 3 ≤ R) :
    Metric.ball (0 : ℂ) ρ ⊆ latDom (discFaces R) := by
  intro w hw
  rw [mem_ball_zero_iff] at hw
  obtain ⟨v, hv⟩ := exists_latZ_near w
  have hvn : ‖latZ v‖ ≤ ‖w‖ + √3 / 3 := by
    have := norm_sub_norm_le (latZ v) w
    rw [norm_sub_rev] at this
    linarith
  refine Set.mem_iUnion₂.2 ⟨v, fun j => ⟨isLatFace_sector v j, fun i => ?_⟩, ?_⟩
  · linarith [norm_corner_sector_le v j i]
  · rw [Metric.mem_ball, dist_eq_norm]
    have h3 : 0 < √3 := by positivity
    linarith

theorem zero_mem_latInt_discFaces {R : ℝ} (hR : 1 < R) : (0 : ℤ × ℤ) ∈ latInt (discFaces R) :=
  fun j => ⟨isLatFace_sector 0 j, fun i => by
    have := norm_corner_sector_le 0 j i
    rw [latZ_zero, norm_zero, zero_add] at this
    linarith⟩

/-- **The pole**: no vertex of the region is labelled by a vertex at flat distance `≥ R` from
the centre. -/
theorem devLabel_ne_of_le_edist (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {h₀ : Fin N.V}
    (hR : ENNReal.ofReal R ≤ edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 h₀)) :
    ∀ a ∈ latVerts (discFaces R), devLabel N x₀ k₀ a ≠ h₀ := by
  rintro a ⟨F, ⟨-, hF⟩, i, rfl⟩ e
  have h1 := edist_vtxPt_latChart_le h h6 hcone (k₀ := k₀) (hF i)
  rw [latChart_latZ_vtxPt, e] at h1
  have h2 : ENNReal.ofReal ‖latZ (corner F i)‖ < ENNReal.ofReal R :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (norm_nonneg _) (hF i))).2 (hF i)
  exact absurd (hR.trans h1) (not_le.2 h2)

/-- **The lattice chart of an embedded cone-free flat disc** (C4c part 2a): the hypotheses of
`disc_latChart` and `hub_latChart`. -/
theorem latChart_disc (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hemb : Set.InjOn (latChart h.1 (devLabel N x₀ k₀)) (Metric.ball 0 R)) :
    IsLatChart N (devLabel N x₀ k₀) (discFaces R) ∧
      (∀ v ∈ latInt (discFaces R),
        devLabel N x₀ k₀ (v + ustep 3) ≠ devLabel N x₀ k₀ (v + ustep 0)) ∧
      Set.InjOn (devLabel N x₀ k₀) (latVerts (discFaces R)) ∧
      devLabel N x₀ k₀ 0 = x₀ ∧
      (∀ ρ : ℝ, ρ + 1 + √3 / 3 ≤ R → Metric.ball (0 : ℂ) ρ ⊆ latDom (discFaces R)) ∧
      (∀ h₀ : Fin N.V, ENNReal.ofReal R ≤ edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 h₀) →
        ∀ a ∈ latVerts (discFaces R), devLabel N x₀ k₀ a ≠ h₀) :=
  ⟨isLatChart_mono (isLatChart_meetFaces h h6 hcone) (discFaces_subset_meetFaces R),
    fun v hv => (good_devLabel h h6 hcone v (norm_latZ_lt_of_mem_latInt hv)).2,
    injOn_devLabel h hemb, devLabel_zero, fun _ hρ => ball_subset_latDom hρ,
    fun _ hR => devLabel_ne_of_le_edist h h6 hcone hR⟩

/-! ## The metric: local isometry, lifting, the flat disc and isometry -/

/-- **The chart is a local isometry** near an interior vertex with the hop. -/
theorem edist_latChart_near (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {v : ℤ × ℤ} (hv : v ∈ latInt 𝓡)
    (h3 : φ (v + ustep 3) ≠ φ (v + ustep 0)) {w w' : ℂ}
    (hw : ‖w' - w‖ + ‖w - latZ v‖ < √3 / 2) :
    edist (latChart h.1 φ w') (latChart h.1 φ w) = ENNReal.ofReal ‖w' - w‖ := by
  obtain ⟨h6, k₁, hk⟩ := latChart_near h hφ hv h3
  have hw1 : ‖w - latZ v‖ < √3 / 2 := by linarith [norm_nonneg (w' - w)]
  have hw2 : ‖w' - latZ v‖ < √3 / 2 :=
    lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub w' w (latZ v)) hw
  obtain ⟨d1, s1, -⟩ := hk w hw1
  obtain ⟨d2, s2, -⟩ := hk w' hw2
  have hp1 : edist (N.vtxPt h.1 (φ v)) (latChart h.1 φ w) < ENNReal.ofReal (√3 / 2) := by
    rw [d1]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hw1
  have hp2 : edist (N.vtxPt h.1 (φ v)) (latChart h.1 φ w') < ENNReal.ofReal (√3 / 2) := by
    rw [d2]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hw2
  have hc : coneDist (N.deg (φ v)) (N.starChart (φ v) (latChart h.1 φ w'))
      (N.starChart (φ v) (latChart h.1 φ w)) = ‖w' - w‖ := by
    rw [h6, coneDist_six, s1, s2, ← mul_sub, norm_mul, norm_ω_pow, one_mul,
      sub_sub_sub_cancel_right]
  have hpq : coneDist (N.deg (φ v)) (N.starChart (φ v) (latChart h.1 φ w'))
      (N.starChart (φ v) (latChart h.1 φ w)) ≤
      √3 / 2 - (edist (N.vtxPt h.1 (φ v)) (latChart h.1 φ w)).toReal := by
    rw [hc, d1, ENNReal.toReal_ofReal (norm_nonneg _)]
    linarith
  rw [edist_eq_coneDist h (mem_vertexChart_source.2 hp2) (mem_vertexChart_source.2 hp1) hpq, hc]

/-- **Lifting near an interior vertex**: a point at flat distance `< √3/2 - |w - v|` from `E w` is
`E w'` with `|w' - w|` at most that distance. -/
theorem exists_latChart_eq_near (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {v : ℤ × ℤ} (hv : v ∈ latInt 𝓡)
    (h3 : φ (v + ustep 3) ≠ φ (v + ustep 0)) {w : ℂ} {q : N.FlatPt}
    (hq : edist (latChart h.1 φ w) q < ENNReal.ofReal (√3 / 2 - ‖w - latZ v‖)) :
    ∃ w', latChart h.1 φ w' = q ∧ ENNReal.ofReal ‖w' - w‖ ≤ edist (latChart h.1 φ w) q := by
  obtain ⟨h6, k₁, hk⟩ := latChart_near h hφ hv h3
  have hL := h.2.1 (φ v)
  have h3' := h.2.2 (φ v)
  have ha0 : 0 ≤ ‖w - latZ v‖ := norm_nonneg _
  have hapos : 0 < √3 / 2 - ‖w - latZ v‖ := by
    by_contra hc
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 hc)] at hq
    exact ENNReal.not_lt_zero hq
  have hw : ‖w - latZ v‖ < √3 / 2 := by linarith
  obtain ⟨d1, s1, -⟩ := hk w hw
  have hp1 : edist (N.vtxPt h.1 (φ v)) (latChart h.1 φ w) < ENNReal.ofReal (√3 / 2) := by
    rw [d1]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hw
  have hqv : edist (N.vtxPt h.1 (φ v)) q < ENNReal.ofReal (√3 / 2) := by
    calc edist (N.vtxPt h.1 (φ v)) q
        ≤ edist (N.vtxPt h.1 (φ v)) (latChart h.1 φ w) + edist (latChart h.1 φ w) q :=
          edist_triangle _ _ _
      _ < ENNReal.ofReal ‖w - latZ v‖ + ENNReal.ofReal (√3 / 2 - ‖w - latZ v‖) := by
          rw [d1]
          exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hq
      _ = ENNReal.ofReal (√3 / 2) := by
          rw [← ENNReal.ofReal_add ha0 hapos.le]
          congr 1
          ring
  have hω : ω ^ k₁ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_ω_pow]
    exact one_ne_zero
  have hζn : ‖N.starChart (φ v) q‖ = (edist (N.vtxPt h.1 (φ v)) q).toReal := by
    have e := norm_starChart_rpow h.1 hL h3' hqv
    have e6 : ((N.deg (φ v) : ℕ) : ℝ) / 6 = 1 := by
      rw [h6]
      norm_num
    rwa [e6, Real.rpow_one] at e
  obtain ⟨w', hw'⟩ : ∃ w', w' = latZ v + N.starChart (φ v) q / ω ^ k₁ := ⟨_, rfl⟩
  have hw'n : ‖w' - latZ v‖ = ‖N.starChart (φ v) q‖ := by
    rw [hw', add_sub_cancel_left, norm_div, norm_ω_pow, div_one]
  have hw'lt : ‖w' - latZ v‖ < √3 / 2 := by
    rw [hw'n, hζn]
    exact ENNReal.toReal_lt_of_lt_ofReal hqv
  obtain ⟨-, -, c2⟩ := hk w' hw'lt
  have hζ : ω ^ k₁ * (w' - latZ v) = N.starChart (φ v) q := by
    rw [hw', add_sub_cancel_left]
    exact mul_div_cancel₀ _ hω
  have hEq : latChart h.1 φ w' = q := by
    rw [c2, hζ]
    exact chartInv_starChart h.1 hL h3' hqv
  refine ⟨w', hEq, ?_⟩
  have hmin := min_le_edist h (mem_vertexChart_source.2 hqv) (mem_vertexChart_source.2 hp1)
  rw [← hζ, h6, coneDist_six, s1, ← mul_sub, norm_mul, norm_ω_pow, one_mul,
    sub_sub_sub_cancel_right, d1, ENNReal.toReal_ofReal ha0, edist_comm] at hmin
  rcases le_total ‖w' - w‖ (√3 / 2 - ‖w - latZ v‖) with hle | hle
  · rwa [min_eq_left hle] at hmin
  · rw [min_eq_right hle] at hmin
    exact absurd (hmin.trans_lt hq) (lt_irrefl _)

/-- **One lifting step** on the disc: within `√3/6` of `E w` every point is `E w'`. -/
theorem exists_latChart_eq_step (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V}
    {𝓡 : Set LatFace} (hφ : IsLatChart N φ 𝓡) {R : ℝ}
    (hgood : ∀ v : ℤ × ℤ, ‖latZ v‖ < R → v ∈ latInt 𝓡 ∧ φ (v + ustep 3) ≠ φ (v + ustep 0))
    {w : ℂ} (hw : ‖w‖ + √3 / 3 < R) {q : N.FlatPt}
    (hq : edist (latChart h.1 φ w) q < ENNReal.ofReal (√3 / 6)) :
    ∃ w', latChart h.1 φ w' = q ∧ ENNReal.ofReal ‖w' - w‖ ≤ edist (latChart h.1 φ w) q := by
  obtain ⟨v, hv⟩ := exists_latZ_near w
  have hvR : ‖latZ v‖ < R := by
    have := norm_sub_norm_le (latZ v) w
    rw [norm_sub_rev] at this
    linarith
  obtain ⟨hvi, h3⟩ := hgood v hvR
  refine exists_latChart_eq_near h hφ hvi h3 (hq.trans_le (ENNReal.ofReal_le_ofReal ?_))
  linarith

/-- **Lifting a chain of short steps.** -/
theorem exists_lift_chain (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {R : ℝ}
    (hgood : ∀ v : ℤ × ℤ, ‖latZ v‖ < R → v ∈ latInt 𝓡 ∧ φ (v + ustep 3) ≠ φ (v + ustep 0))
    {w₀ : ℂ} (P : ℕ → N.FlatPt) (hP0 : P 0 = latChart h.1 φ w₀) (n : ℕ)
    (hstep : ∀ i < n, edist (P i) (P (i + 1)) < ENNReal.ofReal (√3 / 6))
    (hlen : ‖w₀‖ + ∑ i ∈ Finset.range n, (edist (P i) (P (i + 1))).toReal + √3 / 3 < R) :
    ∃ w, latChart h.1 φ w = P n ∧
      ‖w - w₀‖ ≤ ∑ i ∈ Finset.range n, (edist (P i) (P (i + 1))).toReal := by
  have key : ∀ k ≤ n, ∃ w, latChart h.1 φ w = P k ∧
      ‖w - w₀‖ ≤ ∑ i ∈ Finset.range k, (edist (P i) (P (i + 1))).toReal := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨w₀, hP0.symm, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨w, hw, hwd⟩ := ih (by omega)
      have hsum : ∑ i ∈ Finset.range k, (edist (P i) (P (i + 1))).toReal ≤
          ∑ i ∈ Finset.range n, (edist (P i) (P (i + 1))).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun _ _ _ => ENNReal.toReal_nonneg
      have hwR : ‖w‖ + √3 / 3 < R := by
        have := norm_sub_norm_le w w₀
        linarith
      have hq : edist (latChart h.1 φ w) (P (k + 1)) < ENNReal.ofReal (√3 / 6) := by
        rw [hw]
        exact hstep k (by omega)
      obtain ⟨w', hw', hd⟩ := exists_latChart_eq_step h hφ hgood hwR hq
      refine ⟨w', hw', ?_⟩
      rw [Finset.sum_range_succ]
      have hd' : ‖w' - w‖ ≤ (edist (P k) (P (k + 1))).toReal := by
        rw [hw] at hd
        exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_lt (hstep k (by omega)))).1 hd
      calc ‖w' - w₀‖ ≤ ‖w' - w‖ + ‖w - w₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := by linarith
  exact key n le_rfl

/-- **Path lifting.** A path from `E w₀` of length `L` with `|w₀| + L + √3/3 < R` ends at `E w` with
`|w - w₀| ≤ L`. -/
theorem exists_lift_path (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {R : ℝ}
    (hgood : ∀ v : ℤ × ℤ, ‖latZ v‖ < R → v ∈ latInt 𝓡 ∧ φ (v + ustep 3) ≠ φ (v + ustep 0))
    {w₀ : ℂ} {q : N.FlatPt} (γ : Path (latChart h.1 φ w₀) q) (hfin : pathLength γ ≠ ⊤)
    (hlen : ‖w₀‖ + (pathLength γ).toReal + √3 / 3 < R) :
    ∃ w, latChart h.1 φ w = q ∧ ‖w - w₀‖ ≤ (pathLength γ).toReal := by
  have hu : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous γ.continuous
  obtain ⟨δ, hδ, hδγ⟩ := EMetric.uniformContinuous_iff.1 hu (ENNReal.ofReal (√3 / 6))
    (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  obtain ⟨t, ht⟩ : ∃ t : ℕ → unitInterval,
      t = fun i : ℕ => Set.projIcc 0 1 zero_le_one ((i : ℝ) / n) := ⟨_, rfl⟩
  have htm : Monotone t := by
    intro a b hab
    rw [ht]
    exact Set.monotone_projIcc _ (div_le_div_of_nonneg_right (Nat.cast_le.2 hab) hnR.le)
  have hstep : ∀ i, edist (γ (t i)) (γ (t (i + 1))) < ENNReal.ofReal (√3 / 6) := by
    intro i
    apply hδγ
    refine lt_of_le_of_lt ?_ hn
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq, ht]
    calc ENNReal.ofReal |((Set.projIcc 0 1 zero_le_one ((i : ℝ) / n) : unitInterval) : ℝ) -
          (Set.projIcc 0 1 zero_le_one (((i + 1 : ℕ) : ℝ) / n) : unitInterval)|
        ≤ ENNReal.ofReal |(i : ℝ) / n - ((i + 1 : ℕ) : ℝ) / n| :=
          ENNReal.ofReal_le_ofReal (Set.abs_projIcc_sub_projIcc _)
      _ = (n : ENNReal)⁻¹ := by
          rw [show (i : ℝ) / n - ((i + 1 : ℕ) : ℝ) / n = -(1 / n) by push_cast; ring, abs_neg,
            abs_of_pos (by positivity), one_div, ENNReal.ofReal_inv_of_pos hnR,
            ENNReal.ofReal_natCast]
  have ht0 : t 0 = 0 := by
    rw [ht]
    simp only [Nat.cast_zero, zero_div]
    exact Set.projIcc_left _
  have htn : t n = 1 := by
    rw [ht]
    simp only [div_self hnR.ne']
    exact Set.projIcc_right _
  have hP0 : γ (t 0) = latChart h.1 φ w₀ := by
    rw [ht0]
    exact γ.source
  have hsumR : ∑ i ∈ Finset.range n, (edist (γ (t i)) (γ (t (i + 1)))).toReal ≤
      (pathLength γ).toReal := by
    rw [← ENNReal.toReal_sum fun i _ => ne_top_of_lt (hstep i)]
    apply ENNReal.toReal_mono hfin
    calc ∑ i ∈ Finset.range n, edist (γ (t i)) (γ (t (i + 1)))
        = ∑ i ∈ Finset.range n, edist (γ (t (i + 1))) (γ (t i)) :=
          Finset.sum_congr rfl fun i _ => edist_comm _ _
      _ ≤ eVariationOn (⇑γ) Set.univ := eVariationOn.sum_le htm fun _ => Set.mem_univ _
      _ = pathLength γ := rfl
  obtain ⟨w, hw, hwd⟩ := exists_lift_chain h hφ hgood (fun i => γ (t i)) hP0 n
    (fun i _ => hstep i) (by linarith)
  refine ⟨w, ?_, hwd.trans hsumR⟩
  rw [hw, htn]
  exact γ.target

/-- **The flat ball is the image of the plane disc**: when `r + √3/3 ≤ R`, every point at flat
distance `< r` from the centre is `E w` with `|w| < r`. -/
theorem exists_latChart_eq_of_edist_lt (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {r : ℝ} (hr : r + √3 / 3 ≤ R) {p : N.FlatPt}
    (hp : edist (N.vtxPt h.1 x₀) p < ENNReal.ofReal r) :
    ∃ w : ℂ, ‖w‖ < r ∧ latChart h.1 (devLabel N x₀ k₀) w = p := by
  rw [← latChart_devLabel_zero h.1 (k₀ := k₀)] at hp
  obtain ⟨γ, hγ⟩ := exists_shortest_path (ne_top_of_lt hp)
  have hL : (pathLength γ).toReal < r := by
    rw [hγ]
    exact ENNReal.toReal_lt_of_lt_ofReal hp
  obtain ⟨w, hw, hwd⟩ := exists_lift_path h (isLatChart_meetFaces h h6 hcone)
    (good_devLabel h h6 hcone) γ (by rw [hγ]; exact ne_top_of_lt hp)
    (by rw [norm_zero]; linarith)
  rw [sub_zero] at hwd
  exact ⟨w, by linarith, hw⟩

/-- **The chart is an isometry on the embedded disc**: `d(E w₁, E w₂) = |w₁ - w₂|` when
`|w₁| + |w₁ - w₂| + √3/3 < R`. -/
theorem edist_latChart_eq (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hemb : Set.InjOn (latChart h.1 (devLabel N x₀ k₀)) (Metric.ball 0 R)) {w₁ w₂ : ℂ}
    (hw : ‖w₁‖ + ‖w₁ - w₂‖ + √3 / 3 < R) :
    edist (latChart h.1 (devLabel N x₀ k₀) w₁) (latChart h.1 (devLabel N x₀ k₀) w₂) =
      edist w₁ w₂ := by
  have h3 : 0 < √3 := by positivity
  have hw₁ : ‖w₁‖ < R := by linarith [norm_nonneg (w₁ - w₂)]
  have hw₂ : ‖w₂‖ < R := by
    have := norm_sub_norm_le w₂ w₁
    rw [norm_sub_rev w₂ w₁] at this
    linarith
  have hD := edist_latChart_le_ball h h6 hcone (k₀ := k₀) hw₁ hw₂
  refine le_antisymm hD ?_
  have hfin : edist (latChart h.1 (devLabel N x₀ k₀) w₁) (latChart h.1 (devLabel N x₀ k₀) w₂) ≠
      ⊤ := ne_top_of_le_ne_top (edist_ne_top w₁ w₂) hD
  obtain ⟨γ, hγ⟩ := exists_shortest_path hfin
  have hL : (pathLength γ).toReal ≤ ‖w₁ - w₂‖ := by
    rw [hγ]
    refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) ?_
    rwa [edist_dist, dist_eq_norm] at hD
  obtain ⟨w, hw', hwd⟩ := exists_lift_path h (isLatChart_meetFaces h h6 hcone)
    (good_devLabel h h6 hcone) γ (by rw [hγ]; exact hfin) (by linarith)
  have hwR : ‖w‖ < R := by
    have := norm_sub_norm_le w w₁
    linarith
  have e : w = w₂ := hemb (mem_ball_zero_iff.2 hwR) (mem_ball_zero_iff.2 hw₂) hw'
  rw [e] at hwd
  rw [edist_dist w₁ w₂, dist_eq_norm w₁ w₂, norm_sub_rev, ← hγ]
  exact (ENNReal.ofReal_le_iff_le_toReal (by rw [hγ]; exact hfin)).2 hwd

/-- **The flat disc is the chart's image**: when `r + √3/3 ≤ R`, the chart maps the plane disc of
radius `r` one-to-one onto the flat ball of radius `r` about the centre. -/
theorem bijOn_latChart (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hemb : Set.InjOn (latChart h.1 (devLabel N x₀ k₀)) (Metric.ball 0 R)) {r : ℝ}
    (hr : r + √3 / 3 ≤ R) :
    Set.BijOn (latChart h.1 (devLabel N x₀ k₀)) (Metric.ball 0 r)
      {p | edist (N.vtxPt h.1 x₀) p < ENNReal.ofReal r} := by
  have h3 : 0 < √3 := by positivity
  refine ⟨fun w hw => ?_, hemb.mono (Metric.ball_subset_ball (by linarith)), fun p hp => ?_⟩
  · rw [mem_ball_zero_iff] at hw
    exact (edist_vtxPt_latChart_le h h6 hcone (by linarith)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (norm_nonneg w) hw)).2 hw)
  · obtain ⟨w, hw, e⟩ := exists_latChart_eq_of_edist_lt h h6 hcone hr hp
    exact ⟨w, mem_ball_zero_iff.2 hw, e⟩

/-- **The flat distance from the centre** is the plane distance. -/
theorem edist_vtxPt_latChart (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hemb : Set.InjOn (latChart h.1 (devLabel N x₀ k₀)) (Metric.ball 0 R)) {w : ℂ}
    (hw : ‖w‖ + √3 / 3 < R) :
    edist (N.vtxPt h.1 x₀) (latChart h.1 (devLabel N x₀ k₀) w) = ENNReal.ofReal ‖w‖ := by
  have e := edist_latChart_eq h h6 hcone hemb (w₁ := 0) (w₂ := w)
    (by rwa [norm_zero, zero_sub, norm_neg, zero_add])
  rwa [latChart_devLabel_zero, edist_dist, dist_zero_left] at e

/-- **The uniformizer on an embedded cone-free flat disc** (with `disc_latChart`): if the pole is at
flat distance at least `R` from the centre, `f ∘ latChart` is holomorphic and injective on the disc of
radius `ρ` when `ρ + 1 + √3/3 ≤ R`. -/
theorem disc_latChart_of_disc {hP : N.IsPrimeSixNet} {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f)
    (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hemb : Set.InjOn (latChart hP.1 (devLabel N x₀ k₀)) (Metric.ball 0 R))
    (hR : ENNReal.ofReal R ≤ edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 h₀)) {ρ : ℝ}
    (hρ : ρ + 1 + √3 / 3 ≤ R) :
    DifferentiableOn ℂ (f ∘ latChart hP.1 (devLabel N x₀ k₀)) (Metric.ball 0 ρ) ∧
      Set.InjOn (f ∘ latChart hP.1 (devLabel N x₀ k₀)) (Metric.ball 0 ρ) := by
  obtain ⟨hφ, hop, hinj, -, hdom, hpole⟩ :=
    latChart_disc (isTriSurface_of_isPrimeSixNet hP) h6 hcone hemb
  exact disc_latChart hU hφ hop hinj (hpole h₀ hR) (hdom ρ hρ)

/-- **The hub chart on an embedded cone-free flat disc about the hub** (with `hub_latChart`). -/
theorem hub_latChart_of_disc {hP : N.IsPrimeSixNet} {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f)
    (h6 : N.deg h₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hemb : Set.InjOn (latChart hP.1 (devLabel N h₀ k₀)) (Metric.ball 0 R)) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ + 1 + √3 / 3 ≤ R) :
    ∃ (k₁ : ℕ) (g : ℂ → ℂ), DifferentiableOn ℂ g (Metric.ball 0 ρ) ∧
      Set.InjOn (fun σ => σ⁻¹ + g σ) (Metric.ball 0 ρ \ {0}) ∧
      ∀ σ ∈ Metric.ball (0 : ℂ) ρ, σ ≠ 0 →
        σ⁻¹ + g σ = f (latChart hP.1 (devLabel N h₀ k₀) (σ / ω ^ k₁)) := by
  obtain ⟨hφ, hop, hinj, h0, hdom, -⟩ :=
    latChart_disc (isTriSurface_of_isPrimeSixNet hP) h6 hcone hemb
  have hR1 : 1 < R := by
    have : 0 < √3 := by positivity
    linarith
  obtain ⟨k₁, g, hg, hgi, hge⟩ := hub_latChart hU hφ hop hinj (zero_mem_latInt_discFaces hR1) h0
    hρ0 (by rw [latZ_zero]; exact hdom ρ hρ)
  refine ⟨k₁, g, hg, hgi, fun σ hσ hσ0 => ?_⟩
  rw [hge σ hσ hσ0, latZ_zero, zero_add]

end

end FixedSep.LatDev
