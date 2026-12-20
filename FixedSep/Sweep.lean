import FixedSep.LatBand
import FixedSep.ConeChart
import FixedSep.DiscBound

/-!
# The sweep (B2 part 3, the degree-6 side): no short closing vector at a degree-6 point

`not_closing`: at a vertex `x₀` of degree 6 with `hcone` at `R`, `hcone` and `hret` at `M` at every
vertex of degree `≠ 6` exclude every closing vector `t` with `|t| < M` inside the margins;
`no_short_closing` is the deck packet's `hshort`. Strip coordinates `(x, y)`: the period is
`(a + b, −a)` and the level is `lev (x, y) = a x + (a + b) y`.
-/

set_option autoImplicit false

namespace FixedSep.Sweep

noncomputable section

open FixedSep Net Complex Fin.NatCast Seam LatChart LatDev LatBand ConeChart DiscBound
open scoped Real

variable {N : Net}

/-! ## Levels and the strip labels -/

/-- The level of `P` over the period `(a + b, −a)`. -/
def lev (a b : ℕ) (P : ℤ × ℤ) : ℤ := a * P.1 + (a + b) * P.2

theorem lev_add (a b : ℕ) (P Q : ℤ × ℤ) : lev a b (P + Q) = lev a b P + lev a b Q := by
  simp only [lev, Prod.fst_add, Prod.snd_add]; ring

theorem lev_left (a b : ℕ) (P : ℤ × ℤ) : lev a b (P.1 - 1, P.2) = lev a b P - a := by
  simp only [lev]; ring

theorem lev_down (a b : ℕ) (P : ℤ × ℤ) : lev a b (P.1, P.2 - 1) = lev a b P - (a + b) := by
  simp only [lev]; ring

/-- **The strip labels**: the base labels `β` at levels `≤ 0`, and above them `devQuad`'s rule
`σ (x, y) = linkNext σ (x − 1, y) σ (x, y − 1)`. -/
def stripLabel (N : Net) (β : ℤ × ℤ → Fin N.V) (a b : ℕ) (P : ℤ × ℤ) : Fin N.V :=
  if h : lev a b P ≤ 0 ∨ a = 0 then β P
  else N.linkNext (stripLabel N β a b (P.1 - 1, P.2)) (stripLabel N β a b (P.1, P.2 - 1))
termination_by (lev a b P).toNat
decreasing_by
  · rw [lev_left]; omega
  · rw [lev_down]; omega

variable {β : ℤ × ℤ → Fin N.V} {a b : ℕ}

theorem stripLabel_of_le {P : ℤ × ℤ} (h : lev a b P ≤ 0) : stripLabel N β a b P = β P := by
  rw [stripLabel, dif_pos (Or.inl h)]

theorem stripLabel_of_pos (ha : 1 ≤ a) {P : ℤ × ℤ} (h : 0 < lev a b P) :
    stripLabel N β a b P =
      N.linkNext (stripLabel N β a b (P.1 - 1, P.2)) (stripLabel N β a b (P.1, P.2 - 1)) := by
  rw [stripLabel, dif_neg (by omega)]

/-! ## Arcs and the rule -/

/-- The up face `((x, y), (x + 1, y), (x, y + 1))` is labelled by a face of the net. -/
def UpArc (N : Net) (φ : ℤ × ℤ → Fin N.V) (x y : ℤ) : Prop :=
  (φ (x + 1, y), φ (x, y + 1)) ∈ N.linkArcs (φ (x, y))

/-- The down face `((x + 1, y), (x + 1, y + 1), (x, y + 1))` is labelled by a face of the net. -/
def DownArc (N : Net) (φ : ℤ × ℤ → Fin N.V) (x y : ℤ) : Prop :=
  (φ (x + 1, y + 1), φ (x, y + 1)) ∈ N.linkArcs (φ (x + 1, y))

/-- `devQuad`'s rule at `(x, y)`. -/
def Rule (N : Net) (φ : ℤ × ℤ → Fin N.V) (x y : ℤ) : Prop :=
  φ (x, y) = N.linkNext (φ (x - 1, y)) (φ (x, y - 1))

theorem rule_of_downArc (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {x y : ℤ}
    (h : DownArc N φ (x - 1) (y - 1)) : Rule N φ x y := by
  unfold DownArc at h
  rw [sub_add_cancel, sub_add_cancel] at h
  have h1 := (mem_linkArcs_rotate hN).1 ((mem_linkArcs_rotate hN).1 h)
  exact (linkNext_eq_of_mem hN h1).symm

theorem downArc_of_upArc (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {x y : ℤ}
    (h : UpArc N φ x y) (hr : Rule N φ (x + 1) (y + 1)) : DownArc N φ x y := by
  unfold Rule at hr
  rw [add_sub_cancel_right, add_sub_cancel_right] at hr
  have h2 := (mem_linkArcs_rotate hN).1 ((mem_linkArcs_rotate hN).1 h)
  have h3 := arc_next hN h2
  rw [← hr] at h3
  exact (mem_linkArcs_rotate hN).1 h3

/-- **The up-face step** (`qUp_succ_succ` in strip coordinates): the sixth face at a degree-six
label. -/
theorem upArc_step (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V} {x y : ℤ}
    (h6 : N.deg (φ (x, y)) = 6) (h01 : UpArc N φ (x - 1) y) (h00 : UpArc N φ (x - 1) (y - 1))
    (h10 : UpArc N φ x (y - 1)) (r1 : Rule N φ x (y + 1)) (r0 : Rule N φ x y)
    (r2 : Rule N φ (x + 1) y) : UpArc N φ x y := by
  have hN := h.1
  have d01 := downArc_of_upArc hN h01 (by rwa [sub_add_cancel])
  have d00 := downArc_of_upArc hN h00 (by rwa [sub_add_cancel, sub_add_cancel])
  have d10 := downArc_of_upArc hN h10 (by rwa [sub_add_cancel])
  unfold UpArc at h01 h00 h10 ⊢
  unfold DownArc at d01 d00 d10
  simp only [sub_add_cancel] at h01 h00 h10 d01 d00 d10
  have f3 := (mem_linkArcs_rotate hN).1 h01
  have f4 := (mem_linkArcs_rotate hN).1 d00
  have f5 := (mem_linkArcs_rotate hN).1 ((mem_linkArcs_rotate hN).1 h10)
  have f6 := (mem_linkArcs_rotate hN).1 ((mem_linkArcs_rotate hN).1 d10)
  exact arc_close hN (h.2.1 _) h6 d01 f3 f4 f5 f6

/-! ## The strip over the base labels -/

theorem lev_mk (a b : ℕ) (x y : ℤ) : lev a b (x, y) = a * x + (a + b) * y := rfl

/-- The hypotheses on the base labels `β`: periodic under `(a + b, −a)`, a lattice chart at
levels in `(−Yh, Yh)`, of degree six at levels in `[−Yh, Yh]`. -/
structure SweepBase (N : Net) (β : ℤ × ℤ → Fin N.V) (a b : ℕ) (Yh : ℤ) : Prop where
  per : ∀ P : ℤ × ℤ, β (P + ((a : ℤ) + b, -(a : ℤ))) = β P
  up : ∀ x y : ℤ, -Yh < lev a b (x, y) → lev a b (x, y) + a + b < Yh → UpArc N β x y
  down : ∀ x y : ℤ, -Yh < lev a b (x, y) + a → lev a b (x, y) + 2 * a + b < Yh →
    DownArc N β x y
  deg : ∀ P : ℤ × ℤ, -Yh ≤ lev a b P → lev a b P ≤ Yh → N.deg (β P) = 6

variable {Yh : ℤ}

/-- **(i) Periodicity.** -/
theorem stripLabel_add_per (ha : 1 ≤ a) (hper : ∀ P : ℤ × ℤ, β (P + ((a : ℤ) + b, -(a : ℤ))) = β P)
    (P : ℤ × ℤ) : stripLabel N β a b (P + ((a : ℤ) + b, -(a : ℤ))) = stripLabel N β a b P := by
  obtain ⟨n, hn⟩ : ∃ n, (lev a b P).toNat = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    have hl : lev a b (P + ((a : ℤ) + b, -(a : ℤ))) = lev a b P := by
      simp only [lev, Prod.fst_add, Prod.snd_add]; ring
    rcases le_or_gt (lev a b P) 0 with h | h
    · rw [stripLabel_of_le h, stripLabel_of_le (by rwa [hl]), hper]
    · rw [stripLabel_of_pos ha h, stripLabel_of_pos ha (by rwa [hl])]
      have e1 : ((P + ((a : ℤ) + b, -(a : ℤ))).1 - 1, (P + ((a : ℤ) + b, -(a : ℤ))).2) =
          (P.1 - 1, P.2) + ((a : ℤ) + b, -(a : ℤ)) := by
        ext
        · simp only [Prod.fst_add]; ring
        · simp only [Prod.snd_add]
      have e2 : ((P + ((a : ℤ) + b, -(a : ℤ))).1, (P + ((a : ℤ) + b, -(a : ℤ))).2 - 1) =
          (P.1, P.2 - 1) + ((a : ℤ) + b, -(a : ℤ)) := by
        ext
        · simp only [Prod.fst_add]
        · simp only [Prod.snd_add]; ring
      rw [e1, e2, ih _ (by rw [← hn, lev_left]; omega) (P.1 - 1, P.2) rfl,
        ih _ (by rw [← hn, lev_down]; omega) (P.1, P.2 - 1) rfl]

theorem stripLabel_add_zsmul (ha : 1 ≤ a)
    (hper : ∀ P : ℤ × ℤ, β (P + ((a : ℤ) + b, -(a : ℤ))) = β P) (P : ℤ × ℤ) (n : ℤ) :
    stripLabel N β a b (P + n • ((a : ℤ) + b, -(a : ℤ))) = stripLabel N β a b P := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [add_smul, one_smul, ← add_assoc, stripLabel_add_per ha hper, ih]
  | pred i ih =>
    rw [← ih, ← stripLabel_add_per ha hper (P + (-(i : ℤ) - 1) • ((a : ℤ) + b, -(a : ℤ)))]
    congr 1
    rw [sub_smul, one_smul]
    abel

/-- **(ii) The rule** holds at every level `> −Yh + a + b`. -/
theorem rule_stripLabel (hN : N.ClosedOriented) (ha : 1 ≤ a) (hYh : 3 * (a : ℤ) ≤ Yh)
    (hB : SweepBase N β a b Yh) {x y : ℤ} (hl : -Yh + a + b < lev a b (x, y)) :
    Rule N (stripLabel N β a b) x y := by
  rcases lt_or_ge 0 (lev a b (x, y)) with h | h
  · exact stripLabel_of_pos ha h
  · have e1 : lev a b (x - 1, y) = lev a b (x, y) - a := by simp only [lev]; ring
    have e2 : lev a b (x, y - 1) = lev a b (x, y) - (a + b) := by simp only [lev]; ring
    have e3 : lev a b (x - 1, y - 1) = lev a b (x, y) - 2 * a - b := by simp only [lev]; ring
    unfold Rule
    rw [stripLabel_of_le h, stripLabel_of_le (by rw [e1]; omega), stripLabel_of_le (by rw [e2]; omega)]
    exact rule_of_downArc hN (hB.down (x - 1) (y - 1) (by rw [e3]; omega) (by rw [e3]; omega))

/-- **(iii) The strip chart**: if every label at levels in `(0, H)` has degree six, the up face
at every point of level in `(−Yh, H)` is labelled by a face of the net. -/
theorem upArc_stripLabel (h : N.IsTriSurface) (ha : 1 ≤ a)
    (hYh : (a : ℤ) * b + 3 * a + 3 * b ≤ Yh) (hB : SweepBase N β a b Yh) {H : ℤ}
    (hdeg : ∀ P : ℤ × ℤ, 0 < lev a b P → lev a b P < H → N.deg (stripLabel N β a b P) = 6)
    (x y : ℤ) (hlo : -Yh < lev a b (x, y)) (hhi : lev a b (x, y) < H) :
    UpArc N (stripLabel N β a b) x y := by
  have hab : (0 : ℤ) ≤ a * b := by positivity
  obtain ⟨n, hn⟩ : ∃ n, (lev a b (x, y) + Yh).toNat = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
    have f1 : lev a b (x - 1, y) = lev a b (x, y) - a := by simp only [lev]; ring
    have f2 : lev a b (x - 1, y - 1) = lev a b (x, y) - 2 * a - b := by simp only [lev]; ring
    have f3 : lev a b (x, y - 1) = lev a b (x, y) - a - b := by simp only [lev]; ring
    have f4 : lev a b (x, y + 1) = lev a b (x, y) + a + b := by simp only [lev]; ring
    have f5 : lev a b (x + 1, y) = lev a b (x, y) + a := by simp only [lev]; ring
    rcases le_or_gt (lev a b (x, y) + a + b) 0 with hb | hb
    · unfold UpArc
      rw [stripLabel_of_le (by omega), stripLabel_of_le (by rw [f5]; omega),
        stripLabel_of_le (by rw [f4]; omega)]
      exact hB.up x y hlo (by omega)
    · have h6 : N.deg (stripLabel N β a b (x, y)) = 6 := by
        rcases le_or_gt (lev a b (x, y)) 0 with h0 | h0
        · rw [stripLabel_of_le h0]; exact hB.deg _ (by omega) (by omega)
        · exact hdeg _ h0 hhi
      exact upArc_step h h6 (ih _ (by omega) (x - 1) y (by omega) (by omega) rfl)
        (ih _ (by omega) (x - 1) (y - 1) (by omega) (by omega) rfl)
        (ih _ (by omega) x (y - 1) (by omega) (by omega) rfl)
        (rule_stripLabel h.1 ha (by omega) hB (by omega)) (rule_stripLabel h.1 ha (by omega) hB (by omega))
        (rule_stripLabel h.1 ha (by omega) hB (by omega))

theorem downArc_stripLabel (h : N.IsTriSurface) (ha : 1 ≤ a)
    (hYh : (a : ℤ) * b + 3 * a + 3 * b ≤ Yh) (hB : SweepBase N β a b Yh) {H : ℤ}
    (hdeg : ∀ P : ℤ × ℤ, 0 < lev a b P → lev a b P < H → N.deg (stripLabel N β a b P) = 6)
    (x y : ℤ) (hlo : -Yh < lev a b (x, y)) (hhi : lev a b (x, y) < H) :
    DownArc N (stripLabel N β a b) x y := by
  have hab : (0 : ℤ) ≤ a * b := by positivity
  have e : lev a b (x + 1, y + 1) = lev a b (x, y) + 2 * a + b := by simp only [lev]; ring
  exact downArc_of_upArc h.1 (upArc_stripLabel h ha hYh hB hdeg x y hlo hhi)
    (rule_stripLabel h.1 ha (by omega) hB (by omega))

/-- The lattice faces with corners at levels in `(lo, hi]`. -/
def stripFaces (a b : ℕ) (lo hi : ℤ) : Set LatFace :=
  {F | IsLatFace F ∧ ∀ i, lo < lev a b (corner F i) ∧ lev a b (corner F i) ≤ hi}

/-- **(iii) The strip chart** on the faces with corners at levels in `(−Yh + a, H]`. -/
theorem isLatChart_stripLabel (h : N.IsTriSurface) (ha : 1 ≤ a)
    (hYh : (a : ℤ) * b + 3 * a + 3 * b ≤ Yh) (hB : SweepBase N β a b Yh) {H : ℤ}
    (hdeg : ∀ P : ℤ × ℤ, 0 < lev a b P → lev a b P < H → N.deg (stripLabel N β a b P) = 6) :
    IsLatChart N (stripLabel N β a b) (stripFaces a b (-Yh + a) H) := by
  rintro F ⟨hF, hlev⟩
  refine ⟨hF, ?_⟩
  obtain ⟨p, r, rfl | rfl⟩ := hF
  · have c0 := hlev 0
    have c2 := hlev 2
    simp only [corner_zero, corner_two, upFace] at c0 c2
    have e : lev a b (p, r + 1) = lev a b (p, r) + a + b := by simp only [lev]; ring
    exact upArc_stripLabel h ha hYh hB hdeg p r (by omega) (by omega)
  · have c0 := hlev 0
    have c1 := hlev 1
    simp only [corner_zero, corner_one, downFace] at c0 c1
    have e0 : lev a b (p + 1, r) = lev a b (p, r) + a := by simp only [lev]; ring
    have e1 : lev a b (p + 1, r + 1) = lev a b (p, r) + 2 * a + b := by simp only [lev]; ring
    exact downArc_stripLabel h ha hYh hB hdeg p r (by omega) (by omega)

/-! ## A cone point is met -/

theorem forall_corner_sector {p : ℤ × ℤ → Prop} (v : ℤ × ℤ) (k : Fin 6) :
    (∀ i, p (corner (sector v k).1 i)) ↔ p v ∧ p (v + ustep k) ∧ p (v + ustep (k + 1)) := by
  obtain ⟨h0, h1, h2⟩ := corner_sector v k
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rw [← h0]; exact h _
    · rw [← h1]; exact h _
    · rw [← h2]; exact h _
  · rintro ⟨q0, q1, q2⟩ i
    have key : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
    rcases key (sector v k).2 i with rfl | rfl | rfl
    · rw [h0]; exact q0
    · rw [h1]; exact q1
    · rw [h2]; exact q2

theorem lev_ustep (a b : ℕ) (k : Fin 6) :
    -((a : ℤ) + b) ≤ lev a b (ustep k) ∧ lev a b (ustep k) ≤ a + b := by
  fin_cases k <;> simp [lev, ustep] <;> omega

/-- The patterns of the heights `m` and `m + d` on the box `[0, a + b − 1] × [1 − a, 1]` agree:
then the labels above level `m (a + b)` repeat under `(0, d)`. -/
theorem stripLabel_add_up (ha : 1 ≤ a) (hper : ∀ P : ℤ × ℤ, β (P + ((a : ℤ) + b, -(a : ℤ))) = β P)
    {m d : ℕ} (hd : 1 ≤ d)
    (hbox : ∀ x y : ℤ, 0 ≤ x → x ≤ a + b - 1 → 1 - a ≤ y → y ≤ 1 →
      stripLabel N β a b (x, y + m + d) = stripLabel N β a b (x, y + m))
    (P : ℤ × ℤ) (hP : (m : ℤ) * (a + b) < lev a b P) :
    stripLabel N β a b (P + (0, (d : ℤ))) = stripLabel N β a b P := by
  have hab : (0 : ℤ) < a + b := by omega
  obtain ⟨k, hk⟩ : ∃ k, (lev a b P).toNat = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing P with
  | _ k ih =>
    have em : ((m : ℤ) + 1) * (a + b) = m * (a + b) + (a + b) := by ring
    have hm0 : (0 : ℤ) ≤ m * (a + b) := by positivity
    by_cases hP1 : lev a b P ≤ ((m : ℤ) + 1) * (a + b)
    · obtain ⟨x, y⟩ := P
      obtain ⟨n, x₀, e1, e2, e3⟩ : ∃ n x₀ : ℤ, ((a : ℤ) + b) * n + x₀ = x ∧ 0 ≤ x₀ ∧
          x₀ < a + b :=
        ⟨x / ((a : ℤ) + b), x % ((a : ℤ) + b), Int.mul_ediv_add_emod x _,
          Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hab⟩
      subst e1
      have hl : lev a b (((a : ℤ) + b) * n + x₀, y) =
          a * x₀ + (a + b) * (y - m + n * a) + m * (a + b) := by
        simp only [lev]; ring
      rw [hl] at hP hP1
      have hax : (0 : ℤ) ≤ a * x₀ := mul_nonneg (by positivity) e2
      have hY1 : y - m + n * a ≤ 1 := by
        by_contra hc
        have h2 : (2 : ℤ) ≤ y - m + n * a := by omega
        nlinarith [mul_le_mul_of_nonneg_left h2 hab.le]
      have hY0 : 1 - (a : ℤ) ≤ y - m + n * a := by
        by_contra hc
        have h2 : y - m + n * a ≤ -(a : ℤ) := by omega
        have h3 : x₀ ≤ a + b - 1 := by omega
        nlinarith [mul_le_mul_of_nonneg_left h2 hab.le,
          mul_le_mul_of_nonneg_left h3 (show (0 : ℤ) ≤ a by positivity)]
      have q1 : (((a : ℤ) + b) * n + x₀, y) =
          (x₀, y - m + n * a + m) + n • ((a : ℤ) + b, -(a : ℤ)) := by
        ext <;> simp <;> ring
      have q2 : (((a : ℤ) + b) * n + x₀, y) + (0, (d : ℤ)) =
          (x₀, y - m + n * a + m + d) + n • ((a : ℤ) + b, -(a : ℤ)) := by
        ext <;> simp <;> ring
      rw [q2, q1, stripLabel_add_zsmul ha hper, stripLabel_add_zsmul ha hper]
      exact hbox x₀ _ e2 (by omega) hY0 hY1
    · push Not at hP1
      have hd0 : (0 : ℤ) < d * (a + b) := mul_pos (by omega) hab
      have hl : lev a b (P + (0, (d : ℤ))) = lev a b P + d * (a + b) := by
        simp only [lev, Prod.fst_add, Prod.snd_add]; ring
      rw [stripLabel_of_pos ha (P := P + (0, (d : ℤ))) (by omega), stripLabel_of_pos ha (P := P) (by omega)]
      have q1 : ((P + (0, (d : ℤ))).1 - 1, (P + (0, (d : ℤ))).2) = (P.1 - 1, P.2) + (0, (d : ℤ)) := by
        ext <;> simp
      have q2 : ((P + (0, (d : ℤ))).1, (P + (0, (d : ℤ))).2 - 1) = (P.1, P.2 - 1) + (0, (d : ℤ)) := by
        ext <;> simp; ring
      rw [q1, q2, ih _ (by rw [← hk, lev_left]; omega) (P.1 - 1, P.2) (by rw [lev_left]; omega) rfl,
        ih _ (by rw [← hk, lev_down]; omega) (P.1, P.2 - 1) (by rw [lev_down]; omega) rfl]

/-- **A cone point is met**: on a prime 6-net some label above level `0` has degree `≠ 6`. -/
theorem exists_cone_label (hP : N.IsPrimeSixNet) (ha : 1 ≤ a)
    (hYh : (a : ℤ) * b + 3 * a + 3 * b ≤ Yh) (hB : SweepBase N β a b Yh) :
    ∃ P : ℤ × ℤ, 0 < lev a b P ∧ N.deg (stripLabel N β a b P) ≠ 6 := by
  classical
  by_contra hcon
  push Not at hcon
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨hN, hC, hL, -, -, -⟩ := isPrimeSixNet_parts hP
  have hab : (0 : ℤ) ≤ a * b := by positivity
  let box : Finset (ℤ × ℤ) := Finset.Icc (0 : ℤ) (a + b - 1) ×ˢ Finset.Icc (1 - (a : ℤ)) 1
  let f : ℕ → (box → Fin N.V) := fun m Pb => stripLabel N β a b (Pb.1.1, Pb.1.2 + m)
  obtain ⟨m₁, m₂, hne, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hpat : ∀ {m m' : ℕ}, f m = f m' → m < m' → ∀ x y : ℤ, 0 ≤ x → x ≤ a + b - 1 →
      1 - a ≤ y → y ≤ 1 → stripLabel N β a b (x, y + m + ((m' - m : ℕ) : ℤ)) =
        stripLabel N β a b (x, y + m) := by
    intro m m' hff hlt x y hx1 hx2 hy1 hy2
    have := congrFun hff ⟨(x, y), Finset.mem_product.2
      ⟨Finset.mem_Icc.2 ⟨hx1, hx2⟩, Finset.mem_Icc.2 ⟨hy1, hy2⟩⟩⟩
    simp only [f] at this
    rw [show y + (m : ℤ) + ((m' - m : ℕ) : ℤ) = y + m' by omega]
    exact this.symm
  obtain ⟨m, d, hd, hbox⟩ : ∃ m d : ℕ, 1 ≤ d ∧ ∀ x y : ℤ, 0 ≤ x → x ≤ a + b - 1 →
      1 - a ≤ y → y ≤ 1 → stripLabel N β a b (x, y + m + d) = stripLabel N β a b (x, y + m) := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨m₁, m₂ - m₁, by omega, hpat hf hlt⟩
    · exact ⟨m₂, m₁ - m₂, by omega, hpat hf.symm hlt⟩
  have hup := stripLabel_add_up ha hB.per hd hbox
  have hm0 : (0 : ℤ) ≤ m * (a + b) := by positivity
  let L : Finset (Fin N.V) := Finset.univ.filter
    (fun u => ∃ P : ℤ × ℤ, (m : ℤ) * (a + b) < lev a b P ∧ stripLabel N β a b P = u)
  have hLne : L.Nonempty := ⟨stripLabel N β a b (0, m + 1), Finset.mem_filter.2
    ⟨Finset.mem_univ _, (0, m + 1), by simp only [lev]; nlinarith, rfl⟩⟩
  have hcl : ∀ u w, u ∈ L → N.adjB u w = true → w ∈ L := by
    intro u w hu huw
    obtain ⟨-, Q, hQ, rfl⟩ := Finset.mem_filter.1 hu
    have hlQ : lev a b (Q + (0, (d : ℤ))) = lev a b Q + d * (a + b) := by
      simp only [lev, Prod.fst_add, Prod.snd_add]; ring
    have hdab : ((a : ℤ) + b) ≤ d * (a + b) := by nlinarith
    have hφ := isLatChart_stripLabel h ha hYh hB (H := lev a b (Q + (0, (d : ℤ))) + a + b)
      (fun P hP0 _ => hcon P hP0)
    have hv : Q + (0, (d : ℤ)) ∈ latInt (stripFaces a b (-Yh + a)
        (lev a b (Q + (0, (d : ℤ))) + a + b)) := by
      intro j
      refine ⟨isLatFace_sector _ j, (forall_corner_sector (p := fun P => -Yh + a < lev a b P ∧
        lev a b P ≤ lev a b (Q + (0, (d : ℤ))) + a + b) _ j).2 ⟨?_, ?_, ?_⟩⟩
      · constructor <;> omega
      · have := lev_ustep a b j
        rw [lev_add]
        constructor <;> omega
      · have := lev_ustep a b (j + 1)
        rw [lev_add]
        constructor <;> omega
    obtain ⟨k₀, hk₀, hk⟩ := exists_lv_eq hN hφ hv (hL _)
    rw [hup Q hQ] at hk hk₀
    obtain ⟨y', hy'⟩ := exists_linkArcs_of_adjB hN huw
    obtain ⟨k, hk', hkw, -⟩ := exists_lv_of_mem hN (hL _) hy'
    have h6 : N.deg (stripLabel N β a b Q) = 6 := hcon Q (by omega)
    have e : N.lv (stripLabel N β a b Q) k = N.lv (stripLabel N β a b Q) (k₀ + (k + 6 - k₀) % 6) := by
      rw [lv_eq_lv_iff hN (hL _), h6]
      omega
    rw [hkw, hk] at e
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, _, ?_, e.symm⟩
    have := lev_ustep a b (((k + 6 - k₀) % 6 : ℕ) : Fin 6)
    rw [lev_add]
    omega
  have hLu := eq_univ_of_adj_closed hC hLne hcl
  obtain ⟨o, ho⟩ := exists_cone_vertex hP
  have hoL : o ∈ L := by rw [hLu]; exact Finset.mem_univ o
  obtain ⟨-, P, hP', rfl⟩ := Finset.mem_filter.1 hoL
  exact ho (hcon P (by omega))

/-- **The first cone level**: a point `w` above level `0` whose label has degree `≠ 6`, all labels
strictly between level `0` and the level of `w` having degree six. -/
theorem exists_first_cone (hP : N.IsPrimeSixNet) (ha : 1 ≤ a)
    (hYh : (a : ℤ) * b + 3 * a + 3 * b ≤ Yh) (hB : SweepBase N β a b Yh) :
    ∃ w : ℤ × ℤ, 0 < lev a b w ∧ N.deg (stripLabel N β a b w) ≠ 6 ∧
      ∀ P : ℤ × ℤ, 0 < lev a b P → lev a b P < lev a b w → N.deg (stripLabel N β a b P) = 6 := by
  classical
  have hex : ∃ n : ℕ, ∃ P : ℤ × ℤ, lev a b P = n + 1 ∧ N.deg (stripLabel N β a b P) ≠ 6 := by
    obtain ⟨P, hP0, hP6⟩ := exists_cone_label hP ha hYh hB
    exact ⟨(lev a b P - 1).toNat, P, by omega, hP6⟩
  obtain ⟨w, hw, hw6⟩ := Nat.find_spec hex
  refine ⟨w, by omega, hw6, fun P hP0 hPw => ?_⟩
  by_contra hc
  exact Nat.find_min hex (m := (lev a b P - 1).toNat) (by omega) ⟨P, by omega, hc⟩

/-! ## The walk -/

/-- The sector `k` of the star of `X` is labelled by a face of the net. -/
def SecArc (N : Net) (φ : ℤ × ℤ → Fin N.V) (X : ℤ × ℤ) (k : Fin 6) : Prop :=
  (φ (X + ustep k), φ (X + ustep (k + 1))) ∈ N.linkArcs (φ X)

theorem secArc_of_mem (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {X : ℤ × ℤ} {k : Fin 6} (hX : (sector X k).1 ∈ 𝓡) :
    SecArc N φ X k := by
  obtain ⟨h0, h1, h2⟩ := corner_sector X k
  have h := arc_corner hN φ (hφ _ hX).2 (sector X k).2
  rw [h0, h1, h2] at h
  exact h

theorem linkIter_secArc (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {X : ℤ × ℤ} (k : Fin 6) :
    ∀ n : ℕ, (∀ i < n, SecArc N φ X (k + (i : Fin 6))) →
      N.linkIter (φ X) (φ (X + ustep k)) n = φ (X + ustep (k + (n : Fin 6)))
  | 0, _ => by simp [Net.linkIter]
  | n + 1, h => by
    show N.linkNext (φ X) (N.linkIter (φ X) (φ (X + ustep k)) n) = _
    rw [linkIter_secArc hN k n (fun i hi => h i (by omega)),
      linkNext_eq_of_mem hN (h n (by omega)), Nat.cast_succ, ← add_assoc]

theorem secArc_three {φ : ℤ × ℤ → Fin N.V} {X : ℤ × ℤ} {d : Fin 6} (h3 : SecArc N φ X (d + 3))
    (h4 : SecArc N φ X (d + 4)) (h5 : SecArc N φ X (d + 5)) :
    ∀ i : ℕ, i < 3 → SecArc N φ X (d + 3 + (i : Fin 6)) := by
  intro i hi
  interval_cases i
  · simpa using h3
  · rw [show d + 3 + ((1 : ℕ) : Fin 6) = d + 4 by fin_cases d <;> rfl]; exact h4
  · rw [show d + 3 + ((2 : ℕ) : Fin 6) = d + 5 by fin_cases d <;> rfl]; exact h5

theorem ustep_add_three (d : Fin 6) : ustep (d + 3) = -ustep d :=
  eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact ustep_add_ustep_add_three d)

/-- One step of a walk on the state (previous label, current label): the next label is `c` link
steps on from the previous one, in the link of the current one. -/
def walkStep (N : Net) (c : ℕ) (s : Fin N.V × Fin N.V) : Fin N.V × Fin N.V :=
  (s.2, N.linkIter s.2 s.1 c)

/-- The label at the end of the two-leg walk: `a` steps straight on, a left turn, `b` steps
straight on. -/
def walkEnd (N : Net) (s : Fin N.V × Fin N.V) (a b : ℕ) : Fin N.V :=
  if b = 0 then ((walkStep N 3)^[a - 1] s).2
  else ((walkStep N 3)^[b - 1] (walkStep N 4 ((walkStep N 3)^[a - 1] s))).2

/-- **A straight leg**: along `X, X + u_d, …, X + L u_d`, three link steps at each inner vertex,
through the sectors `d + 3` to `d + 5` on the right of the leg. -/
theorem walk_leg (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {X : ℤ × ℤ} {d : Fin 6} {L : ℕ}
    (hs : ∀ m : ℕ, 1 ≤ m → m < L → SecArc N φ (X + (m : ℤ) • ustep d) (d + 3) ∧
      SecArc N φ (X + (m : ℤ) • ustep d) (d + 4) ∧ SecArc N φ (X + (m : ℤ) • ustep d) (d + 5)) :
    ∀ m : ℕ, 1 ≤ m → m ≤ L →
      (walkStep N 3)^[m - 1] (φ X, φ (X + ustep d)) =
        (φ (X + ((m : ℤ) - 1) • ustep d), φ (X + (m : ℤ) • ustep d)) := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    · obtain ⟨h3, h4, h5⟩ := hs m hm0 (by omega)
      have hi := linkIter_secArc hN (φ := φ) (X := X + (m : ℤ) • ustep d) (d + 3) 3
        (secArc_three h3 h4 h5)
      rw [show d + 3 + ((3 : ℕ) : Fin 6) = d by fin_cases d <;> rfl] at hi
      have hX : X + ((m : ℤ) - 1) • ustep d = X + (m : ℤ) • ustep d + ustep (d + 3) := by
        rw [sub_smul, one_smul, ustep_add_three]
        abel
      rw [show m + 1 - 1 = (m - 1) + 1 by omega, Function.iterate_succ_apply', ih hm0 (by omega)]
      simp only [walkStep]
      rw [hX, hi]
      refine Prod.ext ?_ ?_
      · simp
      · simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]

/-- **A left turn**: four link steps, through the sectors `d + 3` to `d + 6`. -/
theorem walk_turn (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {X : ℤ × ℤ} {d : Fin 6}
    (h3 : SecArc N φ X (d + 3)) (h4 : SecArc N φ X (d + 4)) (h5 : SecArc N φ X (d + 5))
    (h6 : SecArc N φ X d) :
    walkStep N 4 (φ (X + ustep (d + 3)), φ X) = (φ X, φ (X + ustep (d + 1))) := by
  have hi := linkIter_secArc hN (φ := φ) (X := X) (d + 3) 4 (by
    intro i hi
    rcases (show i < 3 ∨ i = 3 by omega) with hi3 | rfl
    · exact secArc_three h3 h4 h5 i hi3
    · rw [show d + 3 + ((3 : ℕ) : Fin 6) = d by fin_cases d <;> rfl]; exact h6)
  rw [show d + 3 + ((4 : ℕ) : Fin 6) = d + 1 by fin_cases d <;> rfl] at hi
  simp only [walkStep]
  rw [hi]

/-- **The walk lemma**: along the path of `a ≥ 1` steps along `u_d`, a left turn and `b` steps
along `u_{d+1}`, the end label is `walkEnd` of the first two labels, given the sectors on the
right of the path. -/
theorem walk_eq (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {X : ℤ × ℤ} {d : Fin 6} {a b : ℕ}
    (ha : 1 ≤ a)
    (h1 : ∀ m : ℕ, 1 ≤ m → m < a → SecArc N φ (X + (m : ℤ) • ustep d) (d + 3) ∧
      SecArc N φ (X + (m : ℤ) • ustep d) (d + 4) ∧ SecArc N φ (X + (m : ℤ) • ustep d) (d + 5))
    (h2 : 1 ≤ b → SecArc N φ (X + (a : ℤ) • ustep d) (d + 3) ∧
      SecArc N φ (X + (a : ℤ) • ustep d) (d + 4) ∧ SecArc N φ (X + (a : ℤ) • ustep d) (d + 5) ∧
      SecArc N φ (X + (a : ℤ) • ustep d) d)
    (h3 : ∀ m : ℕ, 1 ≤ m → m < b →
      SecArc N φ (X + (a : ℤ) • ustep d + (m : ℤ) • ustep (d + 1)) (d + 1 + 3) ∧
      SecArc N φ (X + (a : ℤ) • ustep d + (m : ℤ) • ustep (d + 1)) (d + 1 + 4) ∧
      SecArc N φ (X + (a : ℤ) • ustep d + (m : ℤ) • ustep (d + 1)) (d + 1 + 5)) :
    walkEnd N (φ X, φ (X + ustep d)) a b =
      φ (X + (a : ℤ) • ustep d + (b : ℤ) • ustep (d + 1)) := by
  have e1 := walk_leg hN h1 a ha le_rfl
  unfold walkEnd
  split_ifs with hb
  · rw [e1, hb]; simp
  · obtain ⟨g3, g4, g5, g6⟩ := h2 (by omega)
    have hX : X + ((a : ℤ) - 1) • ustep d = X + (a : ℤ) • ustep d + ustep (d + 3) := by
      rw [sub_smul, one_smul, ustep_add_three]
      abel
    rw [e1, hX, walk_turn hN g3 g4 g5 g6]
    rw [walk_leg hN (X := X + (a : ℤ) • ustep d) (d := d + 1) h3 b (by omega) le_rfl]

/-! ## The return -/

theorem lev_zsmul (a b : ℕ) (n : ℤ) (P : ℤ × ℤ) : lev a b (n • P) = n * lev a b P := by
  simp only [lev, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem lev_u0 : lev a b (ustep 0) = a := by simp [lev, ustep]
theorem lev_u1 : lev a b (ustep 1) = a + b := by simp [lev, ustep]
theorem lev_u2 : lev a b (ustep 2) = b := by simp [lev, ustep]
theorem lev_u3 : lev a b (ustep 3) = -a := by simp [lev, ustep]
theorem lev_u4 : lev a b (ustep 4) = -(a + b) := by simp [lev, ustep]
theorem lev_u5 : lev a b (ustep 5) = -b := by simp [lev, ustep]

theorem secArc_stripLabel (h : N.IsTriSurface) (ha : 1 ≤ a)
    (hYh : (a : ℤ) * b + 3 * a + 3 * b ≤ Yh) (hB : SweepBase N β a b Yh) {H : ℤ}
    (hdeg : ∀ P : ℤ × ℤ, 0 < lev a b P → lev a b P < H → N.deg (stripLabel N β a b P) = 6)
    {X : ℤ × ℤ} {k : Fin 6} (h0 : -Yh + a < lev a b X ∧ lev a b X ≤ H)
    (h1 : -Yh + a < lev a b X + lev a b (ustep k) ∧ lev a b X + lev a b (ustep k) ≤ H)
    (h2 : -Yh + a < lev a b X + lev a b (ustep (k + 1)) ∧
      lev a b X + lev a b (ustep (k + 1)) ≤ H) :
    SecArc N (stripLabel N β a b) X k :=
  secArc_of_mem h.1 (isLatChart_stripLabel h ha hYh hB hdeg) ⟨isLatFace_sector X k,
    (forall_corner_sector (p := fun P => -Yh + a < lev a b P ∧ lev a b P ≤ H) X k).2
      ⟨h0, by rw [lev_add]; exact h1, by rw [lev_add]; exact h2⟩⟩

/-- **The strip walk** from the first cone level returns to its start after `t`. -/
theorem stripLabel_walk (h : N.IsTriSurface) (ha : 1 ≤ a) (hYh : (a : ℤ) * b + 3 * a + 3 * b ≤ Yh)
    (hB : SweepBase N β a b Yh) {w : ℤ × ℤ} (hw0 : 0 < lev a b w)
    (hdeg : ∀ P : ℤ × ℤ, 0 < lev a b P → lev a b P < lev a b w → N.deg (stripLabel N β a b P) = 6) :
    walkEnd N (stripLabel N β a b w, stripLabel N β a b (w + ustep 5)) a b = stripLabel N β a b w := by
  have hab : (0 : ℤ) ≤ a * b := by positivity
  have hS := fun X k => secArc_stripLabel (X := X) (k := k) h ha hYh hB hdeg
  have l1 : ∀ m : ℤ, lev a b (w + m • ustep 5) = lev a b w - m * b := by
    intro m; rw [lev_add, lev_zsmul, lev_u5]; ring
  have l2 : ∀ m : ℤ, lev a b (w + (a : ℤ) • ustep 5 + m • ustep 0) =
      lev a b w - a * b + m * a := by
    intro m
    rw [lev_add, lev_add, lev_zsmul, lev_zsmul, lev_u5, lev_u0]
    ring
  rw [walk_eq h.1 (d := 5) ha ?_ ?_ ?_]
  · have e : w + (a : ℤ) • ustep 5 + (b : ℤ) • ustep (5 + 1) = w + ((a : ℤ) + b, -(a : ℤ)) := by
      ext <;> simp [ustep]
      ring
    rw [e, stripLabel_add_per ha hB.per]
  · intro m hm1 hm2
    have e := l1 m
    have q1 : (b : ℤ) ≤ m * b := by nlinarith
    have q2 : (m : ℤ) * b ≤ a * b := by nlinarith
    refine ⟨hS _ _ ?_ ?_ ?_, hS _ _ ?_ ?_ ?_, hS _ _ ?_ ?_ ?_⟩ <;>
      simp only [e, Fin.reduceAdd, lev_u2, lev_u3, lev_u4, lev_u5] <;>
      constructor <;> linarith
  · intro hb
    have e := l1 a
    have q1 : (a : ℤ) ≤ a * b := by nlinarith
    have q2 : (b : ℤ) ≤ a * b := by nlinarith
    refine ⟨hS _ _ ?_ ?_ ?_, hS _ _ ?_ ?_ ?_, hS _ _ ?_ ?_ ?_, hS _ _ ?_ ?_ ?_⟩ <;>
      simp only [e, Fin.reduceAdd, lev_u0, lev_u2, lev_u3, lev_u4, lev_u5] <;>
      constructor <;> linarith
  · intro m hm1 hm2
    have e := l2 m
    have q1 : (m : ℤ) * a + a ≤ a * b := by nlinarith
    have q2 : (0 : ℤ) ≤ m * a := by positivity
    refine ⟨hS _ _ ?_ ?_ ?_, hS _ _ ?_ ?_ ?_, hS _ _ ?_ ?_ ?_⟩ <;>
      simp only [e, Fin.reduceAdd, lev_u0, lev_u3, lev_u4, lev_u5] <;>
      constructor <;> linarith

theorem norm_latZ_lt_of_sq {M : ℝ} (hM : ‖latPt (a : ℤ) (b : ℤ)‖ < M) {v : ℤ × ℤ}
    (hv : v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2 ≤ (a : ℤ) ^ 2 + a * b + b ^ 2) : ‖latZ v‖ < M := by
  have h1 : ‖latZ v‖ ^ 2 ≤ ‖latPt (a : ℤ) (b : ℤ)‖ ^ 2 := by
    rw [show latZ v = latPt v.1 v.2 from rfl, norm_latPt_sq, norm_latPt_sq]
    exact_mod_cast hv
  exact lt_of_le_of_lt (le_of_sq_le_sq h1 (norm_nonneg _)) hM

theorem secArc_up (h : N.IsTriSurface) {o : Fin N.V} {M : ℝ}
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o) (s : ℕ)
    {X : ℤ × ℤ} {k : Fin 6} (h0 : 0 ≤ X.2) (h1 : 0 ≤ (X + ustep k).2)
    (h2 : 0 ≤ (X + ustep (k + 1)).2) (hX : ‖latZ X‖ < M) : SecArc N (devLabel N o s) X k := by
  refine secArc_of_mem h.1 (isLatChart_up h hcone hret s)
    ⟨isLatFace_sector X k, ?_, latZ X, ?_, hX⟩
  · exact (forall_corner_sector (p := fun P : ℤ × ℤ => 0 ≤ P.2) X k).2 ⟨h0, h1, h2⟩
  · have := inLatFace_corner (sector X k).1 (sector X k).2
    rwa [(corner_sector X k).1] at this

/-- **The cone walk** in the developed labelling `s` at `o`, along `a` steps of `u₁` and `b` of
`u₂`, ends at `devQuad N o (s + 1) a b`. -/
theorem cone_walk (h : N.IsTriSurface) {o : Fin N.V} {M : ℝ}
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o) (s : ℕ) (ha : 1 ≤ a)
    (hM : ‖latPt (a : ℤ) (b : ℤ)‖ < M) :
    walkEnd N (o, N.lv o (s + 1)) a b = devQuad N o (s + 1) a b := by
  have hS := fun X k => secArc_up (X := X) (k := k) h hcone hret s
  have e0 : devLabel N o s 0 = o := devLabel_zero
  have e1 : devLabel N o s (0 + ustep 1) = N.lv o (s + 1) := by
    rw [zero_add, show ustep 1 = secPt 1 1 0 by simp [secPt, ustep],
      devLabel_secPt_pos 1 le_rfl 0, devQuad_zero_right]
    rfl
  have p1 : ∀ m : ℤ, (0 : ℤ × ℤ) + m • ustep 1 = (0, m) := by
    intro m; ext <;> simp [ustep]
  have p2 : ∀ m : ℤ, (0 : ℤ × ℤ) + (a : ℤ) • ustep 1 + m • ustep (1 + 1) = (-m, a + m) := by
    intro m; ext <;> simp [ustep]
  have hw := walk_eq h.1 (φ := devLabel N o s) (X := 0) (d := 1) (b := b) ha ?_ ?_ ?_
  · rw [e0, e1] at hw
    rw [hw, show (0 : ℤ × ℤ) + (a : ℤ) • ustep 1 + (b : ℤ) • ustep (1 + 1) = secPt 1 a b by
      simp [secPt], devLabel_secPt_pos 1 ha b]
    rfl
  · intro m hm1 hm2
    rw [p1]
    have hn : ‖latZ ((0 : ℤ), (m : ℤ))‖ < M := norm_latZ_lt_of_sq hM (by simp; nlinarith)
    refine ⟨hS _ _ ?_ ?_ ?_ hn, hS _ _ ?_ ?_ ?_ hn, hS _ _ ?_ ?_ ?_ hn⟩ <;> simp [ustep] <;> omega
  · intro hb
    rw [p1]
    have hn : ‖latZ ((0 : ℤ), (a : ℤ))‖ < M := norm_latZ_lt_of_sq hM (by simp; nlinarith)
    refine ⟨hS _ _ ?_ ?_ ?_ hn, hS _ _ ?_ ?_ ?_ hn, hS _ _ ?_ ?_ ?_ hn, hS _ _ ?_ ?_ ?_ hn⟩ <;>
      simp [ustep] <;> omega
  · intro m hm1 hm2
    rw [p2]
    have hn : ‖latZ (-(m : ℤ), (a : ℤ) + m)‖ < M := norm_latZ_lt_of_sq hM (by simp; nlinarith)
    refine ⟨hS _ _ ?_ ?_ ?_ hn, hS _ _ ?_ ?_ ?_ hn, hS _ _ ?_ ?_ ?_ hn⟩ <;> simp [ustep] <;> omega

/-- **The sweep**: over base labels satisfying `SweepBase`, no prime 6-net has `hcone` and `hret` at
`M` at every cone point when `‖latPt a b‖ < M`. -/
theorem sweep (hP : N.IsPrimeSixNet) (ha : 1 ≤ a) (hYh : (a : ℤ) * b + 3 * a + 3 * b ≤ Yh)
    (hB : SweepBase N β a b Yh) {M : ℝ}
    (hconeM : ∀ o : Fin N.V, N.deg o ≠ 6 → ∀ v : Fin N.V, v ≠ o →
      edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) < ENNReal.ofReal M → N.deg v = 6)
    (hretM : ∀ o : Fin N.V, N.deg o ≠ 6 → ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M →
      devQuad N o k a b ≠ o)
    (hM : ‖latPt (a : ℤ) (b : ℤ)‖ < M) : False := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hab : (0 : ℤ) ≤ a * b := by positivity
  obtain ⟨w, hw0, hw6, hdeg⟩ := exists_first_cone hP ha hYh hB
  have hf : SecArc N (stripLabel N β a b) w 4 := secArc_stripLabel h ha hYh hB hdeg
    ⟨by linarith, le_rfl⟩ (by rw [lev_u4]; constructor <;> linarith)
    (by rw [show (4 : Fin 6) + 1 = 5 from rfl, lev_u5]; constructor <;> linarith)
  obtain ⟨s, -, -, hs1⟩ := exists_lv_of_mem h.1 (h.2.1 _) hf
  have hs1' : N.lv (stripLabel N β a b w) (s + 1) = stripLabel N β a b (w + ustep 5) := hs1
  have e1 := stripLabel_walk h ha hYh hB hw0 hdeg
  have e2 := cone_walk h (hconeM _ hw6) (hretM _ hw6) s ha hM
  rw [hs1'] at e2
  exact hretM _ hw6 (s + 1) a b ha hM (e2.symm.trans e1)

/-! ## The band in strip coordinates -/

/-- **Strip coordinates** in the sector `j`: `(x, y) ↦ x u_{j+1} + y u_{j+2}`. The period
`(a + b, −a)` goes to `secPt j a b` (`stripCoord_per`) and the level to its height `cH`
(`cH_stripCoord`). -/
def stripCoord (j : Fin 6) (P : ℤ × ℤ) : ℤ × ℤ := P.1 • ustep (j + 1) + P.2 • ustep (j + 1 + 1)

theorem stripCoord_add (j : Fin 6) (P Q : ℤ × ℤ) :
    stripCoord j (P + Q) = stripCoord j P + stripCoord j Q := by
  simp only [stripCoord, Prod.fst_add, Prod.snd_add, add_smul]; abel

theorem stripCoord_per (j : Fin 6) (a b : ℕ) :
    stripCoord j ((a : ℤ) + b, -(a : ℤ)) = secPt j a b := by
  have e : ustep (j + 1) = ustep j + ustep (j + 1 + 1) := (ustep_add_two j).symm
  simp only [stripCoord, secPt, add_smul, neg_smul]
  rw [e]
  simp only [smul_add]
  abel

theorem stripCoord_right (j : Fin 6) (x y : ℤ) :
    stripCoord j (x + 1, y) = stripCoord j (x, y) + ustep (j + 1) := by
  simp only [stripCoord, add_smul, one_smul]; abel

theorem stripCoord_up (j : Fin 6) (x y : ℤ) :
    stripCoord j (x, y + 1) = stripCoord j (x, y) + ustep (j + 1 + 1) := by
  simp only [stripCoord, add_smul, one_smul]; abel

theorem stripCoord_left_up (j : Fin 6) (x y : ℤ) :
    stripCoord j (x, y + 1) = stripCoord j (x + 1, y) + ustep (j + 1 + 1 + 1) := by
  have e : ustep (j + 1 + 1 + 1) = ustep (j + 1 + 1) - ustep (j + 1) := by
    rw [← ustep_add_two (j + 1)]; abel
  rw [e]
  simp only [stripCoord, add_smul, one_smul]
  abel

theorem cH_stripCoord (j : Fin 6) (a b : ℕ) (P : ℤ × ℤ) :
    cH (secPt j a b) (stripCoord j P) = lev a b P := by
  obtain ⟨x, y⟩ := P
  fin_cases j <;> simp [cH, stripCoord, secPt, ustep, lev] <;> ring

theorem bandY_latZ (c u : ℤ × ℤ) : bandY c (latZ u) = √3 * cH c u / (2 * ‖latZ c‖) := by
  have e : (latZ u).im * (latZ c).re - (latZ u).re * (latZ c).im = √3 * (cH c u : ℝ) / 2 := by
    rw [latZ_re, latZ_re, latZ_im, latZ_im]
    simp only [cH]
    push_cast
    ring
  rw [bandY, e, div_div]

theorem abs_bandY_stripCoord (j : Fin 6) (a b : ℕ) (P : ℤ × ℤ) :
    |bandY (secPt j a b) (latZ (stripCoord j P))| =
      √3 * |(lev a b P : ℝ)| / (2 * ‖latZ (secPt j a b)‖) := by
  rw [bandY_latZ, cH_stripCoord, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < √3),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ‖latZ (secPt j a b)‖)]

theorem abs_bandY_stripCoord_lt {j : Fin 6} (hn : 0 < ‖latZ (secPt j a b)‖) {P : ℤ × ℤ}
    (h1 : -Yh < lev a b P) (h2 : lev a b P < Yh) :
    |bandY (secPt j a b) (latZ (stripCoord j P))| < √3 * Yh / (2 * ‖latZ (secPt j a b)‖) := by
  rw [abs_bandY_stripCoord]
  refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ?_ (by positivity)) (by linarith)
  exact abs_lt.2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem abs_bandY_stripCoord_le {j : Fin 6} {P : ℤ × ℤ} (h1 : -Yh ≤ lev a b P)
    (h2 : lev a b P ≤ Yh) :
    |bandY (secPt j a b) (latZ (stripCoord j P))| ≤ √3 * Yh / (2 * ‖latZ (secPt j a b)‖) := by
  rw [abs_bandY_stripCoord]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (by positivity)
  exact abs_le.2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem lev_right (x y : ℤ) : lev a b (x + 1, y) = lev a b (x, y) + a := by
  simp only [lev]; ring

theorem lev_up (x y : ℤ) : lev a b (x, y + 1) = lev a b (x, y) + (a + b) := by
  simp only [lev]; ring

/-- A sector of a lattice chart on the band whose corners, in strip coordinates, lie at levels in
`(−Yh, Yh)` is labelled by a face of the net. -/
theorem secArc_band (hN : N.ClosedOriented) {j : Fin 6} (hn : 0 < ‖latZ (secPt j a b)‖)
    {ψ : ℤ × ℤ → Fin N.V}
    (hψ : IsLatChart N ψ (bandFaces (secPt j a b) (√3 * Yh / (2 * ‖latZ (secPt j a b)‖))))
    {k : Fin 6} {P Q S : ℤ × ℤ} (hQ : stripCoord j P + ustep k = stripCoord j Q)
    (hS : stripCoord j P + ustep (k + 1) = stripCoord j S) (hP' : -Yh < lev a b P ∧ lev a b P < Yh)
    (hQ' : -Yh < lev a b Q ∧ lev a b Q < Yh) (hS' : -Yh < lev a b S ∧ lev a b S < Yh) :
    SecArc N ψ (stripCoord j P) k := by
  refine secArc_of_mem hN hψ ⟨isLatFace_sector _ _, ?_⟩
  refine (forall_corner_sector (p := fun Z => |bandY (secPt j a b) (latZ Z)| <
    √3 * Yh / (2 * ‖latZ (secPt j a b)‖)) _ _).2 ⟨?_, ?_, ?_⟩
  · exact abs_bandY_stripCoord_lt hn hP'.1 hP'.2
  · rw [hQ]; exact abs_bandY_stripCoord_lt hn hQ'.1 hQ'.2
  · rw [hS]; exact abs_bandY_stripCoord_lt hn hS'.1 hS'.2

theorem upArc_band (hN : N.ClosedOriented) {j : Fin 6} (hn : 0 < ‖latZ (secPt j a b)‖)
    {ψ : ℤ × ℤ → Fin N.V}
    (hψ : IsLatChart N ψ (bandFaces (secPt j a b) (√3 * Yh / (2 * ‖latZ (secPt j a b)‖))))
    {x y : ℤ} (h1 : -Yh < lev a b (x, y)) (h2 : lev a b (x, y) + a + b < Yh) :
    UpArc N (fun P => ψ (stripCoord j P)) x y := by
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have hb0 : (0 : ℤ) ≤ b := by positivity
  have e1 := lev_right (a := a) (b := b) x y
  have e2 := lev_up (a := a) (b := b) x y
  have hS := secArc_band hN hn hψ (k := j + 1) (stripCoord_right j x y).symm
    (stripCoord_up j x y).symm ⟨h1, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
  show (ψ (stripCoord j (x + 1, y)), ψ (stripCoord j (x, y + 1))) ∈ N.linkArcs (ψ (stripCoord j (x, y)))
  rw [stripCoord_right j x y, stripCoord_up j x y]
  exact hS

theorem downArc_band (hN : N.ClosedOriented) {j : Fin 6} (hn : 0 < ‖latZ (secPt j a b)‖)
    {ψ : ℤ × ℤ → Fin N.V}
    (hψ : IsLatChart N ψ (bandFaces (secPt j a b) (√3 * Yh / (2 * ‖latZ (secPt j a b)‖))))
    {x y : ℤ} (h1 : -Yh < lev a b (x, y) + a) (h2 : lev a b (x, y) + 2 * a + b < Yh) :
    DownArc N (fun P => ψ (stripCoord j P)) x y := by
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have hb0 : (0 : ℤ) ≤ b := by positivity
  have e1 := lev_right (a := a) (b := b) x y
  have e2 := lev_up (a := a) (b := b) x y
  have e3 := lev_up (a := a) (b := b) (x + 1) y
  have hS := secArc_band hN hn hψ (k := j + 1 + 1) (stripCoord_up j (x + 1) y).symm
    (stripCoord_left_up j x y).symm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
  show (ψ (stripCoord j (x + 1, y + 1)), ψ (stripCoord j (x, y + 1))) ∈
    N.linkArcs (ψ (stripCoord j (x + 1, y)))
  rw [stripCoord_up j (x + 1) y, stripCoord_left_up j x y]
  exact hS

/-- **The base labels**: a lattice chart on the band about the period `secPt j a b`, read in strip
coordinates, satisfies `SweepBase`. -/
theorem base_band (hN : N.ClosedOriented) {j : Fin 6} (hn : 0 < ‖latZ (secPt j a b)‖)
    {ψ : ℤ × ℤ → Fin N.V} (hper : ∀ u, ψ (u + secPt j a b) = ψ u)
    (hψ : IsLatChart N ψ (bandFaces (secPt j a b) (√3 * Yh / (2 * ‖latZ (secPt j a b)‖))))
    (hdeg : ∀ u, |bandY (secPt j a b) (latZ u)| ≤ √3 * Yh / (2 * ‖latZ (secPt j a b)‖) →
      N.deg (ψ u) = 6) :
    SweepBase N (fun P => ψ (stripCoord j P)) a b Yh where
  per P := by
    show ψ (stripCoord j (P + ((a : ℤ) + b, -(a : ℤ)))) = ψ (stripCoord j P)
    rw [stripCoord_add, stripCoord_per]
    exact hper _
  up _ _ h1 h2 := upArc_band hN hn hψ h1 h2
  down _ _ h1 h2 := downArc_band hN hn hψ h1 h2
  deg _ h1 h2 := hdeg _ (abs_bandY_stripCoord_le h1 h2)

/-- **The margin**: the band's half-height `√3 (ab + 3a + 3b) / (2|t|)` is at most
`|t| / (2√3) + 3`. -/
theorem bandY_margin {n : ℝ} (hn : 0 < n) (hn2 : n ^ 2 = (a : ℝ) ^ 2 + a * b + b ^ 2) :
    √3 * ((a : ℝ) * b + 3 * a + 3 * b) / (2 * n) ≤ n / (2 * √3) + 3 := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  have k1 : √3 * ((a : ℝ) + b) ≤ 2 * n := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have e : (√3 * ((a : ℝ) + b)) ^ 2 = 3 * ((a : ℝ) + b) ^ 2 := by rw [mul_pow, hs]
    rw [e, mul_pow, hn2]
    nlinarith [sq_nonneg ((a : ℝ) - b)]
  have k2 : 3 * ((a : ℝ) * b) ≤ n ^ 2 := by rw [hn2]; nlinarith [sq_nonneg ((a : ℝ) - b)]
  have e : n / (2 * √3) = √3 * n / 6 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-2 * n) * hs
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left k2 hs0.le, k1]

/-- **No short closing vector at a degree-6 point**: under `hcone` at `R` about `x₀`, and `hcone`
and `hret` at `M` about every cone point, no `t` with `0 < |t| < M` and the band's margins in `R`
closes up the development about `x₀`. -/
theorem not_closing (hP : N.IsPrimeSixNet) {x₀ : Fin N.V} {k₀ : ℕ} (h6 : N.deg x₀ = 6) {R M : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hconeM : ∀ o : Fin N.V, N.deg o ≠ 6 → ∀ v : Fin N.V, v ≠ o →
      edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) < ENNReal.ofReal M → N.deg v = 6)
    (hretM : ∀ o : Fin N.V, N.deg o ≠ 6 → ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M →
      devQuad N o k a b ≠ o)
    {t : ℤ × ℤ} (ht : t ≠ 0) (htM : ‖latZ t‖ < M) (htR : ‖latZ t‖ + 1 ≤ R)
    (hmargin : (‖latZ t‖ / 2 + 1) ^ 2 + (‖latZ t‖ / (2 * √3) + 3) ^ 2 ≤ (R - 1) ^ 2) :
    ¬(devLabel N x₀ k₀ t = x₀ ∧ devLabel N x₀ k₀ (t + ustep 0) = N.lv x₀ k₀) := by
  intro hclose
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨j, a, b, ha, rfl⟩ := exists_secPt_pos ht
  have hn2 : ‖latZ (secPt j a b)‖ ^ 2 = (a : ℝ) ^ 2 + a * b + b ^ 2 := by
    rw [norm_latZ_secPt, norm_latPt_sq]; push_cast; ring
  have hn : 0 < ‖latZ (secPt j a b)‖ := by
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ b := by positivity
    nlinarith [norm_nonneg (latZ (secPt j a b))]
  have hY := bandY_margin hn hn2
  have hY0 : 0 ≤ √3 * ((a : ℝ) * b + 3 * a + 3 * b) / (2 * ‖latZ (secPt j a b)‖) := by
    positivity
  have hband : (‖latZ (secPt j a b)‖ / 2 + 1) ^ 2 +
      (√3 * (((a : ℤ) * b + 3 * a + 3 * b : ℤ) : ℝ) / (2 * ‖latZ (secPt j a b)‖)) ^ 2 ≤
      (R - 1) ^ 2 := by
    push_cast
    linarith [pow_le_pow_left₀ hY0 hY 2]
  have hψ := isLatChart_band (k₀ := k₀) h h6 hcone hn htR hclose hband
  exact sweep hP ha le_rfl
    (base_band h.1 hn (bandLabel_add hn) hψ fun u hu => deg_bandLabel h h6 hcone hn htR hband hu)
    hconeM hretM (by rw [← norm_latZ_secPt j a b]; exact htM)

/-- **The short-closing hypothesis** of the deck packet's disc bound (`hshort` at radius `r`,
with `hcone` at `3r + 5`) from `hcone` and `hret` at `M ≥ 2r + 2` about every cone point. -/
theorem no_short_closing (hP : N.IsPrimeSixNet) {x₀ : Fin N.V} {k₀ : ℕ} (h6 : N.deg x₀ = 6)
    {R M r : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hconeM : ∀ o : Fin N.V, N.deg o ≠ 6 → ∀ v : Fin N.V, v ≠ o →
      edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) < ENNReal.ofReal M → N.deg v = 6)
    (hretM : ∀ o : Fin N.V, N.deg o ≠ 6 → ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M →
      devQuad N o k a b ≠ o)
    (hr1 : 1 ≤ r) (hr : 3 * r + 5 ≤ R) (hrM : 2 * r + 2 ≤ M) :
    ∀ t : ℤ × ℤ, t ≠ 0 → ‖latZ t‖ < 2 * r + 2 →
      ¬(devLabel N x₀ k₀ t = x₀ ∧ devLabel N x₀ k₀ (t + ustep 0) = N.lv x₀ k₀) := by
  intro t ht htr
  have hn0 := norm_nonneg (latZ t)
  have hs1 : (1 : ℝ) ≤ √3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have e1 : ‖latZ t‖ / (2 * √3) ≤ ‖latZ t‖ / 2 :=
    div_le_div_of_nonneg_left hn0 (by norm_num) (by linarith)
  have hA : ‖latZ t‖ / 2 + 1 ≤ r + 2 := by linarith
  have hB : ‖latZ t‖ / (2 * √3) + 3 ≤ r + 4 := by linarith
  have hA0 : 0 ≤ ‖latZ t‖ / 2 + 1 := by positivity
  have hB0 : 0 ≤ ‖latZ t‖ / (2 * √3) + 3 := by positivity
  have hC := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 3 * r + 4) (by linarith : 3 * r + 4 ≤ R - 1) 2
  refine not_closing hP h6 hcone hconeM hretM ht (by linarith) (by linarith) ?_
  nlinarith [pow_le_pow_left₀ hA0 hA 2, pow_le_pow_left₀ hB0 hB 2]

end

end FixedSep.Sweep
