import FixedSep.CylStar

/-!
# Levels of a cylinder: embedding, counts by level, the level pattern, band connectivity

B3, Lemma T (ii): G1 spec `notes/g1-specs/2026-10-30-fixedsep-thincyl.md`; informal proof
`notes/b3-cylinder/lemma-T-ii.md` §5, §6.
-/

set_option autoImplicit false

namespace FixedSep.Topo

noncomputable section

open FixedSep Net Fin.NatCast Seam LatChart LatDev LatBand LongCyl Sweep

variable {N : Net}

/-! ## The level pattern and band connectivity (lattice only) -/

/-- (L2): the level steps read `a, M, b, -a, -M, -b` from `i - 1`, with `a, b ≥ 0`, `a + b = M`. -/
theorem delta_pattern {c : ℤ × ℤ} {i : Fin 6} (hi : cH c (ustep i) = cStep c) :
    0 ≤ cH c (ustep (i - 1)) ∧ 0 ≤ cH c (ustep (i + 1)) ∧
      cH c (ustep (i - 1)) + cH c (ustep (i + 1)) = cStep c ∧
      cH c (ustep (i + 2)) = -cH c (ustep (i - 1)) ∧ cH c (ustep (i + 3)) = -cStep c ∧
      cH c (ustep (i + 4)) = -cH c (ustep (i + 1)) := by
  have e1 : ustep (i - 1) + ustep (i + 1) = ustep i := by
    have := ustep_add_two (i - 1)
    rwa [sub_add_cancel] at this
  have e2 : ustep (i + 2) = -ustep (i - 1) := by
    fin_cases i <;> rfl
  have e4 : ustep (i + 4) = -ustep (i + 1) := by
    fin_cases i <;> rfl
  have hs := congrArg (cH c) e1
  rw [cH_add, hi] at hs
  have t1 := (abs_le.1 (abs_cH_ustep_le c (i - 1))).2
  have t2 := (abs_le.1 (abs_cH_ustep_le c (i + 1))).2
  refine ⟨by linarith, by linarith, hs, by rw [e2, cH_neg_right], ?_, by rw [e4, cH_neg_right]⟩
  rw [ustep_add_three, cH_neg_right, hi]

/-- Zigzag induction in a band of levels. -/
theorem band_induct {c : ℤ × ℤ} {lo hi : ℤ} (Q : ℤ × ℤ → Prop)
    (hstep : ∀ (P : ℤ × ℤ) (j : Fin 6), lo - cStep c ≤ cH c P → cH c P ≤ hi + cStep c →
      lo - cStep c ≤ cH c (P + ustep j) → cH c (P + ustep j) ≤ hi + cStep c → Q P → Q (P + ustep j))
    {R₀ R : ℤ × ℤ} (h0 : lo ≤ cH c R₀ ∧ cH c R₀ ≤ hi) (hR : lo ≤ cH c R ∧ cH c R ≤ hi)
    (hQ0 : Q R₀) : Q R := by
  obtain ⟨j, a, b, hab⟩ := exists_secPt (R - R₀)
  have hR' : R = R₀ + secPt j a b := by
    rw [← hab]
    abel
  rcases Nat.eq_zero_or_pos (a + b) with h00 | hpos
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    rw [hR', ha, hb, secPt_zero_zero, add_zero]
    exact hQ0
  have h1 : lo ≤ cH c (R₀ + secPt j a b) ∧ cH c (R₀ + secPt j a b) ≤ hi := by
    rw [← hR']
    exact hR
  have key : ∀ m, m ≤ a + b → Q (R₀ + zz j a b m) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [zz_zero, add_zero]
      exact hQ0
    | succ m ih =>
      intro hm
      have hq := ih (by omega)
      have b0 := cH_zz_mem hpos (by omega : m ≤ a + b) h0 h1
      have b1 := cH_zz_mem hpos hm h0 h1
      rcases zz_succ j a b m with e | e
      · rw [e, ← add_assoc] at b1 ⊢
        exact hstep _ _ b0.1 b0.2 b1.1 b1.2 hq
      · rw [e, ← add_assoc] at b1 ⊢
        exact hstep _ _ b0.1 b0.2 b1.1 b1.2 hq
  have := key (a + b) le_rfl
  rwa [zz_end, ← hR'] at this

/-- **Band connectivity.** A property that passes along unit steps inside a band of levels of width
at least `3 cStep c` holds on the whole band once it holds at one point. -/
theorem band_all {c : ℤ × ℤ} {lo hi : ℤ} (hw : 3 * cStep c ≤ hi - lo) (Q : ℤ × ℤ → Prop)
    (hstep : ∀ (P : ℤ × ℤ) (j : Fin 6), lo ≤ cH c P → cH c P ≤ hi → lo ≤ cH c (P + ustep j) →
      cH c (P + ustep j) ≤ hi → Q P → Q (P + ustep j))
    {R₀ R : ℤ × ℤ} (h0 : lo ≤ cH c R₀ ∧ cH c R₀ ≤ hi) (hR : lo ≤ cH c R ∧ cH c R ≤ hi)
    (hQ0 : Q R₀) : Q R := by
  obtain ⟨i, hi'⟩ := exists_ustep_cH_eq c
  have hA := cStep_nonneg c
  have hi3 : cH c (ustep (i + 3)) = -cStep c := by rw [ustep_add_three, cH_neg_right, hi']
  have core : ∀ S, lo ≤ cH c S → cH c S ≤ hi → ∃ S', lo + cStep c ≤ cH c S' ∧
      cH c S' ≤ hi - cStep c ∧ (Q S → Q S') ∧ (Q S' → Q S) := by
    intro S hS1 hS2
    by_cases hlow : cH c S < lo + cStep c
    · have e := cH_add c S (ustep i)
      have e' : S + ustep i + ustep (i + 3) = S := by rw [ustep_add_three, add_neg_cancel_right]
      have e'' := cH_add c (S + ustep i) (ustep (i + 3))
      refine ⟨S + ustep i, by linarith, by linarith, fun hQ => hstep _ _ hS1 hS2 (by linarith)
        (by linarith) hQ, fun hQ => ?_⟩
      have := hstep _ _ (by linarith) (by linarith) (by rw [e']; exact hS1) (by rw [e']; exact hS2) hQ
      rwa [e'] at this
    · by_cases hhigh : hi - cStep c < cH c S
      · have e := cH_add c S (ustep (i + 3))
        have e' : S + ustep (i + 3) + ustep i = S := by rw [ustep_add_three, neg_add_cancel_right]
        refine ⟨S + ustep (i + 3), by linarith, by linarith, fun hQ => hstep _ _ hS1 hS2 (by linarith)
          (by linarith) hQ, fun hQ => ?_⟩
        have := hstep _ _ (by linarith) (by linarith) (by rw [e']; exact hS1) (by rw [e']; exact hS2) hQ
        rwa [e'] at this
      · exact ⟨S, by linarith, by linarith, id, id⟩
  obtain ⟨S₀, a1, a2, f0, -⟩ := core R₀ h0.1 h0.2
  obtain ⟨S, b1, b2, -, g0⟩ := core R hR.1 hR.2
  refine g0 (band_induct (lo := lo + cStep c) (hi := hi - cStep c) Q
    (fun P j h1 h2 h3 h4 hq => hstep P j (by linarith) (by linarith) (by linarith) (by linarith) hq)
    ⟨a1, a2⟩ ⟨b1, b2⟩ (f0 hQ0))

/-- The Bot pattern: `D j` says the neighbour `ustep j` reaches the interior band. -/
def botD (i : Fin 6) (p q : Bool) (j : Fin 6) : Bool :=
  decide (j = i) || (decide (j = i - 1) && p) || (decide (j = i + 1) && q)

/-- The local count at a vertex of the bottom row: `2 f + 8 = k + 3 a`. -/
theorem bot_count : ∀ (i : Fin 6) (p q : Bool),
    2 * (Finset.univ.filter fun j : Fin 6 => ¬(botD i p q j = true ∨ botD i p q (j + 1) = true)).card + 8 =
      1 + p.toNat + q.toNat + 3 * (Finset.univ.filter fun j : Fin 6 =>
        ¬(botD i p q (j - 1) = true ∨ botD i p q j = true) ∨
          ¬(botD i p q j = true ∨ botD i p q (j + 1) = true)).card := by
  decide

/-! ## Levels of a cylinder -/

section Cyl

variable {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ}

/-- (E1) In the embedded part, `σ` determines the level and the translates. -/
theorem cyl_sub_eq (h : N.IsTriSurface) (hC : IsCyl N σ c L₀ L₁)
    (hH : c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 + 12 * cStep c ≤ L₁ - L₀) {R R' : ℤ × ℤ}
    (hR : cylIn c L₀ L₁ 2 R) (hR' : cylIn c L₀ L₁ 2 R') (e : σ R = σ R') :
    cH c R = cH c R' ∧ ∀ u, σ (R + u) = σ (R' + u) := by
  obtain ⟨n, hn⟩ := cyl_embedded h hC hH hR hR' e
  refine ⟨?_, fun u => ?_⟩
  · have := congrArg (cH c) hn
    rw [cH_sub, cH_zsmul, cH_self, mul_zero] at this
    linarith
  · rw [show R + u = (R' + u) + n • c by rw [← hn]; abel]
    exact hC.per_zsmul _ n

/-- The vertices `σ R` with `R` at a level in `[x, y]`. -/
def levSet (σ : ℤ × ℤ → Fin N.V) (c : ℤ × ℤ) (x y : ℤ) : Finset (Fin N.V) := by
  classical
  exact Finset.univ.filter fun v => ∃ R, x ≤ cH c R ∧ cH c R ≤ y ∧ σ R = v

theorem mem_lev {x y : ℤ} {v : Fin N.V} :
    v ∈ levSet σ c x y ↔ ∃ R, x ≤ cH c R ∧ cH c R ≤ y ∧ σ R = v := by
  unfold levSet
  simp

theorem mem_lev_self {x y : ℤ} {R : ℤ × ℤ} (h1 : x ≤ cH c R) (h2 : cH c R ≤ y) :
    σ R ∈ levSet σ c x y :=
  mem_lev.2 ⟨R, h1, h2, rfl⟩

theorem lev_neg (x y : ℤ) : levSet σ (-c) x y = levSet σ c (-y) (-x) := by
  ext v
  simp only [mem_lev, cH_neg_left]
  constructor <;> rintro ⟨R, h1, h2, e⟩ <;> exact ⟨R, by linarith, by linarith, e⟩

/-- In the embedded range, `σ Q ∈ levSet x y` iff `Q`'s level is in `[x, y]`. -/
theorem mem_lev_iff (h : N.IsTriSurface) (hC : IsCyl N σ c L₀ L₁)
    (hH : c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 + 12 * cStep c ≤ L₁ - L₀) {x y : ℤ}
    (hx : L₀ + 2 * cStep c ≤ x) (hy : y ≤ L₁ - 2 * cStep c) {Q : ℤ × ℤ} (hQ : cylIn c L₀ L₁ 2 Q) :
    σ Q ∈ levSet σ c x y ↔ x ≤ cH c Q ∧ cH c Q ≤ y := by
  constructor
  · intro hv
    obtain ⟨R, h1, h2, e⟩ := mem_lev.1 hv
    have hR : cylIn c L₀ L₁ 2 R := ⟨by linarith, by linarith⟩
    rw [← (cyl_sub_eq h hC hH hR hQ e).1]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact mem_lev_self h1 h2

/-- (E3) Translation keeps the number of vertices in a range of levels. -/
theorem card_lev_shift (h : N.IsTriSurface) (hC : IsCyl N σ c L₀ L₁)
    (hH : c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 + 12 * cStep c ≤ L₁ - L₀) (u : ℤ × ℤ) {x y : ℤ}
    (hx : L₀ + 2 * cStep c ≤ x) (hy : y ≤ L₁ - 2 * cStep c) (hx' : L₀ + 2 * cStep c ≤ x + cH c u)
    (hy' : y + cH c u ≤ L₁ - 2 * cStep c) :
    (levSet σ c x y).card = (levSet σ c (x + cH c u) (y + cH c u)).card := by
  classical
  let rep : Fin N.V → ℤ × ℤ := fun v =>
    if hv : ∃ R, cylIn c L₀ L₁ 2 R ∧ σ R = v then hv.choose else 0
  have hrep : ∀ R, cylIn c L₀ L₁ 2 R → ∀ w, σ (rep (σ R) + w) = σ (R + w) := by
    intro R hR w
    have hv : ∃ R', cylIn c L₀ L₁ 2 R' ∧ σ R' = σ R := ⟨R, hR, rfl⟩
    simp only [rep, dif_pos hv]
    exact (cyl_sub_eq h hC hH hv.choose_spec.1 hR hv.choose_spec.2).2 w
  have hneg := cH_neg_right c u
  refine Finset.card_nbij' (fun v => σ (rep v + u)) (fun v => σ (rep v + -u)) ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨R, h1, h2, rfl⟩ := mem_lev.1 hv
    dsimp only
    rw [hrep R ⟨by linarith, by linarith⟩]
    exact mem_lev_self (by rw [cH_add]; linarith) (by rw [cH_add]; linarith)
  · intro v hv
    obtain ⟨R, h1, h2, rfl⟩ := mem_lev.1 hv
    dsimp only
    rw [hrep R ⟨by linarith, by linarith⟩]
    exact mem_lev_self (by rw [cH_add]; linarith) (by rw [cH_add]; linarith)
  · intro v hv
    obtain ⟨R, h1, h2, rfl⟩ := mem_lev.1 hv
    dsimp only
    rw [hrep R ⟨by linarith, by linarith⟩,
      hrep (R + u) ⟨by rw [cH_add]; linarith, by rw [cH_add]; linarith⟩, add_neg_cancel_right]
  · intro v hv
    obtain ⟨R, h1, h2, rfl⟩ := mem_lev.1 hv
    dsimp only
    rw [hrep R ⟨by linarith, by linarith⟩,
      hrep (R + -u) ⟨by rw [cH_add]; linarith, by rw [cH_add]; linarith⟩, neg_add_cancel_right]

/-- (E4) Splitting a range of levels. -/
theorem card_lev_split (h : N.IsTriSurface) (hC : IsCyl N σ c L₀ L₁)
    (hH : c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 + 12 * cStep c ≤ L₁ - L₀) {x y z : ℤ}
    (hx : L₀ + 2 * cStep c ≤ x) (hz : z ≤ L₁ - 2 * cStep c) (hxy : x ≤ y + 1) (hyz : y ≤ z) :
    (levSet σ c x z).card = (levSet σ c x y).card + (levSet σ c (y + 1) z).card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext v
    simp only [Finset.mem_union, mem_lev]
    constructor
    · rintro ⟨R, h1, h2, rfl⟩
      by_cases hR : cH c R ≤ y
      · exact Or.inl ⟨R, h1, hR, rfl⟩
      · exact Or.inr ⟨R, by omega, h2, rfl⟩
    · rintro (⟨R, h1, h2, rfl⟩ | ⟨R, h1, h2, rfl⟩)
      · exact ⟨R, h1, by linarith, rfl⟩
      · exact ⟨R, by linarith, h2, rfl⟩
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨R, h1, h2, rfl⟩ := mem_lev.1 hv
    obtain ⟨R', h1', h2', e⟩ := mem_lev.1 hv'
    have := (cyl_sub_eq h hC hH ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ e.symm).1
    linarith

end Cyl

end

end FixedSep.Topo
