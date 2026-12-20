import IdealPrime.Develop

/-!
# No folds on a convex polyhedron (IdealPrime step 3b)

`hinge_le` needs, at each hinge `(a, b, c) | (b, a, d)`, either `0 < det4 a b c d` or the flat value
`-mink c d = det2 C D ^ 2`. Here it is derived from support: if every point of a set `S` containing
`a, b, c, d` is on the inner side of both faces and four points of `S` are independent, the fold
(`det4 a b c d = 0` at the other root of the Gram identity) cannot occur. At a fold `d = αa + βb + γc`
with `γ > 0`, so the two supports force `S` into the plane of `a, b, c`. G1 spec
`notes/g1-specs/2026-11-05-idealprime-arm.md`, item 4 and fixes 3.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests Matrix

/-- The Minkowski normal of `a, b, c`: `mink (normal a b c) v = det4 a b c v`. -/
noncomputable def normal (a b c : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![det4 a b c ![1, 0, 0, 0], det4 a b c ![0, 1, 0, 0], det4 a b c ![0, 0, 1, 0],
    -det4 a b c ![0, 0, 0, 1]]

theorem mink_normal (a b c v : Fin 4 → ℝ) : mink (normal a b c) v = det4 a b c v := by
  simp [normal, mink, det4_eq]; ring

/-- `⟨n, n⟩` is minus the Gram determinant of `a, b, c`. -/
theorem mink_normal_self (a b c : Fin 4 → ℝ) : mink (normal a b c) (normal a b c) =
    -(mink a a * (mink b b * mink c c - mink b c ^ 2) - mink a b * (mink a b * mink c c - mink b c * mink a c)
      + mink a c * (mink a b * mink b c - mink b b * mink a c)) := by
  simp [normal, mink, det4_eq]; ring

/-- The Gram identity at a hinge, with `u = ℓ_ab ℓ_cd`, `p = det2 C A det2 D B`, `r = det2 A D det2 B C`. -/
theorem gram_hinge {a b c d : Fin 4 → ℝ} {A B C D : Z2} (hF : FaceData a b c A B C)
    (hF' : FaceData b a d B A D) :
    det4 a b c d * det4 a b c d =
      -(((det2 A B : ℝ) ^ 2 * -mink c d - ((det2 C A : ℝ) * det2 D B + (det2 A D : ℝ) * det2 B C) ^ 2) *
        ((det2 A B : ℝ) ^ 2 * -mink c d - ((det2 C A : ℝ) * det2 D B - (det2 A D : ℝ) * det2 B C) ^ 2)) := by
  have hab : mink a b = -(det2 A B : ℝ) ^ 2 := by linarith [hF.lab]
  have hba : mink b a = -(det2 A B : ℝ) ^ 2 := by rw [mink_comm]; exact hab
  have hbc : mink b c = -(det2 B C : ℝ) ^ 2 := by linarith [hF.lbc]
  have hcb : mink c b = -(det2 B C : ℝ) ^ 2 := by rw [mink_comm]; exact hbc
  have hca : mink c a = -(det2 C A : ℝ) ^ 2 := by linarith [hF.lca]
  have hac : mink a c = -(det2 C A : ℝ) ^ 2 := by rw [mink_comm]; exact hca
  have had : mink a d = -(det2 A D : ℝ) ^ 2 := by linarith [hF'.lbc]
  have hda : mink d a = -(det2 A D : ℝ) ^ 2 := by rw [mink_comm]; exact had
  have hdb : mink d b = -(det2 D B : ℝ) ^ 2 := by linarith [hF'.lca]
  have hbd : mink b d = -(det2 D B : ℝ) ^ 2 := by rw [mink_comm]; exact hdb
  have hdc : mink d c = mink c d := mink_comm _ _
  rw [gram_det, hF.na, hF.nb, hF.nc, hF'.nc, hab, hba, hbc, hcb, hca, hac, had, hda, hdb, hbd, hdc,
    det4_gram_zero_diag]
  ring

/-- Four vectors orthogonal to a vector `n` with `⟨n, n⟩ ≠ 0` are dependent. -/
theorem det4_eq_zero_of_perp' {n u₁ u₂ u₃ u₄ : Fin 4 → ℝ} (hn : mink n n ≠ 0) (h₁ : mink n u₁ = 0)
    (h₂ : mink n u₂ = 0) (h₃ : mink n u₃ = 0) (h₄ : mink n u₄ = 0) : det4 u₁ u₂ u₃ u₄ = 0 := by
  have h := cramer u₁ u₂ u₃ u₄ n n
  rw [h₁, h₂, h₃, h₄] at h
  simp only [mul_zero, add_zero] at h
  exact (mul_eq_zero.1 h).resolve_right hn

/-- A vector with zero product against the four basis vectors is zero. -/
theorem eq_zero_of_mink {w : Fin 4 → ℝ} (h : ∀ p, mink p w = 0) : w = 0 := by
  have h0 := h ![1, 0, 0, 0]; have h1 := h ![0, 1, 0, 0]
  have h2 := h ![0, 0, 1, 0]; have h3 := h ![0, 0, 0, 1]
  simp [mink] at h0 h1 h2 h3
  funext i; fin_cases i <;> simp [h0, h1, h2, h3]

theorem det4_span (a b c v : Fin 4 → ℝ) (α β γ : ℝ) :
    det4 b a (α • a + β • b + γ • c) v = -γ * det4 a b c v := by
  simp only [det4_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- At a hinge with `det4 a b c d = 0`: the flat root, or `d = αa + βb + γc` with `γ > 0` (the fold). -/
theorem fold_or_flat {a b c d : Fin 4 → ℝ} {A B C D : Z2} (hF : FaceData a b c A B C)
    (hF' : FaceData b a d B A D) (hC : 0 < side A B C) (hD : side A B D < 0) (hzero : det4 a b c d = 0) :
    -mink c d = (det2 C D : ℝ) ^ 2 ∨ ∃ α β γ : ℝ, d = α • a + β • b + γ • c ∧ 0 < γ := by
  set X := -mink c d with hX
  set P : ℝ := (det2 C A : ℝ) * det2 D B with hP
  set R : ℝ := (det2 A D : ℝ) * det2 B C with hR
  set ℓ : ℝ := (det2 A B : ℝ) ^ 2 with hℓ
  have hG := gram_hinge hF hF'
  rw [hzero, mul_zero] at hG
  have hroot : (ℓ * X - (P + R) ^ 2) * (ℓ * X - (P - R) ^ 2) = 0 := by linarith
  have hpl : (det2 A B : ℝ) * det2 C D = P - R := by simp only [hP, hR, det2_cast]; ring
  have hℓ0 : 0 < ℓ := by
    have : (det2 A B : ℝ) ≠ 0 := by exact_mod_cast hF.hAB
    positivity
  have hsides : ((side A B C : ℤ) : ℝ) * (side A B D : ℝ) = ℓ * (P * R) := by
    simp only [side, Int.cast_mul, hℓ, hP, hR, det2_cast]; ring
  have hPR : P * R < 0 := by
    have : ((side A B C : ℤ) : ℝ) * (side A B D : ℝ) < 0 :=
      mul_neg_of_pos_of_neg (by exact_mod_cast hC) (by exact_mod_cast hD)
    by_contra h; push Not at h; nlinarith [mul_nonneg hℓ0.le h]
  rcases mul_eq_zero.1 hroot with hfold | hflat
  swap
  · left
    have : ℓ * X = ℓ * (det2 C D : ℝ) ^ 2 := by rw [hℓ, ← mul_pow, hpl]; linarith
    exact mul_left_cancel₀ hℓ0.ne' this
  right
  set n := normal a b c with hn
  have ℓac : 0 < (det2 C A : ℝ) ^ 2 := by
    have : (det2 C A : ℝ) ≠ 0 := by exact_mod_cast hF.hCA
    positivity
  have ℓbc : 0 < (det2 B C : ℝ) ^ 2 := by
    have : (det2 B C : ℝ) ≠ 0 := by exact_mod_cast hF.hBC
    positivity
  have hab : mink a b = -ℓ := by linarith [hF.lab]
  have hbc : mink b c = -(det2 B C : ℝ) ^ 2 := by linarith [hF.lbc]
  have hac : mink a c = -(det2 C A : ℝ) ^ 2 := by rw [mink_comm]; linarith [hF.lca]
  have hnn : mink n n = 2 * ℓ * (det2 C A : ℝ) ^ 2 * (det2 B C : ℝ) ^ 2 := by
    rw [hn, mink_normal_self, hF.na, hF.nb, hF.nc, hab, hbc, hac]; ring
  have hnn0 : mink n n ≠ 0 := by rw [hnn]; positivity
  have hN : det4 a b c n = mink n n := by rw [hn, mink_normal]
  set Nn := mink n n
  set α := det4 d b c n / Nn
  set β := det4 a d c n / Nn
  set γ := det4 a b d n / Nn
  have hd : d = α • a + β • b + γ • c := by
    have : d - (α • a + β • b + γ • c) = 0 := by
      apply eq_zero_of_mink
      intro p
      have hcr := cramer a b c n d p
      rw [hzero, zero_mul, add_zero, hN] at hcr
      simp only [mink, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcr ⊢
      simp only [α, β, γ]
      field_simp
      linear_combination hcr
    exact sub_eq_zero.1 this
  clear_value α β γ
  have hda : mink d a = -(det2 A D : ℝ) ^ 2 := by rw [mink_comm]; linarith [hF'.lbc]
  have hdb : mink d b = -(det2 D B : ℝ) ^ 2 := by linarith [hF'.lca]
  have hdc : mink d c = -X := by rw [hX, mink_comm, neg_neg]
  have lin : ∀ p, mink d p = α * mink a p + β * mink b p + γ * mink c p := fun p => by
    rw [hd]; simp only [mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e1 := lin a
  have e2 := lin b
  have e3 := lin c
  rw [hda, hF.na, mink_comm b a, hab, mink_comm c a, hac] at e1
  rw [hdb, hab, hF.nb, mink_comm c b, hbc] at e2
  rw [hdc, hac, hbc, hF.nc] at e3
  have hγ : 2 * γ * (det2 C A : ℝ) ^ 2 * (det2 B C : ℝ) ^ 2 = -2 * (P * R) := by
    have e4 : ℓ * X = (P + R) ^ 2 := by linarith
    have hP2 : P ^ 2 = (det2 C A : ℝ) ^ 2 * (det2 D B : ℝ) ^ 2 := by rw [hP]; ring
    have hR2 : R ^ 2 = (det2 A D : ℝ) ^ 2 * (det2 B C : ℝ) ^ 2 := by rw [hR]; ring
    have : ℓ * X = (det2 D B : ℝ) ^ 2 * (det2 C A : ℝ) ^ 2 + (det2 A D : ℝ) ^ 2 * (det2 B C : ℝ) ^ 2 -
        2 * γ * (det2 C A : ℝ) ^ 2 * (det2 B C : ℝ) ^ 2 := by
      linear_combination (det2 B C : ℝ) ^ 2 * e1 + (det2 C A : ℝ) ^ 2 * e2 - ℓ * e3
    linear_combination this - e4 - hP2 - hR2
  refine ⟨α, β, γ, hd, ?_⟩
  by_contra h; push Not at h
  have : 2 * γ * (det2 C A : ℝ) ^ 2 * (det2 B C : ℝ) ^ 2 ≤ 0 := by
    have := mul_nonneg (mul_nonneg ℓac.le ℓbc.le) (by linarith : 0 ≤ -γ); nlinarith
  linarith

/-- **No folds.** Support of a set `S ∋ a, b, c, d` by both faces of a hinge, with four independent points
in `S`, gives `hinge_le`'s hypothesis `hconv`. -/
theorem hconv_of_support {a b c d : Fin 4 → ℝ} {A B C D : Z2} (hF : FaceData a b c A B C)
    (hF' : FaceData b a d B A D) (hC : 0 < side A B C) (hD : side A B D < 0) (S : Set (Fin 4 → ℝ))
    (hdS : d ∈ S) (hsup : ∀ v ∈ S, 0 ≤ det4 a b c v ∧ 0 ≤ det4 b a d v)
    (hind : ∃ u₁ ∈ S, ∃ u₂ ∈ S, ∃ u₃ ∈ S, ∃ u₄ ∈ S, det4 u₁ u₂ u₃ u₄ ≠ 0) :
    0 < det4 a b c d ∨ -mink c d = (det2 C D : ℝ) ^ 2 := by
  rcases (hsup d hdS).1.lt_or_eq with hpos | hzero
  · exact Or.inl hpos
  right
  rcases fold_or_flat hF hF' hC hD hzero.symm with hflat | ⟨α, β, γ, hd, hγ0⟩
  · exact hflat
  -- the fold root: a contradiction
  exfalso
  set n := normal a b c with hn
  set ℓ : ℝ := (det2 A B : ℝ) ^ 2 with hℓ
  have hℓ0 : 0 < ℓ := by
    have : (det2 A B : ℝ) ≠ 0 := by exact_mod_cast hF.hAB
    positivity
  have ℓac : 0 < (det2 C A : ℝ) ^ 2 := by
    have : (det2 C A : ℝ) ≠ 0 := by exact_mod_cast hF.hCA
    positivity
  have ℓbc : 0 < (det2 B C : ℝ) ^ 2 := by
    have : (det2 B C : ℝ) ≠ 0 := by exact_mod_cast hF.hBC
    positivity
  have hab : mink a b = -ℓ := by linarith [hF.lab]
  have hbc : mink b c = -(det2 B C : ℝ) ^ 2 := by linarith [hF.lbc]
  have hac : mink a c = -(det2 C A : ℝ) ^ 2 := by rw [mink_comm]; linarith [hF.lca]
  have hnn : mink n n = 2 * ℓ * (det2 C A : ℝ) ^ 2 * (det2 B C : ℝ) ^ 2 := by
    rw [hn, mink_normal_self, hF.na, hF.nb, hF.nc, hab, hbc, hac]; ring
  have hnn0 : mink n n ≠ 0 := by rw [hnn]; positivity
  -- every point of `S` lies on the plane of `a, b, c`
  have hperp : ∀ v ∈ S, mink n v = 0 := by
    intro v hv
    have h1 := (hsup v hv).1
    have h2 := (hsup v hv).2
    have : det4 b a d v = -γ * det4 a b c v := by rw [hd, det4_span]
    rw [this] at h2
    have hz : det4 a b c v = 0 :=
      le_antisymm (by by_contra hc; push Not at hc; linarith [mul_pos hγ0 hc, neg_mul γ (det4 a b c v)]) h1
    rw [hn, mink_normal, hz]
  obtain ⟨u₁, h₁, u₂, h₂, u₃, h₃, u₄, h₄, hne⟩ := hind
  exact hne (det4_eq_zero_of_perp' hnn0 (hperp _ h₁) (hperp _ h₂) (hperp _ h₃) (hperp _ h₄))

end IdealPrime
