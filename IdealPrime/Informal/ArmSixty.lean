import IdealPrime.Placed
import IdealPrime.Doubled
import IdealPrime.Localize
import IdealPrime.Informal.Perimeter

/-!
# §3 of the informal proof: arm comparison and sixty degrees

Text: `neoconvex/top-level/ideal-prime-informal-proof-2026-11-05/review/corrected.md`, §3. G1 spec
`notes/g1-specs/2026-11-06-informal-design.md` (§6 R1), verdict APPROVE WITH FIXES.

**The mirror (Lemma 3.1, one hinge).** For the hinge `ab` between the faces `(a, b, c)` and `(b, a, d)`, let `N`, `N'`
be their normals (`normal`, with `⟨N, v⟩ = det4 a b c v`), `ν = N/√⟨N,N⟩`, `ν' = N'/√⟨N',N'⟩` the unit normals
pointing into `P`, and `n = ν + ν'`. The text's mirror plane `Π`, through the hinge and perpendicular to the bisector of
the wedge, is `n^⊥`, and the reflection in it is `mirror n v = v - (2⟨v,n⟩/⟨n,n⟩) n`. It fixes `a, b` and exchanges
`ν^⊥` and `ν'^⊥`, the planes of the two faces. A vertex `q` of `P` lies in the wedge, `⟨q, n⟩ ≥ 0`; the far development
`u'` lies beyond the hinge, `⟨u', n⟩ ≥ 0`; and `-⟨mirror u', q⟩ = -⟨u', q⟩ + 2⟨u',n⟩⟨q,n⟩/⟨n,n⟩` is the text's "no
closer".
-/

namespace IdealPrime.Informal

open FixedSep FixedSep.Nondeg FixedSep.Tests Matrix

/-- The mirror in the hyperplane Minkowski-orthogonal to `n`. -/
noncomputable def mirror (n v : Fin 4 → ℝ) : Fin 4 → ℝ := v - (2 * mink v n / mink n n) • n

theorem mink_mirror (n v w : Fin 4 → ℝ) :
    mink (mirror n v) w = mink v w - 2 * mink v n * mink w n / mink n n := by
  simp only [mirror, mink, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem mink_mirror_symm (n v w : Fin 4 → ℝ) : mink (mirror n v) w = mink v (mirror n w) := by
  rw [mink_mirror, mink_comm v (mirror n w), mink_mirror, mink_comm w v]; ring

theorem mink_mirror_mirror {n : Fin 4 → ℝ} (hn : mink n n ≠ 0) (v w : Fin 4 → ℝ) :
    mink (mirror n v) (mirror n w) = mink v w := by
  have h1 : mink (mirror n w) n = -mink w n := by rw [mink_mirror]; field_simp; ring
  rw [mink_mirror, mink_comm v (mirror n w), mink_mirror, h1, mink_comm w v]; ring

theorem mirror_fix {n v : Fin 4 → ℝ} (h : mink v n = 0) : mirror n v = v := by
  simp [mirror, h]

/-- In a plane spanned by null `a, b, c`, a null vector is fixed by its products with `a`, `b` and the sign of its
`c`-coefficient. -/
theorem plane_unique {a b c : Fin 4 → ℝ} (na : mink a a = 0) (nb : mink b b = 0) (nc : mink c c = 0)
    (hab : mink a b ≠ 0) (hac : mink a c ≠ 0) (hbc : mink b c ≠ 0) {α β γ α' β' γ' : ℝ}
    (h0 : mink (α • a + β • b + γ • c) (α • a + β • b + γ • c) = 0)
    (h0' : mink (α' • a + β' • b + γ' • c) (α' • a + β' • b + γ' • c) = 0)
    (ha : mink (α • a + β • b + γ • c) a = mink (α' • a + β' • b + γ' • c) a)
    (hb : mink (α • a + β • b + γ • c) b = mink (α' • a + β' • b + γ' • c) b) (hs : 0 ≤ γ * γ') :
    α • a + β • b + γ • c = α' • a + β' • b + γ' • c := by
  have e : ∀ x y z : ℝ, mink (x • a + y • b + z • c) (x • a + y • b + z • c) =
      2 * x * y * mink a b + 2 * x * z * mink a c + 2 * y * z * mink b c := fun x y z => by
    simp only [mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at na nb nc ⊢
    linear_combination x ^ 2 * na + y ^ 2 * nb + z ^ 2 * nc
  have ea : ∀ x y z : ℝ, mink (x • a + y • b + z • c) a = y * mink a b + z * mink a c := fun x y z => by
    simp only [mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at na ⊢; linear_combination x * na
  have eb : ∀ x y z : ℝ, mink (x • a + y • b + z • c) b = x * mink a b + z * mink b c := fun x y z => by
    simp only [mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at nb ⊢; linear_combination y * nb
  rw [e] at h0 h0'
  rw [ea, ea] at ha
  rw [eb, eb] at hb
  -- `⟨u,a⟩⟨u,b⟩ − γ² ⟨a,c⟩⟨b,c⟩ = ⟨a,b⟩ ⟨u,u⟩ / 2`
  have k : ∀ x y z : ℝ, (y * mink a b + z * mink a c) * (x * mink a b + z * mink b c) - z ^ 2 * mink a c * mink b c
      = mink a b * ((2 * x * y * mink a b + 2 * x * z * mink a c + 2 * y * z * mink b c) / 2) := fun x y z => by
    ring
  have hg2 : γ ^ 2 = γ' ^ 2 := by
    have k1 := k α β γ; have k2 := k α' β' γ'
    rw [h0] at k1; rw [h0'] at k2
    have : γ ^ 2 * (mink a c * mink b c) = γ' ^ 2 * (mink a c * mink b c) := by
      rw [ha, hb] at k1; nlinarith
    exact mul_right_cancel₀ (mul_ne_zero hac hbc) this
  have hg : γ = γ' := by
    have hm : (γ - γ') * (γ + γ') = 0 := by linear_combination hg2
    rcases mul_eq_zero.mp hm with h | h
    · linarith
    · have h2 : γ' = -γ := by linarith
      rw [h2] at hs
      have hz : γ = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by nlinarith) (sq_nonneg γ))
      linarith
  subst hg
  have hβ : β = β' := mul_right_cancel₀ hab (by linarith)
  have hα : α = α' := mul_right_cancel₀ hab (by linarith)
  rw [hα, hβ]

theorem mirror_self {n : Fin 4 → ℝ} (hn : mink n n ≠ 0) (v : Fin 4 → ℝ) : mink (mirror n v) n = -mink v n := by
  rw [mink_mirror]; field_simp; ring

theorem dev_null {a b c : Fin 4 → ℝ} {A B C : Z2} (hF : FaceData a b c A B C) (Y : Z2) :
    mink (dev a b c A B C Y) (dev a b c A B C Y) = 0 := by
  have h := dev_interp hF.hAB hF.hBC hF.hCA Y (q := dev a b c A B C Y) (Q := Y)
    (by rw [mink_comm]; exact hF.mink_dev_a Y) (by rw [mink_comm]; exact hF.mink_dev_b Y)
    (by rw [mink_comm]; exact hF.mink_dev_c Y)
  rw [det2_self] at h; simp at h; linarith

theorem normal_sq_pos {a b c d : Fin 4 → ℝ} {A B C : Z2} (hF : FaceData a b c A B C) (hd : det4 a b c d ≠ 0) :
    0 < mink (normal a b c) (normal a b c) := by
  have hN : normal a b c ≠ 0 := by
    intro h0; apply hd; rw [← mink_normal, h0]; simp [mink]
  have hpa : mink (normal a b c) a = 0 := by rw [mink_normal]; simp [det4_eq]; ring
  have hpb : mink (normal a b c) b = 0 := by rw [mink_normal]; simp [det4_eq]; ring
  have hpc : mink (normal a b c) c = 0 := by rw [mink_normal]; simp [det4_eq]; ring
  have hsq := det4_normal_sq hF hpa hpb hpc
  have hne := det4_normal_ne hF hN hpa hpb hpc
  rw [← mink_normal] at hsq hne
  have hk : 0 < 2 * (det2 A B : ℝ) ^ 2 * (det2 B C : ℝ) ^ 2 * (det2 C A : ℝ) ^ 2 := by
    have h1 : (det2 A B : ℝ) ≠ 0 := by exact_mod_cast hF.hAB
    have h2 : (det2 B C : ℝ) ≠ 0 := by exact_mod_cast hF.hBC
    have h3 : (det2 C A : ℝ) ≠ 0 := by exact_mod_cast hF.hCA
    positivity
  have := mul_right_cancel₀ hne (hsq.trans (by ring) : _ = (2 * (det2 A B : ℝ) ^ 2 * (det2 B C : ℝ) ^ 2 *
    (det2 C A : ℝ) ^ 2) * mink (normal a b c) (normal a b c))
  linarith

/-- **Text §3, proof of Lemma 3.1, one hinge.** "Reflection in `Π` carries the half-plane `F_j` to the extension of
`F_{j-1}` beyond the hinge ... A horoball centred on one side of a mirror is no closer to the mirror image of a horoball
on that same side than to the horoball itself." Across the hinge `ab` from `(a, b, c)` to `(b, a, d)`, the Farey
point `Y` developed into the far face (`u'`, the text's `A_j`) is no closer to `q` than its development into the near
face (`u = mirror u'`, the text's `A_{j-1}`). Same statement as `hinge_le`; proved by the mirror (departure 7). -/
theorem hinge_mirror {a b c d q : Fin 4 → ℝ} {A B C D Y : Z2} (hF : FaceData a b c A B C)
    (hF' : FaceData b a d B A D) (hC : 0 < side A B C) (hD : side A B D < 0)
    (hconv : 0 < det4 a b c d ∨ -mink c d = (det2 C D : ℝ) ^ 2) (hY : side A B Y ≤ 0)
    (hq : 0 ≤ det4 a b c q) (hq' : 0 ≤ det4 b a d q) :
    -mink (dev b a d B A D Y) q ≤ -mink (dev a b c A B C Y) q := by
  rcases hconv with hbent | hflat
  swap
  · rw [dev_flat hF hF' hflat Y]
  have hperm : det4 b a d c = det4 a b c d := by simp only [det4_eq]; ring
  set N := normal a b c
  set N' := normal b a d
  have hNN := normal_sq_pos hF hbent.ne'
  have hNN' := normal_sq_pos hF' (d := c) (by rw [hperm]; exact hbent.ne')
  set s := Real.sqrt (mink N N)
  set s' := Real.sqrt (mink N' N')
  have hs : 0 < s := Real.sqrt_pos.2 hNN
  have hs' : 0 < s' := Real.sqrt_pos.2 hNN'
  have hss : s * s = mink N N := Real.mul_self_sqrt hNN.le
  have hss' : s' * s' = mink N' N' := Real.mul_self_sqrt hNN'.le
  set ν := s⁻¹ • N
  set ν' := s'⁻¹ • N'
  set n := ν + ν'
  have pν : ∀ v, mink ν v = det4 a b c v / s := fun v => by
    simp only [ν, mink_smul_l, mink_normal, N]; field_simp
  have pν' : ∀ v, mink ν' v = det4 b a d v / s' := fun v => by
    simp only [ν', mink_smul_l, mink_normal, N']; field_simp
  have pn : ∀ v, mink v n = det4 a b c v / s + det4 b a d v / s' := fun v => by
    rw [mink_comm, show n = ν + ν' from rfl, mink_add_l, pν, pν']
  have hna : mink a n = 0 := by rw [pn]; simp only [det4_eq]; ring
  have hnb : mink b n = 0 := by rw [pn]; simp only [det4_eq]; ring
  have hcn : 0 < mink c n := by
    rw [pn, hperm, show det4 a b c c = 0 by simp only [det4_eq]; ring]; simp; positivity
  -- `n` is spacelike
  have hab : mink a b ≠ 0 := by
    have : (det2 A B : ℝ) ≠ 0 := by exact_mod_cast hF.hAB
    have := pow_pos (abs_pos.2 this) 2; rw [sq_abs] at this; linarith [hF.lab]
  have hnn : 0 < mink n n := by
    refine spacelike (ℓ := a) (m := (-(mink a b)⁻¹) • b) hF.na ?_ (by rw [mink_comm]; exact hna)
      ?_ ?_
    · rw [mink_smul_right]; field_simp
    · rw [mink_smul_right, mink_comm n b, hnb, mul_zero]
    · intro h0; rw [h0] at hcn; simp [mink] at hcn
  have hnn0 := hnn.ne'
  -- the two developments
  set u := dev a b c A B C Y
  set u' := dev b a d B A D Y
  have hu'ν' : mink u' N' = 0 := by
    rw [mink_comm, mink_normal]; simp only [u', dev, det4_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hu'n : 0 ≤ mink u' n := by
    rw [pn]
    have h1 : det4 b a d u' = 0 := by rw [← mink_normal, mink_comm]; exact hu'ν'
    have h2 : det4 a b c u' = coef D B A Y * det4 a b c d := by
      simp only [u', dev, det4_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h3 : 0 ≤ coef D B A Y := by
      rw [coef_third (by rw [side_swap]; linarith)]
      have e1 : (side B A Y : ℝ) = -side A B Y := by rw [side_swap]; push_cast; ring
      have e2 : (side B A D : ℝ) = -side A B D := by rw [side_swap]; push_cast; ring
      rw [e1, e2]
      have : (side A B Y : ℝ) ≤ 0 := by exact_mod_cast hY
      have : (side A B D : ℝ) < 0 := by exact_mod_cast hD
      exact div_nonneg (by linarith) (by linarith)
    rw [h1, h2]; simp; positivity
  -- the mirror image of `u'` lies in the plane of `(a, b, c)`
  have hνν : mink ν ν = 1 := by
    simp only [ν, mink_smul_l, mink_smul_right]; rw [← hss]; field_simp
  have hν'ν' : mink ν' ν' = 1 := by
    simp only [ν', mink_smul_l, mink_smul_right]; rw [← hss']; field_simp
  set t := mink ν ν'
  have hnn2 : mink n n = 2 + 2 * t := by
    simp only [n, mink_add_l, mink_comm _ (ν + ν'), hνν, hν'ν', t, mink_comm ν' ν]; ring
  have hNn : mink N n = s * (1 + t) := by
    have : N = s • ν := by simp only [ν, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [this, mink_smul_l, show n = ν + ν' from rfl, mink_comm ν (ν + ν'), mink_add_l, hνν,
      mink_comm ν' ν]
  have hu'n' : mink u' n = mink u' N / s := by
    have h1 : det4 b a d u' = 0 := by rw [← mink_normal, mink_comm]; exact hu'ν'
    have h2 : det4 a b c u' = mink u' N := by rw [← mink_normal, mink_comm]
    rw [pn, h1, h2]; simp
  have hmN : mink N (mirror n u') = 0 := by
    rw [mink_comm, mink_mirror, hu'n', mink_comm N n, mink_comm n N, hNn, hnn2]
    have : (1 + t) ≠ 0 := by intro h0; rw [hnn2] at hnn; linarith
    field_simp; ring
  have hN0 : N ≠ 0 := by
    intro h0; have h1 := hNN; change 0 < mink N N at h1; rw [h0] at h1; simp [mink] at h1
  have hpa : mink N a = 0 := by rw [mink_normal]; simp only [det4_eq]; ring
  have hpb : mink N b = 0 := by rw [mink_normal]; simp only [det4_eq]; ring
  have hpc : mink N c = 0 := by rw [mink_normal]; simp only [det4_eq]; ring
  obtain ⟨α, β, hrep⟩ := span_of_perp hF hN0 hpa hpb hpc hmN
  set γ' := det4 a b (mirror n u') N / det4 a b c N
  have hγ' : γ' ≤ 0 := by
    have e : mink (mirror n u') n = γ' * mink c n := by
      rw [hrep]; simp only [mink_add_l, mink_smul_l, hna, hnb]; ring
    rw [mirror_self hnn0] at e
    by_contra h; push Not at h
    have := mul_pos h hcn; linarith
  have hγ : coef C A B Y ≤ 0 := by
    rw [coef_third hC.ne']
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hY) (by exact_mod_cast hC.le)
  have hac : mink a c ≠ 0 := by
    have : (det2 C A : ℝ) ≠ 0 := by exact_mod_cast hF.hCA
    have := pow_pos (abs_pos.2 this) 2; rw [sq_abs] at this; rw [mink_comm]; linarith [hF.lca]
  have hbc : mink b c ≠ 0 := by
    have : (det2 B C : ℝ) ≠ 0 := by exact_mod_cast hF.hBC
    have := pow_pos (abs_pos.2 this) 2; rw [sq_abs] at this; linarith [hF.lbc]
  have hfix : ∀ v, mink v n = 0 → ∀ w, mink (mirror n w) v = mink w v := fun v hv w => by
    rw [mink_mirror, hv]; simp
  have heq : mirror n u' = u := by
    have hu : u = coef A B C Y • a + coef B C A Y • b + coef C A B Y • c := rfl
    rw [hrep, hu]
    refine plane_unique hF.na hF.nb hF.nc hab hac hbc ?_ ?_ ?_ ?_ (mul_nonneg_of_nonpos_of_nonpos hγ' hγ)
    · rw [← hrep, mink_mirror_mirror hnn0, dev_null hF' Y]
    · rw [← hu, dev_null hF Y]
    · rw [← hrep, ← hu, hfix a hna]
      have h1 := hF'.mink_dev_b Y; have h2 := hF.mink_dev_a Y; linarith
    · rw [← hrep, ← hu, hfix b hnb]
      have h1 := hF'.mink_dev_a Y; have h2 := hF.mink_dev_b Y; linarith
  rw [← heq, mink_mirror]
  have hqn : 0 ≤ mink q n := by rw [pn]; positivity
  have : 0 ≤ 2 * mink u' n * mink q n / mink n n := by positivity
  linarith


/-! ## Lemma 3.1 for the placed faces of `R` -/

section Lemma31

variable {N : Net} {R : RivinWitness N}

/-- The text's one-hinge step for neighbouring placed faces `F`, `F'` of `R` (the library's `TFace.hinge`, with
`hinge_mirror` for `hinge_le`): developing the Farey point `Y` into the far face is no closer to any vertex. -/
theorem hinge_face (hP : PolyhedronFaces R.T R.vec) (F F' : TFace R) (h1 : F'.labs.1 = F.labs.2.1)
    (h2 : F'.labs.2.1 = F.labs.1) (hB : PEq F'.pts.1 F.pts.2.1) (hA : PEq F'.pts.2.1 F.pts.1) {Y : Z2}
    (hY : side F.pts.1 F.pts.2.1 Y ≤ 0) (q : Fin N.V) :
    -mink (F'.dev Y) (R.vec q) ≤ -mink (F.dev Y) (R.vec q) := by
  have hv : F'.vecs = (F.vecs.2.1, F.vecs.1, F'.vecs.2.2) := by simp only [TFace.vecs, h1, h2]
  have hF := F.faceData
  have hF' : FaceData F.vecs.2.1 F.vecs.1 F'.vecs.2.2 F.pts.2.1 F.pts.1 F'.pts.2.2 := by
    have := F'.faceData; rw [hv] at this; exact this.peq hB.symm hA.symm (PEq.refl _)
  have hC := F.side_pos
  have hD : side F.pts.1 F.pts.2.1 F'.pts.2.2 < 0 := by
    have := F'.side_pos
    rw [side_peq hB hA (PEq.refl _), side_swap] at this
    linarith
  have hsupF' : ∀ x, 0 ≤ det4 F.vecs.2.1 F.vecs.1 F'.vecs.2.2 (R.vec x) := fun x => by
    have := F'.support hP x; rwa [hv] at this
  have hconv := hconv_of_support hF hF' hC hD (Set.range R.vec) ⟨_, rfl⟩
    (fun v hv => by obtain ⟨x, rfl⟩ := hv; exact ⟨F.support hP x, hsupF' x⟩)
    (by
      obtain ⟨t, ht, x, hx⟩ := hP.2
      exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, hx.ne'⟩)
  have := hinge_mirror hF hF' hC hD hconv hY (F.support hP q) (hsupF' q)
  have hdev : F'.dev Y = IdealPrime.dev F.vecs.2.1 F.vecs.1 F'.vecs.2.2 F.pts.2.1 F.pts.1 F'.pts.2.2 Y := by
    unfold TFace.dev; rw [hv]; exact dev_peq _ _ _ hB hA (PEq.refl _) (PEq.refl _)
  rw [hdev]; exact this

/-- **Lemma 3.1 (arm comparison)**, in the form the arm walk uses: "For every vertex `p ≠ W` of `P`,
`L(A_0, p) ≥ L(W, p)`", one hinge at a time (`hinge_face`, by the mirror). The library's walk (`arm_at`) chains the
steps along the net edge, and (1.1) in the chart gives (3.1). -/
theorem lemma_3_1 (hP : PolyhedronFaces R.T R.vec) : HingeCmp R :=
  fun F F' h1 h2 hB hA _ hY q => hinge_face hP F F' h1 h2 hB hA hY q

end Lemma31

end IdealPrime.Informal

/-! ## Lemma 3.2's sweeps, from the cap fact

The library's `sweep_third`, `sweep_two`, `all_far`, `one_near` (Localize.lean) rest on `half_turn`, a triangle inequality
through the antipodal boundary point. Here they rest on the text's cap fact `cap_fact` (Perimeter.lean): perimeter
monotonicity for nested convex curves, with its rigidity. The strictness removes the library's equality case in
`sweep_two`. -/

namespace IdealPrime.ConvexAround

open Finset
open scoped Real

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

theorem arcLen_nonneg {a c : ℕ} (h : a ≤ c) : 0 ≤ arcLen b a c :=
  (norm_nonneg _).trans (norm_sub_le_arcLen b h)

theorem arcLen_le_arcLen {a m c : ℕ} (h1 : a ≤ m) (h2 : m ≤ c) : arcLen b a m ≤ arcLen b a c := by
  rw [← arcLen_split b h1 h2]; linarith [hb.arcLen_nonneg h2]

/-- The perimeter exceeds twice any vertex radius: the cap fact for the arc from `b k` to `b (k+M-1)`, which
subtends more than `π`, plus the chord back to `b k`. -/
theorem two_norm_lt_perim (k : ℕ) : 2 * ‖b k‖ < arcLen b k (k + M) := by
  have hM := hb.pos
  have hs := hb.ang_succ_lt (k + M - 1)
  rw [show k + M - 1 + 1 = k + M by omega, hb.ang_add_period] at hs
  have h1 := hb.cap_fact (i := k) (j := k + M - 1) (by omega) (by omega) (by linarith)
  have h2 := norm_sub_le_arcLen b (show k + M - 1 ≤ k + M by omega)
  rw [hb.periodic] at h2
  have h3 := norm_sub_norm_le (b k) (b (k + M - 1))
  rw [← arcLen_split b (show k ≤ k + M - 1 by omega) (show k + M - 1 ≤ k + M by omega)]
  linarith

/-- An arc from a vertex at radius `≥ 1` that subtends at least `π` at the inner point is longer than `2`. -/
theorem two_lt_of_half {k k' : ℕ} (hkk : k ≤ k') (hr : 1 ≤ ‖b k‖) (hs : 1 ≤ ‖b k'‖)
    (hπ : ang b k + π ≤ ang b k') : 2 < arcLen b k k' := by
  rcases Nat.lt_or_ge k' (k + M) with h | h
  · have := hb.cap_fact hkk h hπ; linarith
  · have := hb.two_norm_lt_perim k
    have := hb.arcLen_le_arcLen (show k ≤ k + M by omega) h
    linarith

/-- **§3, Lemma 3.2, one unit arc** (the library's `sweep_third`, here from the cap fact). A unit arc between vertices
at radius `≥ 1` subtends at most `π/3`, and exactly `π/3` only at radius `1`. -/
theorem sweep_third_cap {k k' : ℕ} (hkk : k ≤ k') (h1 : arcLen b k k' ≤ 1) (hr : 1 ≤ ‖b k‖) (hs : 1 ≤ ‖b k'‖) :
    ang b k' - ang b k ≤ π / 3 ∧ (ang b k' - ang b k = π / 3 → ‖b k‖ = 1) := by
  have hpi := Real.pi_pos
  have hθ0 : 0 ≤ ang b k' - ang b k := sub_nonneg.2 (hb.ang_mono hkk)
  have hlt : ang b k' - ang b k < π := by
    by_contra hc; push Not at hc
    have := hb.two_lt_of_half hkk hr hs (by linarith)
    linarith
  have hch : ‖b k' - b k‖ ^ 2 ≤ 1 := by
    have := (norm_sub_le_arcLen b hkk).trans h1
    nlinarith [norm_nonneg (b k' - b k)]
  rw [hb.norm_sub_sq_ang] at hch
  set r := ‖b k‖
  set s := ‖b k'‖
  have hcos : 1 / 2 ≤ Real.cos (ang b k' - ang b k) := by
    by_contra hc; push Not at hc
    nlinarith [sq_nonneg (r - s), mul_le_mul hr hs zero_le_one (by linarith : (0 : ℝ) ≤ r)]
  refine ⟨?_, fun he => ?_⟩
  · by_contra hc; push Not at hc
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hlt.le hc
    rw [Real.cos_pi_div_three] at this
    linarith
  · rw [he, Real.cos_pi_div_three] at hch
    nlinarith [sq_nonneg (r - s), mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hs)]

/-- **§3, Lemma 3.2, two unit arcs** (the library's `sweep_two`, here from the cap fact; the strict cap fact makes the
library's equality case and its bound `ang b k'' < ang b k + 3π` unnecessary). A two-unit arc between vertices at radius
`≥ 1` subtends less than `π`. -/
theorem sweep_two_cap {k k' k'' : ℕ} (h1k : k ≤ k') (h2k : k' ≤ k'') (h1 : arcLen b k k' ≤ 1)
    (h2 : arcLen b k' k'' ≤ 1) (hr : 1 ≤ ‖b k‖) (hs : 1 ≤ ‖b k''‖) : ang b k'' - ang b k < π := by
  by_contra hc; push Not at hc
  have := hb.two_lt_of_half (h1k.trans h2k) hr hs (by linarith)
  rw [← arcLen_split b h1k h2k] at this
  linarith

variable {idx : ℕ → ℕ} {d : ℕ}

/-- **§3, Lemma 3.2, all marks far** (the library's `all_far`, with `sweep_third_cap`). All marks at radius `≥ 1`, at
most six of them: the first is at radius exactly `1`. -/
theorem all_far_cap (hm : MarksD b M idx d) (hd : d ≤ 6) (hfar : ∀ j, 1 ≤ ‖b (idx j)‖) : ‖b (idx 0)‖ = 1 := by
  have hpi := Real.pi_pos
  have hs : ∀ j, ang b (idx (j + 1)) - ang b (idx j) ≤ π / 3 ∧
      (ang b (idx (j + 1)) - ang b (idx j) = π / 3 → ‖b (idx j)‖ = 1) := fun j =>
    hb.sweep_third_cap (hm.mono.monotone (Nat.le_succ j)) (hm.unit j).le (hfar j) (hfar (j + 1))
  have htot : ∑ j ∈ range d, (ang b (idx (j + 1)) - ang b (idx j)) = 2 * π := by
    rw [Finset.sum_range_sub (fun j => ang b (idx j)) d]
    have := hb.marks_turn hm 0
    rw [zero_add] at this
    linarith
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := hb.marks_d_pos hm; omega⟩
  rw [Finset.sum_range_succ'] at htot
  have hrest : ∑ j ∈ range e, (ang b (idx (j + 1 + 1)) - ang b (idx (j + 1))) ≤ e * (π / 3) := by
    calc _ ≤ ∑ _j ∈ range e, π / 3 := Finset.sum_le_sum fun j _ => (hs (j + 1)).1
      _ = e * (π / 3) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have he : (e : ℝ) ≤ 5 := by exact_mod_cast (show e ≤ 5 by omega)
  have h0 := (hs 0).1
  simp only [zero_add] at h0 htot
  exact (hs 0).2 (by simp only [zero_add]; nlinarith)

/-- **§3, Lemma 3.2, one mark near** (the library's `one_near`, with `sweep_third_cap` and `sweep_two_cap`). Marks
off a multiple of `d` at radius `≥ 1`, `3 ≤ d ≤ 6`: then `d = 6`. -/
theorem one_near_cap (hm : MarksD b M idx d) (h3 : 3 ≤ d) (hd : d ≤ 6)
    (hfar : ∀ j, j % d ≠ 0 → 1 ≤ ‖b (idx j)‖) : d = 6 := by
  have hpi := Real.pi_pos
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have hfar' : ∀ j, 1 ≤ j → j ≤ e + 1 → 1 ≤ ‖b (idx j)‖ := fun j h1 h2 =>
    hfar j (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hs : ∀ j ∈ range e, ang b (idx (j + 1 + 1)) - ang b (idx (j + 1)) ≤ π / 3 := fun j hj => by
    have hj := Finset.mem_range.1 hj
    exact (hb.sweep_third_cap (hm.mono.monotone (Nat.le_succ _)) (hm.unit (j + 1)).le
      (hfar' _ (by omega) (by omega)) (hfar' _ (by omega) (by omega))).1
  have hsum : ∑ j ∈ range e, (ang b (idx (j + 1 + 1)) - ang b (idx (j + 1))) = ang b (idx (e + 1)) - ang b (idx 1) :=
    Finset.sum_range_sub (fun j => ang b (idx (j + 1))) e
  have hrest : ang b (idx (e + 1)) - ang b (idx 1) ≤ e * (π / 3) := by
    rw [← hsum]
    calc _ ≤ ∑ _j ∈ range e, π / 3 := Finset.sum_le_sum hs
      _ = e * (π / 3) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hturn := hb.marks_turn hm 1
  rw [show 1 + (e + 2) = e + 3 by ring] at hturn
  have hfar3 : 1 ≤ ‖b (idx (e + 3))‖ := hfar _ (by
    rw [show e + 3 = 1 + (e + 2) * 1 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega)
  have h2 := hb.sweep_two_cap (hm.mono.monotone (Nat.le_succ (e + 1))) (hm.mono.monotone (Nat.le_succ (e + 2)))
    (hm.unit (e + 1)).le (hm.unit (e + 2)).le (hfar' _ (by omega) le_rfl) hfar3
  have he : (2 : ℝ) * π < e * (π / 3) + π := by linarith
  have : (3 : ℝ) < e := by nlinarith
  have : 3 < e := by exact_mod_cast this
  omega

end IdealPrime.ConvexAround


/-! ## Lemma 3.2 (sixty degrees)

The library's localization (`closest_edge`, `closest_deg`, `localize`) with the text's two inputs: the arm bound from
Lemma 3.1 by the mirror (`cusp_polygon_gen_H` at `lemma_3_1`) and the sweeps from the cap fact (`all_far_cap`,
`one_near_cap`). -/

namespace IdealPrime.Informal

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset

variable {N : Net} {R : RivinWitness N}
variable (hP : PolyhedronFaces R.T R.vec) (hN : N.ClosedOriented)
  (hL : ∀ v, N.linkCycleB v = true) (hM : N.maxDeg ≤ 6)
include hP hN hL hM

/-- **Lemma 3.2, the case `y` not a neighbour of `x`.** "If `y` is not a net neighbour of `x`, every mark qualifies,
so `360° ≤ d · 60°` ... each neighbour of `x` also forms a closest pair with `y`. Move `x` to the neighbour on a
shortest net path to `y` and repeat": some closest pair is a net edge. The repetition is done as a closure: the
vertices at the least distance from `y` are closed under adjacency (`all_far_cap` at each), so, the net being
connected, they would contain `y`. -/
theorem lemma_3_2_edge (hC : N.connectedB = true) (hnp : ¬ ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) :
    ∃ x y : Fin N.V, y ≠ x ∧ (x, y) ∈ N.dedges ∧ -mink (R.vec x) (R.vec y) < 1 ∧
      ∀ u v, u ≠ v → -mink (R.vec x) (R.vec y) ≤ -mink (R.vec u) (R.vec v) := by
  obtain ⟨x₀, y, hxy₀, hq, hmin⟩ := exists_closest hnp
  by_contra hno
  have hnot : ∀ u, u ≠ y → -mink (R.vec u) (R.vec y) = -mink (R.vec x₀) (R.vec y) → (u, y) ∉ N.dedges := by
    intro u hu he hd
    exact hno ⟨u, y, hu.symm, hd, by rw [he]; exact hq, fun a b hab => by rw [he]; exact hmin a b hab⟩
  set A := (Finset.univ : Finset (Fin N.V)).filter
    (fun u => u ≠ y ∧ -mink (R.vec u) (R.vec y) = -mink (R.vec x₀) (R.vec y)) with hA
  have hq0 : 0 < -mink (R.vec x₀) (R.vec y) := neg_mink_pos R hxy₀
  have hcl : ∀ u w, u ∈ A → N.adjB u w = true → w ∈ A := by
    intro u w hu hadj
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨huy, he⟩ := hu
    have huw : (u, w) ∈ N.dedges := by
      obtain ⟨t, ht⟩ := exists_linkArcs_of_adjB hN hadj
      exact (dedges_of_mem_linkArcs ht).1
    have hwy : w ≠ y := by rintro rfl; exact hnot u huy he huw
    obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R huy.symm
    obtain ⟨b, M, idx, hb, hm, harm⟩ :=
      cusp_polygon_gen_H hN hP (lemma_3_1 hP) huy.symm huw (hL u) (by rw [he]; exact hq) hF
    obtain ⟨z, hz⟩ := exists_linkArcs_of_dedge hN huw
    have hfar : ∀ j, 1 ≤ ‖b (idx j)‖ := by
      intro j
      have hne : N.linkIter u w j ≠ y := by
        intro h
        exact hnot u huy he (by rw [← h]; exact linkIter_dedge hN hz j)
      have h1 := (hmin _ _ hne).trans (harm j)
      rw [he] at h1
      have h2 : 1 ≤ ‖b (idx j)‖ ^ 2 := by nlinarith
      nlinarith [norm_nonneg (b (idx j))]
    have h0 := hb.all_far_cap hm ((deg_le_maxDeg u).trans hM) hfar
    have harm0 := harm 0
    rw [h0, he] at harm0
    simp only [Net.linkIter, one_pow, mul_one] at harm0
    exact ⟨hwy, le_antisymm harm0 (hmin _ _ hwy)⟩
  have hne : A.Nonempty := ⟨x₀, by simp [hA, hxy₀]⟩
  have hy : y ∈ A := by rw [eq_univ_of_adj_closed hC hne hcl]; exact Finset.mem_univ y
  simp [hA] at hy

/-- **Lemma 3.2, the case `y` a neighbour of `x`.** "The `d - 2` unit arcs not touching `m_0` fill at most `60°`
each. The two-unit arc through `m_0` subtends less than `180°` ... So `360° < (d-2) 60° + 180°`, and `d = 6`."
(`one_near_cap`.) -/
theorem lemma_3_2_deg (hC : N.connectedB = true) {x y : Fin N.V} (hyx : y ≠ x) (hxy : (x, y) ∈ N.dedges)
    (hq : -mink (R.vec x) (R.vec y) < 1)
    (hmin : ∀ u, u ≠ y → -mink (R.vec x) (R.vec y) ≤ -mink (R.vec u) (R.vec y)) : N.deg x = 6 := by
  have hq0 : 0 < -mink (R.vec x) (R.vec y) := neg_mink_pos R hyx.symm
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R hyx
  obtain ⟨b, M, idx, hb, hm, harm⟩ := cusp_polygon_gen_H hN hP (lemma_3_1 hP) hyx hxy (hL x) hq hF
  obtain ⟨z, hz⟩ := exists_linkArcs_of_dedge hN hxy
  refine hb.one_near_cap hm (three_le_deg hN hC hL x) ((deg_le_maxDeg x).trans hM) fun j hj => ?_
  have h1 := (hmin _ (linkIter_ne hN (hL x) hz hj)).trans (harm j)
  have h2 : 1 ≤ ‖b (idx j)‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg (b (idx j))]

/-- **Lemma 3.2 (sixty degrees).** "Let `(x, y)` be a closest pair with `q < 1`. Then `d = deg x = 6`, and there is
a closest pair that is a lost net edge, both ends of degree 6." -/
theorem lemma_3_2 (hC : N.connectedB = true) (hnp : ¬ ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) :
    ∃ x y : Fin N.V, y ≠ x ∧ (x, y) ∈ N.dedges ∧ (y, x) ∈ N.dedges ∧ N.deg x = 6 ∧ N.deg y = 6 ∧
      -mink (R.vec x) (R.vec y) < 1 ∧ ∀ u v, u ≠ v → -mink (R.vec x) (R.vec y) ≤ -mink (R.vec u) (R.vec v) := by
  obtain ⟨x, y, hyx, hxy, hq, hmin⟩ := lemma_3_2_edge hP hN hL hM hC hnp
  have hqyx : -mink (R.vec y) (R.vec x) = -mink (R.vec x) (R.vec y) := by rw [mink_comm]
  refine ⟨x, y, hyx, hxy, dedge_symm hN hxy,
    lemma_3_2_deg hP hN hL hM hC hyx hxy hq fun u hu => hmin u y hu,
    lemma_3_2_deg hP hN hL hM hC hyx.symm (dedge_symm hN hxy) (by rw [hqyx]; exact hq)
      (fun u hu => by rw [hqyx]; exact hmin u x hu), hq, hmin⟩

end IdealPrime.Informal
