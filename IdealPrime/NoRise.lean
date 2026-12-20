import IdealPrime.HeadAngles
import IdealPrime.RowWindow

/-!
# No initial rise through `2, 5, 13`

Second proof, nw3000 §4. A *rise* at `z`: consecutive spokes `S, B₁, B₂, B₃` of labels `1, 2, 5, 13` with the
first corner short. The sector has length one and ends at the unit spoke `E` (`rise_sector`). `B₁` and `B₂` are
single-spoke heads (fans `B₂, z, S` and `B₃, z, B₁`, corners `5/2, 1/2` and `13/5, 2/5`; `spoke_fan`), so the turns
`t₁, t₂` of `z`'s polygon at `B₁, B₂` exceed `15/14`. `E` is a head with tail `z` (`tail_fan`), long side `> 5/2`,
hence `K ≥ 5`: its shortcut `s` has `g s ≤ θ < 119/80`. Lemma E (`ear_shortcut`) gives `s ≥ t₁/2 + 3t₂/5`, and
`no_rise` closes.
-/

namespace IdealPrime

open Complex Finset FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn
open scoped Real

noncomputable section

variable {N : Net} {R : RivinWitness N}

/-- The drop of a fan in its labels: `c j / (k j · k (j+1))`. -/
theorem drop_labels (G : TFace R) {Y : Z2} (hXY : det2 G.pts.1 Y = 1) (j : ℕ) :
    fanB G Y j - fanB G Y (j + 1) = (tlam R (fseq G j).t ((fseq G j).i + 1) : ℝ) /
      ((tlam R (fseq G j).t (fseq G j).i : ℝ) * tlam R (fseq G (j + 1)).t (fseq G (j + 1)).i) := by
  rw [fan_drop G hXY j, fan_far_eq]

/-- **The fan at a spoke** `B = ell (i+1)` with far label `λ(B, ell (i+2)) = 1`: it starts at `ell (i+2), x, ell i`,
at position `0`, with corners `k (i+2) / k (i+1)` and `k i / (k (i+1) c i)`. -/
theorem spoke_fan (F : TFace R) (i : ℕ) (hc : tlam R (fseq F (i + 1)).t ((fseq F (i + 1)).i + 1) = 1) :
    ∃ (H : TFace R) (Y : Z2), H.labs.1 = ell F (i + 1) ∧ det2 H.pts.1 Y = 1 ∧ fanB H Y 0 = 0 ∧
      ell H 0 = ell F (i + 2) ∧ ell H 1 = F.labs.1 ∧ ell H 2 = ell F i ∧
      fanB H Y 0 - fanB H Y 1 = (tlam R (fseq F (i + 2)).t (fseq F (i + 2)).i : ℝ) /
        tlam R (fseq F (i + 1)).t (fseq F (i + 1)).i ∧
      fanB H Y 1 - fanB H Y 2 = (tlam R (fseq F i).t (fseq F i).i : ℝ) /
        ((tlam R (fseq F (i + 1)).t (fseq F (i + 1)).i : ℝ) * tlam R (fseq F i).t ((fseq F i).i + 1)) ∧
      tlam R (fseq H 1).t (fseq H 1).i = tlam R (fseq F (i + 1)).t (fseq F (i + 1)).i := by
  obtain ⟨hHx, hH0, hH1, hH2⟩ := fan_at_spoke F i
  set H := (fseq F (i + 1)).rot with hH
  have k0 : tlam R (fseq H 0).t (fseq H 0).i = 1 := by
    have := near_sq H 0
    rw [hH0, hHx, ← far_sq, hc] at this
    exact int_eq_of_sq (tlam_pos R (fseq H 0).mem _) one_pos (by rw [this])
  have k1 : tlam R (fseq H 1).t (fseq H 1).i = tlam R (fseq F (i + 1)).t (fseq F (i + 1)).i := by
    have := near_sq H 1
    rw [hH1, hHx, mink_comm, ← near_sq] at this
    exact int_eq_of_sq (tlam_pos R (fseq H 1).mem _) (tlam_pos R (fseq F (i + 1)).mem _) this
  have k2 : tlam R (fseq H 2).t (fseq H 2).i = tlam R (fseq F i).t ((fseq F i).i + 1) := by
    have := near_sq H 2
    rw [hH2, hHx, mink_comm, ← far_sq] at this
    exact int_eq_of_sq (tlam_pos R (fseq H 2).mem _) (tlam_pos R (fseq F i).mem _) this
  have c0 : tlam R (fseq H 0).t ((fseq H 0).i + 1) = tlam R (fseq F (i + 2)).t (fseq F (i + 2)).i := by
    have := far_sq H 0
    rw [hH0, show (0 + 1 : ℕ) = 1 from rfl, hH1, mink_comm, ← near_sq] at this
    exact int_eq_of_sq (tlam_pos R (fseq H 0).mem _) (tlam_pos R (fseq F (i + 2)).mem _) this
  have c1 : tlam R (fseq H 1).t ((fseq H 1).i + 1) = tlam R (fseq F i).t (fseq F i).i := by
    have := far_sq H 1
    rw [hH1, show (1 + 1 : ℕ) = 2 from rfl, hH2, ← near_sq] at this
    exact int_eq_of_sq (tlam_pos R (fseq H 1).mem _) (tlam_pos R (fseq F i).mem _) this
  obtain ⟨Y, hXY, ha, hb⟩ := exists_aligned H
  have h00 := (unit_near H hXY ha hb k0).1
  refine ⟨H, Y, hHx, hXY, h00, hH0, hH1, hH2, ?_, ?_, k1⟩
  · rw [drop_labels H hXY 0, c0, k0, show (0 + 1 : ℕ) = 1 from rfl, k1]; push_cast; ring
  · rw [drop_labels H hXY 1, c1, k1, show (1 + 1 : ℕ) = 2 from rfl, k2]

/-- **The fan at a unit spoke `E = ell (i+1)` from the tail `x`**: it starts at `x, ell i`, at position `0`, with first
corner `k i / c i`. -/
theorem tail_fan (F : TFace R) (i : ℕ) (hu : tlam R (fseq F (i + 1)).t (fseq F (i + 1)).i = 1) :
    ∃ (F₁ : TFace R) (Y : Z2), F₁.labs.1 = ell F (i + 1) ∧ det2 F₁.pts.1 Y = 1 ∧ fanB F₁ Y 0 = 0 ∧
      ell F₁ 0 = F.labs.1 ∧ ell F₁ 1 = ell F i ∧
      fanB F₁ Y 0 - fanB F₁ Y 1 = (tlam R (fseq F i).t (fseq F i).i : ℝ) / tlam R (fseq F i).t ((fseq F i).i + 1) := by
  obtain ⟨hHx, hH0, hH1, hH2⟩ := fan_at_spoke F i
  set H := (fseq F (i + 1)).rot with hH
  set F₁ := fseq H 1 with hF₁
  have hx1 : F₁.labs.1 = ell F (i + 1) := by rw [hF₁, fseq_x, hHx]
  have he : ∀ j, ell F₁ j = ell H (j + 1) := fun j => ell_fseq H 1 j
  have k0 : tlam R (fseq F₁ 0).t (fseq F₁ 0).i = 1 := by
    have := near_sq F₁ 0
    rw [he, zero_add, hH1, hx1, mink_comm, ← near_sq, hu] at this
    exact int_eq_of_sq (tlam_pos R (fseq F₁ 0).mem _) one_pos this
  have k1 : tlam R (fseq F₁ 1).t (fseq F₁ 1).i = tlam R (fseq F i).t ((fseq F i).i + 1) := by
    have := near_sq F₁ 1
    rw [he, show (1 + 1 : ℕ) = 2 from rfl, hH2, hx1, mink_comm, ← far_sq] at this
    exact int_eq_of_sq (tlam_pos R (fseq F₁ 1).mem _) (tlam_pos R (fseq F i).mem _) this
  have c0 : tlam R (fseq F₁ 0).t ((fseq F₁ 0).i + 1) = tlam R (fseq F i).t (fseq F i).i := by
    have := far_sq F₁ 0
    rw [he, he, zero_add, show (0 + 1 + 1 : ℕ) = 2 from rfl, hH1, hH2, ← near_sq] at this
    exact int_eq_of_sq (tlam_pos R (fseq F₁ 0).mem _) (tlam_pos R (fseq F i).mem _) this
  obtain ⟨Y, hXY, ha, hb⟩ := exists_aligned F₁
  have h00 := (unit_near F₁ hXY ha hb k0).1
  refine ⟨F₁, Y, hx1, hXY, h00, by rw [he, zero_add, hH1], by rw [he, hH2], ?_⟩
  rw [drop_labels F₁ hXY 0, c0, k0, show (0 + 1 : ℕ) = 1 from rfl, k1]; push_cast; ring

/-- **A single-spoke head bends by more than `15/14`**: the floor `s > 3/4` and seven-tenths `s ≤ 7τ/10`, with
`τ = π − physL x (ell 1) (ell 0) (ell 2)`. -/
theorem bend_head (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 543 / 1000 < q) (hq1 : q < 1) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1)
    (h0 : fanB F₀ Y₀ 0 = 0) (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1) (hcap : fanB F₀ Y₀ 2 = -3)
    (hmid : 2 ≤ tlam R (fseq F₀ 1).t (fseq F₀ 1).i) :
    ∃ s, 3 / 4 < s ∧
      s ≤ 7 * (π - physL (R.vec F₀.labs.1) (R.vec (ell F₀ 1)) (R.vec (ell F₀ 0)) (R.vec (ell F₀ 2)))
        / 10 := by
  have hq' : 1 / 2 < q := by linarith
  have hmid' : ∀ i, 0 < i → i < 1 + 1 → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i := fun i h1 h2 => by
    obtain rfl : i = 1 := by omega
    exact hmid
  obtain ⟨w, hmw, hwn, hfw, -⟩ := head_front hN hP hL hM hE hmin hq' hq1 F₀ hXY h0 hlong (m := 1) hcap hmid'
  obtain ⟨b, s, τ, h, hqb, hb0, hb1, hs0, hsπ, hfloor, hsev, -, -, -, -, -, -, hτ⟩ :=
    head_angles hN hP hL hM hmin F₀ hXY h0 hmw hwn hlong hcap hfw
  have hfl := (floor_mark hq hqb hb0 hb1 hs0 hsπ hfloor).1
  have hb23 : 2 / 3 < b := by nlinarith
  refine ⟨s, by linarith, ?_⟩
  rw [← hτ rfl]; linarith [hsev hb23]

set_option maxHeartbeats 400000 in
/-- **A head with a long side above `5/2`**: its shortcut `s = physL x (ell 0) (ell 1) (ell w)` at the unit front
`ell w` has `3/4 < s` and `g s ≤ θ < 119/80` with `g > 721/525`; the front chord is `b² = −⟨ell w, ell 0⟩ ≤ 1`. -/
theorem first_head (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 543 / 1000 < q) (hq1 : q < 1) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1)
    (h0 : fanB F₀ Y₀ 0 = 0) (hlong : 5 / 2 < fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1) :
    ∃ (w : ℕ) (b s g θ : ℝ), 0 < w ∧ w < nper R F₀.labs.1 ∧
      ht (R.vec F₀.labs.1) (R.vec (ell F₀ w)) = 1 ∧ b ^ 2 = -mink (R.vec (ell F₀ w)) (R.vec (ell F₀ 0)) ∧
      0 < b ∧ b ≤ 1 ∧ s = physL (R.vec F₀.labs.1) (R.vec (ell F₀ 0)) (R.vec (ell F₀ 1)) (R.vec (ell F₀ w)) ∧
      3 / 4 < s ∧ s ≤ π ∧ 721 / 525 < g ∧ g * s ≤ θ ∧ θ < 119 / 80 := by
  have hq' : 1 / 2 < q := by linarith
  obtain ⟨m, hcap, hmid⟩ := cap_end hN hP hL hM hE hmin hq' hq1 F₀ hXY h0 hlong.le
  obtain ⟨-, hK⟩ := head_K hN hP hL hM hE hmin hq' hq1 F₀ hXY h0 hlong.le hcap hmid
  have hK5 : 5 ≤ tlam R (fseq F₀ m).t (fseq F₀ m).i := by
    rcases hK with ⟨-, -, h1⟩ | h
    · rw [h0, h1] at hlong; norm_num at hlong
    · exact h
  obtain ⟨-, hθ, -⟩ := row_window hN hP hL hM hE hmin hq hq1 F₀ hXY h0 hlong.le hcap hmid hK5
  obtain ⟨w, hmw, hwn, hfw, -⟩ := head_front hN hP hL hM hE hmin hq' hq1 F₀ hXY h0 hlong.le hcap hmid
  obtain ⟨b, s, τ, h, hqb, hb0, hb1, hs0, hsπ, hfloor, hsev, hh, hh3, -, htr, hb2, hs, -⟩ :=
    head_angles hN hP hL hM hmin F₀ hXY h0 hmw hwn hlong.le hcap hfw
  have hfl := (floor_mark hq hqb hb0 hb1 hs0 hsπ hfloor).1
  have hb23 : 2 / 3 < b := by nlinarith
  have hg := gain_of_transfer hs0 hb0.le (hsev hb23) hh hh3 htr
  have hgm := gain_mu hq hqb hb0 (by linarith)
  have hd5 := head_deg hN hP F₀ hXY h0 hlong.le
  have hWpos : fanB F₀ Y₀ w = -((N.deg F₀.labs.1 - 1 : ℕ) : ℤ) := by
    rw [hfw]; push_cast [show 1 ≤ N.deg F₀.labs.1 by omega]; ring
  exact ⟨w, b, s, _, _, by omega, hwn, ht_unit F₀ hXY hWpos, hb2, hb0, hb1, hs, by linarith, hsπ, hgm, hg, hθ⟩

set_option maxHeartbeats 1600000 in
/-- **No rise** (nw3000 §4): no fan has a unit spoke at position `0`, a short first corner, and then labels
`2, 5, 13`. -/
theorem rise_false (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) (hC : N.connectedB = true) {q : ℝ}
    (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 543 / 1000 < q) (hq1 : q < 1)
    (F : TFace R) {Y : Z2} (hXY : det2 F.pts.1 Y = 1) (h0 : fanB F Y 0 = 0)
    (hshort : fanB F Y 0 - fanB F Y 1 ≤ 1 / 2) (h1 : tlam R (fseq F 1).t (fseq F 1).i = 2)
    (h2 : tlam R (fseq F 2).t (fseq F 2).i = 5) (h3 : tlam R (fseq F 3).t (fseq F 3).i = 13) : False := by
  classical
  have hq' : 1 / 2 < q := by linarith
  obtain ⟨hk, hc, hdl, hnn, hu, hmk, hone⟩ := fan_ladder hN hP hL hM hE hmin hq' hq1 F hXY
  simp only at hk hc hdl hnn hu hmk hone
  set z := F.labs.1 with hz
  have hk0 := unit_zero F hXY h0
  -- the far labels `1, 1, 1` and the positions `0, −1/2, −3/5, −8/13`
  have hc0 : tlam R (fseq F 0).t ((fseq F 0).i + 1) = 1 := by
    have e := hdl 0
    rw [hk0, h1, zero_add] at e
    have hcR : ((tlam R (fseq F 0).t ((fseq F 0).i + 1) : ℤ) : ℝ) ≤ 1 := by
      push_cast at e; linarith
    have hcZ : tlam R (fseq F 0).t ((fseq F 0).i + 1) ≤ 1 := by exact_mod_cast hcR
    have := hc 0
    omega
  have hc1 : tlam R (fseq F 1).t ((fseq F 1).i + 1) = 1 :=
    Ladder.far_one (k := fun j => tlam R (fseq F j).t (fseq F j).i)
    (c := fun j => tlam R (fseq F j).t ((fseq F j).i + 1)) hone (i := 1) (by simp only; omega)
    (by show 2 ≤ tlam R (fseq F 2).t (fseq F 2).i; omega)
  have hc2 : tlam R (fseq F 2).t ((fseq F 2).i + 1) = 1 :=
    Ladder.far_one (k := fun j => tlam R (fseq F j).t (fseq F j).i)
    (c := fun j => tlam R (fseq F j).t ((fseq F j).i + 1)) hone (i := 2) (by simp only; omega)
    (by show 2 ≤ tlam R (fseq F 3).t (fseq F 3).i; omega)
  have hf1 : fanB F Y 1 = -1 / 2 := by
    have e := hdl 0; rw [hk0, h1, hc0, zero_add, h0] at e; push_cast at e; linarith
  have hf2 : fanB F Y 2 = -3 / 5 := by
    have e := hdl 1; rw [h1, h2, hc1, hf1] at e; push_cast at e; linarith
  have hf3 : fanB F Y 3 = -8 / 13 := by
    have e := hdl 2; rw [h2, h3, hc2, hf2] at e; push_cast at e; linarith
  -- the sector ends at the unit spoke `e`, at position `−1`
  have hper := fanB_period F hXY 0
  rw [zero_add, h0, zero_sub] at hper
  have hex : ∃ j, 0 < j ∧ tlam R (fseq F j).t (fseq F j).i = 1 :=
    ⟨nper R z, nper_pos F, unit_at F hXY hper⟩
  obtain ⟨e, he⟩ : ∃ e, Nat.find hex = e := ⟨_, rfl⟩
  obtain ⟨he0, hke⟩ := Nat.find_spec hex
  rw [he] at he0 hke
  have hmid : ∀ i, 0 < i → i < e → 2 ≤ tlam R (fseq F i).t (fseq F i).i := fun i hi hij => by
    have h1 := tlam_pos R (fseq F i).mem (fseq F i).i
    have := Nat.find_min hex (show i < Nat.find hex by omega)
    simp only [not_and] at this
    have := this hi
    omega
  have he4 : 4 ≤ e := by
    by_contra hlt
    interval_cases e <;> simp_all
  have hpm := Ladder.p_strictMono (k := fun j => tlam R (fseq F j).t (fseq F j).i) (c := fun j => tlam R (fseq F j).t ((fseq F j).i + 1))
    (p := fun j => -fanB F Y j) hk hc hdl
  obtain ⟨nn, -, ha, hb⟩ := Ladder.sector_floor (k := fun j => tlam R (fseq F j).t (fseq F j).i) (c := fun j => tlam R (fseq F j).t ((fseq F j).i + 1))
    (p := fun j => -fanB F Y j) hk hc hdl hnn hu hmk hone (j := 0) (j' := e) (by omega) hk0 hke
    hmid
  have hp3 : -fanB F Y 3 ≤ -fanB F Y (e - 1) := hpm.monotone (by omega)
  have hee : e - 1 + 1 = e := by omega
  have hfe : fanB F Y e = -1 := by
    rcases ha with ⟨-, ha⟩ | ⟨ha, -⟩
    · rcases hb with ⟨-, hb⟩ | ⟨hb, hb'⟩
      · rw [h0] at ha; linarith
      · exfalso; rw [h0] at ha; linarith
    · exfalso; linarith
  have hlast : fanB F Y (e - 1) - fanB F Y e ≤ 5 / 13 := by linarith
  -- `e` is inside one turn
  set n := nper R z with hn
  have hd3 := three_le_deg hN hC hL z
  have hen : e < n := by
    have hle : e ≤ n := by rw [← he]; exact Nat.find_min' hex ⟨nper_pos F, unit_at F hXY hper⟩
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso; rw [h] at hfe
      have : (3 : ℝ) ≤ N.deg z := by exact_mod_cast hd3
      linarith
  -- `B₁` and `B₂` are single-spoke heads
  obtain ⟨H₁, Y₁, hx1, hXY₁, h01, e10, e11, e12, d10, d11, k11⟩ := spoke_fan F 0 (by rw [zero_add]; exact hc1)
  simp only [zero_add] at hx1 e10 e12 d10 d11 k11
  rw [h1, h2] at d10
  rw [hk0, h1, hc0] at d11
  obtain ⟨s₁, hs₁, ht₁⟩ := bend_head hN hP hL hM hE hmin hq hq1 H₁ hXY₁ h01 (by rw [d10]; norm_num)
    (by rw [h01] at d10; push_cast at d10 d11; linarith) (by rw [k11, h1])
  obtain ⟨H₂, Y₂, hx2, hXY₂, h02, e20, e21, e22, d20, d21, k21⟩ := spoke_fan F 1 hc2
  rw [h2, h3] at d20
  rw [h1, h2, hc1] at d21
  obtain ⟨s₂, hs₂, ht₂⟩ := bend_head hN hP hL hM hE hmin hq hq1 H₂ hXY₂ h02 (by rw [d20]; norm_num)
    (by rw [h02] at d20; push_cast at d20 d21; linarith) (by rw [k21, h2]; norm_num)
  rw [hx1, e11, e10, e12] at ht₁
  rw [hx2, e21, e20, e22] at ht₂
  -- `E` is a head with tail `z`
  have hdl' := hdl (e - 1)
  rw [hee, hke] at hdl'
  obtain ⟨FA, YA, hxA, hXYA, h0A, eA0, eA1, dA⟩ := tail_fan F (e - 1) (by rw [hee]; exact hke)
  rw [hee] at hxA
  have hcl : (0 : ℝ) < tlam R (fseq F (e - 1)).t ((fseq F (e - 1)).i + 1) := by
    exact_mod_cast tlam_pos R (fseq F (e - 1)).mem _
  have hkl : (0 : ℝ) < tlam R (fseq F (e - 1)).t (fseq F (e - 1)).i := by
    exact_mod_cast tlam_pos R (fseq F (e - 1)).mem _
  have hlongA : 5 / 2 < fanB FA YA 0 - fanB FA YA 1 := by
    rw [dA]
    rw [hfe] at hdl'
    push_cast at hdl'
    have : (tlam R (fseq F (e - 1)).t ((fseq F (e - 1)).i + 1) : ℝ) /
        tlam R (fseq F (e - 1)).t (fseq F (e - 1)).i ≤ 5 / 13 := by
      rw [mul_one] at hdl'; linarith
    rw [div_le_iff₀ hkl] at this
    rw [lt_div_iff₀ hcl]; linarith
  obtain ⟨w, b, s, g, θ, hw0, hwn, hWu, hb2, hb0, hb1, hs, hs34, hsπ, hg, hgs, hθ⟩ :=
    first_head hN hP hL hM hE hmin hq hq1 FA hXYA h0A hlongA
  rw [hxA, eA0, eA1] at hs
  rw [hxA] at hWu
  rw [eA0] at hb2
  set W := ell FA w with hWdef
  -- the cusp polygon of `z`
  have hvx : ell F 0 ≠ z := (ell_ne_x F 0).symm
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R hvx
  obtain ⟨gg, hd, hside, -, -, -, -⟩ := cusp_from hN hP hF F Y rfl hXY (by rw [h0])
  set c : ℕ → ℂ := fun j => cpt F e₁ e₂ j - gg with hc
  have hcj : ∀ j, c j = chart (R.vec z) e₁ e₂ (R.vec (ell F j)) - gg := fun j => rfl
  have hsd : ∀ i, ‖pside c i‖ = fanB F Y i - fanB F Y (i + 1) := fun i => by
    show ‖(cpt F e₁ e₂ (i + 1) - gg) - (cpt F e₁ e₂ i - gg)‖ = _
    rw [sub_sub_sub_cancel_right, hside i, fanB_drop F hXY i]
  have hturn : ∀ j, turnAt c j = π - physL (R.vec z) (R.vec (ell F (j + 1))) (R.vec (ell F j))
      (R.vec (ell F (j + 2))) := fun j => by
    have := physAt_eq_physL hF (R.null _) (R.null _) (R.null _) (ht_pos R (ell_ne_x F j).symm)
      (ht_pos R (ell_ne_x F (j + 1)).symm) (ht_pos R (ell_ne_x F (j + 2)).symm) (hcj j) (hcj (j + 1))
      (hcj (j + 2)) (hd.pside_ne j) (hd.pside_ne (j + 1)) (hd.physAt_mem j)
    rw [← this, physAt]; ring
  have ht₁' : s₁ ≤ 7 * turnAt c 0 / 10 := by
    rw [hturn, physL_swap]; exact ht₁
  have ht₂' : s₂ ≤ 7 * turnAt c 1 / 10 := by
    rw [hturn, physL_swap]; exact ht₂
  -- Lemma E
  have hWz : W ≠ z := fun h => by
    rw [hz, ← eA0] at h
    have := ell_inj FA hwn (nper_pos FA) h; omega
  have hEz : ell F e ≠ z := (ell_ne_x F e).symm
  have hWE : W ≠ ell F e := by rw [← hxA]; exact (ell_ne_x FA w).symm
  have hBE : ell F (e - 1) ≠ ell F e := fun h => by
    have := ell_inj F (show e - 1 < n by omega) hen h; omega
  have hBz : ell F (e - 1) ≠ z := (ell_ne_x F (e - 1)).symm
  set Z := chart (R.vec z) e₁ e₂ (R.vec W) - gg with hZdef
  have hZE : Z - c e = chart (R.vec z) e₁ e₂ (R.vec W) - chart (R.vec z) e₁ e₂ (R.vec (ell F e)) := by
    rw [hZdef, hcj]; ring
  have hBE' : c (e - 1) - c e =
      chart (R.vec z) e₁ e₂ (R.vec (ell F (e - 1))) - chart (R.vec z) e₁ e₂ (R.vec (ell F e)) := by
    rw [hcj, hcj]; ring
  have hfar : 1 ≤ ‖Z - c e‖ := by
    have hsq := chart_dist_sq hF (R.null W) (R.null (ell F e)) (ht_pos R hWz) (ht_pos R hEz)
    rw [← hZE] at hsq
    have hEu : ht (R.vec z) (R.vec (ell F e)) = 1 := by
      have := near_sq F e; rw [hke] at this; simp only [ht]; rw [mink_comm]; push_cast at this; linarith
    have hWb : ht (R.vec z) (R.vec W) = b ^ 2 := by simp only [ht]; rw [hb2]
    have hWE1 : -mink (R.vec W) (R.vec (ell F e)) = 1 := by simpa [ht] using hWu
    rw [hEu, hWb, hWE1, mul_one] at hsq
    have hb2pos : 0 < b ^ 2 := by positivity
    have hge : 1 ≤ ‖Z - c e‖ ^ 2 := by
      rw [hsq, le_div_iff₀ hb2pos]; nlinarith
    nlinarith [norm_nonneg (Z - c e)]
  have hcos : Real.cos s = dot (Z - c e) (c (e - 1) - c e) / (‖Z - c e‖ * ‖c (e - 1) - c e‖) := by
    rw [hs, physL_swap, hZE, hBE']
    exact cos_physL hF (R.null _) (R.null _) (R.null _) (ht_pos R hEz) (ht_pos R hWz) (ht_pos R hBz)
      (fun h => hWE (chart_inj hF hWz hEz h)) (fun h => hBE (chart_inj hF hBz hEz h))
  have hZ : ∀ j < e, 0 ≤ orient (c j) (c (j + 1)) Z := fun j _ => by
    rw [hcj, hcj, hZdef, orient_translate]
    exact cpt_orient hP F hF j hWz
  have hEar := hd.ear_shortcut (e := e) (by omega) hen (by rw [hsd, h0, hf1]; norm_num)
    (by rw [hsd, hf1, hf2]; norm_num)
    (by rw [sum_congr rfl fun k _ => hsd k, sum_Ico_drop _ (show 2 ≤ e by omega), hf2, hfe]; norm_num)
    (by linarith) hZ hfar (by linarith) hsπ hcos
  exact no_rise hs₁ ht₁' hs₂ ht₂' hEar hg hgs hθ

end

end IdealPrime
