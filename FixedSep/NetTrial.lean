import FixedSep.HubNet
import FixedSep.FlatStars

/-!
# E4 packet 8a: the trial and the references on the net; the short case

Part 8 of the E4-rest plan (`notes/e4-rest/PLAN.md` lines 75–88 and 157–169), its first half: the trial and the
references on the whole net, glued from the hub's pieces (`HubNet`) and the cones' (`ConeAssembly`), and (T0)–(T2)
when `C*` is short, so that no tube enters. At the scale `s = 50 w^24`, `w ≥ 2`, with `R = √(s/50) = w^12`, the cone
point `o` takes the row `qr (deg o)`, and `ConeRows` collects `cone_assembly`'s hypotheses on the rows at every cone
point. The trial is `coneTrial` within `3R + 2` of a cone point and the hub trial elsewhere (`pieceTrial`); the
references are `π/3` on the faces at `h₀`, `coneRef` on the faces with a corner within `3R + 1` of a cone point, and a
given `θt` elsewhere (`netRef`): `f`'s chord angles when `C*` is short, `tube_net`'s references when it is long
(packet 8b). The pieces' regions are apart: the cone points are `s` apart and `s/8` from `h₀`, while `s = 50R²` and
`R ≥ 4096`.

* `ConeRows`, `pieceTrial`, `netRef`: the definitions;
* `edist_le_add_ofReal`, `le_edist_sub`, `cone_eq`, `corner_near`, `corner_far`: flat distances;
* `pieceTrial_cone`, `pieceTrial_hub`, `netRef_hub`, `netRef_cone`, `netRef_tube`: the definitions on their regions;
* `net_scale`, `edist_pin_le`, `cone_far_of_hub`, `cone_far_of_cone`, `not_hub_of_cone`: the regions apart;
* `pieceTrial_near_hub`, `pieceTrial_pins`, `angle_congr`: the trial near `h₀`, (T0), and angles from corner values;
* `netRef_sum`, `netRef_defect_cone`, `netRef_star_far`: the face sums and the defects for any `θt` with the stated
  properties;
* `chordAngle_sum_of_far`, `hubRef_star_flat`: `f`'s chord angles away from the cone points;
* `netRef_sum_short`, `net_pieces_short`, `netRef_defect_short`: (T1) and (T2) when `C*` is short.
-/

set_option autoImplicit false

namespace FixedSep.NetTrial

noncomputable section

open FixedSep Net Complex Set Fin.NatCast BlendLoad NetDiscs CornerRow ConeLab ConeAssembly HubNet FlatStars
open scoped Real

variable {N : Net}

/-! ## The definitions -/

/-- The hypotheses of `cone_assembly` at every cone point `o`, for the row `qr (deg o)` with sine margin
`τ (deg o)` and tail constants `C (deg o)` and `r₁ (deg o)`, and its bounds `2 r₁ (deg o) ≤ w` and
`32768 (2304 C (deg o) + 36) ≤ w`. -/
def ConeRows (N : Net) (qr : ℕ → ConeLabel → ℝ) (τ C r₁ : ℕ → ℝ) (w : ℝ) : Prop :=
  ∀ o : Fin N.V, N.deg o ≠ 6 →
    IsCornerRow (N.deg o) (qr (N.deg o)) ∧ 0 < τ (N.deg o) ∧
    (∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i,
      τ (N.deg o) ≤ Real.sin (labAngle (qr (N.deg o)) (coneFace (N.deg o) P j) i)) ∧
    0 ≤ C (N.deg o) ∧
    (∀ P : ConeLabel, 1 ≤ P.2.1 → r₁ (N.deg o) ≤ coneR P → ∀ j : Fin 6,
      |cornerDev (N.deg o) (qr (N.deg o)) (coneNbr (N.deg o) j P) - cornerDev (N.deg o) (qr (N.deg o)) P| ≤
        C (N.deg o) * Real.log (coneR P) ^ 3 / coneR P ^ 2) ∧
    2 * r₁ (N.deg o) ≤ w ∧ 32768 * (2304 * C (N.deg o) + 36) ≤ w

open Classical in
/-- The trial before the tube: within flat distance `3R + 2` of a cone point `o`, `R = √(s/50)`, the cone's trial
with the row `qr (deg o)`; the hub trial elsewhere. -/
def pieceTrial (N : Net) (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) (h₀ : Fin N.V) (qr : ℕ → ConeLabel → ℝ)
    (s : ℝ) : Fin N.V → ℝ :=
  fun x => if h : ∃ o, N.deg o ≠ 6 ∧ edist (N.vtxPt hN o) (N.vtxPt hN x) ≤ ENNReal.ofReal (3 * √(s / 50) + 2)
    then coneTrial N hN f h.choose (qr (N.deg h.choose)) s x else hubTrial N hN f h₀ x

open Classical in
/-- The references on the net: `π/3` on the faces at `h₀`; on a face with a corner within `3R + 1` of a cone point
`o`, the cone's references; `θt` elsewhere. -/
def netRef (N : Net) (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) (h₀ : Fin N.V) (qr : ℕ → ConeLabel → ℝ) (s : ℝ)
    (θt : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ) : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ :=
  fun g j => if ∃ a, N.faceVertex g a = h₀ then π / 3
    else if h : ∃ o, N.deg o ≠ 6 ∧ ∃ a, edist (N.vtxPt hN o) (N.vtxPt hN (N.faceVertex g a)) ≤
        ENNReal.ofReal (3 * √(s / 50) + 1)
      then coneRef N hN f h.choose (qr (N.deg h.choose)) s g j else θt g j

/-! ## Distances -/

theorem edist_le_add_ofReal {x y z : N.FlatPt} {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h1 : edist x y ≤ ENNReal.ofReal r) (h2 : edist y z ≤ ENNReal.ofReal t) :
    edist x z ≤ ENNReal.ofReal (r + t) := by
  rw [ENNReal.ofReal_add hr ht]
  exact (edist_triangle x y z).trans (add_le_add h1 h2)

theorem le_edist_sub {p y x : N.FlatPt} {A ρ : ℝ} (hρ : 0 ≤ ρ) (hA : ρ ≤ A) (h1 : ENNReal.ofReal A ≤ edist p y)
    (h2 : edist y x ≤ ENNReal.ofReal ρ) : ENNReal.ofReal (A - ρ) ≤ edist p x := by
  have e : ENNReal.ofReal A = ENNReal.ofReal (A - ρ) + ENNReal.ofReal ρ := by
    rw [← ENNReal.ofReal_add (by linarith) hρ]
    congr 1
    ring
  have h3 : ENNReal.ofReal (A - ρ) + ENNReal.ofReal ρ ≤ edist p x + ENNReal.ofReal ρ := by
    rw [← e]
    calc ENNReal.ofReal A ≤ edist p y := h1
      _ ≤ edist p x + edist x y := edist_triangle p x y
      _ ≤ edist p x + ENNReal.ofReal ρ := by rw [edist_comm x y]; exact add_le_add le_rfl h2
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h3

/-- Two cone points within `r` of one vertex, `2r < s`, are one. -/
theorem cone_eq (hP : N.IsPrimeSixNet) {s r : ℝ} (hsep : N.FlatConeSeparated s) (hr : 0 ≤ r) (hrs : 2 * r < s)
    {o o' x : Fin N.V} (ho : N.deg o ≠ 6) (ho' : N.deg o' ≠ 6)
    (hx : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal r)
    (hx' : edist (N.vtxPt hP.1 o') (N.vtxPt hP.1 x) ≤ ENNReal.ofReal r) : o = o' := by
  by_contra hne
  have h1 : ENNReal.ofReal s ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 o') := hsep o o' hne ho ho'
  have h2 := edist_le_add_ofReal hr hr hx (by rw [edist_comm]; exact hx')
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 (h1.trans h2)
  linarith

/-- Within `r` of one corner of a face, within `t ≥ r + 1` of every corner. -/
theorem corner_near (hP : N.IsPrimeSixNet) {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) {p : N.FlatPt}
    {r t : ℝ} (hr : 0 ≤ r) (ht : r + 1 ≤ t) {a : Fin 3}
    (ha : edist p (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal r) (b : Fin 3) :
    edist p (N.vtxPt hP.1 (N.faceVertex g b)) ≤ ENNReal.ofReal t := by
  refine (edist_le_add_ofReal hr zero_le_one ha ?_).trans (ENNReal.ofReal_le_ofReal ht)
  rw [ENNReal.ofReal_one]
  exact Collar.edist_faceVertex_le_one hP hg a b

/-- At least `r + 1` from one corner of a face, at least `r` from every corner. -/
theorem corner_far (hP : N.IsPrimeSixNet) {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) {p : N.FlatPt}
    {r : ℝ} (hr : 0 ≤ r) {a : Fin 3} (ha : ENNReal.ofReal (r + 1) ≤ edist p (N.vtxPt hP.1 (N.faceVertex g a)))
    (b : Fin 3) : ENNReal.ofReal r ≤ edist p (N.vtxPt hP.1 (N.faceVertex g b)) := by
  have := le_edist_sub zero_le_one (by linarith) ha
    (by rw [ENNReal.ofReal_one]; exact Collar.edist_faceVertex_le_one hP hg a b)
  simpa using this

/-! ## The trial before the tube -/

theorem pieceTrial_cone (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hs : 2 * (3 * √(s / 50) + 2) < s) (f : N.FlatPt → ℂ) (h₀ : Fin N.V) (qr : ℕ → ConeLabel → ℝ)
    {o x : Fin N.V} (ho : N.deg o ≠ 6)
    (hx : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal (3 * √(s / 50) + 2)) :
    pieceTrial N hP.1 f h₀ qr s x = coneTrial N hP.1 f o (qr (N.deg o)) s x := by
  have h : ∃ o, N.deg o ≠ 6 ∧ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal (3 * √(s / 50) + 2) :=
    ⟨o, ho, hx⟩
  simp only [pieceTrial, dif_pos h]
  rw [cone_eq hP hsep (by positivity) hs h.choose_spec.1 ho h.choose_spec.2 hx]

theorem pieceTrial_hub (hP : N.IsPrimeSixNet) {s : ℝ} (f : N.FlatPt → ℂ) (h₀ : Fin N.V)
    (qr : ℕ → ConeLabel → ℝ) {x : Fin N.V}
    (hx : ∀ o, N.deg o ≠ 6 → ENNReal.ofReal (3 * √(s / 50) + 2) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x)) :
    pieceTrial N hP.1 f h₀ qr s x = hubTrial N hP.1 f h₀ x := by
  have h : ¬∃ o, N.deg o ≠ 6 ∧ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) ≤
      ENNReal.ofReal (3 * √(s / 50) + 2) := fun ⟨o, ho, h⟩ => not_le.2 (hx o ho) h
  simp only [pieceTrial, dif_neg h]

/-! ## The references -/

theorem netRef_hub {hN : N.ClosedOriented} {f : N.FlatPt → ℂ} {h₀ : Fin N.V} {qr : ℕ → ConeLabel → ℝ} {s : ℝ}
    {θt : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ} {g : Fin N.V × Fin N.V × Fin N.V}
    (hg : ∃ a, N.faceVertex g a = h₀) (j : Fin 3) : netRef N hN f h₀ qr s θt g j = π / 3 := by
  simp only [netRef, if_pos hg]

theorem netRef_cone (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hs : 2 * (3 * √(s / 50) + 2) < s) {f : N.FlatPt → ℂ} {h₀ : Fin N.V} {qr : ℕ → ConeLabel → ℝ}
    {θt : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ} {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces)
    (hg0 : ¬∃ a, N.faceVertex g a = h₀) {o : Fin N.V} (ho : N.deg o ≠ 6)
    (hgo : ∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1))
    (j : Fin 3) : netRef N hP.1 f h₀ qr s θt g j = coneRef N hP.1 f o (qr (N.deg o)) s g j := by
  have h : ∃ o, N.deg o ≠ 6 ∧ ∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤
      ENNReal.ofReal (3 * √(s / 50) + 1) := ⟨o, ho, hgo⟩
  simp only [netRef, if_neg hg0, dif_pos h]
  obtain ⟨a, ha⟩ := h.choose_spec.2
  obtain ⟨b, hb⟩ := hgo
  have hR : (0 : ℝ) ≤ 3 * √(s / 50) + 1 := by positivity
  have e : h.choose = o := cone_eq hP hsep (by positivity) hs h.choose_spec.1 ho
    (corner_near hP hg hR (by linarith) ha 0) (corner_near hP hg hR (by linarith) hb 0)
  rw [e]

theorem netRef_tube {hN : N.ClosedOriented} {f : N.FlatPt → ℂ} {h₀ : Fin N.V} {qr : ℕ → ConeLabel → ℝ} {s : ℝ}
    {θt : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ} {g : Fin N.V × Fin N.V × Fin N.V}
    (hg0 : ¬∃ a, N.faceVertex g a = h₀)
    (hgo : ∀ o, N.deg o ≠ 6 → ∀ a,
      ENNReal.ofReal (3 * √(s / 50) + 1) < edist (N.vtxPt hN o) (N.vtxPt hN (N.faceVertex g a)))
    (j : Fin 3) : netRef N hN f h₀ qr s θt g j = θt g j := by
  have h : ¬∃ o, N.deg o ≠ 6 ∧ ∃ a, edist (N.vtxPt hN o) (N.vtxPt hN (N.faceVertex g a)) ≤
      ENNReal.ofReal (3 * √(s / 50) + 1) := fun ⟨o, ho, a, ha⟩ => not_le.2 (hgo o ho a) ha
  simp only [netRef, if_neg hg0, dif_neg h]

/-! ## The scale and the distances between the pieces -/

/-- At `s = 50 w^24`, `w ≥ 2`: `R = √(s/50) ≥ 4096`, `s ≥ 328050`, two cone regions of radius `3R + 2` are apart,
and the hub's region of radius `200` is apart from the cones'. -/
theorem net_scale {s w : ℝ} (hs : s = 50 * w ^ 24) (hw : 2 ≤ w) :
    4096 ≤ √(s / 50) ∧ 328050 ≤ s ∧ 2 * (3 * √(s / 50) + 2) < s ∧ 3 * √(s / 50) + 2 + 200 < s / 8 := by
  obtain ⟨hRw, -, hs', -⟩ := cone_scale hs hw
  have hw12 : 4096 ≤ w ^ 12 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hw 12
    norm_num at this
    linarith
  have hR : 4096 ≤ √(s / 50) := hRw ▸ hw12
  have hsR : s = 50 * √(s / 50) ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]
    ring
  refine ⟨hR, hs', ?_, ?_⟩ <;> nlinarith

/-- A pin is within `1` of `h₀`. -/
theorem edist_pin_le (hP : N.IsPrimeSixNet) {h₀ p : Fin N.V} (hp : N.adjB h₀ p = true) :
    edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 p) ≤ ENNReal.ofReal 1 := by
  rw [ENNReal.ofReal_one]
  by_cases e : h₀ = p
  · rw [e, edist_self]
    exact zero_le_one
  · exact edist_vtxPt_le_one hP ((graph_adj_iff_adjB N h₀ p).2 ⟨e, hp⟩)

/-- Within `r` of `h₀`, `3R + 2 + r < s/8`: more than `3R + 2` from every cone point. -/
theorem cone_far_of_hub (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {s : ℝ}
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {r : ℝ} (hr : 0 ≤ r) (hrs : 3 * √(s / 50) + 2 + r < s / 8) {x : Fin N.V}
    (hx : edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal r) {o : Fin N.V} (ho : N.deg o ≠ 6) :
    ENNReal.ofReal (3 * √(s / 50) + 2) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) := by
  have hR := Real.sqrt_nonneg (s / 50)
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    (le_edist_sub hr (by linarith) (hfar o ho) hx)

/-- Within `3R + 1` of a cone point `o`: at least `3R + 1` from every other cone point. -/
theorem cone_far_of_cone (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hs : 2 * (3 * √(s / 50) + 2) < s) {o o' v : Fin N.V} (ho : N.deg o ≠ 6) (ho' : N.deg o' ≠ 6) (hne : o' ≠ o)
    (hv : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)) :
    ENNReal.ofReal (3 * √(s / 50) + 1) ≤ edist (N.vtxPt hP.1 o') (N.vtxPt hP.1 v) := by
  have hR := Real.sqrt_nonneg (s / 50)
  have h0 : ENNReal.ofReal s ≤ edist (N.vtxPt hP.1 o') (N.vtxPt hP.1 o) := hsep o' o hne ho' ho
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (le_edist_sub (by positivity) (by linarith) h0 hv)

/-- A face with a corner within `3R + 1` of a cone point has no corner `h₀`. -/
theorem not_hub_of_cone (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {s : ℝ}
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    (hsc : 3 * √(s / 50) + 2 + 200 < s / 8) {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) {o : Fin N.V}
    (ho : N.deg o ≠ 6) {b : Fin 3}
    (hb : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g b)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)) :
    ¬∃ a, N.faceVertex g a = h₀ := by
  rintro ⟨a, ha⟩
  have hR := Real.sqrt_nonneg (s / 50)
  have h1 := corner_near hP hg (by positivity) le_rfl hb a
  rw [ha] at h1
  have h2 := (hfar o ho).trans h1
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  linarith

/-! ## The trial on the pieces' regions -/

/-- Within `200` of `h₀` the trial is the hub trial. -/
theorem pieceTrial_near_hub (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {s : ℝ}
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    (hsc : 3 * √(s / 50) + 2 + 200 < s / 8) (f : N.FlatPt → ℂ) (qr : ℕ → ConeLabel → ℝ) {x : Fin N.V}
    (hx : edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal 200) :
    pieceTrial N hP.1 f h₀ qr s x = hubTrial N hP.1 f h₀ x :=
  pieceTrial_hub hP f h₀ qr fun _ ho => cone_far_of_hub hP hfar (by norm_num) hsc hx ho

/-- **(T0)**: the trial is `0` at `h₀` and at the pins. -/
theorem pieceTrial_pins (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {s : ℝ}
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    (hsc : 3 * √(s / 50) + 2 + 200 < s / 8) (f : N.FlatPt → ℂ) (qr : ℕ → ConeLabel → ℝ) :
    pieceTrial N hP.1 f h₀ qr s h₀ = 0 ∧ ∀ p, N.adjB h₀ p = true → pieceTrial N hP.1 f h₀ qr s p = 0 := by
  refine ⟨?_, fun p hp => ?_⟩
  · rw [pieceTrial_near_hub hP hfar hsc f qr (by rw [edist_self]; exact zero_le _), hubTrial_eq, if_pos (Or.inl rfl)]
  · rw [pieceTrial_near_hub hP hfar hsc f qr ((edist_pin_le hP hp).trans (ENNReal.ofReal_le_ofReal (by norm_num))),
      hubTrial_eq, if_pos (Or.inr hp)]

/-- The angles of a function at a face depend only on its values at the corners. -/
theorem angle_congr {q q' : Fin N.V → ℝ} {g : Fin N.V × Fin N.V × Fin N.V}
    (h : ∀ a, q (N.faceVertex g a) = q' (N.faceVertex g a)) (j : Fin 3) : N.angle q g j = N.angle q' g j := by
  simp only [Net.angle, h]

/-! ## The references on every face -/

/-- **(T1), the face sums**: the references sum to `π` on every face, for any `θt` that does on the faces with no
corner `h₀` and every corner farther than `3R + 1` from every cone point. -/
theorem netRef_sum (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) {θt : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ}
    (hθt : ∀ g ∈ N.faces, (¬∃ a, N.faceVertex g a = h₀) → (∀ o, N.deg o ≠ 6 → ∀ a,
      ENNReal.ofReal (3 * √(s / 50) + 1) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a))) →
      ∑ j, θt g j = π)
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) : ∑ j, netRef N hP.1 f h₀ qr s θt g j = π := by
  obtain ⟨-, -, hs2, -⟩ := net_scale hs hw
  by_cases h0 : ∃ a, N.faceVertex g a = h₀
  · simp only [netRef_hub h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  by_cases hc : ∃ o, N.deg o ≠ 6 ∧ ∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤
      ENNReal.ofReal (3 * √(s / 50) + 1)
  · obtain ⟨o, ho, hgo⟩ := hc
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hrows o ho
    simp only [netRef_cone hP hsep hs2 hg h0 ho hgo]
    exact ((cone_assembly hP hV hU hsep hfar ho h1 h2 h3 h4 h5 hs hw h6 h7).2.2.1 g hg hgo).1
  · push Not at hc
    simp only [netRef_tube h0 hc]
    exact hθt g hg h0 hc

/-- **(T2) near a cone point**: within `3R + 1` of a cone point the defect of the references is the sum of the
cones' loads, for any `θt`. -/
theorem netRef_defect_cone (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) (θt : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ) {o v : Fin N.V} (ho : N.deg o ≠ 6)
    (hv : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)) :
    cornerStar N (netRef N hP.1 f h₀ qr s θt) v - 2 * π =
      ∑ o ∈ Finset.univ.filter (fun o => N.deg o ≠ 6), coneLoad N hP.1 f o (qr (N.deg o)) s v := by
  obtain ⟨-, -, hs2, hsc⟩ := net_scale hs hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hrows o ho
  obtain ⟨-, -, -, -, he, -, -⟩ := cone_assembly hP hV hU hsep hfar ho h1 h2 h3 h4 h5 hs hw h6 h7
  have hstar : cornerStar N (netRef N hP.1 f h₀ qr s θt) v = cornerStar N (coneRef N hP.1 f o (qr (N.deg o)) s) v := by
    refine cornerStar_congr fun g hg j hj => ?_
    have hgo : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g j)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1) := by
      rw [hj]
      exact hv
    exact netRef_cone hP hsep hs2 hg (not_hub_of_cone hP hfar hsc hg ho hgo) ho ⟨j, hgo⟩ j
  rw [hstar, he v hv, Finset.sum_eq_single_of_mem o (Finset.mem_filter.2 ⟨Finset.mem_univ o, ho⟩)]
  intro o' ho' hne
  have ho'6 : N.deg o' ≠ 6 := (Finset.mem_filter.1 ho').2
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hrows o' ho'6
  exact (cone_assembly hP hV hU hsep hfar ho'6 k1 k2 k3 k4 k5 hs hw k6 k7).2.2.2.2.2.1 v
    (Or.inr (cone_far_of_cone hP hsep hs2 ho ho'6 hne hv))

/-- **(T2) away from the cone points**: farther than `3R + 1` from every cone point the cones' loads vanish, and the
references' star is that of `π/3` on the faces at `h₀` and `θt` elsewhere, for any `θt` equal to `f`'s chord angles
on the faces with a corner within `3R + 1` of a cone point and every corner at least `3R` from it. -/
theorem netRef_star_far (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) {θt : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ}
    (hθt : ∀ g ∈ N.faces, ∀ o, N.deg o ≠ 6 →
      (∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)) →
      (∀ a, ENNReal.ofReal (3 * √(s / 50)) ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a))) →
      ∀ j, θt g j = chordAngle (fun v => f (N.vtxPt hP.1 v)) g j)
    {v : Fin N.V}
    (hv : ∀ o, N.deg o ≠ 6 → ENNReal.ofReal (3 * √(s / 50) + 1) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v)) :
    (∑ o ∈ Finset.univ.filter (fun o => N.deg o ≠ 6), coneLoad N hP.1 f o (qr (N.deg o)) s v) = 0 ∧
      cornerStar N (netRef N hP.1 f h₀ qr s θt) v =
        cornerStar N (fun g j => if ∃ a, N.faceVertex g a = h₀ then π / 3 else θt g j) v := by
  obtain ⟨-, -, hs2, -⟩ := net_scale hs hw
  have hR := Real.sqrt_nonneg (s / 50)
  refine ⟨Finset.sum_eq_zero fun o ho => ?_, cornerStar_congr fun g hg j hj => ?_⟩
  · have ho6 : N.deg o ≠ 6 := (Finset.mem_filter.1 ho).2
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hrows o ho6
    exact (cone_assembly hP hV hU hsep hfar ho6 k1 k2 k3 k4 k5 hs hw k6 k7).2.2.2.2.2.1 v (Or.inr (hv o ho6).le)
  by_cases h0 : ∃ a, N.faceVertex g a = h₀
  · rw [netRef_hub h0, if_pos h0]
  rw [if_neg h0]
  by_cases hc : ∃ o, N.deg o ≠ 6 ∧ ∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤
      ENNReal.ofReal (3 * √(s / 50) + 1)
  · obtain ⟨o, ho, hgo⟩ := hc
    -- every corner is within `1` of `v`, so at least `3R` from `o`
    have hall : ∀ a, ENNReal.ofReal (3 * √(s / 50)) ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) := by
      intro a
      have hvj : ENNReal.ofReal (3 * √(s / 50) + 1) ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g j)) := by
        rw [hj]
        exact (hv o ho).le
      exact corner_far hP hg (by positivity) hvj a
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hrows o ho
    rw [netRef_cone hP hsep hs2 hg h0 ho hgo,
      (cone_assembly hP hV hU hsep hfar ho k1 k2 k3 k4 k5 hs hw k6 k7).2.1 g hall j, hθt g hg o ho hgo hall j]
  · push Not at hc
    rw [netRef_tube h0 hc]

/-! ## `f`'s chord angles away from the cone points -/

/-- On a face with no corner `h₀` and every corner farther than `3R + 1` from every cone point, `f`'s chord angles sum
to `π`: by (H2) within `199` of `h₀`, by (Fs) beyond. -/
theorem chordAngle_sum_of_far (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {w : ℝ} (hs : s = 50 * w ^ 24) (hw : 2 ≤ w) {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces)
    (h0 : ¬∃ a, N.faceVertex g a = h₀)
    (hc : ∀ o, N.deg o ≠ 6 → ∀ a,
      ENNReal.ofReal (3 * √(s / 50) + 1) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a))) :
    ∑ j, chordAngle (fun v => f (N.vtxPt hP.1 v)) g j = π := by
  obtain ⟨hR, hs', -, -⟩ := net_scale hs hw
  have h3 : (0 : ℝ) < √3 := by positivity
  have h32 : √3 < 2 := DiscBound.sqrt_three_lt_two
  by_cases hh : ∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal 199
  · have e := (hub_assembly hP hU hs' hsep hfar).2.2.2.2.1 g hg hh
    simpa only [hubRef_eq, if_neg h0] using e
  push Not at hh
  obtain ⟨hc', he', hh'⟩ := disc_of_far hP hsep (by linarith) (x := N.faceVertex g 0) (h₀ := h₀)
    (fun c hc6 => by
      rw [edist_comm]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (hc c hc6 0).le)
    (by
      rw [edist_comm]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (hh 0).le)
  exact face_sum_at hU (ρ := 40) (by norm_num) hc' he' hh' hg rfl

/-- At a free vertex farther than `3R + 1` from every cone point, the star of the hub references is flat: by (H2)
within `199` of `h₀`, by (Fs) beyond, where the hub references are `f`'s chord angles. -/
theorem hubRef_star_flat (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {w : ℝ} (hs : s = 50 * w ^ 24) (hw : 2 ≤ w) {v : Fin N.V} (hv0 : v ≠ h₀) (hvp : N.adjB h₀ v = false)
    (hv : ∀ o, N.deg o ≠ 6 → ENNReal.ofReal (3 * √(s / 50) + 1) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v)) :
    cornerStar N (hubRef N hP.1 f h₀) v = 2 * π := by
  obtain ⟨hR, hs', -, -⟩ := net_scale hs hw
  have h3 : (0 : ℝ) < √3 := by positivity
  have h32 : √3 < 2 := DiscBound.sqrt_three_lt_two
  by_cases hB : edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 v) ≤ ENNReal.ofReal 199
  · exact (hub_assembly hP hU hs' hsep hfar).2.2.2.2.2.1 v hB hv0 hvp
  push Not at hB
  obtain ⟨hc', he', hh'⟩ := disc_of_far hP hsep (by linarith) (x := v) (h₀ := h₀)
    (fun c hc6 => by
      rw [edist_comm]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (hv c hc6).le)
    (by
      rw [edist_comm]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hB.le)
  rw [← star_flat_at hU (ρ := 40) (by norm_num) hc' he' hh']
  refine cornerStar_congr fun g hg j hj => ?_
  have h0 : ¬∃ a, N.faceVertex g a = h₀ := by
    rintro ⟨a, ha⟩
    have h1 := Collar.edist_faceVertex_le_one hP hg a j
    rw [ha, hj, ← ENNReal.ofReal_one] at h1
    exact absurd (h1.trans (ENNReal.ofReal_le_ofReal (by norm_num))) (not_le.2 hB)
  rw [hubRef_eq, if_neg h0]

/-! ## The short case: no long tube -/

/-- **(T1), the face sums, when `C*` is short**: with `θt` the chord angles of `f`, the references sum to `π` on
every face. -/
theorem netRef_sum_short (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) :
    ∑ j, netRef N hP.1 f h₀ qr s (chordAngle fun v => f (N.vtxPt hP.1 v)) g j = π :=
  netRef_sum hP hV hU hsep hfar hrows hs hw
    (fun _ hg' h0 hc => chordAngle_sum_of_far hP hU hsep hfar hs hw hg' h0 hc) hg

/-- **(T1), the pieces, when `C*` is short**: on a face with a corner within `3R + 1` of a cone point `o`, the trial's
angles are `coneTrial`'s and the references are `coneRef`; on a face with a corner within `199` of `h₀`, the hub
trial's and `hubRef`; on a face with no corner `h₀` or a pin and every corner farther than `3R + 1` from every cone
point, `qOut`'s and `f`'s chord angles. -/
theorem net_pieces_short (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) :
    (∀ o, N.deg o ≠ 6 → ∀ g ∈ N.faces,
      (∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)) →
      ∀ j, N.angle (pieceTrial N hP.1 f h₀ qr s) g j = N.angle (coneTrial N hP.1 f o (qr (N.deg o)) s) g j ∧
        netRef N hP.1 f h₀ qr s (chordAngle fun v => f (N.vtxPt hP.1 v)) g j =
          coneRef N hP.1 f o (qr (N.deg o)) s g j) ∧
    (∀ g ∈ N.faces, (∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal 199) →
      ∀ j, N.angle (pieceTrial N hP.1 f h₀ qr s) g j = N.angle (hubTrial N hP.1 f h₀) g j ∧
        netRef N hP.1 f h₀ qr s (chordAngle fun v => f (N.vtxPt hP.1 v)) g j = hubRef N hP.1 f h₀ g j) ∧
    ∀ g ∈ N.faces, (∀ a, N.faceVertex g a ≠ h₀ ∧ N.adjB h₀ (N.faceVertex g a) = false) →
      (∀ o, N.deg o ≠ 6 → ∀ a,
        ENNReal.ofReal (3 * √(s / 50) + 1) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a))) →
      ∀ j, N.angle (pieceTrial N hP.1 f h₀ qr s) g j = N.angle (DiscBound.qOut hP.1 f) g j ∧
        netRef N hP.1 f h₀ qr s (chordAngle fun v => f (N.vtxPt hP.1 v)) g j =
          chordAngle (fun v => f (N.vtxPt hP.1 v)) g j := by
  obtain ⟨-, -, hs2, hsc⟩ := net_scale hs hw
  have hR := Real.sqrt_nonneg (s / 50)
  refine ⟨fun o ho g hg hgo j => ⟨angle_congr (fun b => ?_) j, ?_⟩, fun g hg hh j => ⟨angle_congr (fun b => ?_) j, ?_⟩,
    fun g hg hgp hgc j => ⟨angle_congr (fun b => ?_) j, ?_⟩⟩
  · obtain ⟨a, ha⟩ := hgo
    exact pieceTrial_cone hP hsep hs2 f h₀ qr ho (corner_near hP hg (by positivity) (by linarith) ha b)
  · exact netRef_cone hP hsep hs2 hg (not_hub_of_cone hP hfar hsc hg ho hgo.choose_spec) ho hgo j
  · obtain ⟨a, ha⟩ := hh
    exact pieceTrial_near_hub hP hfar hsc f qr (corner_near hP hg (by norm_num) (by norm_num) ha b)
  · by_cases h0 : ∃ a, N.faceVertex g a = h₀
    · rw [netRef_hub h0, hubRef_eq, if_pos h0]
    · obtain ⟨a, ha⟩ := hh
      have hfar' : ∀ o, N.deg o ≠ 6 → ∀ b,
          ENNReal.ofReal (3 * √(s / 50) + 1) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g b)) := by
        intro o ho b
        exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
          (cone_far_of_hub hP hfar (by norm_num) hsc (corner_near hP hg (by norm_num) (by norm_num) ha b) ho)
      rw [netRef_tube h0 hfar', hubRef_eq, if_neg h0]
  · obtain ⟨hb0, hbp⟩ := hgp b
    by_cases h : ∃ o, N.deg o ≠ 6 ∧ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g b)) ≤
        ENNReal.ofReal (3 * √(s / 50) + 2)
    · obtain ⟨o, ho, hx⟩ := h
      obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hrows o ho
      rw [pieceTrial_cone hP hsep hs2 f h₀ qr ho hx]
      exact (cone_assembly hP hV hU hsep hfar ho k1 k2 k3 k4 k5 hs hw k6 k7).1 _
        ((ENNReal.ofReal_le_ofReal (by linarith)).trans (hgc o ho b).le)
    · push Not at h
      rw [pieceTrial_hub hP f h₀ qr h, hubTrial_eq, if_neg (by rintro (e | e) <;> simp_all)]
  · exact netRef_tube (fun ⟨a, ha⟩ => (hgp a).1 ha) hgc j

/-- **(T2) when `C*` is short**: at every free vertex the defect of the references is the sum of the cones' loads. -/
theorem netRef_defect_short (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) {v : Fin N.V} (hv0 : v ≠ h₀) (hvp : N.adjB h₀ v = false) :
    cornerStar N (netRef N hP.1 f h₀ qr s (chordAngle fun v => f (N.vtxPt hP.1 v))) v - 2 * π =
      ∑ o ∈ Finset.univ.filter (fun o => N.deg o ≠ 6), coneLoad N hP.1 f o (qr (N.deg o)) s v := by
  by_cases hA : ∃ o, N.deg o ≠ 6 ∧ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)
  · obtain ⟨o, ho, hov⟩ := hA
    exact netRef_defect_cone hP hV hU hsep hfar hrows hs hw _ ho hov
  push Not at hA
  obtain ⟨hz, hstar⟩ := netRef_star_far hP hV hU hsep hfar hrows hs hw (fun _ _ _ _ _ _ _ => rfl) hA
  rw [hz, hstar, sub_eq_zero]
  exact hubRef_star_flat hP hU hsep hfar hs hw hv0 hvp hA

end

end FixedSep.NetTrial
