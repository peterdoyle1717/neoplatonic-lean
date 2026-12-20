import IdealPrime.NonprimeTwoCuspAngle
import IdealPrime.NonprimeUnitFaceFoot

/-! Face geometry in the cyclic order specified by an actual link arc. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FiniteRadius

private theorem cycle_face_normal (a b c : Fin 4 → ℝ) :
    faceNormal b c a = faceNormal a b c := by
  funext j
  have hdet (z : Fin 4 → ℝ) : det4 b c a z = det4 a b c z := by
    simp only [FixedSep.Tests.det4_eq]
    ring
  simp only [faceNormal,hdet]

theorem ideal_outward_normal_cycle {N : Net} (R : IdealRealization N) (a b c : Fin N.V) :
    idealFaceOutwardNormal R (b,c,a) = idealFaceOutwardNormal R (a,b,c) := by
  simp only [idealFaceOutwardNormal,cycle_face_normal]

theorem ideal_outward_apex_cycle {N : Net} (R : IdealRealization N) (a b c : Fin N.V) :
    outwardApex (R.vec b) (R.vec c) (R.vec a) (idealFaceOutwardNormal R (b,c,a)) =
      outwardApex (R.vec a) (R.vec b) (R.vec c) (idealFaceOutwardNormal R (a,b,c)) := by
  rw [ideal_outward_normal_cycle]
  simp only [outwardApex]
  congr 2
  abel

theorem arc_face_edges {N : Net} (hN : N.ClosedOriented) {a b c : Fin N.V}
    (harc : (b,c) ∈ N.linkArcs a) : N.graph.Adj a b ∧ N.graph.Adj b c ∧ N.graph.Adj c a := by
  rcases (mem_linkArcs_iff hN).mp harc with hf | hf | hf
  · exact face_adj hN hf
  · obtain ⟨hca,hab,hbc⟩ := face_adj hN hf
    exact ⟨hab,hbc,hca⟩
  · obtain ⟨hbc,hca,hab⟩ := face_adj hN hf
    exact ⟨hab,hbc,hca⟩

theorem ideal_arc_face_normal_data {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R) {a b c : Fin N.V}
    (harc : (b,c) ∈ N.linkArcs a) :
    let m := faceNormal (R.vec a) (R.vec b) (R.vec c)
    FixedSep.mink m m = 2 ∧ FixedSep.mink m (R.vec a) = 0 ∧
      FixedSep.mink m (R.vec b) = 0 ∧ FixedSep.mink m (R.vec c) = 0 := by
  intro m
  rcases (mem_linkArcs_iff hN).mp harc with hf | hf | hf
  · exact ideal_face_normal_data hN R hR (f := (a,b,c)) hf
  · have h := ideal_face_normal_data hN R hR (f := (c,a,b)) hf
    dsimp only at h
    rw [cycle_face_normal (R.vec b) (R.vec c) (R.vec a),
      cycle_face_normal (R.vec a) (R.vec b) (R.vec c)] at h
    exact ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩
  · have h := ideal_face_normal_data hN R hR (f := (b,c,a)) hf
    dsimp only at h
    rw [cycle_face_normal (R.vec a) (R.vec b) (R.vec c)] at h
    exact ⟨h.1,h.2.2.2,h.2.1,h.2.2.1⟩

theorem ideal_arc_face_outward_normal {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R) {a b c : Fin N.V}
    (harc : (b,c) ∈ N.linkArcs a) :
    let n := idealFaceOutwardNormal R (a,b,c)
    FixedSep.mink n n = 1 ∧ FixedSep.mink (R.vec a) n = 0 ∧
      FixedSep.mink (R.vec b) n = 0 ∧ FixedSep.mink (R.vec c) n = 0 ∧
      ∀ x, OffFace (a,b,c) x → FixedSep.mink n (R.vec x) < 0 := by
  intro n
  rcases (mem_linkArcs_iff hN).mp harc with hf | hf | hf
  · exact ideal_face_outward_normal hN R hR hf
  · have h := ideal_face_outward_normal hN R hR hf
    dsimp only at h
    rw [ideal_outward_normal_cycle R b c a,ideal_outward_normal_cycle R a b c] at h
    refine ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.1,?_⟩
    intro x hx
    exact h.2.2.2.2 x ⟨hx.2.2,hx.1,hx.2.1⟩
  · have h := ideal_face_outward_normal hN R hR hf
    dsimp only at h
    rw [ideal_outward_normal_cycle R a b c] at h
    refine ⟨h.1,h.2.2.2.1,h.2.1,h.2.2.1,?_⟩
    intro x hx
    exact h.2.2.2.2 x ⟨hx.2.1,hx.2.2,hx.1⟩

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn FiniteRadius

set_option maxHeartbeats 600000 in
theorem ideal_arc_face_edge_cusp_frame {N : Net} (hN : N.ClosedOriented) (R : IdealRealization N)
    (hR : FixedSep.StrictlyConvex R) {b a c : Fin N.V} (hac : (a,c) ∈ N.linkArcs b) :
    let B := R.vec b
    let A := R.vec a
    let C := R.vec c
    let e₁ := (1/2 : ℝ) • (C-B-A)
    let e₂ := (1/2 : ℝ) • faceNormal B A C
    CuspFrame B A e₁ e₂ ∧ chart B e₁ e₂ C = 1 ∧
      (Real.sqrt 2)⁻¹ • (C-B-A) = Real.sqrt 2 • e₁ ∧
      idealFaceOutwardNormal R (b,a,c) = (-Real.sqrt 2) • e₂ := by
  intro B A C e₁ e₂
  let M := faceNormal B A C
  obtain ⟨hM,hMB,hMA,hMC⟩ := ideal_arc_face_normal_data hN R hR hac
  change FixedSep.mink M M = 2 at hM
  change FixedSep.mink M B = 0 at hMB
  change FixedSep.mink M A = 0 at hMA
  change FixedSep.mink M C = 0 at hMC
  obtain ⟨hba,hac',hcb⟩ := arc_face_edges hN hac
  have hBB : FixedSep.mink B B = 0 := R.null b
  have hAA : FixedSep.mink A A = 0 := R.null a
  have hCC : FixedSep.mink C C = 0 := R.null c
  have hBA : FixedSep.mink B A = -1 := R.equilateral _ _ hba
  have hBC : FixedSep.mink B C = -1 := R.equilateral _ _ hcb.symm
  have hAC : FixedSep.mink A C = -1 := R.equilateral _ _ hac'
  have hBe₁ : FixedSep.mink B e₁ = 0 := by
    simp only [FixedSep.mink,e₁,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at hBA hBC hBB ⊢
    linear_combination (hBC-hBB-hBA)/2
  have hAe₁ : FixedSep.mink A e₁ = 0 := by
    simp only [FixedSep.mink,e₁,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at hBA hAC hAA ⊢
    linear_combination (hAC-hBA-hAA)/2
  have hBe₂ : FixedSep.mink B e₂ = 0 := by
    change FixedSep.mink B ((1/2 : ℝ) • M) = 0
    rw [mink_smul_right,mink_comm B M,hMB,mul_zero]
  have hAe₂ : FixedSep.mink A e₂ = 0 := by
    change FixedSep.mink A ((1/2 : ℝ) • M) = 0
    rw [mink_smul_right,mink_comm A M,hMA,mul_zero]
  have he₁e₁ : FixedSep.mink e₁ e₁ = 1/2 := by
    simp only [FixedSep.mink,e₁,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at hBA hBC hAC hBB hAA hCC ⊢
    linear_combination (hCC+hBB+hAA-2*hBC-2*hAC+2*hBA)/4
  have he₂e₂ : FixedSep.mink e₂ e₂ = 1/2 := by
    change FixedSep.mink ((1/2 : ℝ) • M) ((1/2 : ℝ) • M) = _
    rw [mink_smul_right,mink_comm ((1/2 : ℝ) • M) M,mink_smul_right,hM]
    norm_num
  have he₁e₂ : FixedSep.mink e₁ e₂ = 0 := by
    change FixedSep.mink e₁ ((1/2 : ℝ) • M) = 0
    rw [mink_smul_right,mink_comm e₁ M]
    simp only [FixedSep.mink,e₁,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at hMB hMA hMC ⊢
    linear_combination (hMC-hMB-hMA)/4
  have hdet : det4 B A e₁ e₂ = 1/2 := by
    have hDM : det4 B A C M = 2 := (mink_faceNormal B A C M).symm.trans hM
    have hE : det4 B A e₁ e₂ = (1/4)*det4 B A C M := by
      change det4 B A ((1/2 : ℝ) • (C-B-A)) ((1/2 : ℝ) • M) = _
      simp only [det4_eq,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      ring
    rw [hE,hDM]
    norm_num
  have hCe₁ : FixedSep.mink C e₁ = 1 := by
    simp only [FixedSep.mink,e₁,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at hBC hAC hCC ⊢
    linear_combination (hCC-hBC-hAC)/2
  have hCe₂ : FixedSep.mink C e₂ = 0 := by
    change FixedSep.mink C ((1/2 : ℝ) • M) = 0
    rw [mink_smul_right,mink_comm C M,hMC,mul_zero]
  have htBC : ht B C = 1 := by rw [ht,mink_comm C B,hBC,neg_neg]
  have hroot : Real.sqrt 2 * (1/2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    have hp := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
    field_simp [hp.ne']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨⟨hBB,hAA,hBA,hBe₁,hBe₂,hAe₁,hAe₂,he₁e₁,he₂e₂,he₁e₂,by rw [hdet]; norm_num⟩,
    ?_,?_,?_⟩
  · apply Complex.ext <;> simp [chart,htBC,hCe₁,hCe₂]
  · change _ = Real.sqrt 2 • ((1/2 : ℝ) • (C-B-A))
    rw [smul_smul,hroot]
  · change (-(Real.sqrt 2)⁻¹) • M = (-Real.sqrt 2) • ((1/2 : ℝ) • M)
    rw [smul_smul,neg_mul,hroot]

theorem ideal_degree_four_arc_edge_supports {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R) {b a c u : Fin N.V}
    (hac : (a,c) ∈ N.linkArcs b) (hua : (u,a) ∈ N.linkArcs b)
    (hLa : N.linkCycleB a = true) (hLb : N.linkCycleB b = true)
    (ha : N.deg a = 4) (hb : N.deg b = 4) :
    let B := R.vec b
    let A := R.vec a
    let C := R.vec c
    let m := (Real.sqrt 2)⁻¹ • (C-B-A)
    let n := idealFaceOutwardNormal R (b,a,c)
    ∃ s t : ℝ, 0 < s ∧ s^2+t^2 = 1 ∧ -(1/2 : ℝ) ≤ t ∧
      ∀ x ∈ idealUnitCore R, FixedSep.mink n x ≤ 0 ∧ FixedSep.mink ((-s) • m+(-t) • n) x ≤ 0 := by
  intro B A C m n
  let e₁ := (1/2 : ℝ) • (C-B-A)
  let e₂ := (1/2 : ℝ) • faceNormal B A C
  obtain ⟨hF,hZC,hm,hn⟩ := ideal_arc_face_edge_cusp_frame hN R hR hac
  change CuspFrame B A e₁ e₂ at hF
  change m = Real.sqrt 2 • e₁ at hm
  change n = (-Real.sqrt 2) • e₂ at hn
  let Z (i : Fin N.V) := chart B e₁ e₂ (R.vec i)
  change Z c = 1 at hZC
  let w := Z u
  let s := w.im
  let t := w.re
  have hang := ideal_degree_four_edge_wedge hN R hR hF hLa hLb ha hb hac hua
  change ‖(starRingEnd ℂ) (Z c)*w‖ = 1 ∧
    0 < ((starRingEnd ℂ) (Z c)*w).im ∧ -(1/2 : ℝ) ≤ ((starRingEnd ℂ) (Z c)*w).re at hang
  rw [hZC,map_one,one_mul] at hang
  have hs : 0 < s := hang.2.1
  have hst : s^2+t^2 = 1 := by
    have he : ‖w‖^2 = (1 : ℝ)^2 := congrArg (fun x : ℝ => x^2) hang.1
    rw [Complex.sq_norm,Complex.normSq_apply,one_pow] at he
    simpa [s,t,pow_two,add_comm] using he
  let n₂ := (-s) • m+(-t) • n
  refine ⟨s,t,hs,hst,hang.2.2,?_⟩
  obtain ⟨_,hBn,hAn,hCn,hoff⟩ := ideal_arc_face_outward_normal hN R hR hac
  have hs₁ (i : Fin N.V) : FixedSep.mink n (R.vec i) ≤ 0 := by
    by_cases hi : OffFace (b,a,c) i
    · exact (hoff i hi).le
    · simp only [OffFace,not_and_or,not_not] at hi
      rcases hi with rfl | rfl | rfl
      · exact ((mink_comm _ _).trans hBn).le
      · exact ((mink_comm _ _).trans hAn).le
      · exact ((mink_comm _ _).trans hCn).le
  obtain ⟨d,hcd⟩ := exists_linkArcs_of_end hN hac
  obtain ⟨u',hdu'⟩ := exists_linkArcs_of_end hN hcd
  have hau' := (degree_four_link_close hN hLb hb hac hcd hdu').1
  have hdu : (d,u) ∈ N.linkArcs b := (linkArcs_end_unique hN hau' hua) ▸ hdu'
  obtain ⟨_,_,_,_,hori,hHull⟩ := ideal_degree_four_cusp_hull hN R hR hF hLb hb hac hcd hdu
  change 0 < orient 0 (Z c) w at hori
  have hs₂ (i : Fin N.V) : FixedSep.mink n₂ (R.vec i) ≤ 0 := by
    have htrans (X : Fin 4 → ℝ) : FixedSep.mink n₂ X =
        -s*(Real.sqrt 2)*FixedSep.mink X e₁ + t*(Real.sqrt 2)*FixedSep.mink X e₂ := by
      simp only [n₂,hm,hn,mink_add_l,mink_smul_l,mink_comm e₁ X,mink_comm e₂ X]
      ring
    by_cases hi : i = b
    · subst i
      change FixedSep.mink n₂ B ≤ 0
      rw [htrans,hF.l1,hF.l2]
      norm_num
    have hht : 0 < ht B (R.vec i) := by
      simpa only [B,ht,aV,mink_comm] using aV_pos hN hR hi
    have hset : Z i ∈ convexHull ℝ ({0,Z c,Z c+w,w} : Set ℂ) := hHull i hi
    have hprod := ((mem_cusp_parallelogram_iff hori.ne').mp hset).2.2.2
    have hor := nonneg_of_mul_nonneg_right hprod hori
    have hpoly : orient w 0 (Z i) = s*(Z i).re - t*(Z i).im := by
      simp [orient,s,t]
      ring
    rw [htrans,chart_re hht.ne',chart_im hht.ne']
    change -s*Real.sqrt 2*(ht B (R.vec i)*(Z i).re) +
      t*Real.sqrt 2*(ht B (R.vec i)*(Z i).im) ≤ 0
    rw [hpoly] at hor
    nlinarith only [mul_nonneg (show 0 ≤ Real.sqrt 2 * ht B (R.vec i) by positivity) hor]
  exact fun x hx => ⟨ideal_unit_core_support R n hs₁ x hx,ideal_unit_core_support R n₂ hs₂ x hx⟩

theorem ideal_second_branch_lift_arc_contact {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R) {i j l : Fin N.V}
    (hjl : (j,l) ∈ N.linkArcs i) (hLi : N.linkCycleB i = true) (hLj : N.linkCycleB j = true)
    (hi : N.deg i = 4) (hj : N.deg j = 4)
    {a b d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hde : d ≤ e)
    (hpos : 0 < d+e) :
    let A := R.vec i
    let B := R.vec j
    let C := R.vec l
    let D := outwardApex A B C (idealFaceOutwardNormal R (i,j,l))
    let E := reflectedApex A B D C
    let X := a • A + b • B + d • D + e • E
    let u := a+d+e
    let v := b+d+e
    let height := Real.sqrt (2*u*v)
    let q := height⁻¹ • (u • A+v • B)
    q ∈ idealUnitCore R ∧ ∀ x ∈ idealUnitCore R,
      height ≤ -FixedSep.mink X x ∧ (-FixedSep.mink X x = height ↔ x = q) := by
  intro A B C D E X u v height q
  let n := idealFaceOutwardNormal R (i,j,l)
  let k := Real.sqrt (3/2)
  let r := Real.sqrt 2
  let m : Fin 4 → ℝ := r⁻¹ • (C-A-B)
  obtain ⟨o,hlo⟩ := exists_linkArcs_of_end hN hjl
  obtain ⟨p,hop⟩ := exists_linkArcs_of_end hN hlo
  have hpj := (degree_four_link_close hN hLi hi hjl hlo hop).1
  obtain ⟨s,t,hs,hst,ht,hsupp⟩ :=
    ideal_degree_four_arc_edge_supports hN R hR hjl hpj hLj hLi hj hi
  let n₂ : Fin 4 → ℝ := (-s) • m+(-t) • n
  let β := (e-d)/(r*s)
  let γ := k*(d+e)+t*β
  let W : Fin 4 → ℝ := β • n₂+γ • n
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hk : 0 < k := Real.sqrt_pos.2 (by norm_num)
  have hrs : 0 < r*s := mul_pos hr hs
  have hr2 : r^2 = 2 := Real.sq_sqrt (by norm_num)
  have hk2 : k^2 = 3/2 := Real.sq_sqrt (by norm_num)
  have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr hde) hrs.le
  have hγ : 0 < γ := by
    by_cases ht0 : 0 ≤ t
    · exact add_pos_of_pos_of_nonneg (mul_pos hk hpos) (mul_nonneg ht0 hβ)
    · have hsq : (k*r*s)^2 = 3*s^2 := by rw [mul_pow,mul_pow,hk2,hr2]; ring
      have ht2 : t^2 ≤ 1/4 := by
        nlinarith only [mul_nonneg (show 0 ≤ t+1/2 by linarith)
          (show 0 ≤ 1/2-t by linarith)]
      have hkr : 0 < k*r*s := by positivity
      have hkt : 0 < k*r*s+t := by
        by_contra! hn
        have hh := mul_nonneg (show 0 ≤ -t-k*r*s by linarith)
          (show 0 ≤ -t+k*r*s by linarith)
        nlinarith only [hh,hsq,hst,ht2]
      have hγmul : γ*(r*s) = (d+e)*(k*r*s+t) + (-2*t)*d := by
        dsimp only [γ,β]
        field_simp [hrs.ne']
        ring
      apply (mul_pos_iff_of_pos_right hrs).mp
      rw [hγmul]
      exact add_pos_of_pos_of_nonneg (mul_pos hpos hkt)
        (mul_nonneg (by linarith) hd)
  have hu : 0 < u := by dsimp [u]; linarith
  have hv : 0 < v := by dsimp [v]; linarith
  have hheight : 0 < height := Real.sqrt_pos.2 (by positivity)
  obtain ⟨hij,hjl',hli⟩ := arc_face_edges hN hjl
  obtain ⟨_,hAn,hBn,_,_⟩ := ideal_arc_face_outward_normal hN R hR hjl
  have hq : q ∈ idealUnitCore R := (ideal_unit_open_edge_foot R hij hu hv).1
  have hAA : FixedSep.mink A A = 0 := R.null i
  have hBB : FixedSep.mink B B = 0 := R.null j
  have hAB : FixedSep.mink A B = -1 := R.equilateral _ _ hij
  have hAC : FixedSep.mink A C = -1 := R.equilateral _ _ hli.symm
  have hBC : FixedSep.mink B C = -1 := R.equilateral _ _ hjl'
  have hWq : FixedSep.mink W q = 0 := by
    simp only [W,n₂,m,q,FixedSep.mink,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      at hAA hBB hAB hAC hBC hAn hBn ⊢
    linear_combination (-β*s*r⁻¹*height⁻¹)*(u*(hAC-hAA-hAB)+v*(hBC-hAB-hBB)) +
      ((γ-β*t)*height⁻¹)*(u*hAn+v*hBn)
  have hWs (x : Fin 4 → ℝ) (hx : x ∈ idealUnitCore R) : FixedSep.mink W x ≤ 0 := by
    have h := hsupp x hx
    change FixedSep.mink n x ≤ 0 ∧ FixedSep.mink n₂ x ≤ 0 at h
    have heq : FixedSep.mink W x = β*FixedSep.mink n₂ x+γ*FixedSep.mink n x := by
      simp only [W,FixedSep.mink,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [heq]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hβ h.2)
      (mul_nonpos_of_nonneg_of_nonpos hγ.le h.1)
  have hβm : β*s*r⁻¹ = (e-d)/2 := by
    dsimp only [β]
    have h := hrs.ne'
    field_simp [hr.ne', hs.ne']
    rw [hr2]
  have hX : X = height • q+W := by
    rw [show height • q = u • A+v • B by
      simp only [q,smul_smul,mul_inv_cancel₀ hheight.ne',one_smul]]
    funext z
    simp only [X,D,E,k,u,v,W,n₂,m,γ,n,outwardApex,reflectedApex,Pi.add_apply,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination (C z-A z-B z)*hβm
  rw [hX]
  exact ⟨hq,support_height_contact _ q W hheight (fun _ hx => hx.1) hq hWq hWs⟩

end IdealPrime.Nonprime
