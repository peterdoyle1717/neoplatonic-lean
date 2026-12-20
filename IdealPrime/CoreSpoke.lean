import IdealPrime.CoreSep

/-!
# The variational core, packet C12b: no double spokes, simpliciality

G1 spec `notes/g1-specs/2026-11-07-idealprime-core-c12b.md` with its verdict; the mathematics is §0 of the C11 spec
with its second-round fixes. At C9's minimizer with C10's first-order conditions (`hk`):
* (KKT) two spokes at `v` leave no off corner (`kkt_deg₂`);
* (Prop) `deg₂ = 0` passes along a side to a label off `vinf` (`prop`: the two `vinf`-face corners at the far end
  form a `σ`-orbit since its spoke is unique), and (Spread) then no face is off (`spread`);
* (Case L) with no off face exactly two labels have one spoke (`caseL_count`, from `Σ k = nInf = F = 2V − 4`);
* (Fan) a label `z` with a determinant-one pair to `vinf` has `u z = 0`, determinant-one spokes, and at most one
  spoke (`fan`): a second spoke `σ^m c` gives `W = Y₀ + t X`, `0 < t < deg z` (`orbit_sum`), and `lab_shear` puts
  `vinf` on a cycle of `linkNext z` shorter than `deg z`;
* three such labels `lab (Y₀' + n X')`, `n = 0, 1, 2`, about a lift `X'` of `vinf`, contradict case L.
Exports `no_double_spoke` and `side_inj` (with C12a's `no_loop`, the simpliciality used in C13).
-/

set_option linter.unusedSectionVars false

namespace IdealPrime.Core

open IdealPrime FixedSep Finset Real Matrix

namespace ITri

section general

variable {N : Net} {lab : Z2 → Fin N.V} {vinf : Fin N.V} (T : ITri N lab vinf)

theorem Θ_nonneg (u : Fin N.V → ℝ) (v : Fin N.V) : 0 ≤ T.Θ u v :=
  sum_nonneg fun c _ => T.ang_nonneg u c

theorem Θ_pos {u : Fin N.V → ℝ} (hstr : ∀ f, T.IsOff f → T.Strict u f) {v : Fin N.V} (h : 0 < T.deg₂ v) :
    0 < T.Θ u v := by
  unfold Θ
  refine sum_pos (fun c hc => T.ang_pos (hstr _ (mem_filter.1 hc).2.1)) ?_
  unfold deg₂ at h
  exact card_pos.1 h

theorem Θ_zero {u : Fin N.V → ℝ} {v : Fin N.V} (h : T.deg₂ v = 0) : T.Θ u v = 0 := by
  unfold Θ
  unfold deg₂ at h
  rw [card_eq_zero.1 h, sum_empty]

theorem notOff_of_deg₂ {a : Fin N.V} (h : T.deg₂ a = 0) {c : Side N.faces.length} (hc : T.vert c = a) :
    ¬ T.IsOff c.1 := by
  intro ho
  unfold deg₂ at h
  have : c ∈ univ.filter (fun c : Side N.faces.length => T.IsOff c.1 ∧ T.vert c = a) := by simp [ho, hc]
  rw [card_eq_zero.1 h] at this; simp at this

theorem third_vinf {f : Fin N.faces.length} (hf : ¬ T.IsOff f) {i : Fin 3} (h0 : T.vert (f, i) ≠ vinf)
    (h1 : T.vert (f, i + 1) ≠ vinf) : T.vert (f, i + 2) = vinf := by
  unfold IsOff at hf; push Not at hf
  obtain ⟨j, hj⟩ := hf
  rcases fin3_cases3 i j with rfl | rfl | rfl
  · exact absurd hj h0
  · exact absurd hj h1
  · exact hj

/-- The spokes correspond to the corners at `vinf`. -/
theorem card_spoke : #(univ.filter T.IsSpoke) = T.nInf := by
  unfold nInf
  refine card_nbij' (fun s => (s.1, s.2 + 1)) (fun c => (c.1, c.2 + 2)) ?_ ?_ ?_ ?_
  · intro s hs; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, IsSpoke] at hs ⊢; exact hs.2
  · intro c hc
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, IsSpoke] at hc ⊢
    refine ⟨fun h => fin3_ne_add2 c.2 (T.oneInf c.1 c.2 (c.2 + 2) hc h), ?_⟩
    rw [f3_add21]; exact hc
  · intro s _; simp only [f3_add12]
  · intro c _; simp only [f3_add21]

theorem sum_nSpoke : ∑ v ∈ univ.filter (· ≠ vinf), T.nSpoke v = T.nInf := by
  rw [← T.card_spoke, card_eq_sum_card_fiberwise (f := T.vert) (t := univ.filter (· ≠ vinf))]
  · refine sum_congr rfl fun v _ => ?_
    unfold nSpoke; rw [filter_filter]
  · intro s hs
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, IsSpoke] at hs ⊢
    exact hs.1

end general

section prime

variable {N : Net} {d₀ : Fin N.V × Fin N.V} {vinf : Fin N.V} (T : ITri N (IdealPrime.lab N d₀) vinf)

/-- **(KKT)** two spokes leave no off corner. -/
theorem kkt_deg₂ {u : Fin N.V → ℝ} (hstr : ∀ f, T.IsOff f → T.Strict u f)
    (hk : ∀ v, v ≠ vinf → (T.nSpoke v = 0 → T.Θ u v = 2 * π) ∧ (0 < T.nSpoke v → T.Θ u v ≤ π * (2 - T.nSpoke v)))
    {v : Fin N.V} (hv : v ≠ vinf) (h2 : 2 ≤ T.nSpoke v) : T.deg₂ v = 0 := by
  by_contra h
  have h1 := (hk v hv).2 (by omega)
  have h3 := T.Θ_pos hstr (Nat.pos_of_ne_zero h)
  have : (2 : ℝ) ≤ T.nSpoke v := by exact_mod_cast h2
  nlinarith [pi_pos]

/-- **(Prop)** a `deg₂ = 0` label passes `deg₂ = 0` along a side to a label off `vinf`. -/
theorem prop (hP : N.IsPrimeSixNet) (hd₀ : d₀ ∈ N.dedges) {u : Fin N.V → ℝ}
    (hstr : ∀ f, T.IsOff f → T.Strict u f)
    (hk : ∀ v, v ≠ vinf → (T.nSpoke v = 0 → T.Θ u v = 2 * π) ∧ (0 < T.nSpoke v → T.Θ u v ≤ π * (2 - T.nSpoke v)))
    {a b : Fin N.V} {t : Side N.faces.length} (ha : a ≠ vinf) (h2 : T.deg₂ a = 0) (hta : T.vert t = a)
    (htb : T.vert (t.1, t.2 + 1) = b) (hb : b ≠ vinf) : T.deg₂ b = 0 := by
  classical
  obtain ⟨horb, -⟩ := T.vertexOrb_prime hP hd₀
  by_contra hb2
  have hbpos : 0 < T.deg₂ b := Nat.pos_of_ne_zero hb2
  have hf : ¬ T.IsOff t.1 := T.notOff_of_deg₂ h2 hta
  have hg : ¬ T.IsOff (T.opp t).1 :=
    T.notOff_of_deg₂ h2 (c := ((T.opp t).1, (T.opp t).2 + 1)) (by rw [T.vert_opp1, hta])
  have hf3 : T.vert (t.1, t.2 + 2) = vinf :=
    T.third_vinf hf (i := t.2) (show T.vert t ≠ vinf by rw [hta]; exact ha) (by rw [htb]; exact hb)
  have hg3 : T.vert ((T.opp t).1, (T.opp t).2 + 2) = vinf :=
    T.third_vinf hg (i := (T.opp t).2) (show T.vert (T.opp t) ≠ vinf by rw [T.vert_opp0, htb]; exact hb)
      (by rw [T.vert_opp1, hta]; exact ha)
  set cf : Side N.faces.length := (t.1, t.2 + 1) with hcfd
  have hcf : T.IsSpoke cf ∧ T.vert cf = b := by
    refine ⟨⟨by rw [htb]; exact hb, ?_⟩, htb⟩
    show T.vert (t.1, t.2 + 1 + 1) = vinf
    rw [fin3_add11]; exact hf3
  have hsig1 : T.sig cf = T.opp t := by
    rw [T.sig_apply]; simp only [prevS, hcfd, add_sub_cancel_right]
  set e : Side N.faces.length := ((T.opp t).1, (T.opp t).2 + 2) with hed
  have hsig2 : T.sig (T.opp t) = T.opp e := by
    rw [T.sig_apply]; simp only [prevS, fin3_sub1, hed]
  have hspk : T.IsSpoke (T.opp e) ∧ T.vert (T.opp e) = b := by
    have hv : T.vert (T.opp e) = b := by
      rw [← hsig2, T.vert_sig, T.vert_opp0, htb]
    refine ⟨⟨by rw [hv]; exact hb, ?_⟩, hv⟩
    rw [T.vert_opp1]; exact hg3
  have hmem : ∀ s, T.IsSpoke s ∧ T.vert s = b →
      s ∈ univ.filter (fun s : Side N.faces.length => T.IsSpoke s ∧ T.vert s = b) := fun s hs => by simpa using hs
  have hk1 : 0 < T.nSpoke b := card_pos.2 ⟨cf, hmem cf hcf⟩
  have hkb : T.nSpoke b ≤ 1 := by
    have h := (hk b hb).2 hk1
    have := T.Θ_pos hstr hbpos (u := u)
    have : (T.nSpoke b : ℝ) < 2 := by nlinarith [pi_pos]
    have : T.nSpoke b < 2 := by exact_mod_cast this
    omega
  have huniq : T.opp e = cf := card_le_one.1 hkb _ (hmem _ hspk) _ (hmem _ hcf)
  have hcyc : ∀ n : ℕ, (T.sig ^ n) cf = cf ∨ (T.sig ^ n) cf = T.opp t := by
    intro n
    induction n with
    | zero => left; rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h <;> rw [h]
      · right; exact hsig1
      · left; rw [hsig2, huniq]
  apply hb2
  unfold deg₂; rw [card_eq_zero, filter_eq_empty_iff]
  rintro c - ⟨hoff, hcb⟩
  obtain ⟨n, hn⟩ := ((horb cf c).2 (by rw [hcf.2, hcb])).exists_nat_pow_eq
  rcases hcyc n with h | h <;> rw [h] at hn <;> subst hn
  · exact hf hoff
  · exact hg hoff

theorem face_Z (hP : N.IsPrimeSixNet) (hd₀ : d₀ ∈ N.dedges) {u : Fin N.V → ℝ}
    (hstr : ∀ f, T.IsOff f → T.Strict u f)
    (hk : ∀ v, v ≠ vinf → (T.nSpoke v = 0 → T.Θ u v = 2 * π) ∧ (0 < T.nSpoke v → T.Θ u v ≤ π * (2 - T.nSpoke v)))
    {f : Fin N.faces.length} {i : Fin 3} (hi : T.vert (f, i) ≠ vinf) (h2 : T.deg₂ (T.vert (f, i)) = 0)
    {j : Fin 3} (hj : T.vert (f, j) ≠ vinf) : T.deg₂ (T.vert (f, j)) = 0 := by
  rcases fin3_cases3 i j with rfl | rfl | rfl
  · exact h2
  · exact T.prop hP hd₀ hstr hk (t := (f, i)) hi h2 rfl rfl hj
  · refine T.prop hP hd₀ hstr hk (t := T.opp (f, i + 2)) hi h2 ?_ (T.vert_opp1 _) hj
    rw [T.vert_opp0]; simp only [f3_add21]

theorem good_step (hP : N.IsPrimeSixNet) (hd₀ : d₀ ∈ N.dedges) {u : Fin N.V → ℝ}
    (hstr : ∀ f, T.IsOff f → T.Strict u f)
    (hk : ∀ v, v ≠ vinf → (T.nSpoke v = 0 → T.Θ u v = 2 * π) ∧ (0 < T.nSpoke v → T.Θ u v ≤ π * (2 - T.nSpoke v)))
    {f : Fin N.faces.length} (hG : ∃ i, T.vert (f, i) ≠ vinf ∧ T.deg₂ (T.vert (f, i)) = 0) (i : Fin 3) :
    ∃ j, T.vert ((T.opp (f, i)).1, j) ≠ vinf ∧ T.deg₂ (T.vert ((T.opp (f, i)).1, j)) = 0 := by
  obtain ⟨i₀, h0, h2⟩ := hG
  by_cases hx : T.vert (f, i) = vinf
  · have hy : T.vert (f, i + 1) ≠ vinf := fun h => fin3_ne_add1 i (T.oneInf f i (i + 1) hx h)
    refine ⟨(T.opp (f, i)).2, ?_⟩
    show T.vert (T.opp (f, i)) ≠ vinf ∧ T.deg₂ (T.vert (T.opp (f, i))) = 0
    rw [T.vert_opp0]
    exact ⟨hy, T.face_Z hP hd₀ hstr hk h0 h2 hy⟩
  · refine ⟨(T.opp (f, i)).2 + 1, ?_⟩
    rw [T.vert_opp1]
    exact ⟨hx, T.face_Z hP hd₀ hstr hk h0 h2 hx⟩

/-- **(Spread)** a `deg₂ = 0` label off `vinf` leaves no off face. -/
theorem spread (hP : N.IsPrimeSixNet) (hd₀ : d₀ ∈ N.dedges) {u : Fin N.V → ℝ}
    (hstr : ∀ f, T.IsOff f → T.Strict u f)
    (hk : ∀ v, v ≠ vinf → (T.nSpoke v = 0 → T.Θ u v = 2 * π) ∧ (0 < T.nSpoke v → T.Θ u v ≤ π * (2 - T.nSpoke v)))
    {a : Fin N.V} (ha : a ≠ vinf) (h2 : T.deg₂ a = 0) (f : Fin N.faces.length) : ¬ T.IsOff f := by
  obtain ⟨-, hsurj⟩ := T.vertexOrb_prime hP hd₀
  obtain ⟨c, hc⟩ := hsurj a
  have hG : ∀ g, ∃ j, T.vert (g, j) ≠ vinf ∧ T.deg₂ (T.vert (g, j)) = 0 := by
    intro g
    induction T.conn c.1 g with
    | refl => exact ⟨c.2, show T.vert c ≠ vinf ∧ T.deg₂ (T.vert c) = 0 by rw [hc]; exact ⟨ha, h2⟩⟩
    | tail _ hst ih =>
      obtain ⟨i, j, h⟩ := hst
      have := T.good_step hP hd₀ hstr hk ih i
      rw [h] at this; exact this
  obtain ⟨j, -, hj2⟩ := hG f
  exact T.notOff_of_deg₂ hj2 (c := (f, j)) rfl

theorem caseL_pos {u : Fin N.V → ℝ}
    (hk : ∀ v, v ≠ vinf → (T.nSpoke v = 0 → T.Θ u v = 2 * π) ∧ (0 < T.nSpoke v → T.Θ u v ≤ π * (2 - T.nSpoke v)))
    (hno : ∀ f, ¬ T.IsOff f) {v : Fin N.V} (hv : v ≠ vinf) : 1 ≤ T.nSpoke v := by
  have hd2 : T.deg₂ v = 0 := by
    unfold deg₂; rw [card_eq_zero, filter_eq_empty_iff]; exact fun c _ h => hno _ h.1
  by_contra h
  have := (hk v hv).1 (by omega)
  rw [T.Θ_zero hd2] at this; linarith [pi_pos]

/-- **(Case L)** with no off face, exactly two labels have one spoke. -/
theorem caseL_count (hP : N.IsPrimeSixNet) {u : Fin N.V → ℝ}
    (hk : ∀ v, v ≠ vinf → (T.nSpoke v = 0 → T.Θ u v = 2 * π) ∧ (0 < T.nSpoke v → T.Θ u v ≤ π * (2 - T.nSpoke v)))
    (hno : ∀ f, ¬ T.IsOff f) : #((univ.filter (· ≠ vinf)).filter (fun v => T.nSpoke v = 1)) = 2 := by
  classical
  have hd2 : ∀ v, T.deg₂ v = 0 := fun v => by
    unfold deg₂; rw [card_eq_zero, filter_eq_empty_iff]; exact fun c _ h => hno _ h.1
  have h1 : ∀ v, v ≠ vinf → 1 ≤ T.nSpoke v := fun v hv => T.caseL_pos hk hno hv
  have h2 : ∀ v, v ≠ vinf → T.nSpoke v ≤ 2 := by
    intro v hv
    have := (hk v hv).2 (h1 v hv)
    rw [T.Θ_zero (hd2 v)] at this
    have : (T.nSpoke v : ℝ) ≤ 2 := by nlinarith [pi_pos]
    exact_mod_cast this
  have hsum := T.sum_nSpoke
  set A := univ.filter (· ≠ vinf)
  have hA : #A = N.V - 1 := by
    rw [show A = univ.erase vinf by ext v; simp [A]]
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hoff := T.card_off_add
  rw [show #(univ.filter fun f => T.IsOff f) = 0 by rw [card_eq_zero, filter_eq_empty_iff]; exact fun f _ => hno f]
    at hoff
  have hcount := faces_add_four hP
  have hsplit := sum_filter_add_sum_filter_not A (fun v => T.nSpoke v = 1) T.nSpoke
  rw [sum_congr rfl (fun v hv => (mem_filter.1 hv).2), sum_const, smul_eq_mul, mul_one] at hsplit
  have e2 : ∑ v ∈ A.filter (fun v => ¬ T.nSpoke v = 1), T.nSpoke v = ∑ v ∈ A.filter (fun v => ¬ T.nSpoke v = 1), 2 := by
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨hvA, hv1⟩ := mem_filter.1 hv
    have hv' : v ≠ vinf := (mem_filter.1 hvA).2
    have := h1 v hv'; have := h2 v hv'; omega
  rw [e2, sum_const, smul_eq_mul] at hsplit
  have hc := card_filter_add_card_filter_not (s := A) (fun v => T.nSpoke v = 1)
  have hV : 1 ≤ N.V := by omega
  omega

/-! ## The Farey fan -/

/-- A spoke at a label with a determinant-one pair to `vinf` has determinant `1`. -/
theorem spoke_det {u : Fin N.V → ℝ} (hu0 : u vinf = 0) (hA : T.Adm u 1)
    (hm : PairMin (IdealPrime.lab N d₀) vinf u 1) {P Z : Z2} (hPZ : det2 P Z = 1)
    (hPl : IdealPrime.lab N d₀ P = vinf) {z : Fin N.V} (hZl : IdealPrime.lab N d₀ Z = z) (hz : z ≠ vinf)
    {s : Side N.faces.length} (hs : T.IsSpoke s) (hsz : T.vert s = z) : det2 (T.st s) (T.en s) = 1 := by
  have hlen := hA.2 s hs
  unfold len at hlen
  have e1 : IdealPrime.lab N d₀ (T.st s) = z := hsz
  have e2 : IdealPrime.lab N d₀ (T.en s) = vinf := hs.2
  rw [e1, e2, hu0, add_zero] at hlen
  have hpm := hm P Z (primitive_of_det hPZ) (primitive_of_det (show det2 Z (-P) = 1 by rw [det2_S, hPZ])) hPl (by rw [hZl]; exact hz)
  rw [hPZ, hZl] at hpm
  simp only [Int.cast_one, abs_one, one_mul] at hpm
  have hd : 0 < det2 (T.st s) (T.en s) := T.ccw s.1 s.2
  have hd' : (1 : ℝ) ≤ (det2 (T.st s) (T.en s) : ℝ) := by exact_mod_cast hd
  rw [abs_of_pos (by linarith)] at hlen
  have : (det2 (T.st s) (T.en s) : ℝ) ≤ 1 := by nlinarith [exp_pos (u z / 2)]
  have : det2 (T.st s) (T.en s) ≤ 1 := by exact_mod_cast this
  omega

/-- The corner lengths around the orbit of `c` add up to `deg (vert c)`. -/
theorem orbit_sum (hP : N.IsPrimeSixNet) (hd₀ : d₀ ∈ N.dedges) (c : Side N.faces.length) :
    ∑ l ∈ range (Function.minimalPeriod T.sig c), T.cl ((T.sig ^ l) c) = N.deg (T.vert c) := by
  classical
  obtain ⟨horb, -⟩ := T.vertexOrb_prime hP hd₀
  set r := Function.minimalPeriod T.sig c
  have inj : Set.InjOn (fun l => (T.sig ^ l) c) (range r : Set ℕ) := by
    intro a ha b hb hab
    simp only [Equiv.Perm.coe_pow] at hab
    exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using ha) (by simpa using hb) hab
  rw [← sum_image inj]
  have hO : (range r).image (fun l => (T.sig ^ l) c) =
      univ.filter fun y : Side N.faces.length => IdealPrime.lab N d₀ (T.lift y.1 y.2) = T.vert c := by
    ext y
    simp only [mem_image, mem_range, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨l, -, rfl⟩; exact T.vert_sig_pow c l
    · intro hy
      obtain ⟨n, hn⟩ := ((horb c y).2 hy.symm).exists_nat_pow_eq
      refine ⟨n % r, Nat.mod_lt _ (T.sig_period_pos c), ?_⟩
      rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hn]
  rw [hO]
  exact T.cusp (T.vert c)

/-- **(Fan)** a label with a determinant-one pair to `vinf` has at most one spoke. -/
theorem fan (hP : N.IsPrimeSixNet) (hd₀ : d₀ ∈ N.dedges) {u : Fin N.V → ℝ} (hu0 : u vinf = 0) (hA : T.Adm u 1)
    (hm : PairMin (IdealPrime.lab N d₀) vinf u 1) {P Z : Z2} (hPZ : det2 P Z = 1)
    (hPl : IdealPrime.lab N d₀ P = vinf) {z : Fin N.V} (hZl : IdealPrime.lab N d₀ Z = z) (hz : z ≠ vinf) :
    T.nSpoke z ≤ 1 := by
  classical
  obtain ⟨hN, -, hL, -⟩ := isPrimeSixNet_parts hP
  obtain ⟨horb, -⟩ := T.vertexOrb_prime hP hd₀
  unfold nSpoke
  rw [card_le_one]
  intro c hc c' hc'
  simp only [mem_filter, mem_univ, true_and] at hc hc'
  by_contra hne
  have hdet := fun s (hs : T.IsSpoke s ∧ T.vert s = z) => T.spoke_det hu0 hA hm hPZ hPl hZl hz hs.1 hs.2
  obtain ⟨n, hn⟩ := ((horb c c').2 (by rw [hc.2, hc'.2])).exists_nat_pow_eq
  set r := Function.minimalPeriod T.sig c
  set m := n % r
  have hm' : (T.sig ^ m) c = c' := by
    rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hn]
  have hmr : m < r := Nat.mod_lt _ (T.sig_period_pos c)
  have hm0 : m ≠ 0 := by intro h; rw [h, pow_zero, Equiv.Perm.one_apply] at hm'; exact hne hm'
  obtain ⟨hD, hX, hf⟩ := T.hol_spec c m
  rw [hm'] at hX hf
  set X := T.lift c.1 c.2
  set Y₀ := T.lift c.1 (c.2 + 1)
  have hXY : det2 X Y₀ = 1 := hdet c hc
  set W := T.hol c m *ᵥ T.lift c'.1 (c'.2 + 1)
  have h1 := hf Y₀ hXY
  have hXW : det2 X W = 1 := by
    rw [← hX, det2_deck hD.1]; exact hdet c' hc'
  have hY0 : fanQ X Y₀ Y₀ = 0 := by
    unfold fanQ; rw [show det2 Y₀ Y₀ = 0 by simp only [det2]; ring]; simp
  set Sm := ∑ l ∈ range m, T.cl ((T.sig ^ l) c)
  rw [hY0, zero_sub] at h1
  unfold fanQ at h1
  rw [hXW, Int.cast_one, div_one] at h1
  set t := det2 W Y₀
  have ht : (t : ℚ) = Sm := by
    have := det2_comm Y₀ W
    rw [show t = det2 W Y₀ from rfl, this]; push_cast; linarith
  have hSpos : 0 < Sm := sum_pos (fun l _ => T.cl_pos _) (nonempty_range_iff.2 hm0)
  have hSlt : Sm < N.deg z := by
    have hfull := T.orbit_sum hP hd₀ c
    rw [hc.2, ← sum_range_add_sum_Ico _ hmr.le] at hfull
    have : 0 < ∑ l ∈ Ico m r, T.cl ((T.sig ^ l) c) :=
      sum_pos (fun l _ => T.cl_pos _) (nonempty_Ico.2 hmr)
    linarith
  have ht0 : 0 < t := by exact_mod_cast (ht ▸ hSpos)
  have htd : t < N.deg z := by exact_mod_cast (ht ▸ hSlt)
  have hW' : W = Y₀ + t.toNat • X := by
    have hc := cramer hXY W
    rw [hXW, one_smul] at hc
    rw [hc, ← natCast_zsmul, Int.toNat_of_nonneg ht0.le, add_comm]
  have hlabW : IdealPrime.lab N d₀ W = vinf := by
    rw [hD.2 _ (T.prim _ _)]; exact hc'.1.2
  have hsh := lab_shear hN hd₀ hXY t.toNat
  rw [← hW', hlabW] at hsh
  have hXl : IdealPrime.lab N d₀ X = z := hc.2
  have hYl : IdealPrime.lab N d₀ Y₀ = vinf := hc.1.2
  rw [hXl, hYl] at hsh
  have hmem : (z, vinf) ∈ N.dedges := by
    obtain ⟨e1, e2, -⟩ := lab_tri hN hd₀ hXY
    rw [← hXl, ← hYl, e1, e2]; exact dart_mem hN hd₀ X Y₀
  obtain ⟨y, hy⟩ := exists_linkArcs_of_dedge hN hmem
  have hper := minimalPeriod_linkNext hN (hL z) hy
  rw [length_linkArcs hN] at hper
  have hpt : Function.IsPeriodicPt (N.linkNext z) t.toNat vinf := hsh.symm
  have hdvd := hpt.minimalPeriod_dvd
  rw [hper] at hdvd
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **No double spokes.** -/
theorem no_double_spoke (hP : N.IsPrimeSixNet) (hd₀ : d₀ ∈ N.dedges) {u : Fin N.V → ℝ} (hu0 : u vinf = 0)
    (hA : T.Adm u 1) (hm : PairMin (IdealPrime.lab N d₀) vinf u 1)
    (hk : ∀ v, v ≠ vinf → (T.nSpoke v = 0 → T.Θ u v = 2 * π) ∧ (0 < T.nSpoke v → T.Θ u v ≤ π * (2 - T.nSpoke v)))
    {v : Fin N.V} (hv : v ≠ vinf) : T.nSpoke v ≤ 1 := by
  classical
  obtain ⟨hN, hC, hL, -⟩ := isPrimeSixNet_parts hP
  obtain ⟨-, hsurj⟩ := T.vertexOrb_prime hP hd₀
  by_contra h
  have h2 := T.kkt_deg₂ hA.1 hk hv (by omega)
  have hno := T.spread hP hd₀ hA.1 hk hv h2
  have hcnt := T.caseL_count hP hk hno
  obtain ⟨c₀, hc₀⟩ := hsurj vinf
  set X' := T.lift c₀.1 c₀.2
  have hX'l : IdealPrime.lab N d₀ X' = vinf := hc₀
  have hY := det2_partner (T.prim c₀.1 c₀.2)
  set Y' := partner X'
  set zz : ℕ → Fin N.V := fun n => IdealPrime.lab N d₀ (Y' + n • X') with hzzd
  have hzz : ∀ n, zz n = (N.linkNext vinf)^[n] (IdealPrime.lab N d₀ Y') := by
    intro n; simp only [hzzd]; rw [lab_shear hN hd₀ hY n, hX'l]
  have hne : ∀ n, zz n ≠ vinf := by
    intro n
    obtain ⟨e1, e2, -⟩ := lab_tri hN hd₀ (det2_shear hY n)
    have := fst_ne_snd_of_mem_dedges hN (dart_mem hN hd₀ X' (Y' + n • X'))
    rw [← e1, ← e2, hX'l] at this
    exact fun h => this h.symm
  have hk1 : ∀ n, T.nSpoke (zz n) = 1 := fun n =>
    le_antisymm (T.fan hP hd₀ hu0 hA hm (det2_shear hY n) hX'l rfl (hne n)) (T.caseL_pos hk hno (hne n))
  have hmem : (vinf, IdealPrime.lab N d₀ Y') ∈ N.dedges := by
    obtain ⟨e1, e2, -⟩ := lab_tri hN hd₀ hY
    rw [← hX'l, e1, e2]; exact dart_mem hN hd₀ X' Y'
  obtain ⟨y, hy⟩ := exists_linkArcs_of_dedge hN hmem
  have hper := minimalPeriod_linkNext hN (hL vinf) hy
  rw [length_linkArcs hN] at hper
  have h3 := three_le_deg hN hC hL vinf
  have hinj : ∀ a b : ℕ, a < 3 → b < 3 → zz a = zz b → a = b := by
    intro a b ha hb hab
    rw [hzz, hzz] at hab
    exact Function.iterate_injOn_Iio_minimalPeriod (by simp only [Set.mem_Iio]; omega)
      (by simp only [Set.mem_Iio]; omega) hab
  have hsub : ({zz 0, zz 1, zz 2} : Finset (Fin N.V)) ⊆
      (univ.filter (· ≠ vinf)).filter (fun v => T.nSpoke v = 1) := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    simp only [mem_filter, mem_univ, true_and]
    rcases hw with rfl | rfl | rfl <;> exact ⟨hne _, hk1 _⟩
  have h01 : zz 0 ≠ zz 1 := fun e => absurd (hinj 0 1 (by omega) (by omega) e) (by omega)
  have h02 : zz 0 ≠ zz 2 := fun e => absurd (hinj 0 2 (by omega) (by omega) e) (by omega)
  have h12 : zz 1 ≠ zz 2 := fun e => absurd (hinj 1 2 (by omega) (by omega) e) (by omega)
  have hcard : #({zz 0, zz 1, zz 2} : Finset (Fin N.V)) = 3 := by
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨h01, h02⟩), card_pair h12]
  have := card_le_card hsub
  omega

/-- **Simpliciality**: a side is determined by its two ends. -/
theorem side_inj (hP : N.IsPrimeSixNet) (hd₀ : d₀ ∈ N.dedges) {u : Fin N.V → ℝ} (hu0 : u vinf = 0)
    (hA : T.Adm u 1) (hm : PairMin (IdealPrime.lab N d₀) vinf u 1)
    (hk : ∀ v, v ≠ vinf → (T.nSpoke v = 0 → T.Θ u v = 2 * π) ∧ (0 < T.nSpoke v → T.Θ u v ≤ π * (2 - T.nSpoke v)))
    {s s' : Side N.faces.length} (ha : T.vert s = T.vert s')
    (hb : T.vert (s.1, s.2 + 1) = T.vert (s'.1, s'.2 + 1)) : s = s' := by
  classical
  obtain ⟨-, hsurj⟩ := T.vertexOrb_prime hP hd₀
  have hcount := faces_add_four hP
  have hflat : ∀ v, v ≠ vinf → T.nSpoke v = 0 → T.Θ u v = 2 * π := fun v hv => (hk v hv).1
  have uniq : ∀ {v : Fin N.V} {x y : Side N.faces.length}, v ≠ vinf → T.IsSpoke x → T.vert x = v →
      T.IsSpoke y → T.vert y = v → x = y := by
    intro v x y hv hx hxv hy hyv
    exact card_le_one.1 (T.no_double_spoke hP hd₀ hu0 hA hm hk hv) x (by simp [hx, hxv]) y (by simp [hy, hyv])
  by_cases ha' : T.vert s = vinf
  · have hb' : T.vert (s.1, s.2 + 1) ≠ vinf := by
      have := T.no_loop hsurj hcount hA.1 hflat s; rwa [ha'] at this
    have hx : T.IsSpoke (T.opp s) := ⟨by rw [T.vert_opp0]; exact hb', by rw [T.vert_opp1]; exact ha'⟩
    have hy : T.IsSpoke (T.opp s') := ⟨by rw [T.vert_opp0, ← hb]; exact hb', by rw [T.vert_opp1, ← ha]; exact ha'⟩
    have := uniq hb' hx (T.vert_opp0 s) hy (by rw [T.vert_opp0, ← hb])
    rw [← T.opp_opp s, this, T.opp_opp]
  · by_cases hb' : T.vert (s.1, s.2 + 1) = vinf
    · exact uniq ha' ⟨ha', hb'⟩ rfl ⟨by rw [← ha]; exact ha', by rw [← hb]; exact hb'⟩ ha.symm
    · by_contra hne
      exact T.no_double_off hsurj hcount hA.1 hflat hne ha hb ha' hb'

end prime

end ITri

end IdealPrime.Core
