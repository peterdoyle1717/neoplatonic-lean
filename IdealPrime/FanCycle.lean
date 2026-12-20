import IdealPrime.Fan
import FixedSep.Link

/-!
# The fan's labels and period

`notes/g1-specs/2026-11-05-idealprime-cuspgon.md` §4, with fix 4 of its G1 verdict. Turning a placed face `F₀`
about its first point, `fseq F₀ j = turn^[j] F₀`, the labels are `(x, ℓ j, ℓ (j+1))` with `ℓ` the successor orbit
in the link of `x = F₀.labs.1` (in the net of `R.T`), of exact period `n` = the number of link arcs. The fan
coordinate `b j` of the far edge drops by the corner length of face `j`; that is a function of the face of `R.T`
holding the arc, so it is `n`-periodic, and over a period the drops add up to `cuspLen = deg x`:
`b (j + n) = b j - deg x` (`fanB_period`). Duplicate faces are excluded by `closedOriented_parts`.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests Matrix

/-! ## Corners of a face at a vertex -/

/-- The corner lengths of face `t` at `v` (one per rotation putting `v` first). -/
def cornerAt {V : ℕ} (lift : Fin V × Fin V × Fin V → Z2 × Z2 × Z2) (v : Fin V) (t : Fin V × Fin V × Fin V) : ℚ :=
  ((List.range 3).map fun i =>
    if (rot3^[i] t).1 = v then
      cornerLen (rot3^[i] (lift t)).1 (rot3^[i] (lift t)).2.1 (rot3^[i] (lift t)).2.2
    else 0).sum

theorem cuspLen_eq {V : ℕ} (T : List (Fin V × Fin V × Fin V)) (lift : Fin V × Fin V × Fin V → Z2 × Z2 × Z2)
    (v : Fin V) : cuspLen T lift v = (T.map (cornerAt lift v)).sum := rfl

theorem cornerAt_mk {V : ℕ} (lift : Fin V × Fin V × Fin V → Z2 × Z2 × Z2) (v : Fin V)
    (t : Fin V × Fin V × Fin V) :
    cornerAt lift v t = (if t.1 = v then cornerLen (lift t).1 (lift t).2.1 (lift t).2.2 else 0) +
      (if t.2.1 = v then cornerLen (lift t).2.1 (lift t).2.2 (lift t).1 else 0) +
      (if t.2.2 = v then cornerLen (lift t).2.2 (lift t).1 (lift t).2.1 else 0) := by
  have h2 : ∀ {α : Type} (s : α × α × α), rot3^[2] s = rot3 (rot3 s) := fun _ => rfl
  rw [cornerAt, show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.iterate_zero, id,
    Function.iterate_one, h2, rot3]
  ring

theorem iter_cases (i : ℕ) : (∀ {α : Type} (s : α × α × α), rot3^[i] s = s) ∨
    (∀ {α : Type} (s : α × α × α), rot3^[i] s = rot3 s) ∨
    (∀ {α : Type} (s : α × α × α), rot3^[i] s = rot3 (rot3 s)) := by
  have h := Nat.mod_lt i (show 0 < 3 by norm_num)
  interval_cases hr : i % 3
  · exact Or.inl fun s => by rw [rot3_iter_mod, hr]; rfl
  · exact Or.inr (Or.inl fun s => by rw [rot3_iter_mod, hr]; rfl)
  · exact Or.inr (Or.inr fun s => by rw [rot3_iter_mod, hr]; rfl)

/-- A rotation `s` of a face `t` with distinct vertices: the arc `s` reads at `s.1` is a link arc there, `rotAt`
finds it, and the corners of `t` at `s.1` are the one corner of `s`. -/
theorem rot_mem {V : ℕ} {T : List (Fin V × Fin V × Fin V)} {t : Fin V × Fin V × Fin V} (ht : t ∈ T) (i : ℕ) :
    ((rot3^[i] t).1, (rot3^[i] t).2.1, (rot3^[i] t).2.2) ∈ T ∨
      ((rot3^[i] t).2.2, (rot3^[i] t).1, (rot3^[i] t).2.1) ∈ T ∨
      ((rot3^[i] t).2.1, (rot3^[i] t).2.2, (rot3^[i] t).1) ∈ T := by
  obtain ⟨a, b, c⟩ := t
  rcases iter_cases i with h | h | h <;> simp only [h, rot3] <;> simp [ht]

set_option linter.unusedSimpArgs false in
theorem rot_rotAt {V : ℕ} {T : List (Fin V × Fin V × Fin V)} {t : Fin V × Fin V × Fin V}
    (hd : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) (i : ℕ) :
    (Net.mk V T).rotAt (rot3^[i] t).1 t = some ((rot3^[i] t).2.1, (rot3^[i] t).2.2) := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨h1, h2, h3⟩ := hd
  simp only at h1 h2 h3
  rcases iter_cases i with h | h | h <;> simp only [h, rot3] <;>
    simp [Net.rotAt, h1, h2, h3, h1.symm, h2.symm, h3.symm]

set_option linter.unusedSimpArgs false in
theorem rot_cornerAt {V : ℕ} {t : Fin V × Fin V × Fin V} (hd : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1)
    (lift : Fin V × Fin V × Fin V → Z2 × Z2 × Z2) (i : ℕ) :
    cornerAt lift (rot3^[i] t).1 t =
      cornerLen (rot3^[i] (lift t)).1 (rot3^[i] (lift t)).2.1 (rot3^[i] (lift t)).2.2 := by
  rw [cornerAt_mk]
  generalize lift t = L
  obtain ⟨a, b, c⟩ := t
  obtain ⟨h1, h2, h3⟩ := hd
  simp only at h1 h2 h3
  rcases iter_cases i with h | h | h <;> simp only [h, rot3] <;>
    simp [h1, h2, h3, h1.symm, h2.symm, h3.symm]

theorem cornerAt_none {V : ℕ} {T : List (Fin V × Fin V × Fin V)} {t : Fin V × Fin V × Fin V} {v : Fin V}
    (h : (Net.mk V T).rotAt v t = none) (lift : Fin V × Fin V × Fin V → Z2 × Z2 × Z2) : cornerAt lift v t = 0 := by
  rw [cornerAt_mk]
  unfold Net.rotAt at h
  split_ifs at h with h1 h2 h3
  simp [h1, h2, h3]

/-- A dart lies on one face: two faces of `T` reading the same arc at `v` are equal. -/
theorem face_unique {V : ℕ} {T : List (Fin V × Fin V × Fin V)} (hN : (Net.mk V T).ClosedOriented)
    {t t' : Fin V × Fin V × Fin V} (ht : t ∈ T) (ht' : t' ∈ T) {v : Fin V} {e : Fin V × Fin V}
    (h : (Net.mk V T).rotAt v t = some e) (h' : (Net.mk V T).rotAt v t' = some e) : t = t' := by
  have dart : ∀ {s : Fin V × Fin V × Fin V}, (Net.mk V T).rotAt v s = some e →
      (v, e.1) ∈ [(s.1, s.2.1), (s.2.1, s.2.2), (s.2.2, s.1)] := fun {s} hs => by
    rcases rotAt_eq_some hs with rfl | rfl | rfl <;> simp
  exact face_eq_of_dedge (N := Net.mk V T) hN ht ht' (dart h) (dart h')

variable {N : Net} {R : RivinWitness N}

/-- The net of `R`'s faces. -/
abbrev tnet (R : RivinWitness N) : Net := Net.mk N.V R.T

theorem TFace.distinct (F : TFace R) : F.t.1 ≠ F.t.2.1 ∧ F.t.2.1 ≠ F.t.2.2 ∧ F.t.2.2 ≠ F.t.1 :=
  (closedOriented_parts R.closed).2.2 F.t F.mem

theorem TFace.arc_mem (F : TFace R) : (F.labs.2.1, F.labs.2.2) ∈ (tnet R).linkArcs F.labs.1 := by
  rw [mem_linkArcs_iff R.closed]
  exact rot_mem F.mem F.i

theorem TFace.rotAt_t (F : TFace R) : (tnet R).rotAt F.labs.1 F.t = some (F.labs.2.1, F.labs.2.2) :=
  rot_rotAt F.distinct F.i

theorem TFace.cornerAt_t (F : TFace R) :
    cornerAt R.lift F.labs.1 F.t = cornerLen F.lft.1 F.lft.2.1 F.lft.2.2 :=
  rot_cornerAt F.distinct R.lift F.i

theorem TFace.turn_labs (F : TFace R) : F.turn.labs.1 = F.labs.1 ∧ F.turn.labs.2.1 = F.labs.2.2 := by
  obtain ⟨h1, h2, -, -⟩ := Classical.choose_spec F.rot.rot.neighbor
  have e : F.rot.rot.labs = rot3 (rot3 F.labs) := by rw [TFace.labs_rot, TFace.labs_rot]
  exact ⟨h1.trans (by rw [e]; rfl), h2.trans (by rw [e]; rfl)⟩

theorem linkCycle_of_sphere (R : RivinWitness N) (v : Fin N.V) : (tnet R).linkCycleB v = true := by
  have h := R.sphere
  unfold Net.SphereLike Net.sphereLikeB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.2 v (List.mem_finRange v)

/-! ## The face sequence -/

/-- The faces met turning about the first point of `F₀`. -/
noncomputable def fseq (F₀ : TFace R) (j : ℕ) : TFace R := TFace.turn^[j] F₀

/-- The link label of the near point of the far edge of face `j`. -/
noncomputable def ell (F₀ : TFace R) (j : ℕ) : Fin N.V := (fseq F₀ j).labs.2.1

/-- The number of arcs in the link of `x`: the period. -/
def nper (R : RivinWitness N) (x : Fin N.V) : ℕ := ((tnet R).linkArcs x).length

/-- The fan coordinate of the near point of the far edge of face `j`. -/
noncomputable def fanB (F₀ : TFace R) (Y₀ : Z2) (j : ℕ) : ℝ := fanCoord F₀.pts.1 Y₀ (fseq F₀ j).pts.2.1

variable (F₀ : TFace R)

theorem fseq_succ (j : ℕ) : fseq F₀ (j + 1) = (fseq F₀ j).turn := Function.iterate_succ_apply' _ _ _

theorem fseq_x (j : ℕ) : (fseq F₀ j).labs.1 = F₀.labs.1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [fseq_succ, (fseq F₀ j).turn_labs.1, ih]

theorem fseq_X (j : ℕ) : PEq (fseq F₀ j).pts.1 F₀.pts.1 := by
  induction j with
  | zero => exact PEq.refl _
  | succ j ih => rw [fseq_succ]; exact (fseq F₀ j).turn_spec.1.trans ih

theorem fseq_far (j : ℕ) : (fseq F₀ j).labs.2.2 = ell F₀ (j + 1) := by
  rw [ell, fseq_succ, (fseq F₀ j).turn_labs.2]

theorem fseq_labs (j : ℕ) : (fseq F₀ j).labs = (F₀.labs.1, ell F₀ j, ell F₀ (j + 1)) := by
  rw [← fseq_x F₀ j, ← fseq_far]; rfl

theorem ell_arc (j : ℕ) : (ell (N := N) F₀ j, ell (N := N) F₀ (j + 1)) ∈ (tnet R).linkArcs F₀.labs.1 := by
  have := (fseq F₀ j).arc_mem
  rwa [fseq_x, fseq_far] at this

theorem ell_succ (j : ℕ) : ell (N := N) F₀ (j + 1) = (tnet R).linkNext F₀.labs.1 (ell (N := N) F₀ j) :=
  (linkNext_eq_of_mem R.closed (ell_arc F₀ j)).symm

theorem ell_eq (j : ℕ) : ell (N := N) F₀ j = (tnet R).linkIter F₀.labs.1 (ell (N := N) F₀ 0) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ell_succ, ih]; rfl

theorem ell_period (j : ℕ) : ell F₀ (j + nper R F₀.labs.1) = ell F₀ j := by
  have hp := (linkIter_exact_period R.closed (linkCycle_of_sphere R F₀.labs.1) (ell_arc F₀ 0)).1
  rw [ell_eq, ell_eq F₀ j, linkIter_eq_iterate, linkIter_eq_iterate, Function.iterate_add_apply]
  rw [linkIter_eq_iterate] at hp
  unfold nper; rw [hp]

theorem ell_inj {j j' : ℕ} (hj : j < nper R F₀.labs.1) (hj' : j' < nper R F₀.labs.1)
    (h : ell F₀ j = ell F₀ j') : j = j' := by
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := (tnet R).linkNext F₀.labs.1) (x := ell (N := N) F₀ 0)
  rw [minimalPeriod_linkNext R.closed (linkCycle_of_sphere R F₀.labs.1) (ell_arc F₀ 0)] at hinj
  rw [ell_eq, ell_eq F₀ j', linkIter_eq_iterate, linkIter_eq_iterate] at h
  exact hinj (by simpa [nper] using hj) (by simpa [nper] using hj') h

theorem ell_ne_x (j : ℕ) : F₀.labs.1 ≠ ell F₀ j := (ne_of_mem_linkArcs R.closed (ell_arc F₀ j)).1

theorem nper_pos : 0 < nper R F₀.labs.1 := List.length_pos_of_mem (ell_arc F₀ 0)

theorem fseq_rotAt (j : ℕ) : (tnet R).rotAt F₀.labs.1 (fseq F₀ j).t = some (ell (N := N) F₀ j, ell (N := N) F₀ (j + 1)) := by
  have := (fseq F₀ j).rotAt_t
  rwa [fseq_x, fseq_far] at this

/-- The faces recur with the period of the link. -/
theorem fseq_t_period (j : ℕ) : (fseq F₀ (j + nper R F₀.labs.1)).t = (fseq F₀ j).t := by
  have h := fseq_rotAt F₀ (j + nper R F₀.labs.1)
  rw [ell_period, show j + nper R F₀.labs.1 + 1 = (j + 1) + nper R F₀.labs.1 by omega, ell_period] at h
  exact face_unique R.closed (fseq F₀ _).mem (fseq F₀ j).mem h (fseq_rotAt F₀ j)

/-! ## The drops of the fan coordinate -/

/-- The drop of the fan coordinate across a placed face at `X` is its corner length. -/
theorem drop_eq_cornerLen {X Y₀ : Z2} (hXY : det2 X Y₀ = 1) (F : TFace R) (hF : PEq F.pts.1 X) :
    fanCoord X Y₀ F.pts.2.1 - fanCoord X Y₀ F.pts.2.2 = (cornerLen F.lft.1 F.lft.2.1 F.lft.2.2 : ℝ) := by
  obtain ⟨hB, hC, -⟩ := fan_face hXY F hF
  have e := det2_fan hXY hB hC
  have hB' : (det2 X F.pts.2.1 : ℝ) ≠ 0 := by exact_mod_cast hB
  have hC' : (det2 X F.pts.2.2 : ℝ) ≠ 0 := by exact_mod_cast hC
  have hl : cornerLen F.lft.1 F.lft.2.1 F.lft.2.2 = cornerLen F.pts.1 F.pts.2.1 F.pts.2.2 := by
    simp only [cornerLen, TFace.pts, det2_deck F.deck.1]
  rw [hl, cornerLen]
  push_cast
  rcases hF with h | h <;> rw [h]
  · rw [e, det2_comm X F.pts.2.2]; push_cast; field_simp; ring
  · rw [det2_neg_left, det2_neg_right, e, det2_comm X F.pts.2.2]; push_cast; field_simp; ring

theorem fanB_succ {Y₀ : Z2} (j : ℕ) : fanB F₀ Y₀ (j + 1) = fanCoord F₀.pts.1 Y₀ (fseq F₀ j).pts.2.2 := by
  simp only [fanB, fseq_succ]; exact fanCoord_peq _ _ (fseq F₀ j).turn_spec.2

theorem fanB_drop {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (j : ℕ) :
    fanB F₀ Y₀ j - fanB F₀ Y₀ (j + 1) = (cornerAt R.lift F₀.labs.1 (fseq F₀ j).t : ℝ) := by
  rw [fanB_succ, fanB, ← fseq_x F₀ j, (fseq F₀ j).cornerAt_t]
  exact drop_eq_cornerLen hXY _ (fseq_X F₀ j)

theorem fanB_lt {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (j : ℕ) : fanB F₀ Y₀ (j + 1) < fanB F₀ Y₀ j := by
  rw [fanB_succ]; exact (fan_face hXY _ (fseq_X F₀ j)).2.2

/-! ## The period -/

theorem sum_list_range (f : ℕ → ℚ) (n : ℕ) : ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- The corners at `x` over one period are the corners of all faces of `T` at `x`. -/
theorem sum_cornerAt : ∑ k ∈ Finset.range (nper R F₀.labs.1), cornerAt R.lift F₀.labs.1 (fseq F₀ k).t =
    cuspLen R.T R.lift F₀.labs.1 := by
  classical
  set x := F₀.labs.1 with hx
  let H : Fin N.V × Fin N.V → ℚ := fun e =>
    if h : ∃ t ∈ R.T, (tnet R).rotAt x t = some e then cornerAt R.lift x (Classical.choose h) else 0
  have hH : ∀ t ∈ R.T, ∀ e, (tnet R).rotAt x t = some e → H e = cornerAt R.lift x t := by
    intro t ht e he
    have hex : ∃ t ∈ R.T, (tnet R).rotAt x t = some e := ⟨t, ht, he⟩
    obtain ⟨hm, hs⟩ := Classical.choose_spec hex
    simp only [H, dif_pos hex]
    rw [face_unique R.closed hm ht hs he]
  have hL : ∀ L : List (Fin N.V × Fin N.V × Fin N.V), (∀ t ∈ L, t ∈ R.T) →
      (L.map (cornerAt R.lift x)).sum = ((L.filterMap ((tnet R).rotAt x)).map H).sum := by
    intro L
    induction L with
    | nil => simp
    | cons t L ih =>
      intro hT
      have ht := hT t (List.mem_cons_self ..)
      have ih' := ih fun s hs => hT s (List.mem_cons_of_mem _ hs)
      rcases h : (tnet R).rotAt x t with _ | e
      · rw [List.filterMap_cons_none h, List.map_cons, List.sum_cons, cornerAt_none h, zero_add, ih']
      · rw [List.filterMap_cons_some h, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih',
          hH t ht e h]
  have hperm := linkArcs_perm_cycle R.closed (linkCycle_of_sphere R x) (ell_arc F₀ 0)
  rw [cuspLen_eq, hL R.T fun _ h => h, show R.T.filterMap ((tnet R).rotAt x) = (tnet R).linkArcs x from rfl,
    ← (hperm.map H).sum_eq, List.map_map, sum_list_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp]
  rw [hx, ← ell_eq, ← ell_eq]
  exact (hH _ (fseq F₀ k).mem _ (fseq_rotAt F₀ k)).symm

/-- **The period.** Over one period of the link of `x`, the fan coordinate drops by `deg x`. -/
theorem fanB_period {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (j : ℕ) :
    fanB F₀ Y₀ (j + nper R F₀.labs.1) = fanB F₀ Y₀ j - N.deg F₀.labs.1 := by
  set n := nper R F₀.labs.1
  have hD : fanB F₀ Y₀ 0 - fanB F₀ Y₀ n = N.deg F₀.labs.1 := by
    rw [← Finset.sum_range_sub' (fanB F₀ Y₀) n]
    simp only [fanB_drop F₀ hXY]
    rw [← Rat.cast_sum, sum_cornerAt, R.cusp]; push_cast; rfl
  induction j with
  | zero => rw [zero_add]; linarith
  | succ j ih =>
    have h1 := fanB_drop F₀ hXY (j + n)
    have h2 := fanB_drop F₀ hXY j
    rw [fseq_t_period] at h1
    rw [show j + 1 + n = j + n + 1 by omega]
    linarith

end IdealPrime
