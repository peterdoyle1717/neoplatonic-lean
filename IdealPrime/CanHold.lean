import IdealPrime.Farey
import FixedSep.Lift

/-!
# The hypothesis can hold: a strictly convex realization gives Rivin's data

The brief (`neoconvex/top-level/lean-prover/BRIEF.md`) asks that a strictly convex `R`, such as
`FixedSep.Lift.separatedExistenceFlat` supplies on separated nets, yield `RivinData` for its net,
to show that `RivinExistence` can hold. The witness: `T` is the net itself, each face lifted to the
Farey triangle carrying its first dart, every deck map the one matching two Farey darts that carry
the same dart of the net, every corner of length `1`, and `PolyhedronFaces` from strict convexity.
-/

namespace IdealPrime

open FixedSep Matrix

variable {N : Net}

/-- `s` is a face of `N` read from its first vertex. -/
def FaceRot (N : Net) (s : Fin N.V × Fin N.V × Fin N.V) : Prop := (s.2.1, s.2.2) ∈ N.linkArcs s.1

section facerot
variable (hN : N.ClosedOriented)
include hN

theorem faceRot_of_mem {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ N.faces) : FaceRot N t :=
  (mem_linkArcs_iff hN).2 (Or.inl ht)

theorem faceRot_rot3 {s : Fin N.V × Fin N.V × Fin N.V} (hs : FaceRot N s) : FaceRot N (rot3 s) :=
  (mem_linkArcs_rotate hN).1 hs

theorem FaceRot.dedge {s : Fin N.V × Fin N.V × Fin N.V} (hs : FaceRot N s) :
    (s.1, s.2.1) ∈ N.dedges :=
  (dedges_of_mem_linkArcs hs).1

theorem FaceRot.next {s : Fin N.V × Fin N.V × Fin N.V} (hs : FaceRot N s) :
    N.linkNext s.1 s.2.1 = s.2.2 :=
  linkNext_eq_of_mem hN hs

end facerot

theorem det2_C {A B : Z2} (h : det2 A B = 1) : det2 (-A - B) A = 1 := by
  have := det2_R B (-A - B); rw [show -B - (-A - B) = A by abel, det2_R, h] at this; exact this

open Classical in
/-- The lift of a face: the Farey triangle on a Farey dart carrying its first dart. -/
noncomputable def faceLift (N : Net) (d₀ : Fin N.V × Fin N.V) (t : Fin N.V × Fin N.V × Fin N.V) :
    Z2 × Z2 × Z2 :=
  if h : Carried N d₀ (t.1, t.2.1) then
    (h.choose, h.choose_spec.choose, -h.choose - h.choose_spec.choose)
  else (0, 0, 0)

section lifts
variable {d₀ : Fin N.V × Fin N.V} (hN : N.ClosedOriented) (hd₀ : d₀ ∈ N.dedges)
  (hC : N.connectedB = true) (hL : ∀ w, N.linkCycleB w = true)
include hN hd₀ hC hL

/-- Each rotation of a face and of its lift: a face read from a corner, over a Farey dart
carrying its first dart. -/
theorem rotLift {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ N.faces) (i : ℕ) :
    FaceRot N (rot3^[i] t) ∧ ∃ P Q : Z2, det2 P Q = 1 ∧
      dart N d₀ P Q = ((rot3^[i] t).1, (rot3^[i] t).2.1) ∧
      rot3^[i] (faceLift N d₀ t) = (P, Q, -P - Q) := by
  induction i with
  | zero =>
    have hc := carried_all hN hd₀ hC hL (FaceRot.dedge hN (faceRot_of_mem hN ht))
    refine ⟨faceRot_of_mem hN ht, hc.choose, hc.choose_spec.choose,
      hc.choose_spec.choose_spec.1, hc.choose_spec.choose_spec.2, ?_⟩
    simp only [Function.iterate_zero, id, faceLift, dif_pos hc]
  | succ i ih =>
    obtain ⟨hs, P, Q, h, hd, hl⟩ := ih
    refine ⟨?_, Q, -P - Q, by rw [det2_R, h], ?_, ?_⟩
    · rw [Function.iterate_succ_apply']; exact faceRot_rot3 hN hs
    · rw [dart_R hN hd₀ h, hd, Function.iterate_succ_apply']
      simp only [sig, rot3]; rw [FaceRot.next hN hs]
    · rw [Function.iterate_succ_apply', hl]
      simp only [rot3, Prod.mk.injEq, true_and]; abel

theorem isLift_faceLift {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ N.faces) :
    IsLift (lab N d₀) t (faceLift N d₀ t) := by
  obtain ⟨hs, P, Q, h, hd, hl⟩ := rotLift hN hd₀ hC hL ht 0
  simp only [Function.iterate_zero, id] at hs hd hl
  obtain ⟨h1, h2, h3⟩ := lab_tri hN hd₀ h
  rw [hl, hd] at *
  rw [hd] at h1 h2 h3
  have hQ : det2 Q (-P - Q) = 1 := by rw [det2_R, h]
  refine ⟨primitive_of_det h, primitive_of_det hQ, primitive_of_det (det2_C h), h1, h2, ?_,
    by rw [h]; norm_num, by rw [hQ]; norm_num, by rw [det2_C h]; norm_num⟩
  rw [h3]; exact FaceRot.next hN hs

end lifts

/-- Counting corners at `v`: one for each face through `v`. -/
theorem sum_corners_count {V : ℕ} (v : Fin V) (l : List (Fin V × Fin V × Fin V)) :
    (l.map fun t => ((List.range 3).map fun i =>
        if (rot3^[i] t).1 = v then (1 : ℚ) else 0).sum).sum =
      (((l.flatMap fun f => [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]).filter
        fun e => e.1 == v).length : ℚ) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.filter_append,
      List.length_append, Nat.cast_add]
    congr 1
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Function.iterate_zero, id, Function.iterate_succ,
      Function.comp, rot3, List.filter_cons, List.filter_nil, beq_iff_eq]
    split_ifs <;> simp_all [rot3] <;> norm_num

/-- **The hypothesis can hold.** A strictly convex realization of a prime 6-net gives Rivin's
data for that net. -/
theorem rivinData_of_strictlyConvex (hP : N.IsPrimeSixNet) {R : IdealRealization N}
    (hR : StrictlyConvex R) : RivinData N := by
  obtain ⟨hN, hC, hL, -, -, -⟩ := isPrimeSixNet_parts hP
  have hV := four_le_of_closedOriented hN
  obtain ⟨f0, hf0, -⟩ := exists_face_of_closedOriented hN ⟨0, by omega⟩
  have hd₀ : (f0.1, f0.2.1) ∈ N.dedges := FaceRot.dedge hN (faceRot_of_mem hN hf0)
  obtain ⟨hdist, hsupp, f1, hf1, x1, -, hpos⟩ := convexRealization_of_strictlyConvex hN hR
  set d₀ := (f0.1, f0.2.1)
  refine ⟨{
    lab := lab N d₀
    farey := fareyLabelling hN hd₀
    vec := R.vec
    null := R.null
    future := R.future
    distinct := hdist
    T := N.faces
    closed := hN
    sphere := hP.2.1
    lift := faceLift N d₀
    isLift := fun t ht => isLift_faceLift hN hd₀ hC hL ht
    lambda := ?_
    glue := ?_
    cusp := ?_
    shape := Or.inl ⟨fun t ht x h1 h2 h3 => hsupp t ht x ⟨h1, h2, h3⟩, f1, hf1, x1, hpos⟩ }⟩
  · intro t ht i
    obtain ⟨hs, P, Q, h, -, hl⟩ := rotLift hN hd₀ hC hL ht i
    have hd := FaceRot.dedge hN hs
    rw [hl, R.equilateral _ _ ((graph_adj_iff_adjB N _ _).2
      ⟨fst_ne_snd_of_mem_dedges hN hd, (adjB_of_dedge hd).1⟩)]
    simp only [h]; norm_num
  · intro t₁ ht₁ t₂ ht₂ i j e1' e2'
    obtain ⟨-, P₁, Q₁, h₁, hd₁, hl₁⟩ := rotLift hN hd₀ hC hL ht₁ i
    obtain ⟨-, P₂, Q₂, h₂, hd₂, hl₂⟩ := rotLift hN hd₀ hC hL ht₂ j
    have hUW : det2 Q₁ (-P₁) = 1 := by rw [det2_S, h₁]
    have heq : dart N d₀ Q₁ (-P₁) = dart N d₀ P₂ Q₂ := by
      rw [dart_S hN hd₀ h₁, hd₁, hd₂, e1', e2']; rfl
    obtain ⟨hg, hgP, hgQ⟩ := isDeck_of_dart_eq hN hd₀ h₂ hUW heq
    refine ⟨_, hg, ?_, ?_⟩
    · rw [hl₁, hl₂]; exact Or.inl hgP
    · rw [hl₁, hl₂]; exact Or.inr hgQ
  · intro v
    rw [← length_linkArcs hN v, Net.linkArcs,
      length_filterMap_rotAt v N.faces (closedOriented_parts hN).2.2, ← sum_corners_count]
    unfold cuspLen
    congr 1
    refine List.map_congr_left fun t ht => ?_
    congr 1
    refine List.map_congr_left fun i _ => ?_
    obtain ⟨-, P, Q, h, -, hl⟩ := rotLift hN hd₀ hC hL ht i
    rw [hl]
    split_ifs
    · simp only [cornerLen, det2_R, det2_C h, h]; norm_num
    · rfl

/-- So the hypothesis holds on every separated prime 6-net: `RivinExistence` is not vacuous. -/
theorem rivinData_of_separated : ∃ s₀ : ℝ, ∀ N : Net, N.IsPrimeSixNet →
    N.FlatConeSeparated s₀ → RivinData N := by
  obtain ⟨s₀, hs⟩ := FixedSep.Lift.separatedExistenceFlat
  exact ⟨s₀, fun N hN hsep => by
    obtain ⟨R, hR⟩ := hs N hN hsep
    exact rivinData_of_strictlyConvex hN hR⟩

end IdealPrime
