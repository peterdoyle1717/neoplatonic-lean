import IdealPrime.HeadQuad
import IdealPrime.NetRev

/-!
# The reflected witness (second proof, mirror heads)

nw3000 §2 and §4 use facts at *mirror* heads, unit sectors whose last side is long. Rather than
reprove the fan lemmas clockwise, reflect the whole witness: `R.refl : RivinWitness N.rev` reads
every face of `T` backwards, reflects the first spatial coordinate of every vertex vector and swaps
the coordinates of every Farey point. A mirror head of `R` is a first-long head of `R.refl`, and
physical angles and lambda lengths, being Minkowski quantities, do not change.

G1 audit: `notes/g1-specs/2026-11-06-reflection.md` (approved with fixes,
`notes/codex-consults/2026-11-06-045023-g1-reflection.md`).
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests Matrix

/-! ## The three involutions -/

/-- Swap the coordinates of a Farey point. -/
def swapZ (X : Z2) : Z2 := ![X 1, X 0]

/-- The matrix of `swapZ`. -/
def swapM : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- Reflect the first spatial coordinate. -/
def reflV (v : Fin 4 → ℝ) : Fin 4 → ℝ := ![-v 0, v 1, v 2, v 3]

/-- The lift of a reversed face: swap every point and read the triangle backwards. -/
def liftRev (L : Z2 × Z2 × Z2) : Z2 × Z2 × Z2 := (swapZ L.1, swapZ L.2.2, swapZ L.2.1)

/-- Swap every point of a triple. -/
def swap3 (L : Z2 × Z2 × Z2) : Z2 × Z2 × Z2 := (swapZ L.1, swapZ L.2.1, swapZ L.2.2)

theorem swapZ_swapZ (X : Z2) : swapZ (swapZ X) = X := by
  ext i; fin_cases i <;> rfl

theorem swapZ_neg (X : Z2) : swapZ (-X) = -swapZ X := by
  ext i; fin_cases i <;> rfl

theorem swapZ_sub (X Y : Z2) : swapZ (X - Y) = swapZ X - swapZ Y := by
  ext i; fin_cases i <;> rfl

theorem det2_swapZ (X Y : Z2) : det2 (swapZ X) (swapZ Y) = det2 Y X := by
  simp [det2, swapZ]; ring

theorem primitive_swapZ {X : Z2} (h : Primitive X) : Primitive (swapZ X) := by
  simpa [Primitive, swapZ, Int.gcd_comm] using h

theorem swapM_mulVec (X : Z2) : swapM *ᵥ X = swapZ X := by
  ext i; fin_cases i <;> simp [swapM, swapZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem det_swapM : swapM.det = -1 := by simp [swapM, Matrix.det_fin_two]

theorem PEq.swapZ {X Y : Z2} (h : PEq X Y) : PEq (IdealPrime.swapZ X) (IdealPrime.swapZ Y) := by
  simpa [swapM_mulVec] using h.mulVec swapM

theorem mink_reflV (a b : Fin 4 → ℝ) : mink (reflV a) (reflV b) = mink a b := by
  simp [mink, reflV]

theorem reflV_three (v : Fin 4 → ℝ) : reflV v 3 = v 3 := rfl

theorem det4_reflV (a b c d : Fin 4 → ℝ) :
    det4 (reflV a) (reflV b) (reflV c) (reflV d) = -det4 a b c d := by
  simp only [det4_eq, reflV]; simp; ring

theorem det4_reflV_swap (a b c d : Fin 4 → ℝ) :
    det4 (reflV a) (reflV c) (reflV b) (reflV d) = det4 a b c d := by
  simp only [det4_eq, reflV]; simp; ring

theorem det4_reflV_swap' (a b c d : Fin 4 → ℝ) :
    det4 (reflV b) (reflV a) (reflV c) (reflV d) = det4 a b c d := by
  simp only [det4_eq, reflV]; simp; ring

theorem cornerLen_rev (X Y Z : Z2) :
    cornerLen (swapZ X) (swapZ Z) (swapZ Y) = cornerLen X Y Z := by
  simp only [cornerLen, det2_swapZ, mul_comm]

/-! ## Rotation bookkeeping (G1 fix 2) -/

theorem rot3_rev3_corner {α : Type*} (t : α × α × α) (i : ℕ) :
    rot3^[i] (rev3 t) = rev3 (rot3^[(3 - i % 3) % 3] t) := by
  rw [rot3_iter_mod]
  obtain h | h | h : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  all_goals rw [h]; rfl

theorem rot3_rev3_edge {α : Type*} (t : α × α × α) (i : ℕ) :
    rot3^[i] (rev3 t) =
      ((rot3^[2 - i % 3] t).2.1, (rot3^[2 - i % 3] t).1, (rot3^[2 - i % 3] t).2.2) := by
  rw [rot3_iter_mod]
  obtain h | h | h : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  all_goals rw [h]; rfl

theorem rot3_swap3 (L : Z2 × Z2 × Z2) (i : ℕ) : rot3^[i] (swap3 L) = swap3 (rot3^[i] L) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [rot3_iter_succ, rot3_iter_succ, ih]; rfl

theorem liftRev_eq (L : Z2 × Z2 × Z2) : liftRev L = rev3 (swap3 L) := rfl

theorem rot3_liftRev_edge (L : Z2 × Z2 × Z2) (i : ℕ) :
    rot3^[i] (liftRev L) = (swapZ (rot3^[2 - i % 3] L).2.1, swapZ (rot3^[2 - i % 3] L).1,
      swapZ (rot3^[2 - i % 3] L).2.2) := by
  rw [liftRev_eq, rot3_rev3_edge, rot3_swap3]; rfl

theorem isFaceRot_rev {N : Net} {a b c : Fin N.V} (h : IsFaceRot N b a c) : IsFaceRot N.rev a b c := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl (List.mem_map_of_mem (f := rev3) h))
  · exact Or.inl (List.mem_map_of_mem (f := rev3) h)
  · exact Or.inr (Or.inr (List.mem_map_of_mem (f := rev3) h))

theorem corner_sum_rev {V : ℕ} (s : Fin V × Fin V × Fin V) (L : Z2 × Z2 × Z2) (v : Fin V) :
    ((List.range 3).map fun i => if (rot3^[i] (rev3 s)).1 = v then
      cornerLen (rot3^[i] (liftRev L)).1 (rot3^[i] (liftRev L)).2.1 (rot3^[i] (liftRev L)).2.2
      else 0).sum =
    ((List.range 3).map fun i => if (rot3^[i] s).1 = v then
      cornerLen (rot3^[i] L).1 (rot3^[i] L).2.1 (rot3^[i] L).2.2 else 0).sum := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Function.iterate_succ,
    Function.iterate_zero, Function.comp, id, rot3, rev3, liftRev]
  rw [cornerLen_rev, cornerLen_rev, cornerLen_rev]
  ring

/-! ## The reflected witness -/

variable {N : Net}

theorem polyhedronFaces_refl {V : ℕ} {T : List (Fin V × Fin V × Fin V)} {vec : Fin V → Fin 4 → ℝ}
    (h : PolyhedronFaces T vec) : PolyhedronFaces (T.map rev3) fun v => reflV (vec v) := by
  obtain ⟨hP1, t, ht, x, hx⟩ := h
  refine ⟨fun t ht x h1 h2 h3 => ?_, rev3 t, List.mem_map_of_mem ht, x, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    simpa [rev3, det4_reflV_swap] using hP1 s hs x h1 h3 h2
  · simpa [rev3, det4_reflV_swap] using hx

/-- The reflection of a Rivin witness: the witness for the reversed net. -/
def RivinWitness.refl (R : RivinWitness N) (hN : N.ClosedOriented) : RivinWitness N.rev where
  lab X := R.lab (swapZ X)
  farey := by
    refine ⟨fun X => by simp only [swapZ_neg, R.farey.neg], fun A B h => ?_⟩
    have h' : det2 (swapZ B) (swapZ A) = 1 := by rw [det2_swapZ, h]
    have := R.farey.tri _ _ h'
    rw [show -swapZ B - swapZ A = swapZ (-A - B) by rw [swapZ_sub, swapZ_neg]; abel] at this
    exact isFaceRot_rev this
  vec v := reflV (R.vec v)
  null v := by rw [mink_reflV]; exact R.null v
  future v := R.future v
  distinct a b h := by rw [mink_reflV]; exact R.distinct a b h
  T := R.T.map rev3
  closed := closedOriented_rev (N := Net.mk N.V R.T) R.closed
  sphere := sphereLike_rev (N := Net.mk N.V R.T) R.closed R.sphere
  lift t := liftRev (R.lift (rev3 t))
  isLift t ht := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    obtain ⟨p1, p2, p3, l1, l2, l3, d1, d2, d3⟩ := R.isLift s hs
    refine ⟨primitive_swapZ p1, primitive_swapZ p3, primitive_swapZ p2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [liftRev, rev3, swapZ_swapZ] using l1
    · simpa [liftRev, rev3, swapZ_swapZ] using l3
    · simpa [liftRev, rev3, swapZ_swapZ] using l2
    · simpa [liftRev, rev3, det2_swapZ] using d3
    · simpa [liftRev, rev3, det2_swapZ] using d2
    · simpa [liftRev, rev3, det2_swapZ] using d1
  lambda t ht i := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    rw [rev3_rev3, rot3_rev3_edge, rot3_liftRev_edge]
    dsimp only
    rw [mink_reflV, mink_comm, det2_swapZ]
    exact R.lambda s hs _
  glue t₁ ht₁ t₂ ht₂ i j h1 h2 := by
    obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.1 ht₁
    obtain ⟨s₂, hs₂, rfl⟩ := List.mem_map.1 ht₂
    rw [rot3_rev3_edge] at h1 h2
    rw [rot3_rev3_edge] at h1 h2
    obtain ⟨g, hg, e1, e2⟩ := R.glue s₁ hs₁ s₂ hs₂ (2 - i % 3) (2 - j % 3) h2 h1
    refine ⟨swapM * g * swapM, ⟨?_, fun X hX => ?_⟩, ?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_mul, det_swapM, hg.1]; ring
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, swapM_mulVec, swapM_mulVec]
      dsimp only; rw [swapZ_swapZ]
      exact hg.2 _ (primitive_swapZ hX)
    · rw [rev3_rev3, rev3_rev3, rot3_liftRev_edge, rot3_liftRev_edge]
      dsimp only
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, swapM_mulVec, swapM_mulVec, swapZ_swapZ]
      exact e2.swapZ
    · rw [rev3_rev3, rev3_rev3, rot3_liftRev_edge, rot3_liftRev_edge]
      dsimp only
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, swapM_mulVec, swapM_mulVec, swapZ_swapZ]
      exact e1.swapZ
  cusp v := by
    rw [deg_rev hN, ← R.cusp v]
    simp only [cuspLen, List.map_map]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp, rev3_rev3]
    exact corner_sum_rev s (R.lift s) v
  shape := by
    rcases R.shape with ⟨hP1, t, ht, x, hx⟩ | ⟨n, hn, hnv, hD⟩
    · exact Or.inl (polyhedronFaces_refl ⟨hP1, t, ht, x, hx⟩)
    · refine Or.inr ⟨reflV n, fun h => hn ?_, fun v => by rw [mink_reflV]; exact hnv v, ?_⟩
      · ext k
        have := congrFun h k
        fin_cases k <;> simp_all [reflV]
      intro t₁ ht₁ t₂ ht₂ i j h1 h2 hpos x
      obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.1 ht₁
      obtain ⟨s₂, hs₂, rfl⟩ := List.mem_map.1 ht₂
      simp only [rot3_rev3_edge] at h1 h2 hpos ⊢
      rw [det4_reflV_swap', det4_reflV_swap'] at hpos ⊢
      exact hD s₁ hs₁ s₂ hs₂ _ _ h2 h1 hpos x

section Dictionary

variable {R : RivinWitness N} (hN : N.ClosedOriented)

theorem physL_reflV (u v w w' : Fin 4 → ℝ) :
    physL (reflV u) (reflV v) (reflV w) (reflV w') = physL u v w w' := by
  simp only [physL, ht, mink_reflV]

theorem isDeck_refl {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : IsDeck R.lab g) :
    IsDeck (R.refl hN).lab (swapM * g * swapM) := by
  refine ⟨?_, fun X hX => ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, det_swapM, hg.1]; ring
  · show R.lab (swapZ _) = R.lab (swapZ X)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, swapM_mulVec, swapM_mulVec, swapZ_swapZ]
    exact hg.2 _ (primitive_swapZ hX)

/-- The placed face of the reflected witness read from the same vertex (G1 fix 3). -/
def TFace.refl (F : TFace R) : TFace (R.refl hN) :=
  ⟨rev3 F.t, List.mem_map_of_mem F.mem, (3 - F.i % 3) % 3, swapM * F.g * swapM, isDeck_refl hN F.deck⟩

theorem TFace.refl_labs (F : TFace R) : (F.refl hN).labs = rev3 F.labs := by
  show rot3^[(3 - F.i % 3) % 3] (rev3 F.t) = rev3 (rot3^[F.i] F.t)
  rw [rot3_rev3_corner, rot3_iter_mod F.t F.i]
  congr 2
  omega

theorem TFace.refl_lft (F : TFace R) : (F.refl hN).lft = liftRev F.lft := by
  show rot3^[(3 - F.i % 3) % 3] (liftRev (R.lift (rev3 (rev3 F.t)))) = liftRev (rot3^[F.i] (R.lift F.t))
  rw [rev3_rev3, liftRev_eq, rot3_rev3_corner, rot3_swap3, liftRev_eq, rot3_iter_mod (R.lift F.t) F.i]
  congr 3
  omega

theorem TFace.refl_pts (F : TFace R) : (F.refl hN).pts = liftRev F.pts := by
  have e : ∀ X, (swapM * F.g * swapM) *ᵥ swapZ X = swapZ (F.g *ᵥ X) := fun X => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, swapM_mulVec, swapM_mulVec, swapZ_swapZ]
  simp only [TFace.pts, TFace.refl_lft]
  show ((swapM * F.g * swapM) *ᵥ swapZ F.lft.1, (swapM * F.g * swapM) *ᵥ swapZ F.lft.2.2,
    (swapM * F.g * swapM) *ᵥ swapZ F.lft.2.1) = _
  rw [e, e, e]; rfl

end Dictionary

end IdealPrime
