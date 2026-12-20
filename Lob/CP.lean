import Lob.Nets

/-!
# CP statement layer: Minkowski form, tangency predicates, witnesses

G1 spec notes/g1-specs/2026-08-16-cp-statement-layer-r1.md, approved
(notes/codex-consults/2026-08-16-cp-statement-layer-r2-g1-output.md).
Bounded content: the Minkowski layer, `IdealCP.EdgeNormalized`,
`FiniteCP.EdgeTangent`, the algebraic K4 witness on a literal
tetrahedral net, and the finite two-center control. Nothing from the
ladder steps (a)-(d); no `SphereLike`.

Signature (+,+,+,-) with future time coordinate at index 3. Agrees
with the CP Gram convention of neoproof-packing
(Packing/MetricControl.lean) after moving the time coordinate to the
last slot: unit hyperboloid `mink X X = -1`, centers at distance `d`
have `mink X Y = -cosh d`, tangent spheres `d = r_a + r_b`.
-/

/-- Minkowski bilinear form on `Fin 4 → ℝ`, signature (+,+,+,-),
time coordinate at index 3. -/
def mink (u v : Fin 4 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3

theorem mink_symm (u v : Fin 4 → ℝ) : mink u v = mink v u := by
  simp only [mink]; ring

/-- Future null vector: on the light cone, positive time coordinate. -/
def FutureNull (u : Fin 4 → ℝ) : Prop := mink u u = 0 ∧ 0 < u 3

/-- Future unit timelike vector: on the unit hyperboloid, positive
time coordinate. -/
def FutureUnitTimelike (x : Fin 4 → ℝ) : Prop := mink x x = -1 ∧ 0 < x 3

/-- Ideal CP data on a net: one vector per vertex. The intended `U v`
are DECORATED null representatives — a choice of scale on each ideal
ray encoding the horosphere. -/
structure IdealCP (N : Net) where
  U : Fin N.V → Fin 4 → ℝ

/-- Equilateral tangency normalization: all vertices future null and
every edge product equal to `-2`. The value `-2` is a property of the
decoration (the lambda = 1 normalization), not of the unscaled rays. -/
def IdealCP.EdgeNormalized {N : Net} (P : IdealCP N) : Prop :=
  (∀ v, FutureNull (P.U v)) ∧
  ∀ e ∈ N.edges, mink (P.U e.1) (P.U e.2) = -2

/-- Finite CP data on a net: sphere centers and radii. -/
structure FiniteCP (N : Net) where
  X : Fin N.V → Fin 4 → ℝ
  r : Fin N.V → ℝ

/-- Edge tangency for finite CP data: unit timelike centers, positive
radii, and each edge's centers at distance `r a + r b`. Asserts edge
tangency only — nothing about nonedge disjointness, embeddedness, or
face realization. -/
def FiniteCP.EdgeTangent {N : Net} (P : FiniteCP N) : Prop :=
  (∀ v, FutureUnitTimelike (P.X v)) ∧ (∀ v, 0 < P.r v) ∧
  ∀ e ∈ N.edges, mink (P.X e.1) (P.X e.2) = - Real.cosh (P.r e.1 + P.r e.2)

/-! ## Validation layer -/

/-- The literal coherently wound tetrahedral net. -/
def tetra : Net :=
  mkNet 4 (by decide) [(0,1,2), (0,2,3), (0,3,1), (1,3,2)]

example : tetra.closedOrientedB = true := by decide
example : tetra.faces.length = 4 := by decide
example : tetra.edges.length = 6 := by decide

namespace CPWitness

noncomputable def s : ℝ := Real.sqrt 2 / 2
noncomputable def t : ℝ := Real.sqrt 6 / 2

theorem s_sq : s * s = 1 / 2 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 :=
    Real.mul_self_sqrt (by norm_num)
  simp only [s, div_mul_div_comm, h]; norm_num

theorem t_sq : t * t = 3 / 2 := by
  have h : Real.sqrt 6 * Real.sqrt 6 = 6 :=
    Real.mul_self_sqrt (by norm_num)
  simp only [t, div_mul_div_comm, h]; norm_num

theorem t_pos : 0 < t := by
  have : (0:ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  simp only [t]; linarith

/-- Componentwise evaluation of `mink` on literal vectors (definitional). -/
theorem mink_explicit (a b c d a' b' c' d' : ℝ) :
    mink ![a, b, c, d] ![a', b', c', d'] = a*a' + b*b' + c*c' - d*d' := rfl

/-- The regular ideal K4 witness: four decorated null vectors with all
six pairwise products `-2` (rational witnesses are impossible: the
Gram determinant `-48` forces `(det A)^2 = 48`, which has no rational
solution). -/
noncomputable def U : Fin 4 → Fin 4 → ℝ :=
  ![![s, s, s, t], ![s, -s, -s, t], ![-s, s, -s, t], ![-s, -s, s, t]]

theorem k4_edgeNormalized :
    (IdealCP.mk U : IdealCP tetra).EdgeNormalized := by
  constructor
  · intro v
    fin_cases v
    · refine ⟨?_, t_pos⟩
      show mink ![s, s, s, t] ![s, s, s, t] = 0
      rw [mink_explicit]
      nlinarith [s_sq, t_sq]
    · refine ⟨?_, t_pos⟩
      show mink ![s, -s, -s, t] ![s, -s, -s, t] = 0
      rw [mink_explicit]
      nlinarith [s_sq, t_sq]
    · refine ⟨?_, t_pos⟩
      show mink ![-s, s, -s, t] ![-s, s, -s, t] = 0
      rw [mink_explicit]
      nlinarith [s_sq, t_sq]
    · refine ⟨?_, t_pos⟩
      show mink ![-s, -s, s, t] ![-s, -s, s, t] = 0
      rw [mink_explicit]
      nlinarith [s_sq, t_sq]
  · intro e he
    have hE : tetra.edges =
        [(⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨3, by decide⟩),
         (⟨0, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩),
         (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩)] := by
      decide
    rw [hE] at he
    fin_cases he
    · show mink ![s, s, s, t] ![-s, s, -s, t] = -2
      rw [mink_explicit]
      nlinarith [s_sq, t_sq]
    · show mink ![s, s, s, t] ![-s, -s, s, t] = -2
      rw [mink_explicit]
      nlinarith [s_sq, t_sq]
    · show mink ![s, s, s, t] ![s, -s, -s, t] = -2
      rw [mink_explicit]
      nlinarith [s_sq, t_sq]
    · show mink ![s, -s, -s, t] ![-s, -s, s, t] = -2
      rw [mink_explicit]
      nlinarith [s_sq, t_sq]
    · show mink ![-s, s, -s, t] ![-s, -s, s, t] = -2
      rw [mink_explicit]
      nlinarith [s_sq, t_sq]
    · show mink ![s, -s, -s, t] ![-s, s, -s, t] = -2
      rw [mink_explicit]
      nlinarith [s_sq, t_sq]

/-- Finite two-center control: the displayed centers, at boost
parameter `a + b`, have Minkowski product `-cosh (a + b)` — a
metric-sign control for the finite layer, which the K4 witness does
not exercise. -/
theorem two_center (a b : ℝ) :
    mink ![0, 0, 0, 1] ![Real.sinh (a+b), 0, 0, Real.cosh (a+b)]
      = - Real.cosh (a + b) := by
  rw [mink_explicit]; ring

end CPWitness
