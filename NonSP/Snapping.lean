import Euclidean.Statement

/-! Exact integer snapping data (RESULTS-r4 §41a, exactsnap.py). The edge
identities, noncongruence, and non-SP obstruction are proved below. Geometric
class membership is stated separately; the numerical checks are not proofs.
G1: 2026-12-08-euclidean-weak-statements. -/

namespace NonSP

/-- Without the SP hypothesis: two embedded undented positive-defect realizations
of one non-SP metric, on a six-net, are not congruent (target). -/
def conjecture_nonSPNonuniqueness : Prop :=
  ∃ N : Net, N.IsSixNet ∧ ∃ X Y : Fin N.V → Fin 3 → ℝ,
    Euclidean.StrictlyNeoconvex N X ∧ Euclidean.StrictlyNeoconvex N Y ∧
    (∀ e ∈ N.edges, Euclidean.length (X e.1) (X e.2) =
      Euclidean.length (Y e.1) (Y e.2)) ∧
    ¬ Euclidean.Congruent N X Y ∧
    ¬ Euclidean.IsSPMetric N (fun a b => Euclidean.length (X a) (X b))

/-- A separate possible failure of general existence. A snapping pair alone does
not prove this target; the metric here must have no Euclidean realization at all. -/
def question_nonSPNonexistence : Prop :=
  ∃ N : Net, N.IsSixNet ∧ ∃ l : Fin N.V → Fin N.V → ℝ,
    Euclidean.ValidMetric N l ∧ (∀ v, 0 < Euclidean.metricDefect N l v) ∧
    ¬ Euclidean.IsSPMetric N l ∧
    ¬ ∃ X : Fin N.V → Fin 3 → ℝ, Euclidean.RealizesMetric N l X

namespace IntegerOctahedron

/-- Literal winding from the saved exact construction. -/
abbrev net : Net := mkNet 6 (by decide)
  [(0,2,4),(2,1,4),(1,3,4),(3,0,4),(2,0,5),(1,2,5),(3,1,5),(0,3,5)]

def p (v : Fin 6) : Fin 3 → ℝ :=
  match v.val with
  | 0 => ![32,0,16]
  | 1 => ![0,-30,-14]
  | 2 => ![-16,24,16]
  | 3 => ![30,15,-14]
  | 4 => ![-16,-24,16]
  | _ => ![-30,15,-14]

def q (v : Fin 6) : Fin 3 → ℝ :=
  match v.val with
  | 0 => ![0,300,139]
  | 1 => ![-240,0,-139]
  | 2 => ![-225,-150,139]
  | 3 => ![120,-240,-139]
  | 4 => ![225,-150,139]
  | _ => ![120,240,-139]

def plus (v : Fin 6) : Fin 3 → ℝ := (64 : ℝ) • p v + q v

def minus (v : Fin 6) : Fin 3 → ℝ := (64 : ℝ) • p v - q v

theorem isPrimeSixNet : net.IsPrimeSixNet := by
  unfold Net.IsPrimeSixNet Net.ClosedOriented Net.SphereLike Net.IsPrime
  decide

theorem flex : Euclidean.InfinitesimalFlex net p q := by
  intro e he
  have hE : ∀ e : Fin 6 × Fin 6, e ∈ net.edges ↔ e ∈
      [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),
       (2,4),(2,5),(3,4),(3,5)] := by
    intro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide
  have he' := (hE e).mp he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
  rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Euclidean.dot, p, q, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- A nonedge distance changes to first order, excluding ambient rigid motions. -/
theorem nontrivial : Euclidean.dot (p 0 - p 1) (q 0 - q 1) ≠ 0 := by
  norm_num [p, q, Euclidean.dot, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem same_squared_edges : ∀ e ∈ net.edges,
    Euclidean.sqDist (plus e.1) (plus e.2) =
      Euclidean.sqDist (minus e.1) (minus e.2) :=
  Euclidean.snapping_edges flex 64

theorem same_edge_lengths : ∀ e ∈ net.edges,
    Euclidean.length (plus e.1) (plus e.2) =
      Euclidean.length (minus e.1) (minus e.2) := by
  intro e he
  exact congrArg Real.sqrt (same_squared_edges e he)

theorem plus_nonedge01 : Euclidean.sqDist (plus 0) (plus 1) = 14994548 := by
  norm_num [Euclidean.sqDist, Euclidean.dot, plus, p, q, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem minus_nonedge01 : Euclidean.sqDist (minus 0) (minus 1) = 8589428 := by
  norm_num [Euclidean.sqDist, Euclidean.dot, minus, p, q, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem not_congruent : ¬ Euclidean.Congruent net plus minus := by
  intro h
  have hd := h (0 : Fin 6) (1 : Fin 6)
  rw [plus_nonedge01, minus_nonedge01] at hd
  norm_num at hd

private theorem plus_sq02 : Euclidean.sqDist (plus 0) (plus 2) = 12049605 := by
  norm_num [Euclidean.sqDist, Euclidean.dot, plus, p, q, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem plus_sq13 : Euclidean.sqDist (plus 1) (plus 3) = 12168000 := by
  norm_num [Euclidean.sqDist, Euclidean.dot, plus, p, q, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem plus_sq03 : Euclidean.sqDist (plus 0) (plus 3) = 5007668 := by
  norm_num [Euclidean.sqDist, Euclidean.dot, plus, p, q, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem plus_sq12 : Euclidean.sqDist (plus 1) (plus 2) = 16778921 := by
  norm_num [Euclidean.sqDist, Euclidean.dot, plus, p, q, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- Exact four-cycle obstruction to additive radii; positivity of the radii is
not even needed for the contradiction. -/
theorem not_sp : ¬ Euclidean.IsSPMetric net
    (fun a b => Euclidean.length (plus a) (plus b)) := by
  rintro ⟨r, _, hr⟩
  have h02 := hr ((0 : Fin 6), (2 : Fin 6)) (by decide)
  have h13 := hr ((1 : Fin 6), (3 : Fin 6)) (by decide)
  have h03 := hr ((0 : Fin 6), (3 : Fin 6)) (by decide)
  have h12 := hr ((1 : Fin 6), (2 : Fin 6)) (by decide)
  have b02 : (3471 : ℝ) ≤ Euclidean.length (plus 0) (plus 2) := by
    rw [Euclidean.length, plus_sq02]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have b13 : (3488 : ℝ) ≤ Euclidean.length (plus 1) (plus 3) := by
    rw [Euclidean.length, plus_sq13]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have b03 : Euclidean.length (plus 0) (plus 3) < 2238 := by
    rw [Euclidean.length, plus_sq03]
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have b12 : Euclidean.length (plus 1) (plus 2) < 4097 := by
    rw [Euclidean.length, plus_sq12]
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

/-- Remaining geometric assertion for this exact snapping pair (open). -/
def conjecture_snappingPair : Prop :=
  Euclidean.StrictlyNeoconvex net plus ∧ Euclidean.StrictlyNeoconvex net minus

/-- Remaining geometric assertion at the original infinitesimally flexible
placement (open). The exact nontrivial flex is proved independently above. -/
def conjecture_shaky : Prop := Euclidean.StrictlyNeoconvex net p

theorem nonuniqueness_of_snapping (h : conjecture_snappingPair) : conjecture_nonSPNonuniqueness :=
  ⟨net, isPrimeSixNet.isSixNet, plus, minus, h.1, h.2,
    same_edge_lengths, not_congruent, not_sp⟩

end IntegerOctahedron
end NonSP
