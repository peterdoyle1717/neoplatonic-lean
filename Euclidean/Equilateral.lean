import Euclidean.Statement
import FixedSep.Link

/-! P1 is the constant-radius instance of the Euclidean SP statements. These
lemmas reuse the existing link-counting theorem; they do not solve P1. -/

namespace Euclidean

theorem spAngle_half : spAngle (1 / 2) (1 / 2) (1 / 2) = Real.pi / 3 := by
  have ha : Real.arcsin (1 / 2) = Real.pi / 6 := by
    have h := Real.arcsin_sin (x := Real.pi / 6)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [Real.sin_pi_div_six] at h
    exact h
  have harg : (1 / 2 : ℝ) * (1 / 2) / (((1 / 2) + (1 / 2)) *
      ((1 / 2) + (1 / 2))) = 1 / 4 := by norm_num
  have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by norm_num
  rw [spAngle, harg, hs, ha]
  ring

theorem half_defect {N : Net} (hN : N.ClosedOriented) (v : Fin N.V) :
    defect N (fun _ => 1 / 2) v = 2 * Real.pi - (N.deg v : ℝ) * (Real.pi / 3) := by
  simp only [defect, spAngle_half]
  simp [FixedSep.length_linkArcs hN, nsmul_eq_mul]

theorem half_convexMetric {N : Net} (hN : N.IsSixNet) :
    ConvexMetric N (fun _ => 1 / 2) := by
  intro v
  rw [half_defect hN.1]
  have hd : (N.deg v : ℝ) ≤ 6 := by
    exact_mod_cast (FixedSep.deg_le_maxDeg v).trans hN.2.2
  nlinarith [Real.pi_pos]

theorem neoplatonic_iff_neoconvex_half {N : Net} (hN : N.IsSixNet)
    (X : Fin N.V → Fin 3 → ℝ) :
    Neoplatonic N X ↔ Neoconvex N (fun _ => 1 / 2) X := by
  constructor
  · intro h
    refine ⟨⟨fun _ => by norm_num, ?_⟩, half_convexMetric hN, h.2⟩
    intro e he
    convert h.1 e he using 1; norm_num
  · intro h
    refine ⟨?_, h.2.2⟩
    intro e he
    convert h.1.2 e he using 1; norm_num

theorem p1Existence_of_existence (h : conjecture_existence) : conjecture_p1Existence := by
  intro N hN
  obtain ⟨X, hX⟩ := h N hN (fun _ => 1 / 2) (fun _ => by norm_num) (half_convexMetric hN)
  exact ⟨X, (neoplatonic_iff_neoconvex_half hN X).mpr hX⟩

theorem p1Uniqueness_of_uniqueness (h : conjecture_uniqueness) : conjecture_p1Uniqueness := by
  intro N hN X Y hX hY
  exact h N hN (fun _ => 1 / 2) (fun _ => by norm_num) (half_convexMetric hN) X Y
    ((neoplatonic_iff_neoconvex_half hN X).mp hX)
    ((neoplatonic_iff_neoconvex_half hN Y).mp hY)

end Euclidean
