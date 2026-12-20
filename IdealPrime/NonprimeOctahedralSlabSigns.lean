import FixedSep.Nondeg

/-! Sign propagation across ordered octahedral seam planes. -/
namespace IdealPrime.Nonprime

theorem octahedral_forward_evaluation_sign {p e : ℕ → ℝ} {m j : ℕ}
    (hp : ∀ k < m, p (k+1) = 2*p k+3*e k)
    (he : ∀ k < m, e (k+1) = p k+2*e k)
    (hpj : p j < 0) (hej : e j ≤ 0) :
    ∀ i, j ≤ i → i ≤ m → p i < 0 ∧ e i ≤ 0 ∧ (j < i → e i < 0) := by
  intro i hji
  induction i, hji using Nat.le_induction with
  | base =>
    intro _
    exact ⟨hpj,hej,fun h => (Nat.lt_irrefl j h).elim⟩
  | succ k h jk =>
    intro hkm
    have hk : k < m := by omega
    obtain ⟨hpk,hek,_⟩ := jk hk.le
    have hs : e (k+1) < 0 := by linarith only [he k hk,hpk,hek]
    exact ⟨by linarith only [hp k hk,hpk,hek],hs.le,fun _ => hs⟩

theorem octahedral_backward_evaluation_sign {p e : ℕ → ℝ} {m j : ℕ}
    (hp : ∀ k < m, p (k+1) = 2*p k+3*e k)
    (he : ∀ k < m, e (k+1) = p k+2*e k)
    (hjm : j ≤ m) (hpj : p j < 0) (hej : 0 ≤ e j) :
    ∀ i, i ≤ j → p i < 0 ∧ 0 ≤ e i ∧ (i < j → 0 < e i) := by
  have hback (d : ℕ) (hd : d ≤ j) :
      p (j-d) < 0 ∧ 0 ≤ e (j-d) ∧ (0 < d → 0 < e (j-d)) := by
    induction d with
    | zero =>
      rw [Nat.sub_zero]
      exact ⟨hpj,hej,fun h => (Nat.lt_irrefl 0 h).elim⟩
    | succ d ih =>
      let k := j-(d+1)
      have hkd : k+1 = j-d := by dsimp [k]; omega
      have hk : k < m := by dsimp [k]; omega
      obtain ⟨hpk,hek,_⟩ := ih (by omega)
      rw [← hkd] at hpk hek
      have hs : 0 < e k := by linarith only [hp k hk,he k hk,hpk,hek]
      exact ⟨by linarith only [hp k hk,he k hk,hpk,hek],hs.le,fun _ => hs⟩
  intro i hij
  have h := hback (j-i) (by omega)
  have hi : j-(j-i) = i := by omega
  rw [hi] at h
  exact ⟨h.1,h.2.1,fun hlt => h.2.2 (by omega)⟩

theorem octahedral_seam_lift_sign {P E : ℕ → Fin 4 → ℝ} {m j : ℕ} (hjm : j ≤ m)
    (hstep : ∀ k < m, P (k+1) = (2 : ℝ) • P k+(3 : ℝ) • E k ∧
      E (k+1) = P k+(2 : ℝ) • E k)
    (x : Fin 4 → ℝ) (hpj : FixedSep.mink (P j) x < 0) (hej : FixedSep.mink (E j) x = 0) :
    ∀ i ≤ m, FixedSep.mink (P i) x < 0 ∧
      (i < j → 0 < FixedSep.mink (E i) x) ∧
      (i = j → FixedSep.mink (E i) x = 0) ∧
      (j < i → FixedSep.mink (E i) x < 0) := by
  let p k := FixedSep.mink (P k) x
  let e k := FixedSep.mink (E k) x
  have hp (k : ℕ) (hk : k < m) : p (k+1) = 2*p k+3*e k := by
    simp only [p,e,(hstep k hk).1,FixedSep.mink,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have he (k : ℕ) (hk : k < m) : e (k+1) = p k+2*e k := by
    simp only [p,e,(hstep k hk).2,FixedSep.mink,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hforward := octahedral_forward_evaluation_sign hp he hpj hej.le
  have hback := octahedral_backward_evaluation_sign hp he hjm hpj hej.ge
  intro i hi
  refine ⟨?_,fun hij => (hback i hij.le).2.2 hij,?_ ,fun hji => (hforward i hji.le hi).2.2 hji⟩
  · rcases le_total i j with h | h
    · exact (hback i h).1
    · exact (hforward i h hi).1
  · rintro rfl
    exact hej

end IdealPrime.Nonprime
