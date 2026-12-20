import Checkpoint.LargeSizeProjection

namespace Checkpoint.LargeSize
open Filter

theorem finite_closed_cover_entrance {E : Type*} [TopologicalSpace E]
    {I : Type*} [Finite I] (S : I → Set E) (hS : ∀ i, IsClosed (S i))
    (p : ℕ → E) (j : E) (hp : Tendsto p atTop (nhds j))
    (hcover : ∀ n, ∃ i, p n ∈ S i) :
    ∃ n i, p n ∈ S i ∧ j ∈ S i := by
  have havoid : ∀ᶠ x in nhds j, ∀ i, j ∉ S i → x ∉ S i := by
    apply eventually_all.2
    intro i
    by_cases hj : j ∈ S i
    · exact Filter.Eventually.of_forall (by intro x h; exact False.elim (h hj))
    · have hmem : ∀ᶠ x in nhds j, x ∉ S i := (hS i).isOpen_compl.mem_nhds hj
      exact hmem.mono (by intro x hx _; exact hx)
  obtain ⟨n,hn⟩ := (hp.eventually havoid).exists
  obtain ⟨i,hi⟩ := hcover n
  refine ⟨n,i,hi,?_⟩
  by_contra hj
  exact hn i hj hi

theorem barycentric_exit (j k l m : Fin 4 → ℝ) (t a b c : ℝ)
    (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a+b+c=1)
    (hv : j+t • (k-j)=a • j+b • l+c • m)
    (hout : ¬ ∃ A B G : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ G ∧ A+B+G=1 ∧
      k=A • j+B • l+G • m) :
    k=(1+(a-1)/t) • j+(b/t) • l+(c/t) • m ∧
    1+(a-1)/t<0 ∧ 0 ≤ b/t ∧ 0 ≤ c/t ∧ (1+(a-1)/t)+b/t+c/t=1 := by
  have hrepr : k=(1+(a-1)/t) • j+(b/t) • l+(c/t) • m := by
    ext n
    have h := congrFun hv n
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h ⊢
    apply mul_left_cancel₀ (ne_of_gt ht)
    field_simp [ne_of_gt ht]
    <;> nlinarith only [h]
  have hsum : (1+(a-1)/t)+b/t+c/t=1 := by field_simp [ne_of_gt ht]; nlinarith only [hs]
  have hB := div_nonneg hb (le_of_lt ht)
  have hG := div_nonneg hc (le_of_lt ht)
  have hA : 1+(a-1)/t<0 := by
    by_contra hn
    exact hout ⟨_,_,_,le_of_not_gt hn,hB,hG,hsum,hrepr⟩
  exact ⟨hrepr,hA,hB,hG,hsum⟩

theorem barycentric_crossing (j k l m : Fin 4 → ℝ) (t a b c : ℝ)
    (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a+b+c=1) (hv : j+t • (k-j)=a • j+b • l+c • m)
    (hout : ¬ ∃ A B G : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ G ∧ A+B+G=1 ∧
      k=A • j+B • l+G • m) :
    1 < (b+c)/t ∧ 0 ≤ c/(b+c) ∧ c/(b+c) ≤ 1 ∧
    k=j+((b+c)/t) • ((1-c/(b+c)) • l+(c/(b+c)) • m-j) := by
  have he := barycentric_exit j k l m t a b c ht ha hb hc hs hv hout
  have hbc : t < b+c := by
    have hdiv : (a-1)/t < -1 := by linarith [he.2.1]
    have hh := (div_lt_iff₀ ht).mp hdiv
    linarith
  have hbc0 : 0 < b+c := lt_trans ht hbc
  refine ⟨(lt_div_iff₀ ht).2 (by linarith),div_nonneg hc (le_of_lt hbc0),
    (div_le_one hbc0).2 (by linarith),?_⟩
  have hA : 1+(a-1)/t=1-(b+c)/t := by
    field_simp [ne_of_gt ht]
    nlinarith only [hs]
  rw [he.1,hA]
  ext n
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [ne_of_gt ht,ne_of_gt hbc0]
  <;> ring

end Checkpoint.LargeSize
