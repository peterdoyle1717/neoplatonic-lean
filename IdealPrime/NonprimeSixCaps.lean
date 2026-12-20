import IdealPrime.NonprimeCappedConnected
import IdealPrime.NonprimeCappedLink
import IdealPrime.NonprimeEulerBound
import FiniteRadius.Weak

/-! Cutting a missing triangle preserves the six-net hypotheses on both smaller caps. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Topo Net

variable {N : Net}

private theorem cap_dart_no_reverse {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1)
    {e : Fin N.V × Fin N.V} (he : e ∈ faceDarts f) : (e.2,e.1) ∉ faceDarts f := by
  obtain ⟨a,b,c⟩ := f
  obtain ⟨hab,hbc,hca⟩ := hf
  simp only [faceDarts,List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl <;>
    simp [faceDarts,hab,hbc,hca,Ne.symm hab,Ne.symm hbc,Ne.symm hca]

theorem decoded_capped_dart_mem (hN : N.ClosedOriented)
    (X : Finset (Fin N.V × Fin N.V × Fin N.V)) (cap : Fin N.V × Fin N.V × Fin N.V)
    (hc : cap.1 ≠ cap.2.1 ∧ cap.2.1 ≠ cap.2.2 ∧ cap.2.2 ≠ cap.1) :
    let L := cap :: N.faces.filter (· ∈ X)
    let M := reindexFaces L
    M.ClosedOriented → (∀ e ∈ M.dedges, (decodeVertex L e.1,decodeVertex L e.2) ∈ N.dedges) := by
  intro L M hM
  let D : Fin M.V → Fin N.V := decodeVertex L
  have raw (e : Fin M.V × Fin M.V) (he : e ∈ M.dedges) :
      (D e.1,D e.2) ∈ faceDarts cap ∨ (D e.1,D e.2) ∈ N.dedges := by
    have hm : (D e.1,D e.2) ∈ faceListDarts L := by
      rw [← reindexed_darts_decode L]
      exact List.mem_map.mpr ⟨e,he,rfl⟩
    change (D e.1,D e.2) ∈ faceDarts cap ++ faceListDarts (N.faces.filter (· ∈ X)) at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact Or.inl hm
    · obtain ⟨f,hf,hfd⟩ := List.mem_flatMap.mp hm
      exact Or.inr (mem_dedges_of_fd (List.mem_filter.mp hf).1 hfd)
  intro e he
  rcases raw e he with hu | ho
  · have hrev := raw (e.2,e.1) ((closedOriented_parts hM).2.1 _ he)
    exact (closedOriented_parts hN).2.1 _ (hrev.resolve_left (cap_dart_no_reverse hc hu))
  · exact ho

theorem capped_degree_le (hN : N.ClosedOriented)
    (X : Finset (Fin N.V × Fin N.V × Fin N.V)) (cap : Fin N.V × Fin N.V × Fin N.V)
    (hc : cap.1 ≠ cap.2.1 ∧ cap.2.1 ≠ cap.2.2 ∧ cap.2.2 ≠ cap.1) :
    let L := cap :: N.faces.filter (· ∈ X)
    let M := reindexFaces L
    M.ClosedOriented → ∀ v, M.deg v ≤ N.deg (decodeVertex L v) := by
  intro L M hM v
  let D : Fin M.V → Fin N.V := decodeVertex L
  let P := Prod.map D D
  have hd : Function.Injective D := fun _ _ h =>
    (faceListNumbering L).symm.injective (Subtype.ext h)
  have hp : Function.Injective P := fun _ _ h =>
    Prod.ext (hd (congrArg Prod.fst h)) (hd (congrArg Prod.snd h))
  let A := M.dedges.filter fun e => e.1 == v
  let B := N.dedges.filter fun e => e.1 == D v
  have hsub : A.toFinset.image P ⊆ B.toFinset := by
    intro d h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨he,hev⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    exact ⟨decoded_capped_dart_mem hN X cap hc hM e he,beq_iff_eq.mpr (congrArg D (beq_iff_eq.mp hev))⟩
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hp,
    List.toFinset_card_of_nodup ((closedOriented_parts hM).1.filter _),
    List.toFinset_card_of_nodup ((closedOriented_parts hN).1.filter _),
    length_out_eq_deg hM,length_out_eq_deg hN] at hcard

private theorem maxDeg_le_of_degrees {M : Net} {n : ℕ} (h : ∀ v, M.deg v ≤ n) : M.maxDeg ≤ n := by
  unfold Net.maxDeg
  have fold_le (l : List ℕ) (hl : ∀ a ∈ l, a ≤ n) : l.foldr max 0 ≤ n := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons a l ih =>
      exact max_le (hl a (List.mem_cons_self)) (ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)))
  apply fold_le
  intro a ha
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
  exact h v

private theorem capped_face_length (hN : N.ClosedOriented)
    {X : Finset (Fin N.V × Fin N.V × Fin N.V)} (hX : X ⊆ N.faces.toFinset)
    (cap : Fin N.V × Fin N.V × Fin N.V) :
    (reindexFaces (cap :: N.faces.filter (· ∈ X))).faces.length = X.card + 1 := by
  have hlen := congrArg List.length (reindexed_faces_decode (cap :: N.faces.filter (· ∈ X)))
  simp only [List.length_map,List.length_cons] at hlen
  have hx : (N.faces.filter (· ∈ X)).toFinset = X := by
    ext f
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hf => ⟨List.mem_toFinset.mp (hX hf),hf⟩⟩
  rw [← List.toFinset_card_of_nodup ((faces_nodup hN).filter _),hx] at hlen
  exact hlen

private theorem corner_support_cover (hN : N.ClosedOriented)
    (X : Finset (Fin N.V × Fin N.V × Fin N.V)) :
    cornerSet N X ∪ cornerSet N (N.faces.toFinset \ X) = Finset.univ := by
  ext v
  simp only [Finset.mem_union,Finset.mem_univ,iff_true,cornerSet,Finset.mem_filter,true_and]
  obtain ⟨f,hf,hvf⟩ := exists_face_of_closedOriented hN v
  have hv : IsCornerOf v f := by simpa only [IsCornerOf,eq_comm] using hvf
  by_cases hfx : f ∈ X
  · exact Or.inl ⟨f,hfx,hv⟩
  · exact Or.inr ⟨f,Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hf,hfx⟩,hv⟩

theorem two_smaller_six_caps (hN : N.IsSixNet)
    {a b c : Fin N.V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (eab : N.edgeOf (a,b) ∈ N.edges) (ebc : N.edgeOf (b,c) ∈ N.edges)
    (eca : N.edgeOf (c,a) ∈ N.edges)
    (hmissing : ∀ f ∈ N.faces, ¬ (IsCornerOf a f ∧ IsCornerOf b f ∧ IsCornerOf c f)) :
    ∃ X ⊆ N.faces.toFinset, faceBdry N X = triangleBoundary N a b c ∧
      ∃ cap₁ cap₂ : Fin N.V × Fin N.V × Fin N.V,
        (cap₁ = (a,b,c) ∨ cap₁ = (a,c,b)) ∧ (cap₂ = (a,b,c) ∨ cap₂ = (a,c,b)) ∧
        let X₂ := N.faces.toFinset \ X
        let M₁ := reindexFaces (cap₁ :: N.faces.filter (· ∈ X))
        let M₂ := reindexFaces (cap₂ :: N.faces.filter (· ∈ X₂))
        M₁.IsSixNet ∧ M₂.IsSixNet ∧ M₁.V < N.V ∧ M₂.V < N.V := by
  obtain ⟨hO,hS,hmax⟩ := hN
  obtain ⟨X,hX,hB,hcommon,hsmall₁,hsmall₂⟩ :=
    missing_triangle_face_partition hO hS hab hbc hca eab ebc eca hmissing
  let X₂ := N.faces.toFinset \ X
  have hX₂ : X₂ ⊆ N.faces.toFinset := Finset.sdiff_subset
  have hB₂ := (boundary_complement hO hX).trans hB
  obtain ⟨cap₁,hcap₁,hO₁,hv₁⟩ := closed_capped_side hO hX hab hbc hca hB hmissing
  obtain ⟨cap₂,hcap₂,hO₂,hv₂⟩ := closed_capped_side hO hX₂ hab hbc hca hB₂ hmissing
  let M₁ := reindexFaces (cap₁ :: N.faces.filter (· ∈ X))
  let M₂ := reindexFaces (cap₂ :: N.faces.filter (· ∈ X₂))
  have hc₁ := capped_side_connected hO hS hX hab hbc hca hB hcap₁ hO₁
  have hc₂ := capped_side_connected hO hS hX₂ hab hbc hca hB₂ hcap₂ hO₂
  have hparts := hS
  unfold Net.SphereLike Net.sphereLikeB at hparts
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies] at hparts
  have hL₁ := capped_link_cycle hO hparts.1.2 X cap₁ hO₁
  have hL₂ := capped_link_cycle hO hparts.1.2 X₂ cap₂ hO₂
  have hE : N.V + N.faces.length = N.edges.length + 2 := by simpa [Net.eulerB] using hparts.2
  have hg₁ := euler_upper_bound hO₁ hL₁ hc₁
  have hg₂ := euler_upper_bound hO₂ hL₂ hc₂
  have hseam : ({a,b,c} : Finset (Fin N.V)).card = 3 := by simp [hab,hbc,hca.symm]
  have hvs := Finset.card_union_add_card_inter (cornerSet N X) (cornerSet N X₂)
  rw [corner_support_cover hO X,hcommon,Finset.card_univ,Fintype.card_fin,hseam,← hv₁,← hv₂] at hvs
  have hf₁ := capped_face_length hO hX cap₁
  have hf₂ := capped_face_length hO hX₂ cap₂
  have hXsum : X.card + X₂.card = N.faces.length := by
    rw [show X₂.card = N.faces.toFinset.card - X.card from Finset.card_sdiff_of_subset hX]
    rw [← List.toFinset_card_of_nodup (faces_nodup hO)]
    have := Finset.card_le_card hX
    omega
  have hfs : M₁.faces.length + M₂.faces.length = N.faces.length + 2 := by
    change M₁.faces.length = X.card + 1 at hf₁
    change M₂.faces.length = X₂.card + 1 at hf₂
    omega
  have edge_count {M : Net} (h : M.ClosedOriented) : 3 * M.faces.length = 2 * M.edges.length :=
    length_dedges.symm.trans (length_dedges_eq h)
  have hes : M₁.edges.length + M₂.edges.length = N.edges.length + 3 := by
    have h₁ : 3 * M₁.faces.length = 2 * M₁.edges.length := edge_count hO₁
    have h₂ : 3 * M₂.faces.length = 2 * M₂.edges.length := edge_count hO₂
    have h₀ := edge_count hO
    omega
  have he₁ : M₁.eulerB = true := by
    simp only [Net.eulerB,beq_iff_eq]
    change M₁.V + M₁.faces.length ≤ M₁.edges.length + 2 at hg₁
    change M₂.V + M₂.faces.length ≤ M₂.edges.length + 2 at hg₂
    change N.V + 3 = M₁.V + M₂.V at hvs
    omega
  have he₂ : M₂.eulerB = true := by
    simp only [Net.eulerB,beq_iff_eq]
    have he' : M₁.V + M₁.faces.length = M₁.edges.length + 2 := beq_iff_eq.mp he₁
    change N.V + 3 = M₁.V + M₂.V at hvs
    omega
  have hdistinct (f : Fin N.V × Fin N.V × Fin N.V) (h : f = (a,b,c) ∨ f = (a,c,b)) :
      f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1 := by
    rcases h with rfl | rfl
    · exact ⟨hab,hbc,hca⟩
    · exact ⟨hca.symm,hbc.symm,hab.symm⟩
  have hmax₁ := maxDeg_le_of_degrees (fun v =>
    ((capped_degree_le hO X cap₁ (hdistinct cap₁ hcap₁) hO₁ v).trans (deg_le_maxDeg _)).trans hmax)
  have hmax₂ := maxDeg_le_of_degrees (fun v =>
    ((capped_degree_le hO X₂ cap₂ (hdistinct cap₂ hcap₂) hO₂ v).trans (deg_le_maxDeg _)).trans hmax)
  have sphere {M : Net} (hC : M.connectedB = true)
      (hL : ∀ v, M.linkCycleB v = true) (hE : M.eulerB = true) : M.SphereLike := by
    simp [Net.SphereLike,Net.sphereLikeB,List.all_eq_true,hC,hL,hE]
  exact ⟨X,hX,hB,cap₁,cap₂,hcap₁,hcap₂,⟨hO₁,sphere hc₁ hL₁ he₁,hmax₁⟩,
    ⟨hO₂,sphere hc₂ hL₂ he₂,hmax₂⟩,by rw [hv₁]; exact hsmall₁,by rw [hv₂]; exact hsmall₂⟩

end IdealPrime.Nonprime
