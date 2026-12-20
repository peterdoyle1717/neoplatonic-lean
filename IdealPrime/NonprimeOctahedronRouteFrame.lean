import IdealPrime.NonprimeActualOctahedronFrame
import IdealPrime.NonprimeOppositeSeams
import IdealPrime.Informal.Background

/-! The frame step on actual listed faces along the cut path. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FiniteRadius

private theorem prime_six_vertices_degree_four {N : Net} (hP : N.IsPrimeSixNet)
    (hV : N.V = 6) (v : Fin N.V) : N.deg v = 4 := by
  have hlow (u : Fin N.V) : 4 ≤ N.deg u := by
    obtain ⟨hd,hsmall⟩ := IdealPrime.Informal.nets_deg hP
    by_contra! hlt
    have he : N.deg u = 3 := by have := (hd u).1; omega
    have := hsmall u he
    omega
  obtain ⟨hN,_,_,hEuler,_,_⟩ := isPrimeSixNet_parts hP
  have hsum : (∑ u : Fin N.V, (N.deg u : ℤ)) = 24 := by
    rw [IdealPrime.Informal.euler_deg hN hEuler, hV]
    norm_num
  by_contra hne
  have hlt : 4 < N.deg v := by have := hlow v; omega
  have hlt' : (∑ _ : Fin N.V, (4 : ℤ)) < ∑ u : Fin N.V, (N.deg u : ℤ) :=
    Finset.sum_lt_sum (fun u _ => by exact_mod_cast hlow u)
      ⟨v,Finset.mem_univ _,by exact_mod_cast hlt⟩
  simp [hsum,hV] at hlt'

set_option maxHeartbeats 900000 in
private theorem ideal_listed_face_frame_of_arc {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : StrictlyConvex R) {a b c i j k v : Fin N.V}
    (harc : (b,c) ∈ N.linkArcs a) (hg : (i,j,k) ∈ N.faces)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hset : faceVerts (i,j,k) = faceVerts (a,b,c)) (hv : OffFace (a,b,c) v) :
    R.vec i+R.vec j+R.vec k = R.vec a+R.vec b+R.vec c ∧
      idealFaceOutwardNormal R (i,j,k) = idealFaceOutwardNormal R (a,b,c) := by
  have ⟨hij,hjk,hki⟩ := closed_oriented_face_distinct N hN (i,j,k) hg
  have hi : i = a ∨ i = b ∨ i = c := by
    have hi : i ∈ faceVerts (i,j,k) := by simp [faceVerts]
    rw [hset] at hi
    simpa only [faceVerts,Finset.mem_insert,Finset.mem_singleton] using hi
  have hj : j = a ∨ j = b ∨ j = c := by
    have hj : j ∈ faceVerts (i,j,k) := by simp [faceVerts]
    rw [hset] at hj
    simpa only [faceVerts,Finset.mem_insert,Finset.mem_singleton] using hj
  have hk : k = a ∨ k = b ∨ k = c := by
    have hk : k ∈ faceVerts (i,j,k) := by simp [faceVerts]
    rw [hset] at hk
    simpa only [faceVerts,Finset.mem_insert,Finset.mem_singleton] using hk
  have hv' : OffFace (i,j,k) v := by
    simp only [OffFace] at hv ⊢
    grind
  have hArcNeg := (ideal_arc_face_outward_normal hN R hR harc).2.2.2.2 v hv
  have hgNeg := (ideal_face_outward_normal hN R hR hg).2.2.2.2 v hv'
  have hcy1 := ideal_outward_normal_cycle R a b c
  have hcy2 := ideal_outward_normal_cycle R b c a
  have hrev := ideal_outward_normal_reverse R R a b c a c b rfl rfl rfl
  have hrev1 := (ideal_outward_normal_cycle R a c b).trans hrev
  have hrev2 := (ideal_outward_normal_cycle R c b a).trans hrev1
  have orders : (i,j,k) = (a,b,c) ∨ (i,j,k) = (b,c,a) ∨ (i,j,k) = (c,a,b) ∨
      (i,j,k) = (a,c,b) ∨ (i,j,k) = (c,b,a) ∨ (i,j,k) = (b,a,c) := by
    simp only [Prod.mk.injEq]
    grind
  simp only [Prod.mk.injEq] at orders
  rcases orders with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact ⟨by abel,hcy1⟩
  · exact ⟨by abel,hcy2.trans hcy1⟩
  all_goals
    first | rw [hrev] at hgNeg | rw [hrev1] at hgNeg | rw [hrev2] at hgNeg
    simp only [FixedSep.mink,Pi.neg_apply] at hArcNeg hgNeg
    linarith only [hArcNeg,hgNeg]

set_option maxHeartbeats 1100000 in
theorem ideal_listed_octahedron_opposite_face_frame {N : Net} (hP : N.IsPrimeSixNet)
    (hV : N.V = 6) (R : IdealRealization N) (hR : StrictlyConvex R)
    {f g : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hg : g ∈ N.faces)
    (hcomp : faceVerts g = Finset.univ \ faceVerts f) :
    let P := R.vec f.1+R.vec f.2.1+R.vec f.2.2
    let E := (-Real.sqrt 2) • idealFaceOutwardNormal R f
    R.vec g.1+R.vec g.2.1+R.vec g.2.2 = (2 : ℝ) • P+(3 : ℝ) • E ∧
      (Real.sqrt 2) • idealFaceOutwardNormal R g = P+(2 : ℝ) • E := by
  rcases f with ⟨a,b,c⟩
  rcases g with ⟨i,j,k⟩
  intro P E
  obtain ⟨x,y,z,hn,hall,harc,hsum,hstep⟩ :=
    ideal_actual_octahedron_frame hP R hR hf (prime_six_vertices_degree_four hP hV a)
      (prime_six_vertices_degree_four hP hV b) (prime_six_vertices_degree_four hP hV c)
  have hset : faceVerts (i,j,k) = faceVerts (x,z,y) := by
    rw [hcomp]
    ext v
    have hs := hall v
    simp only [faceVerts,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton,
      List.mem_cons,List.not_mem_nil,or_false,List.nodup_cons,not_or] at hs hn ⊢
    grind
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  have hxy : x ≠ y := by grind
  have hxz : x ≠ z := by grind
  have hyz : y ≠ z := by grind
  have hao : OffFace (x,z,y) a := by simp only [OffFace]; grind
  obtain ⟨heq,hne⟩ := ideal_listed_face_frame_of_arc hP.1 R hR harc hg hxz hyz.symm hxy.symm hset hao
  exact ⟨heq.trans hsum,(congrArg (fun n : Fin 4 → ℝ => (Real.sqrt 2) • n) hne).trans hstep⟩

theorem ideal_actual_routed_octahedron_frame {N : Net} (hN : N.IsSixNet) (T : PrimeCutTree N)
    {p q r : List Bool} (hp : p ∈ primeLeafAddresses T)
    (hq : q ∈ primeLeafAddresses T) (hr : r ∈ primeLeafAddresses T)
    (hpq : primeBlockAdjacent T p q) (hpr : primeBlockAdjacent T p r) (hrq : r ≠ q)
    (hp4 : 4 < (primeLeafAt T p hp).net.V)
    (hnear : 4 < (primeLeafAt T q hq).net.V ∨ 4 < (primeLeafAt T r hr).net.V)
    (R : IdealRealization (primeLeafAt T p hp).net) (hR : StrictlyConvex R)
    {f g : Fin (primeLeafAt T p hp).net.V × Fin (primeLeafAt T p hp).net.V ×
      Fin (primeLeafAt T p hp).net.V}
    (hf : f ∈ (primeLeafAt T p hp).net.faces) (hg : g ∈ (primeLeafAt T p hp).net.faces)
    (hF : (primeLeafAt T p hp).decode '' (faceVerts f : Set _) =
      Set.range (primeLeafAt T p hp).decode ∩ Set.range (primeLeafAt T q hq).decode)
    (hG : (primeLeafAt T p hp).decode '' (faceVerts g : Set _) =
      Set.range (primeLeafAt T p hp).decode ∩ Set.range (primeLeafAt T r hr).decode) :
    let P := R.vec f.1+R.vec f.2.1+R.vec f.2.2
    let E := (-Real.sqrt 2) • idealFaceOutwardNormal R f
    R.vec g.1+R.vec g.2.1+R.vec g.2.2 = (2 : ℝ) • P+(3 : ℝ) • E ∧
      (Real.sqrt 2) • idealFaceOutwardNormal R g = P+(2 : ℝ) • E := by
  let D := (primeLeafAt T p hp).decode
  let S := Set.range D
  let F := S ∩ Set.range (primeLeafAt T q hq).decode
  let G := S ∩ Set.range (primeLeafAt T r hr).decode
  have hsize : (primeLeafAt T p hp).net.V = 6 := by
    rcases hnear with hq4 | hr4
    · exact (adjacent_non_tetrahedral_prime_leaves_octahedral hN T p q hp hq hpq hp4 hq4).1
    · exact (adjacent_non_tetrahedral_prime_leaves_octahedral hN T p r hp hr hpr hp4 hr4).1
  have hcomplement : G = S \ F := by
    rcases hnear with hq4 | hr4
    · exact non_tetrahedral_opposite_seam hN T p q r hp hq hr hpq hpr hrq hp4 hq4
    · have he : F = S \ G :=
        non_tetrahedral_opposite_seam hN T p r q hp hr hq hpr hpq hrq.symm hp4 hr4
      ext v
      have hs (hv : v ∈ S) : v ∈ F ↔ v ∉ G := by rw [he]; exact and_iff_right hv
      constructor
      · intro hv
        have hm : v ∈ S := hv.1
        exact ⟨hm,fun hvF => ((hs hm).mp hvF) hv⟩
      · rintro ⟨hm,hv⟩
        by_contra! hn
        exact hv ((hs hm).mpr hn)
  change D '' (faceVerts f : Set _) = F at hF
  change D '' (faceVerts g : Set _) = G at hG
  have hinj : Function.Injective D := (primeLeafAt T p hp).injective
  have decode_mem (f : Fin (primeLeafAt T p hp).net.V × Fin (primeLeafAt T p hp).net.V ×
      Fin (primeLeafAt T p hp).net.V) (v : Fin (primeLeafAt T p hp).net.V) :
      D v ∈ D '' (faceVerts f : Set _) ↔ v ∈ faceVerts f := by
    constructor
    · rintro ⟨u,hu,he⟩
      exact hinj he ▸ hu
    · intro hv
      exact ⟨v,hv,rfl⟩
  have hlocal : faceVerts g = Finset.univ \ faceVerts f := by
    ext v
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
    rw [← decode_mem g,← decode_mem f,hG,hF,hcomplement]
    exact and_iff_right (show D v ∈ S from ⟨v,rfl⟩)
  exact ideal_listed_octahedron_opposite_face_frame (primeLeafAt T p hp).prime hsize R hR hf hg hlocal

end IdealPrime.Nonprime
