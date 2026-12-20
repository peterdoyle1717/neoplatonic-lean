import IdealPrime.NonprimePrimeEmbedding
import IdealPrime.NonprimeIdealDecoration

/-! Exact pairwise block intersections descend to the original boundary. -/
namespace IdealPrime.Nonprime

open FixedSep FiniteRadius

private theorem hull_decode_image {N M : Net} (Z : Fin N.V → Fin 4 → ℝ)
    (D : Fin M.V → Fin N.V) (R : IdealRealization M)
    (hZ : ∀ i, R.vec i = Z (D i)) (A : Finset (Fin M.V)) :
    hull Z (A.image D) = hull R.vec A := by
  unfold hull
  congr 1
  ext x
  simp only [Set.mem_image,Finset.mem_coe,Finset.mem_image]
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,hx⟩
    exact ⟨u,hu,by simpa only [hZ] using hx⟩
  · rintro ⟨u,hu,hx⟩
    exact ⟨D u,⟨u,hu,rfl⟩,by simpa only [hZ] using hx⟩

private theorem image_faceVerts {N M : Net} (D : Fin M.V → Fin N.V)
    (f : Fin M.V × Fin M.V × Fin M.V) :
    (faceVerts f).image D = faceVerts (mapFace D f) := by
  simp [faceVerts,mapFace]

private theorem decoded_face_hull_inter {N M : Net} (Z : Fin N.V → Fin 4 → ℝ)
    (D : Fin M.V → Fin N.V) (hD : Function.Injective D) (R : IdealRealization M)
    (hR : FixedSep.StrictlyConvex R) (hZ : ∀ i, R.vec i = Z (D i))
    {f : Fin M.V × Fin M.V × Fin M.V} (hf : f ∈ M.faces)
    (A : Finset (Fin N.V)) (hA : A ⊆ Finset.univ.image D) :
    hull Z (faceVerts (mapFace D f)) ∩ hull Z A =
      hull Z (faceVerts (mapFace D f) ∩ A) := by
  let B := Finset.univ.filter (fun i => D i ∈ A)
  have hB : B.image D = A := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hi).2
    · intro hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hA hv)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
  have h := ideal_strictlyConvex_face_hull_inter_vertices R hR hf B
  rw [← hull_decode_image Z D R hZ (faceVerts f),← hull_decode_image Z D R hZ B,
    ← hull_decode_image Z D R hZ (faceVerts f ∩ B),Finset.image_inter _ _ hD,
    image_faceVerts,hB] at h
  exact h

private theorem original_hull_mono {N : Net} {Z : Fin N.V → Fin 4 → ℝ}
    {A B : Finset (Fin N.V)} (h : A ⊆ B) : hull Z A ⊆ hull Z B :=
  convexHull_mono (Set.image_mono h)

theorem ideal_embedded_of_prime_leaf_hulls {N : Net} (hN : N.ClosedOriented)
    (T : PrimeCutTree N) (R : IdealRealization N)
    (hR : ∀ (p : List Bool) (hp : p ∈ primeLeafAddresses T),
      ∃ S : IdealRealization (primeLeafAt T p hp).net, FixedSep.StrictlyConvex S ∧
        ∀ i, S.vec i = R.vec ((primeLeafAt T p hp).decode i))
    (hsep : ∀ (p q : {a // a ∈ primeLeafAddresses T}),
      let S := Finset.univ.image (primeLeafAt T p.val p.property).decode
      let U := Finset.univ.image (primeLeafAt T q.val q.property).decode
      hull R.vec S ∩ hull R.vec U = hull R.vec (S ∩ U)) :
    Embedded N R.vec := by
  refine ⟨ideal_faces_affineIndependent hN R,?_⟩
  have locate (f : Fin N.V × Fin N.V × Fin N.V) (hf : f ∈ N.faces) :
      ∃ p : {a // a ∈ primeLeafAddresses T},
        ∃ f' ∈ (primeLeafAt T p.val p.property).net.faces,
          mapFace (primeLeafAt T p.val p.property).decode f' = f := by
    obtain ⟨p,hp,_⟩ := exists_unique_face_route T f hf
    let ha := face_route_is_prime_leaf T hp
    exact ⟨⟨p,ha⟩,prime_leaf_decode_face T p ha f hp⟩
  have routedSection {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
      ∃ p : {a // a ∈ primeLeafAddresses T},
        let C := Finset.univ.image (primeLeafAt T p.val p.property).decode
        faceVerts f ⊆ C ∧
        ∀ A ⊆ C, hull R.vec (faceVerts f) ∩ hull R.vec A = hull R.vec (faceVerts f ∩ A) := by
    obtain ⟨p,f',hf',hdecode⟩ := locate f hf
    obtain ⟨S,hS,hRS⟩ := hR p.val p.property
    let D := (primeLeafAt T p.val p.property).decode
    change mapFace D f' = f at hdecode
    refine ⟨p,?_,?_⟩
    · rw [← hdecode,← image_faceVerts]
      exact Finset.image_subset_image (Finset.subset_univ _)
    · intro A hA
      rw [← hdecode]
      exact decoded_face_hull_inter R.vec D (primeLeafAt T p.val p.property).injective S hS hRS hf' A hA
  intro f hf g hg x hx
  obtain ⟨p,hp,hSp⟩ := routedSection hf
  obtain ⟨q,hq,hSq⟩ := routedSection hg
  let Cp := Finset.univ.image (primeLeafAt T p.val p.property).decode
  let Cq := Finset.univ.image (primeLeafAt T q.val q.property).decode
  have hxleaf : x ∈ hull R.vec (Cp ∩ Cq) := by
    rw [← hsep p q]
    exact ⟨original_hull_mono hp hx.1,original_hull_mono hq hx.2⟩
  have hxF : x ∈ hull R.vec (faceVerts f ∩ (Cp ∩ Cq)) := by
    rw [← hSp (Cp ∩ Cq) Finset.inter_subset_left]
    exact ⟨hx.1,hxleaf⟩
  have hxFq : x ∈ hull R.vec (faceVerts f ∩ Cq) :=
    original_hull_mono (fun _ hv => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
      (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).2⟩) hxF
  have hxG : x ∈ hull R.vec (faceVerts g ∩ (faceVerts f ∩ Cq)) := by
    rw [← hSq (faceVerts f ∩ Cq) Finset.inter_subset_right]
    exact ⟨hx.2,hxFq⟩
  exact original_hull_mono (fun _ hv => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).1,
    (Finset.mem_inter.mp hv).1⟩) hxG

end IdealPrime.Nonprime
