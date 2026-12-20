import IdealPrime.CoreMap
import IdealPrime.CanHold

/-!
# The variational core, packet C3: the start

G1 spec `notes/g1-specs/2026-11-06-idealprime-core-c3.md` §2. The net's own triangulation as an `ITri`: face `f`
gets the Farey triangle `(A, B, −A − B)` over a Farey dart `(A, B)` carrying its first dart (`carried_all`), so every
side has determinant `1` and every corner length is `1`. Sides are the darts of `N.dedges` (`dedges_eq`); the side
across `s` carries the reversed dart, and its deck is `isDeck_of_dart_eq`. Faces are connected by turning about each
vertex and crossing edges; the corners at `v` are the darts out of `v`, `N.deg v` of them.
-/

namespace IdealPrime.Core
open IdealPrime FixedSep Matrix

variable {N : Net}

def sideDart (N : Net) (s : Side N.faces.length) : Fin N.V × Fin N.V :=
  (N.faceVertex (N.faces.get s.1) s.2, N.faceVertex (N.faces.get s.1) (s.2 + 1))

def allSides (N : Net) : List (Side N.faces.length) :=
  (List.finRange _).flatMap fun f => (List.finRange 3).map fun i => (f, i)

theorem mem_allSides (s : Side N.faces.length) : s ∈ allSides N := by
  simp [allSides]

theorem three_darts (t : Fin N.V × Fin N.V × Fin N.V) :
    [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] =
      (List.finRange 3).map fun i => (N.faceVertex t i, N.faceVertex t (i + 1)) := by
  simp [List.finRange_succ, Net.faceVertex]

theorem dedges_eq : N.dedges = (allSides N).map (sideDart N) := by
  conv_lhs => rw [Net.dedges, ← List.map_get_finRange N.faces]
  simp only [allSides, List.flatMap_map, List.map_flatMap, List.map_map]
  rfl

theorem allSides_nodup : (allSides N).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun f _ => (List.nodup_finRange 3).map fun i j h => by
    simpa using h, ?_⟩
  refine (List.nodup_finRange _).pairwise_of_forall_ne fun f _ g _ hfg => ?_
  simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_finRange, true_and]
  rintro _ ⟨i, rfl⟩ ⟨j, h⟩; exact hfg (congrArg Prod.fst h).symm

theorem sideDart_mem (s : Side N.faces.length) : sideDart N s ∈ N.dedges := by
  rw [dedges_eq]; exact List.mem_map_of_mem (mem_allSides s)

theorem exists_side {d : Fin N.V × Fin N.V} (hd : d ∈ N.dedges) : ∃ s, sideDart N s = d := by
  rw [dedges_eq] at hd; obtain ⟨s, -, hs⟩ := List.mem_map.1 hd; exact ⟨s, hs⟩

variable (hN : N.ClosedOriented)
include hN

theorem sideDart_inj {s t : Side N.faces.length} (h : sideDart N s = sideDart N t) : s = t := by
  have hnd := (closedOriented_parts hN).1; rw [dedges_eq] at hnd
  exact List.inj_on_of_nodup_map hnd (mem_allSides s) (mem_allSides t) h

theorem fv_ne (f : Fin N.faces.length) {i j : Fin 3} (hij : i ≠ j) :
    N.faceVertex (N.faces.get f) i ≠ N.faceVertex (N.faces.get f) j := by
  obtain ⟨h1, h2, h3⟩ := (closedOriented_parts hN).2.2 _ (List.get_mem N.faces f)
  fin_cases i <;> fin_cases j <;> simp [Net.faceVertex] at hij ⊢ <;> tauto

theorem arc_of_side (f : Fin N.faces.length) (i : Fin 3) :
    (N.faceVertex (N.faces.get f) (i + 1), N.faceVertex (N.faces.get f) (i + 2)) ∈
      N.linkArcs (N.faceVertex (N.faces.get f) i) := by
  rw [mem_linkArcs_iff hN]
  fin_cases i <;> simp [Net.faceVertex]

omit hN in
theorem iot_ne_self (f : Fin N.faces.length) (i : Fin 3) (hN : N.ClosedOriented) :
    iot (sideDart N (f, i)) ≠ sideDart N (f, i) := by
  intro h; have := congrArg Prod.fst h
  exact fv_ne hN f (show i + 1 ≠ i by fin_cases i <;> decide) this

end IdealPrime.Core

namespace IdealPrime.Core
open IdealPrime FixedSep Matrix
variable {N : Net}

open Classical in
/-- The side across `s`: the side carrying the reversed dart. -/
noncomputable def sOpp (N : Net) (s : Side N.faces.length) : Side N.faces.length :=
  if h : ∃ t, sideDart N t = iot (sideDart N s) then h.choose else s

open Classical in
/-- The lifts of face `f`: a Farey triangle `(A, B, −A − B)` whose dart `(A, B)` carries the face's first dart. -/
noncomputable def sLift (N : Net) (d₀ : Fin N.V × Fin N.V) (f : Fin N.faces.length) : Fin 3 → Z2 :=
  if h : Carried N d₀ (sideDart N (f, 0)) then
    ![h.choose, h.choose_spec.choose, -h.choose - h.choose_spec.choose]
  else fun _ => 0

/-- The deck of side `s`: carries the lifts of `sOpp s` onto the reversed lifts of `s`. -/
noncomputable def sDeck (N : Net) (d₀ : Fin N.V × Fin N.V) (s : Side N.faces.length) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  toMat (sLift N d₀ s.1 (s.2 + 1)) (-sLift N d₀ s.1 s.2) *
    toMat (invP (sLift N d₀ (sOpp N s).1 (sOpp N s).2) (sLift N d₀ (sOpp N s).1 ((sOpp N s).2 + 1)))
      (invQ (sLift N d₀ (sOpp N s).1 (sOpp N s).2) (sLift N d₀ (sOpp N s).1 ((sOpp N s).2 + 1)))

/-- Faces adjacent across a side. -/
def sAdj (N : Net) (f f' : Fin N.faces.length) : Prop := ∃ i j, sOpp N (f, i) = (f', j)

theorem fin3_add11 (i : Fin 3) : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
theorem fin3_add21 (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> rfl

variable (hN : N.ClosedOriented)
include hN

theorem sideDart_sOpp (s : Side N.faces.length) : sideDart N (sOpp N s) = iot (sideDart N s) := by
  have h : ∃ t, sideDart N t = iot (sideDart N s) := exists_side (iot_mem hN (sideDart_mem s))
  rw [sOpp, dif_pos h]; exact h.choose_spec

theorem sOpp_sOpp (s : Side N.faces.length) : sOpp N (sOpp N s) = s :=
  sideDart_inj hN (by rw [sideDart_sOpp hN, sideDart_sOpp hN, iot_iot])

theorem sOpp_ne (s : Side N.faces.length) : sOpp N s ≠ s := by
  intro h; have := sideDart_sOpp hN s; rw [h] at this; exact iot_ne_self s.1 s.2 hN this.symm

variable {d₀ : Fin N.V × Fin N.V} (hd₀ : d₀ ∈ N.dedges) (hC : N.connectedB = true)
  (hL : ∀ w, N.linkCycleB w = true)
include hd₀ hC hL

theorem sLift_ok (f : Fin N.faces.length) (i : Fin 3) :
    det2 (sLift N d₀ f i) (sLift N d₀ f (i + 1)) = 1 ∧
      dart N d₀ (sLift N d₀ f i) (sLift N d₀ f (i + 1)) = sideDart N (f, i) := by
  have hc := carried_all hN hd₀ hC hL (sideDart_mem (f, 0))
  obtain ⟨h, hd⟩ := hc.choose_spec.choose_spec
  set A := hc.choose; set B := hc.choose_spec.choose
  have hl : sLift N d₀ f = ![A, B, -A - B] := by rw [sLift, dif_pos hc]
  have hBC : det2 B (-A - B) = 1 := by rw [det2_R, h]
  have hCA : det2 (-A - B) A = 1 := det2_C h
  have hR := dart_R hN hd₀ h
  have hR2 := dart_R hN hd₀ hBC
  rw [show -B - (-A - B) = A by abel] at hR2
  have hnext : N.linkNext (N.faceVertex (N.faces.get f) 0) (N.faceVertex (N.faces.get f) 1) =
      N.faceVertex (N.faces.get f) 2 := linkNext_eq_of_mem hN (arc_of_side hN f 0)
  have hnext' : N.linkNext (N.faceVertex (N.faces.get f) 1) (N.faceVertex (N.faces.get f) 2) =
      N.faceVertex (N.faces.get f) 0 := linkNext_eq_of_mem hN (arc_of_side hN f 1)
  rw [hl]
  fin_cases i
  · exact ⟨h, hd⟩
  · refine ⟨hBC, ?_⟩
    show dart N d₀ B (-A - B) = _
    rw [hR, hd]; simp only [sig, sideDart, zero_add] at hnext ⊢; rw [hnext]; rfl
  · refine ⟨hCA, ?_⟩
    show dart N d₀ (-A - B) A = _
    rw [hR2, hR, hd]; simp only [sig, sideDart, zero_add] at hnext hnext' ⊢; rw [hnext, hnext']; rfl

theorem lab_sLift (f : Fin N.faces.length) (i : Fin 3) :
    lab N d₀ (sLift N d₀ f i) = N.faceVertex (N.faces.get f) i := by
  rw [lab_spec hN hd₀ (sLift_ok hN hd₀ hC hL f i).1, (sLift_ok hN hd₀ hC hL f i).2]; rfl

theorem sDeck_spec (s : Side N.faces.length) :
    IsDeck (lab N d₀) (sDeck N d₀ s) ∧
      sDeck N d₀ s *ᵥ sLift N d₀ (sOpp N s).1 (sOpp N s).2 = sLift N d₀ s.1 (s.2 + 1) ∧
      sDeck N d₀ s *ᵥ sLift N d₀ (sOpp N s).1 ((sOpp N s).2 + 1) = -sLift N d₀ s.1 s.2 := by
  obtain ⟨hPQ, hdPQ⟩ := sLift_ok hN hd₀ hC hL (sOpp N s).1 (sOpp N s).2
  obtain ⟨hst, hdst⟩ := sLift_ok hN hd₀ hC hL s.1 s.2
  have hUW : det2 (sLift N d₀ s.1 (s.2 + 1)) (-sLift N d₀ s.1 s.2) = 1 := by rw [det2_S, hst]
  have heq : dart N d₀ (sLift N d₀ s.1 (s.2 + 1)) (-sLift N d₀ s.1 s.2) =
      dart N d₀ (sLift N d₀ (sOpp N s).1 (sOpp N s).2) (sLift N d₀ (sOpp N s).1 ((sOpp N s).2 + 1)) := by
    rw [dart_S hN hd₀ hst, hdst, hdPQ, Prod.mk.eta, sideDart_sOpp hN]
  exact isDeck_of_dart_eq hN hd₀ hPQ hUW heq

omit hd₀ hC hL in
theorem reach_turn {f₀ : Fin N.faces.length} {t : Side N.faces.length}
    (ht : Relation.ReflTransGen (sAdj N) f₀ t.1) :
    ∃ u, sideDart N u = ((sideDart N t).1, N.linkNext (sideDart N t).1 (sideDart N t).2) ∧
      Relation.ReflTransGen (sAdj N) f₀ u.1 := by
  refine ⟨sOpp N (t.1, t.2 + 2), ?_, ht.tail ⟨t.2 + 2, _, rfl⟩⟩
  rw [sideDart_sOpp hN]; simp only [sideDart, iot]
  rw [linkNext_eq_of_mem hN (arc_of_side hN t.1 t.2), fin3_add21]

omit hd₀ hC hL in
theorem reach_iter {f₀ : Fin N.faces.length} {t : Side N.faces.length}
    (ht : Relation.ReflTransGen (sAdj N) f₀ t.1) (k : ℕ) :
    ∃ u, sideDart N u = ((sideDart N t).1, (N.linkNext (sideDart N t).1)^[k] (sideDart N t).2) ∧
      Relation.ReflTransGen (sAdj N) f₀ u.1 := by
  induction k with
  | zero => exact ⟨t, by simp, ht⟩
  | succ k ih =>
    obtain ⟨u, hu, hr⟩ := ih
    obtain ⟨w, hw, hr'⟩ := reach_turn hN hr
    rw [hu] at hw
    exact ⟨w, by rw [hw, Function.iterate_succ_apply'], hr'⟩

omit hd₀ hC in
theorem reach_spread {f₀ : Fin N.faces.length} {s t : Side N.faces.length}
    (hs : Relation.ReflTransGen (sAdj N) f₀ s.1) (h : (sideDart N t).1 = (sideDart N s).1) :
    Relation.ReflTransGen (sAdj N) f₀ t.1 := by
  obtain ⟨y, hy⟩ := exists_linkArcs_of_dedge hN
    (show ((sideDart N s).1, (sideDart N s).2) ∈ N.dedges from sideDart_mem s)
  obtain ⟨z, hz⟩ := exists_linkArcs_of_dedge hN
    (show ((sideDart N s).1, (sideDart N t).2) ∈ N.dedges by rw [← h]; exact sideDart_mem t)
  obtain ⟨k, -, hk⟩ := exists_iterate_eq_of_linkCycleB hN (hL _) hy hz
  obtain ⟨u, hu, hr⟩ := reach_iter hN hs k
  rw [hk, ← h, Prod.mk.eta] at hu
  rwa [sideDart_inj hN hu] at hr

omit hd₀ in
theorem sConn (f f' : Fin N.faces.length) : Relation.ReflTransGen (sAdj N) f f' := by
  classical
  let T := Finset.univ.filter fun v => ∀ t : Side N.faces.length, (sideDart N t).1 = v →
    Relation.ReflTransGen (sAdj N) f t.1
  have hT : T = Finset.univ := by
    refine eq_univ_of_adj_closed hC ⟨(sideDart N (f, 0)).1, ?_⟩ ?_
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      intro t ht; exact reach_spread (s := (f, 0)) hN hL Relation.ReflTransGen.refl ht
    · intro u w hu huw
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      obtain ⟨y, hy⟩ := exists_linkArcs_of_adjB hN huw
      obtain ⟨s, hs⟩ := exists_side (dedges_of_mem_linkArcs hy).1
      have hr : Relation.ReflTransGen (sAdj N) f (sOpp N s).1 :=
        (hu s (by rw [hs])).tail ⟨s.2, _, rfl⟩
      intro t ht
      exact reach_spread hN hL hr (by rw [ht, sideDart_sOpp hN, hs]; rfl)
  have h := Finset.mem_univ (sideDart N (f', 0)).1
  rw [← hT] at h; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h (f', 0) rfl

theorem sCorner (c : Side N.faces.length) :
    cornerLen (sLift N d₀ c.1 c.2) (sLift N d₀ c.1 (c.2 + 1)) (sLift N d₀ c.1 (c.2 + 2)) = 1 := by
  have h0 := (sLift_ok hN hd₀ hC hL c.1 c.2).1
  have h1 := (sLift_ok hN hd₀ hC hL c.1 (c.2 + 1)).1
  have h2 := (sLift_ok hN hd₀ hC hL c.1 (c.2 + 2)).1
  rw [fin3_add11] at h1; rw [fin3_add21] at h2
  simp [cornerLen, h0, h1, h2]

theorem sCusp (v : Fin N.V) :
    ∑ c ∈ Finset.univ.filter (fun c : Side N.faces.length => lab N d₀ (sLift N d₀ c.1 c.2) = v),
      cornerLen (sLift N d₀ c.1 c.2) (sLift N d₀ c.1 (c.2 + 1)) (sLift N d₀ c.1 (c.2 + 2)) =
        (N.deg v : ℚ) := by
  rw [Finset.sum_congr rfl (fun c _ => sCorner hN hd₀ hC hL c), Finset.sum_const, nsmul_eq_mul, mul_one,
    ← length_out_eq_deg hN v, dedges_eq, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup (allSides_nodup.filter _)]
  congr 2; ext c
  simp [mem_allSides, lab_sLift hN hd₀ hC hL, sideDart]

/-- **The start**: the net's own triangulation, every face a Farey triangle. -/
noncomputable def ofNet' (vinf : Fin N.V) : ITri N (lab N d₀) vinf where
  lift := sLift N d₀
  prim f i := primitive_of_det (sLift_ok hN hd₀ hC hL f i).1
  ccw f i := by rw [(sLift_ok hN hd₀ hC hL f i).1]; exact one_pos
  opp := sOpp N
  opp_opp := sOpp_sOpp hN
  opp_ne := sOpp_ne hN
  deck := sDeck N d₀
  deck_isDeck s := (sDeck_spec hN hd₀ hC hL s).1
  deck_fst s := (sDeck_spec hN hd₀ hC hL s).2.1
  deck_snd s := (sDeck_spec hN hd₀ hC hL s).2.2
  conn := sConn hN hC hL
  cusp := sCusp hN hd₀ hC hL
  oneInf f i j hi hj := by
    rw [lab_sLift hN hd₀ hC hL] at hi hj
    by_contra h; exact fv_ne hN f h (hi.trans hj.symm)

theorem ofNet'_lift (vinf : Fin N.V) : (ofNet' hN hd₀ hC hL vinf).lift = sLift N d₀ := rfl

/-- Every side of the start has determinant `1`. -/
theorem ofNet'_det (vinf : Fin N.V) (s : Side N.faces.length) :
    det2 ((ofNet' hN hd₀ hC hL vinf).st s) ((ofNet' hN hd₀ hC hL vinf).en s) = 1 :=
  (sLift_ok hN hd₀ hC hL s.1 s.2).1

theorem ofNet'_vert (vinf : Fin N.V) (c : Side N.faces.length) :
    (ofNet' hN hd₀ hC hL vinf).vert c = N.faceVertex (N.faces.get c.1) c.2 :=
  lab_sLift hN hd₀ hC hL c.1 c.2

end IdealPrime.Core

namespace IdealPrime.Core
open IdealPrime FixedSep
variable {N : Net}

/-- The start for a prime 6-net. -/
noncomputable def ofNet (hP : N.IsPrimeSixNet) {d₀ : Fin N.V × Fin N.V} (hd₀ : d₀ ∈ N.dedges)
    (vinf : Fin N.V) : ITri N (lab N d₀) vinf :=
  ofNet' (isPrimeSixNet_parts hP).1 hd₀ (isPrimeSixNet_parts hP).2.1 (isPrimeSixNet_parts hP).2.2.1 vinf

end IdealPrime.Core
