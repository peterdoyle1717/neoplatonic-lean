import IdealPrime.NonprimeLeafSupport
import IdealPrime.NonprimeSplitDegree
import IdealPrime.NonprimeBudget
import IdealPrime.Informal.Background

/-! The degree budget of the actual prime leaves incident to a vertex. -/
namespace IdealPrime.Nonprime

open FixedSep.Topo

structure PrimeLeafDegree where
  address : List Bool
  vertexCount : ℕ
  degree : ℕ

private def prefixDegree (b : Bool) (e : PrimeLeafDegree) : PrimeLeafDegree :=
  { e with address := b :: e.address }

noncomputable def primeLeafDegrees : ∀ {N : Net}, PrimeCutTree N → Fin N.V → List PrimeLeafDegree
  | N, .leaf _, v => [⟨[],N.V,N.deg v⟩]
  | N, .split _ _ _ _ _ _ _ X _ _ cap₁ cap₂ _ _ _ _ left right, v => by
      classical
      let L := cap₁ :: N.faces.filter (· ∈ X)
      let R := cap₂ :: N.faces.filter (· ∈ (N.faces.toFinset \ X))
      exact (if h : v ∈ Set.range (decodeVertex L)
        then (primeLeafDegrees left (Classical.choose h)).map (prefixDegree false) else []) ++
        (if h : v ∈ Set.range (decodeVertex R)
        then (primeLeafDegrees right (Classical.choose h)).map (prefixDegree true) else [])

private theorem decode_injective {V : Type*} [DecidableEq V] (L : List (V × V × V)) :
    Function.Injective (decodeVertex L) := fun _ _ h =>
  (faceListNumbering L).symm.injective (Subtype.ext h)

private theorem prefix_degree_addresses (b : Bool) (l : List PrimeLeafDegree) :
    (l.map (prefixDegree b)).map PrimeLeafDegree.address =
      (l.map PrimeLeafDegree.address).map (List.cons b) := by
  simp only [List.map_map,Function.comp_def,prefixDegree]

private theorem mem_prefix_degree_of_range {U V : Type*} (D : U → V) (hD : Function.Injective D)
    (e : U → List PrimeLeafDegree) (Q : U → Prop) (b i : Bool) (p : List Bool) (v : V)
    (he : ∀ j, p ∈ (e j).map PrimeLeafDegree.address ↔ Q j)
    [Decidable (v ∈ Set.range D)] :
    i :: p ∈ List.map PrimeLeafDegree.address
      (if h : v ∈ Set.range D then (e (Classical.choose h)).map (prefixDegree b) else []) ↔
        i = b ∧ ∃ j, D j = v ∧ Q j := by
  classical
  by_cases hv : v ∈ Set.range D
  · rw [dif_pos hv,prefix_degree_addresses,List.mem_map]
    constructor
    · rintro ⟨q,hq,hqp⟩
      obtain ⟨hbi,hq'⟩ := List.cons.inj hqp
      exact ⟨hbi.symm,_,Classical.choose_spec hv,(he _).mp (hq' ▸ hq)⟩
    · rintro ⟨rfl,j,hj,hq⟩
      have hje : j = Classical.choose hv := hD (hj.trans (Classical.choose_spec hv).symm)
      exact ⟨p,(he _).mpr (hje ▸ hq),rfl⟩
  · rw [dif_neg hv]
    exact ⟨fun h => (List.not_mem_nil h).elim,
      fun ⟨_,j,hj,_⟩ => (hv ⟨j,hj⟩).elim⟩

theorem prime_leaf_degree_address_iff {N : Net} (T : PrimeCutTree N) :
    ∀ p v, p ∈ (primeLeafDegrees T v).map PrimeLeafDegree.address ↔ primeLeafHasVertex T p v := by
  induction T with
  | leaf _ => intro p v; simp [primeLeafDegrees,primeLeafHasVertex]
  | @split N hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right ihL ihR =>
    classical
    intro p v
    rw [primeLeafDegrees,List.map_append,List.mem_append]
    cases p with
    | nil =>
      change _ ↔ False
      constructor
      · rintro (hl | hr)
        · split at hl
          · rw [prefix_degree_addresses] at hl
            obtain ⟨_,_,h⟩ := List.mem_map.mp hl
            cases h
          · exact (List.not_mem_nil hl).elim
        · split at hr
          · rw [prefix_degree_addresses] at hr
            obtain ⟨_,_,h⟩ := List.mem_map.mp hr
            cases h
          · exact (List.not_mem_nil hr).elim
      · exact False.elim
    | cons side p =>
      let L := cap₁ :: N.faces.filter (· ∈ X)
      let R := cap₂ :: N.faces.filter (· ∈ (N.faces.toFinset \ X))
      have hl := mem_prefix_degree_of_range (decodeVertex L) (decode_injective L)
        (primeLeafDegrees left) (primeLeafHasVertex left p) false side p v (ihL p)
      have hr := mem_prefix_degree_of_range (decodeVertex R) (decode_injective R)
        (primeLeafDegrees right) (primeLeafHasVertex right p) true side p v (ihR p)
      refine (or_congr hl hr).trans ?_
      cases side with
      | false => exact ⟨fun h => h.elim And.right (fun h' => Bool.noConfusion h'.1),
          fun h => Or.inl ⟨rfl,h⟩⟩
      | true => exact ⟨fun h => h.elim (fun h' => Bool.noConfusion h'.1) And.right,
          fun h => Or.inr ⟨rfl,h⟩⟩

private theorem prefix_degree_addresses_nodup (b : Bool) (l : List PrimeLeafDegree)
    (h : (l.map PrimeLeafDegree.address).Nodup) :
    ((l.map (prefixDegree b)).map PrimeLeafDegree.address).Nodup := by
  rw [prefix_degree_addresses]
  exact h.map (fun _ _ h => (List.cons.inj h).2)

theorem prime_leaf_degree_addresses_nodup {N : Net} (T : PrimeCutTree N) :
    ∀ v, ((primeLeafDegrees T v).map PrimeLeafDegree.address).Nodup := by
  induction T with
  | leaf _ => intro v; simp [primeLeafDegrees]
  | @split N hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right ihL ihR =>
    classical
    intro v
    rw [primeLeafDegrees,List.map_append]
    apply List.nodup_append.mpr
    refine ⟨?_,?_,?_⟩
    · split
      · exact prefix_degree_addresses_nodup _ _ (ihL _)
      · exact List.nodup_nil
    · split
      · exact prefix_degree_addresses_nodup _ _ (ihR _)
      · exact List.nodup_nil
    · intro p hp q hq h
      subst q
      split at hp
      · split at hq
        · rw [prefix_degree_addresses] at hp hq
          obtain ⟨p',_,hp'⟩ := List.mem_map.mp hp
          obtain ⟨q',_,hq'⟩ := List.mem_map.mp hq
          cases (List.cons.inj (hp'.trans hq'.symm)).1
        · exact (List.not_mem_nil hq).elim
      · exact (List.not_mem_nil hp).elim

theorem prime_leaf_degree_bounds {N : Net} (T : PrimeCutTree N) :
    ∀ v e, e ∈ primeLeafDegrees T v →
      3 ≤ e.degree ∧ e.degree ≤ 6 ∧ (4 < e.vertexCount → 4 ≤ e.degree) := by
  induction T with
  | @leaf N hN =>
    intro v e he
    have he' : e = ⟨[],N.V,N.deg v⟩ := List.mem_singleton.mp he
    subst e
    obtain ⟨hd,htet⟩ := IdealPrime.Informal.nets_deg hN
    refine ⟨(hd v).1,(hd v).2,fun hv => ?_⟩
    by_contra h
    have he : N.deg v = 3 := by have := (hd v).1; change ¬4 ≤ N.deg v at h; omega
    exact (Nat.ne_of_gt hv) (htet v he)
  | @split N hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right ihL ihR =>
    classical
    intro v e he
    rw [primeLeafDegrees,List.mem_append] at he
    rcases he with h | h
    · split at h
      · obtain ⟨e',hm,rfl⟩ := List.mem_map.mp h
        exact ihL _ e' hm
      · exact (List.not_mem_nil h).elim
    · split at h
      · obtain ⟨e',hm,rfl⟩ := List.mem_map.mp h
        exact ihR _ e' hm
      · exact (List.not_mem_nil h).elim

private theorem cut_tree_sixNet {N : Net} (T : PrimeCutTree N) : N.IsSixNet := by
  cases T with
  | leaf h => exact ⟨h.1,h.2.1,h.2.2.2⟩
  | split h => exact h

private theorem degree_sum_prefix (b : Bool) (l : List PrimeLeafDegree) :
    ((l.map (prefixDegree b)).map (fun e => e.degree - 2)).sum =
      (l.map (fun e => e.degree - 2)).sum := by
  simp only [List.map_map,Function.comp_def,prefixDegree]

theorem prime_leaf_degree_sum {N : Net} (T : PrimeCutTree N) :
    ∀ v, N.deg v = 2 + ((primeLeafDegrees T v).map (fun e => e.degree - 2)).sum := by
  induction T with
  | @leaf N hN =>
    intro v
    have hd := (IdealPrime.Informal.nets_deg hN).1 v
    simp only [primeLeafDegrees,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega
  | @split N hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right ihL ihR =>
    classical
    intro v
    let L := cap₁ :: N.faces.filter (· ∈ X)
    let R := cap₂ :: N.faces.filter (· ∈ (N.faces.toFinset \ X))
    have hS := hN.2.1
    unfold Net.SphereLike Net.sphereLikeB at hS
    simp only [Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies] at hS
    have hseam : v ∈ ({a,b,c} : Finset (Fin N.V)) ↔
        v ∈ Set.range (decodeVertex L) ∧ v ∈ Set.range (decodeVertex R) := by
      rw [mem_decodeVertex_range_iff,mem_decodeVertex_range_iff,← Finset.mem_inter]
      rw [capped_support_inter hN.1 hS.1.2 a b c X hX hB cap₁ cap₂ hc₁ hc₂]
    have hcounts : countAt v L + countAt v R =
        N.deg v + (if v ∈ ({a,b,c} : Finset (Fin N.V)) then 2 else 0) :=
      split_cap_counts hN.1 v a b c X cap₁ cap₂ hc₁ hc₂
    have hleft (h : v ∈ Set.range (decodeVertex L)) :
        countAt v L = 2 + ((primeLeafDegrees left (Classical.choose h)).map (fun e => e.degree - 2)).sum := by
      have hd := reindexed_degree_eq_countAt L (cut_tree_sixNet left).1 (Classical.choose h)
      have hj : decodeVertex L (Classical.choose h) = v := Classical.choose_spec h
      exact (congrArg (fun w => countAt w L) hj).symm.trans (hd.symm.trans (ihL _))
    have hright (h : v ∈ Set.range (decodeVertex R)) :
        countAt v R = 2 + ((primeLeafDegrees right (Classical.choose h)).map (fun e => e.degree - 2)).sum := by
      have hd := reindexed_degree_eq_countAt R (cut_tree_sixNet right).1 (Classical.choose h)
      have hj : decodeVertex R (Classical.choose h) = v := Classical.choose_spec h
      exact (congrArg (fun w => countAt w R) hj).symm.trans (hd.symm.trans (ihR _))
    have h0L (h : v ∉ Set.range (decodeVertex L)) : countAt v L = 0 :=
      countAt_eq_zero_of_not_mem_support v L (fun hv => h ((mem_decodeVertex_range_iff L v).mpr hv))
    have h0R (h : v ∉ Set.range (decodeVertex R)) : countAt v R = 0 :=
      countAt_eq_zero_of_not_mem_support v R (fun hv => h ((mem_decodeVertex_range_iff R v).mpr hv))
    have hd3 := FixedSep.three_le_deg hN.1 hS.1.1 hS.1.2 v
    rw [primeLeafDegrees,List.map_append,List.sum_append]
    by_cases hl : v ∈ Set.range (decodeVertex L)
    · by_cases hr : v ∈ Set.range (decodeVertex R)
      · rw [if_pos (hseam.mpr ⟨hl,hr⟩),hleft hl,hright hr] at hcounts
        simp only [L,R] at hl hr
        rw [dif_pos hl,dif_pos hr,degree_sum_prefix,degree_sum_prefix]
        omega
      · rw [if_neg (fun hv => hr (hseam.mp hv).2),hleft hl,h0R hr] at hcounts
        simp only [L,R] at hl hr
        rw [dif_pos hl,dif_neg hr,degree_sum_prefix]
        simpa using hcounts.symm
    · by_cases hr : v ∈ Set.range (decodeVertex R)
      · rw [if_neg (fun hv => hl (hseam.mp hv).1),h0L hl,hright hr] at hcounts
        simp only [L,R] at hl hr
        rw [dif_neg hl,dif_pos hr,degree_sum_prefix]
        simpa using hcounts.symm
      · rw [if_neg (fun hv => hl (hseam.mp hv).1),h0L hl,h0R hr] at hcounts
        omega

theorem prime_leaf_degree_length_le_four {N : Net} (T : PrimeCutTree N) (v : Fin N.V) :
    (primeLeafDegrees T v).length ≤ 4 := by
  let degrees := (primeLeafDegrees T v).map PrimeLeafDegree.degree
  have hmin : ∀ d ∈ degrees, 3 ≤ d := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    exact (prime_leaf_degree_bounds T v e he).1
  have hcount := length_le_degree_excess degrees hmin
  have hd := prime_leaf_degree_sum T v
  have hmax := (FixedSep.deg_le_maxDeg v).trans (cut_tree_sixNet T).2.2
  simp only [degrees,List.length_map,List.map_map,Function.comp_def] at hcount
  omega

end IdealPrime.Nonprime
