import Checkpoint.NearIdealGauge
import Mathlib.Analysis.Calculus.ImplicitContDiff

namespace Checkpoint.NearIdeal
open Checkpoint.LargeSize Matrix
noncomputable section

abbrev ConstraintRow (N : Net) := Fin N.V ⊕ {e : Fin N.V × Fin N.V // e∈N.edges}
abbrev AugmentedRow (N : Net) := ConstraintRow N ⊕ Fin 6

def constraints (N : Net) (sigma : Fin N.V → ℝ) (q : Fin N.V → Fin 4 → ℝ) :
    ConstraintRow N → ℝ :=
  Sum.elim (fun v => FixedSep.mink (q v) (q v)+2*sigma v)
    (fun e => FixedSep.mink (q e.1.1) (q e.1.2)+1+sigma e.1.1*sigma e.1.2)

def constraintLinear (N : Net) (q W : Fin N.V → Fin 4 → ℝ) : ConstraintRow N → ℝ :=
  Sum.elim (fun v => 2*FixedSep.mink (q v) (W v))
    (fun e => FixedSep.mink (W e.1.1) (q e.1.2)+FixedSep.mink (q e.1.1) (W e.1.2))

def gaugeRows {N : Net} (idx : Fin 4 → Fin N.V) (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (W : Fin N.V → Fin 4 → ℝ) : Fin 6 → ℝ :=
  lieCoords ((Matrix.of (fun j => W (idx j)))ᵀ*Q⁻¹)

def augmented {N : Net} (idx : Fin 4 → Fin N.V) (R : FixedSep.IdealRealization N)
    (sigma : Fin N.V → ℝ) (q : Fin N.V → Fin 4 → ℝ) : AugmentedRow N → ℝ :=
  Sum.elim (constraints N sigma q)
    (gaugeRows idx (Matrix.of (fun j => R.vec (idx j)))ᵀ (q-R.vec))

def augmentedLinear {N : Net} (idx : Fin 4 → Fin N.V) (R : FixedSep.IdealRealization N)
    (q W : Fin N.V → Fin 4 → ℝ) : AugmentedRow N → ℝ :=
  Sum.elim (constraintLinear N q W) (gaugeRows idx (Matrix.of (fun j => R.vec (idx j)))ᵀ W)

theorem lieCoords_add (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    lieCoords (A+B)=lieCoords A+lieCoords B := by
  ext i
  fin_cases i <;> rfl

theorem lieCoords_smul (t : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    lieCoords (t • A)=t • lieCoords A := by
  ext i
  fin_cases i <;> rfl

theorem gaugeRows_add {N : Net} (idx : Fin 4 → Fin N.V) (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (W V : Fin N.V → Fin 4 → ℝ) : gaugeRows idx Q (W+V)=gaugeRows idx Q W+gaugeRows idx Q V := by
  change lieCoords (((Matrix.of (fun j => W (idx j)))ᵀ+
    (Matrix.of (fun j => V (idx j)))ᵀ)*Q⁻¹)=_
  rw [Matrix.add_mul,lieCoords_add]
  rfl

theorem gaugeRows_smul {N : Net} (idx : Fin 4 → Fin N.V) (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (t : ℝ) (W : Fin N.V → Fin 4 → ℝ) : gaugeRows idx Q (t • W)=t • gaugeRows idx Q W := by
  change lieCoords ((t • (Matrix.of (fun j => W (idx j)))ᵀ)*Q⁻¹)=_
  rw [Matrix.smul_mul,lieCoords_smul]
  rfl

def gaugeLinearMap {N : Net} (idx : Fin 4 → Fin N.V) (Q : Matrix (Fin 4) (Fin 4) ℝ) :
    (Fin N.V → Fin 4 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun := gaugeRows idx Q
  map_add' := gaugeRows_add idx Q
  map_smul' := gaugeRows_smul idx Q

theorem constraints_contDiff (N : Net) :
    ContDiff ℝ ⊤ (fun p : (Fin N.V → ℝ) × (Fin N.V → Fin 4 → ℝ) => constraints N p.1 p.2) := by
  apply contDiff_pi.2
  intro i
  cases i <;> simp only [constraints,Sum.elim_inl,Sum.elim_inr,FixedSep.mink] <;> fun_prop

theorem augmented_contDiff {N : Net} (idx : Fin 4 → Fin N.V) (R : FixedSep.IdealRealization N) :
    ContDiff ℝ ⊤ (fun p : (Fin N.V → ℝ) × (Fin N.V → Fin 4 → ℝ) => augmented idx R p.1 p.2) := by
  apply contDiff_pi.2
  intro i
  cases i with
  | inl i =>
    cases i <;> simp only [augmented,constraints,Sum.elim_inl,Sum.elim_inr,FixedSep.mink] <;> fun_prop
  | inr i =>
    have hg : ContDiff ℝ ⊤ (gaugeRows idx (Matrix.of (fun j => R.vec (idx j)))ᵀ) :=
      (LinearMap.toContinuousLinearMap (gaugeLinearMap idx (Matrix.of (fun j => R.vec (idx j)))ᵀ)).contDiff
    exact contDiff_pi.1 (hg.comp (contDiff_snd.sub contDiff_const)) i

theorem augmented_path_derivative {N : Net} (idx : Fin 4 → Fin N.V)
    (R : FixedSep.IdealRealization N) (sigma : Fin N.V → ℝ)
    (q W : Fin N.V → Fin 4 → ℝ) :
    HasDerivAt (fun t : ℝ => augmented idx R sigma (q+t • W)) (augmentedLinear idx R q W) 0 := by
  apply hasDerivAt_pi.2
  intro i
  cases i with
  | inl i =>
    cases i with
    | inl v => exact (self_derivative (q v) (W v)).add_const (2*sigma v)
    | inr e =>
      exact ((mixed_derivative (q e.1.1) (q e.1.2) (W e.1.1) (W e.1.2)).add_const 1).add_const
        (sigma e.1.1*sigma e.1.2)
  | inr i =>
    have he (t : ℝ) : q+t • W-R.vec=(q-R.vec)+t • W := by abel
    have hh : HasDerivAt (fun t : ℝ =>
        gaugeRows idx (Matrix.of (fun j => R.vec (idx j)))ᵀ (q-R.vec)+
        t • gaugeRows idx (Matrix.of (fun j => R.vec (idx j)))ᵀ W)
        (gaugeRows idx (Matrix.of (fun j => R.vec (idx j)))ᵀ W) 0 := by
      simpa only [zero_add,one_smul] using (hasDerivAt_const (0:ℝ) (gaugeRows idx (Matrix.of (fun j => R.vec (idx j)))ᵀ (q-R.vec))).add
        ((hasDerivAt_id (0:ℝ)).smul_const (gaugeRows idx (Matrix.of (fun j => R.vec (idx j)))ᵀ W))
    convert (hasDerivAt_pi.1 hh i) using 1
    funext t
    simp only [augmented,augmentedLinear,Sum.elim_inr,he,gaugeRows_add,gaugeRows_smul]

theorem augmented_fderiv_apply {N : Net} (idx : Fin 4 → Fin N.V)
    (R : FixedSep.IdealRealization N) (sigma : Fin N.V → ℝ)
    (q W : Fin N.V → Fin 4 → ℝ) :
    fderiv ℝ (augmented idx R sigma) q W=augmentedLinear idx R q W := by
  have hc : ContDiff ℝ ⊤ (augmented idx R sigma) :=
    (augmented_contDiff idx R).comp (contDiff_const.prodMk contDiff_id)
  have hd := ((hc.differentiable (by simp)) q).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => q+t • W) W 0 := by
    simpa only [zero_add,one_smul] using (hasDerivAt_const (0:ℝ) q).add ((hasDerivAt_id (0:ℝ)).smul_const W)
  have hh := hd.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact hh.unique (augmented_path_derivative idx R sigma q W)

theorem graph_edge_bridge {N : Net} (hN : N.ClosedOriented) (a b : Fin N.V) :
    N.graph.Adj a b ↔ N.edgeOf (a,b)∈N.edges := by
  constructor
  · intro h
    have hB := ((FixedSep.graph_adj_iff_adjB N a b).1 h).2
    simp only [Net.adjB,Bool.or_eq_true,List.contains_iff_mem] at hB
    rcases hB with h | h
    · exact FixedSep.edgeOf_mem_edges h
    · rw [FixedSep.edgeOf_swap (b,a)]
      exact FixedSep.edgeOf_mem_edges h
  · intro h
    obtain ⟨d,hd,he⟩ := FixedSep.mem_edges.1 h
    have hadj := FixedSep.Nondeg.adj_of_dedge hN hd
    rcases FixedSep.eq_or_eq_swap_of_edgeOf_eq he with h | h
    · have ha := congrArg Prod.fst h
      have hb := congrArg Prod.snd h
      dsimp only at ha hb
      rw [ha,hb]
      exact hadj
    · have ha := congrArg Prod.fst h
      have hb := congrArg Prod.snd h
      dsimp only at ha hb
      rw [ha,hb]
      exact hadj.symm

theorem edge_adj {N : Net} (hN : N.ClosedOriented) (e : Fin N.V × Fin N.V)
    (he : e∈N.edges) : N.graph.Adj e.1 e.2 := by
  apply (graph_edge_bridge hN _ _).2
  rw [FixedSep.edgeOf_of_mem_edges he]
  exact he

theorem constraints_base_zero {N : Net} (hN : N.ClosedOriented)
    (R : FixedSep.IdealRealization N) : constraints N 0 R.vec=0 := by
  ext i
  cases i with
  | inl v => simp [constraints,R.null]
  | inr e => simp [constraints,R.equilateral _ _ (edge_adj hN e.1 e.2)]

theorem constraintLinear_zero_iff {N : Net} (hN : N.ClosedOriented)
    (R : FixedSep.IdealRealization N) (W : Fin N.V → Fin 4 → ℝ) :
    constraintLinear N R.vec W=0 ↔ W∈FixedSep.DecoratedKernel R := by
  constructor
  · intro h
    refine ⟨fun v => ?_,fun a b hab => ?_⟩
    · have hv := congrFun h (Sum.inl v)
      change 2*FixedSep.mink (R.vec v) (W v)=0 at hv
      linarith
    · have he := congrFun h (Sum.inr ⟨N.edgeOf (a,b),(graph_edge_bridge hN a b).1 hab⟩)
      rcases FixedSep.edgeOf_eq_or (a,b) with h | h <;>
        simp only [constraintLinear,Sum.elim_inr,h,Pi.zero_apply] at he
      · linarith
      · rw [mink_comm (W b) (R.vec a),mink_comm (R.vec b) (W a)] at he
        linarith
  · rintro ⟨hv,he⟩
    ext i
    cases i with
    | inl v => simp [constraintLinear,hv]
    | inr e =>
      have hh := he e.1.1 e.1.2 (edge_adj hN e.1 e.2)
      change FixedSep.mink (W e.1.1) (R.vec e.1.2)+FixedSep.mink (R.vec e.1.1) (W e.1.2)=0
      linarith

theorem augmented_dimension {N : Net} (hN : N.IsPrimeSixNet) :
    N.V+N.edges.length+6=4*N.V := by
  have hp := FixedSep.isPrimeSixNet_parts hN
  have h1 := FixedSep.length_dedges (N:=N)
  have h2 := FixedSep.length_dedges_eq hp.1
  have h3 : N.V+N.faces.length=N.edges.length+2 := by
    simpa [Net.eulerB] using hp.2.2.2.1
  omega

theorem augmented_derivative_zero {N : Net} (hN : N.IsPrimeSixNet)
    (idx : Fin 4 → Fin N.V) (R : FixedSep.IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    (hQ : IsUnit (Matrix.of (fun j => R.vec (idx j)))ᵀ.det)
    (sigma : Fin N.V → ℝ) (W : Fin N.V → Fin 4 → ℝ)
    (h : fderiv ℝ (augmented idx R sigma) R.vec W=0) : W=0 := by
  rw [augmented_fderiv_apply] at h
  have hc : constraintLinear N R.vec W=0 := by
    funext i
    exact congrFun h (Sum.inl i)
  have hg : gaugeRows idx (Matrix.of (fun j => R.vec (idx j)))ᵀ W=0 := by
    funext i
    exact congrFun h (Sum.inr i)
  exact kernel_frame_gauge_zero hN R hR idx hQ W
    ((constraintLinear_zero_iff hN.1 R W).1 hc) hg

theorem augmented_fderiv_injective {N : Net} (hN : N.IsPrimeSixNet)
    (idx : Fin 4 → Fin N.V) (R : FixedSep.IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    (hQ : IsUnit (Matrix.of (fun j => R.vec (idx j)))ᵀ.det) (sigma : Fin N.V → ℝ) :
    Function.Injective (fderiv ℝ (augmented idx R sigma) R.vec) := by
  intro W V h
  have h0 : fderiv ℝ (augmented idx R sigma) R.vec (W-V)=0 := by
    rw [map_sub,h,sub_self]
  exact sub_eq_zero.1 (augmented_derivative_zero hN idx R hR hQ sigma (W-V) h0)

theorem augmented_finrank {N : Net} (hN : N.IsPrimeSixNet) :
    Module.finrank ℝ (Fin N.V → Fin 4 → ℝ)=Module.finrank ℝ (AugmentedRow N → ℝ) := by
  have hdim := augmented_dimension hN
  simpa [Module.finrank_pi_fintype,AugmentedRow,ConstraintRow,
    FixedSep.card_edges_type,Nat.mul_comm] using hdim.symm

theorem augmented_fderiv_bijective {N : Net} (hN : N.IsPrimeSixNet)
    (idx : Fin 4 → Fin N.V) (R : FixedSep.IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    (hQ : IsUnit (Matrix.of (fun j => R.vec (idx j)))ᵀ.det) (sigma : Fin N.V → ℝ) :
    Function.Bijective (fderiv ℝ (augmented idx R sigma) R.vec) := by
  have hi := augmented_fderiv_injective hN idx R hR hQ sigma
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (augmented_finrank hN)).1 hi⟩

theorem augmented_base_zero {N : Net} (hN : N.ClosedOriented)
    (idx : Fin 4 → Fin N.V) (R : FixedSep.IdealRealization N) : augmented idx R 0 R.vec=0 := by
  ext i
  cases i with
  | inl i => exact congrFun (constraints_base_zero hN R) i
  | inr i =>
    change gaugeRows idx (Matrix.of (fun j => R.vec (idx j)))ᵀ (R.vec-R.vec) i=0
    rw [sub_self]
    exact congrFun (map_zero (gaugeLinearMap idx (Matrix.of (fun j => R.vec (idx j)))ᵀ)) i

end
end Checkpoint.NearIdeal
