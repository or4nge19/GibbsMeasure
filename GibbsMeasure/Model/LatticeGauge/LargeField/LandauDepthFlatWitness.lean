/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthFlat
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthNormaliserTrace
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthPlaquetteWitness

/-!
# The full nine-site Pauli cell

At depth one both domains are the whole torus. The trace branch and the
two-point estimate hold on the same positive ball. A constant Pauli
parameter has its exact amplitude as norm and gives zero residual.
-/

@[expose] public section

open Finset Filter Topology Matrix Complex NormedSpace Metric ScaledSup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

/-- At the flat SU(2) datum the normaliser hypotheses are jointly satisfiable
for every positive tolerance, with all nine fine sites in each coarse cell. -/
theorem exists_normalizerResidual_lipschitz_pauli {N : ℕ} [NeZero N]
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    let X := Fin 2 → ZMod (towerSize 3 N 1)
    let Ω := fun _ : ℕ ↦ (univ : Finset X)
    let W := (1 : LatticeLink X (Fin 2) → unitary M)
    let b := Matrix.pauliTracelessBasis
    let p := fun i ↦ (2 : ℂ)⁻¹ •
      ((traceLinearMap (Fin 2) ℂ ℂ) ∘ₗ LinearMap.mulLeft ℂ (b i : M)).toContinuousLinearMap
    let σ := tracelessAdjointColour b trace_coe_pauliTracelessBasis_mul two_ne_zero
    let Q := cellKernelMatrix 3 1 Ω (fun c y ↦ gaugeAverageKernel 3 N 1 contourFamily 1 Ω W c y σ)
    let J := {x : X × Fin 3 // x.1 ∈ (univ : Finset X)}
    let D := (torusDiffMatrix (fun j ↦ σ (W j))).submatrix id (Subtype.val : J → X × Fin 3)
    let w := layerScale 3 1 Ω
    let hw := fun x ↦ layerScale_pos (k := 1) (Ω := Ω) (NeZero.pos 3) x
    let E := ScaledSupData.ofScale (fun q : J ↦ w q.1.1) (fun _ ↦ hw _) 0
      (fun j ↦ w j.1.1) (fun _ ↦ (hw _).le) 1 D.mulVecLin
    let Z : ScaledSupData ℂ (CornerIndex 3 1 Ω univ (Fin 3)) Empty ℂ := ScaledSupData.ofScale
      (fun q ↦ (w q.1.1)⁻¹) (fun _ ↦ inv_pos.mpr (hw _)) (Fintype.card (Fin 2))
      0 (fun _ ↦ le_rfl) 0 0
    let s := fun (l : ScaledSup E) (x : X) ↦
      let y := b.equivFun.symm (fun i ↦ (toFun l ⟨(x, i), mem_univ x⟩).re)
      (⟨y, y.2.1⟩ : selfAdjoint M)
    let u := fun l x ↦ selfAdjoint.expUnitary (-s l x)
    let TN := fun l ↦ towerNormalizerQuotient contourFamily W (u l) W
    let r := fun v : unitary M ↦ I • localLog ℂ M (v : M)
    let re := fun (l : ScaledSup E) (q : J) ↦ ((toFun l q).re : ℂ)
    let 𝒞 := fun l ↦ ofFun Z fun q ↦
      let i := 1 - layer 1 Ω q.1.1
      (Z.weight q)⁻¹ • p q.1.2 (r (TN l i (towerIndex 3 N 1 i q.1.1))) -
        (averageOn univ 3 1 Ω Q *ᵥ re l) q
    (∀ q, Z.weight q = (9 : ℝ)⁻¹) ∧
    ∃ α > 0, let ball := closedBall (0 : ScaledSup E) α
      (∀ l ∈ ball, ∀ i ≤ 1, ∀ z, ‖(TN l i z : M) - 1‖ < δ ∧
        r (TN l i z) ∈ tracelessSelfAdjoint (Fin 2)) ∧
      (∀ l ∈ ball, ∀ m ∈ ball, ‖𝒞 l - 𝒞 m‖ ≤ η * ‖l - m‖) ∧
      𝒞 0 = 0 ∧ ∀ t : ℝ, 0 < t → t ≤ α →
        let l := ofFun E fun q ↦ if q.1.2 = 0 then (t : ℂ) else 0
        ‖l‖ = t ∧ 𝒞 l = 0 := by
  intro X Ω W b p σ Q J D w hw E Z s u TN r re 𝒞
  have hg : IsDomainSequence 3 N 1 1 0 Ω := isDomainSequence_univ 1 1 0
  have hpb := (tracelessAdjointColour_trace_coordinates b trace_coe_pauliTracelessBasis_mul
    two_ne_zero).2.2.1
  have hnear := eventually_all.mpr fun i : Fin 2 ↦
    eventually_towerNormalizerQuotient_mem_tracelessSelfAdjoint contourFamily W
      (show i.val ≤ 1 by omega) hδ
  have hE (q) : E.weight q = 1 := pow_zero _
  obtain ⟨α, hα, hball, hLip, hconst⟩ :=
    exists_normalizerResidual_lipschitz_of_flat b (fun _ hx ↦ hx.1) p hpb σ
      hg.isMultiscaleGeometry isContourChoice_contourFamily hη E Z hE (fun _ ↦ rfl) _ hnear
  refine ⟨?_, α, hα, ?_, hLip, hconst 0 (mem_closedBall_self hα.le) (fun _ _ ↦ rfl), ?_⟩
  · intro q
    norm_num [Z, w, layerScale, Ω, layer_univ_eq]
  · intro l hl i hi z
    refine hball l hl ⟨i, by omega⟩ ?_ z
    intro x
    change (-(s l x : M)).trace = 0
    rw [trace_neg]
    have hs : (s l x : M) ∈ tracelessSelfAdjoint (Fin 2) :=
      (b.equivFun.symm (fun j ↦ (toFun l ⟨(x, j), mem_univ x⟩).re)).property
    rw [hs.2, neg_zero]
  · intro t ht htα l
    have hd : E.der (toFun l) = 0 := by
      change D *ᵥ toFun l = 0
      unfold D
      rw [submatrix_mulVec_univ]
      funext j
      obtain ⟨⟨x, μ⟩, a⟩ := j
      have h := euclideanField_torusDiffMatrix_mulVec (fun j ↦ σ (W j))
        (fun q : X × Fin 3 ↦ if q.2 = 0 then (t : ℂ) else 0) x μ
      simp only [W, Pi.one_apply, map_one, OneMemClass.coe_one, one_apply_eq_self,
        euclideanField, sub_self] at h
      simp only [W, Pi.one_apply, map_one]
      exact congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v a) h
    have hn : ‖l‖ = t := by
      refine le_antisymm ((ScaledSup.norm_le_iff ht.le).mpr ⟨?_, ?_⟩) ?_
      · intro q
        rw [hE, one_mul]
        simp only [l, toFun_ofFun]
        split <;> simp [abs_of_pos ht, ht.le]
      · intro j
        simp [hd, ht.le]
      · have h := weight_mul_norm_le l ⟨(0, 0), mem_univ _⟩
        rw [hE, one_mul] at h
        simpa [l, abs_of_pos ht] using h
    refine ⟨hn, hconst l ?_ (fun _ _ ↦ rfl)⟩
    rwa [mem_closedBall, dist_zero_right, hn]

/-- info:
'LatticeGauge.LargeField.exists_normalizerResidual_lipschitz_pauli'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_normalizerResidual_lipschitz_pauli

end LatticeGauge.LargeField
