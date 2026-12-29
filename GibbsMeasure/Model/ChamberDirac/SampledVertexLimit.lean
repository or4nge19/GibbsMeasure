/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.SampledVertex
public import GibbsMeasure.Model.ChamberDirac.SampledMultiplicationLimit

/-!
# The sampled first vertex converges to the torus vertex

[QED3], proof of `prop:response-fourth`, *The sampled vertices* (L16009–16027). In the antiperiodic
background at spacing `η = R/N`, the first rescaled vertex `V_{1,η} = η⁻¹ D_1` of a probe link
field `A` is `-∑_ν [i A_ν T^+_ν U^+_ν - i A^-_ν T^-_ν U^-_ν]`
(`AffineSignedPerm.probeVertex_eq_neg_smul_sum_directedExternalHop`); carried to `ℋ_R` it is the
same combination of the sampled multiplications and the shifts in the common Fourier space
(`AffineSignedPerm.fourierEmbedding_comp_inv_smul_probeVertex_comp_adjoint`). If `|A| ≤ C` and
`A_ν(x)`, `A^-_ν(x)` are uniformly within `ε_N → 0` of `a_ν((R/N) x)`, then

  `ι V_{1,η} ι* → V_0 = -i ∑_ν a_ν (T^+_ν - T^-_ν)` strongly and adjoint-strongly

(`AffineSignedPerm.tendsto_fourierEmbedding_comp_inv_smul_probeVertex_comp_adjoint_apply`,
`AffineSignedPerm.tendsto_adjoint_fourierEmbedding_comp_inv_smul_probeVertex_comp_adjoint_apply`),
`V_0` the torus vertex of the label field `vertexField (T^- - T^+) a` (the `V_0` of
`AffineSignedPerm.diagonal_adjoint_clusterInjection_comp_diracTorusVertex_comp_diagonal`).

This is the step of [QED3] for any link field with the printed uniform approximation. It is
applied to the sampled periodic probe `A_{η,ν}` of eq:response-periodic-probe, through the
periodization `β^R` (`ProbePeriodic`), inside the proof of
`AffineSignedPerm.tendsto_quarticChamberResponse_sampledProbe`.

The torus vertex is additive and homogeneous in the field, and
`V^R[A] ∘ diag U = V^R[A U]` (`MeasureTheory.Lp.diracTorusVertex_comp_constDiagonal`).

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), proof of `prop:response-fourth`, L16009–16027.
-/

@[expose] public section

open Filter Finset Matrix ContinuousLinearMap MeasureTheory MeasureTheory.Lp SchwartzMap
open Complex (I)
open CubicalCell (linkEquiv)
open scoped Topology InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace MeasureTheory.Lp

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F]

/-- The torus vertex is additive in the field. -/
theorem diracTorusVertex_add {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ)
    (A B : EuclideanSpace ℝ (Fin 3) →ᵇ (F →L[ℂ] F)) :
    diracTorusVertex hR c (A + B) = diracTorusVertex hR c A + diracTorusVertex hR c B := by
  unfold diracTorusVertex
  rw [mulL_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

/-- The torus vertex is homogeneous in the field. -/
theorem diracTorusVertex_smul {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ) (z : ℂ)
    (A : EuclideanSpace ℝ (Fin 3) →ᵇ (F →L[ℂ] F)) :
    diracTorusVertex hR c (z • A) = z • diracTorusVertex hR c A := by
  unfold diracTorusVertex
  rw [mulL_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

theorem diracTorusVertex_zero {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ) :
    diracTorusVertex (F := F) hR c 0 = 0 := by
  have h := diracTorusVertex_add (F := F) hR c 0 0
  rw [add_zero] at h
  simpa using h

theorem diracTorusVertex_neg {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ)
    (A : EuclideanSpace ℝ (Fin 3) →ᵇ (F →L[ℂ] F)) :
    diracTorusVertex hR c (-A) = -diracTorusVertex hR c A :=
  eq_neg_of_add_eq_zero_left (by
    rw [← diracTorusVertex_add, neg_add_cancel, diracTorusVertex_zero])

theorem diracTorusVertex_sum {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ) {ι : Type*} (t : Finset ι)
    (A : ι → EuclideanSpace ℝ (Fin 3) →ᵇ (F →L[ℂ] F)) :
    diracTorusVertex hR c (∑ i ∈ t, A i) = ∑ i ∈ t, diracTorusVertex hR c (A i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, diracTorusVertex_zero]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, diracTorusVertex_add, ih]

/-- **A vertex followed by a constant fibre operator**: `V^R[A] ∘ diag U = V^R[A U]`. -/
theorem diracTorusVertex_comp_constDiagonal {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ)
    (A : EuclideanSpace ℝ (Fin 3) →ᵇ (F →L[ℂ] F)) (U : F →L[ℂ] F) :
    diracTorusVertex hR c A ∘L constDiagonal U =
      diracTorusVertex hR c (A * BoundedContinuousFunction.const _ U) := by
  unfold diracTorusVertex
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    ← mulL_const_comp_adjoint_boxFourier hR c U,
    ← ContinuousLinearMap.comp_assoc (mulL 2 volume A), ← mulL_mul]

end MeasureTheory.Lp

namespace AffineSignedPerm

section Decomposition

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **The first vertex in the common Fourier space** ([QED3] eq:response-connection-derivatives,
`j = 1`): `ι V_{1,η} ι* = -∑_ν [i (ι A_ν ι*)(ι T^+_ν U^+_ν ι*) - i (ι A^-_ν ι*)(ι T^-_ν U^-_ν ι*)]`
with `V_{1,η} = η⁻¹ D_1`, since `ι* ι = 1`. -/
theorem fourierEmbedding_comp_inv_smul_probeVertex_comp_adjoint {N : ℕ} [NeZero N]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
    (τ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) {η : ℝ} (hη : η ≠ 0)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ) :
    fourierEmbedding (n := n) (s := s) N ∘L toEuclideanCLM (𝕜 := ℂ)
        (((η : ℂ) ^ 1)⁻¹ • probeVertex p γ w ρ M τ (fun b ↦ η * A b) 1) ∘L
        adjoint (fourierEmbedding N) =
      -∑ ν, (I • (fourierEmbedding N ∘L toEuclideanCLM (𝕜 := ℂ)
            (diagonal fun c : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
              (A (linkEquiv (c.1.1, ν)) : ℂ)) ∘L adjoint (fourierEmbedding N)) ∘L
          (fourierEmbedding N ∘L toEuclideanCLM (𝕜 := ℂ) (directedExternalHop p γ w ρ τ ν 1) ∘L
            adjoint (fourierEmbedding N)) +
        (-I) • (fourierEmbedding N ∘L toEuclideanCLM (𝕜 := ℂ)
            (diagonal fun c : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
              (A (linkEquiv (c.1.1 - p (Pi.single ν 1), ν)) : ℂ)) ∘L
              adjoint (fourierEmbedding N)) ∘L
          (fourierEmbedding N ∘L toEuclideanCLM (𝕜 := ℂ) (directedExternalHop p γ w ρ τ ν (-1)) ∘L
            adjoint (fourierEmbedding N))) := by
  have hι : ∀ v, adjoint (fourierEmbedding (n := n) (s := s) N) (fourierEmbedding N v) = v :=
    fun v ↦ congrArg (· v) (adjoint_fourierEmbedding_comp_fourierEmbedding (n := n) (s := s))
  have hη1 : ((η : ℂ) ^ 1) ≠ 0 := by simpa using hη
  have hV : ((η : ℂ) ^ 1)⁻¹ • probeVertex p γ w ρ M τ (fun b ↦ η * A b) 1 = -∑ ν,
      (I • diagonal (fun c : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          (A (linkEquiv (c.1.1, ν)) : ℂ)) * directedExternalHop p γ w ρ τ ν 1 +
        (-I) • diagonal (fun c : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          (A (linkEquiv (c.1.1 - p (Pi.single ν 1), ν)) : ℂ)) *
            directedExternalHop p γ w ρ τ ν (-1)) := by
    rewrite [probeVertex_eq_neg_smul_sum_directedExternalHop p γ w ρ M τ η A one_ne_zero,
      smul_neg, smul_smul, inv_mul_cancel₀ hη1, one_smul]
    simp only [pow_one]
  rewrite [hV]
  refine ContinuousLinearMap.ext fun u ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, map_neg, map_sum, map_add, map_smul, map_mul,
    _root_.neg_apply, _root_.sum_apply, _root_.add_apply, _root_.smul_apply, mul_apply_eq_comp,
    hι]

end Decomposition

section Limit

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (2 + 1) → Matrix s s ℂ)
  (w : Fin (2 + 2) → ℝ) (ρ M : ℝ)

/-- **The label field of `V_0` as a combination of constant fibre operators**:
`-i ∑_ν a_ν (T^+_ν - T^-_ν) = -∑_ν [i (a_ν • 1) T^+_ν - i (a_ν • 1) T^-_ν]`. -/
theorem toBoundedContinuousFunction_vertexField_directedExternalHop
    (a : Fin 3 → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) :
    (vertexField (fun ν ↦ toEuclideanCLM (𝕜 := ℂ)
        (directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν (-1) -
          directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν 1))
        a).toBoundedContinuousFunction =
      -∑ ν, (I • (((ofRealCLM (a ν)).toBoundedContinuousFunction •
            (1 : EuclideanSpace ℝ (Fin 3) →ᵇ
              (EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s) →L[ℂ]
                EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)))) *
          BoundedContinuousFunction.const _ (toEuclideanCLM (𝕜 := ℂ)
            (directedExternalHop (s := s) (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν 1))) +
        (-I) • (((ofRealCLM (a ν)).toBoundedContinuousFunction • 1) *
          BoundedContinuousFunction.const _ (toEuclideanCLM (𝕜 := ℂ)
            (directedExternalHop (s := s) (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν (-1))))) := by
  ext1 x
  have hsum : ∀ g : Fin (2 + 1) → EuclideanSpace ℝ (Fin 3) →ᵇ
        (EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s) →L[ℂ]
        EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)),
      (∑ ν, g ν) x = ∑ ν, g ν x := fun g ↦ by
    simp only [FunLike.coe_sum, Finset.sum_apply]
  have hsm : ∀ ν (V : EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s) →L[ℂ]
      EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)),
      (((ofRealCLM (a ν)).toBoundedContinuousFunction •
          (1 : EuclideanSpace ℝ (Fin 3) →ᵇ
            (EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s) →L[ℂ]
              EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s))) :
          EuclideanSpace ℝ (Fin 3) →ᵇ
            (EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s) →L[ℂ]
              EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s))) *
        BoundedContinuousFunction.const (EuclideanSpace ℝ (Fin 3)) V) x =
        (a ν x : ℂ) • V := fun ν V ↦ by
    change ((ofRealCLM (a ν)).toBoundedContinuousFunction x •
      (1 : EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s) →L[ℂ]
        EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s))) * V = _
    rw [smul_mul_assoc, one_mul, toBoundedContinuousFunction_apply, ofRealCLM_apply]
  rw [toBoundedContinuousFunction_apply, vertexField_apply, BoundedContinuousFunction.neg_apply,
    hsum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
    BoundedContinuousFunction.smul_apply, hsm, hsm, map_sub]
  module

/-- **`V_0` as a combination of torus multiplications and constant fibre operators**:
`V^R[-i ∑_ν a_ν (T^+_ν - T^-_ν)] = -∑_ν [i V^R[a_ν • 1] T^+_ν - i V^R[a_ν • 1] T^-_ν]`. -/
theorem diracTorusVertex_vertexField_directedExternalHop {R : ℝ} (hR : 0 < R)
    (a : Fin 3 → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) :
    diracTorusVertex hR 0 (vertexField (fun ν ↦ toEuclideanCLM (𝕜 := ℂ)
        (directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν (-1) -
          directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν 1))
        a).toBoundedContinuousFunction =
      -∑ ν, (I • diracTorusVertex hR 0 ((ofRealCLM (a ν)).toBoundedContinuousFunction •
            (1 : EuclideanSpace ℝ (Fin 3) →ᵇ
              (EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s) →L[ℂ]
                EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)))) ∘L
          lp.diagonal (fun _ ↦ toEuclideanCLM (𝕜 := ℂ)
            (directedExternalHop (s := s) (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν 1))
            (fun _ ↦ le_rfl) +
        (-I) • diracTorusVertex hR 0 ((ofRealCLM (a ν)).toBoundedContinuousFunction • 1) ∘L
          lp.diagonal (fun _ ↦ toEuclideanCLM (𝕜 := ℂ)
            (directedExternalHop (s := s) (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν (-1)))
            (fun _ ↦ le_rfl)) := by
  rewrite [toBoundedContinuousFunction_vertexField_directedExternalHop, diracTorusVertex_neg,
    diracTorusVertex_sum]
  simp only [diracTorusVertex_add, diracTorusVertex_smul, diracTorusVertex_comp_constDiagonal]

/-- The directed hops in the common Fourier space are bounded by their label matrices:
`‖ι T^σ_ν U^σ_ν ι*‖ ≤ ‖T^σ_ν‖` (the multipliers have modulus at most `1`). -/
theorem norm_fourierEmbedding_comp_directedExternalHop_comp_adjoint_le {N : ℕ} [NeZero N]
    {p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (ν : Fin (2 + 1)) (σ : ℤˣ) :
    ‖fourierEmbedding (n := 2) (s := s) N ∘L toEuclideanCLM (𝕜 := ℂ)
        (directedExternalHop p γ w ρ (constantLink fun _ ↦ Real.pi / N) ν σ) ∘L
        adjoint (fourierEmbedding N)‖ ≤
      ‖toEuclideanCLM (𝕜 := ℂ)
        (directedExternalHop (s := s) (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν σ)‖ := by
  rw [fourierEmbedding_comp_directedExternalHop_comp_adjoint γ w ρ hp one_pos ν σ
    fun _ ↦ norm_ite_exp_smul_le _ _ _]
  exact lp.norm_diagonal_le _ _ (norm_nonneg _)

/-- **The sampled first vertex converges strongly**: reduction of [QED3], proof of
`prop:response-fourth`, L16021–16027 ("bounded products preserve both convergences. Consequently
`V_{1,η} → V_0 = -i ∑_ν a^R_ν (T^+_ν - T^-_ν)` strongly") to the uniform approximation of
L16010–16012: in the antiperiodic background at
`η = R/N`, for a link field with `|A| ≤ C` whose values `A_ν(x)` and `A^-_ν(x) = A_ν(x - e_ν)`
are uniformly within `ε_N → 0` of `a_ν((R/N) x)`, `ι V_{1,η} ι* → V_0` strongly on `ℋ_R`. It
is applied to the sampled periodic probe inside the proof of
`AffineSignedPerm.tendsto_quarticChamberResponse_sampledProbe`. -/
theorem tendsto_fourierEmbedding_comp_inv_smul_probeVertex_comp_adjoint_apply
    {p : ∀ N : ℕ+, (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (N : ℕ))}
    (hp : ∀ N μ, p N (Pi.single μ 1) = Pi.single μ 1) {R : ℝ} (hR : 0 < R)
    (a : Fin 3 → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ))
    {A : ∀ N : ℕ+, CubicalCell (Fin (2 + 1) → ZMod (N : ℕ)) (Fin (2 + 1)) 1 → ℝ} {C : ℝ}
    (hC : ∀ N b, |A N b| ≤ C) {ε : ℕ+ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hA : ∀ N x ν, |A N (linkEquiv (x, ν)) -
      a ν (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ))| ≤ ε N)
    (hA' : ∀ N x ν, |A N (linkEquiv (x - p N (Pi.single ν 1), ν)) -
      a ν (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ))| ≤ ε N)
    (u : lp (fun _ : Fin 3 → ℤ ↦ EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)) 2) :
    Tendsto (fun N : ℕ+ ↦ (fourierEmbedding (n := 2) (s := s) (N : ℕ) ∘L toEuclideanCLM (𝕜 := ℂ)
        ((((R / (N : ℕ) : ℝ) : ℂ) ^ 1)⁻¹ • probeVertex (p N) γ w ρ M
          (constantLink fun _ ↦ Real.pi / (N : ℕ)) (fun b ↦ R / (N : ℕ) * A N b) 1) ∘L
        adjoint (fourierEmbedding (N : ℕ))) u)
      atTop (𝓝 (diracTorusVertex hR 0 (vertexField (fun ν ↦ toEuclideanCLM (𝕜 := ℂ)
        (directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν (-1) -
          directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν 1))
        a).toBoundedContinuousFunction u)) := by
  have hS : ∀ (f : ∀ N : ℕ+, (Fin (2 + 1) → ZMod (N : ℕ)) → ℝ), (∀ N x, |f N x| ≤ C) → ∀ ν,
      (∀ N x, |f N x - a ν (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ))| ≤ ε N) →
      ∀ σ : ℤˣ, Tendsto (fun N : ℕ+ ↦ ((fourierEmbedding (n := 2) (s := s) (N : ℕ) ∘L
          toEuclideanCLM (𝕜 := ℂ) (diagonal fun c : ((Fin (2 + 1) → ZMod (N : ℕ)) ×
            SignedPerm (Fin (2 + 1))) × s ↦ (f N c.1.1 : ℂ)) ∘L
            adjoint (fourierEmbedding (N : ℕ))) ∘L
          (fourierEmbedding (N : ℕ) ∘L toEuclideanCLM (𝕜 := ℂ) (directedExternalHop (p N) γ w ρ
            (constantLink fun _ ↦ Real.pi / (N : ℕ)) ν σ) ∘L
            adjoint (fourierEmbedding (N : ℕ)))) u) atTop
        (𝓝 ((diracTorusVertex hR 0 ((ofRealCLM (a ν)).toBoundedContinuousFunction •
            (1 : EuclideanSpace ℝ (Fin 3) →ᵇ
              (EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s) →L[ℂ]
                EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)))) ∘L
          lp.diagonal (fun _ ↦ toEuclideanCLM (𝕜 := ℂ)
            (directedExternalHop (s := s) (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν σ))
            (fun _ ↦ le_rfl)) u)) := by
    intro f hf ν hfa σ
    refine tendsto_comp_apply (C := C) ?_ ?_ ?_ u
    · refine Eventually.of_forall fun N ↦ norm_fourierEmbedding_comp_diagonal_comp_adjoint_le
        (fun x ↦ (f N x : ℂ)) fun x ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hf N x
    · refine tendsto_fourierEmbedding_comp_diagonal_comp_adjoint_apply hR _
        (φ := fun N x ↦ (f N x : ℂ)) (C := C) (fun N x ↦ ?_) hε (fun N x ↦ ?_)
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact hf N x
      · rw [toBoundedContinuousFunction_apply, ofRealCLM_apply, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        exact hfa N x
    · exact tendsto_fourierEmbedding_comp_directedExternalHop_comp_adjoint_apply (p := p) γ w ρ
        hp ν σ
  have hP := fun ν ↦ hS (fun N x ↦ A N (linkEquiv (x, ν))) (fun N x ↦ hC N _) ν
    (fun N x ↦ hA N x ν) 1
  have hM := fun ν ↦ hS (fun N x ↦ A N (linkEquiv (x - p N (Pi.single ν 1), ν)))
    (fun N x ↦ hC N _) ν (fun N x ↦ hA' N x ν) (-1)
  have hL := (tendsto_finsetSum Finset.univ fun ν _ ↦
    ((hP ν).const_smul I).add ((hM ν).const_smul (-I))).neg
  refine (hL.congr fun N ↦ ?_).mono_right (le_of_eq (congrArg 𝓝 ?_))
  · have hη : (R / (N : ℕ) : ℝ) ≠ 0 := div_ne_zero hR.ne' (Nat.cast_ne_zero.2 N.ne_zero)
    refine Eq.trans ?_ (congrArg (· u) (fourierEmbedding_comp_inv_smul_probeVertex_comp_adjoint
      γ w ρ M (p N) (constantLink fun _ ↦ Real.pi / (N : ℕ)) hη (A N))).symm
    simp only [_root_.neg_apply, _root_.sum_apply, _root_.add_apply, _root_.smul_apply]
  · rw [diracTorusVertex_vertexField_directedExternalHop γ w ρ hR a]
    simp only [_root_.neg_apply, _root_.sum_apply, _root_.add_apply, _root_.smul_apply]

/-- **The sampled first vertex converges adjoint-strongly**: reduction of [QED3], proof of
`prop:response-fourth`, L16021–16027 ("`V_{1,η} → V_0` … strongly and adjoint-strongly") to the
uniform approximation of L16010–16012 (sampled-probe instance: inside the proof of
`AffineSignedPerm.tendsto_quarticChamberResponse_sampledProbe`): under
the hypotheses of `tendsto_fourierEmbedding_comp_inv_smul_probeVertex_comp_adjoint_apply`,
`(ι V_{1,η} ι*)* → V_0*` strongly on `ℋ_R`. -/
theorem tendsto_adjoint_fourierEmbedding_comp_inv_smul_probeVertex_comp_adjoint_apply
    {p : ∀ N : ℕ+, (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (N : ℕ))}
    (hp : ∀ N μ, p N (Pi.single μ 1) = Pi.single μ 1) {R : ℝ} (hR : 0 < R)
    (a : Fin 3 → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ))
    {A : ∀ N : ℕ+, CubicalCell (Fin (2 + 1) → ZMod (N : ℕ)) (Fin (2 + 1)) 1 → ℝ} {C : ℝ}
    (hC : ∀ N b, |A N b| ≤ C) {ε : ℕ+ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hA : ∀ N x ν, |A N (linkEquiv (x, ν)) -
      a ν (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ))| ≤ ε N)
    (hA' : ∀ N x ν, |A N (linkEquiv (x - p N (Pi.single ν 1), ν)) -
      a ν (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ))| ≤ ε N)
    (u : lp (fun _ : Fin 3 → ℤ ↦ EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)) 2) :
    Tendsto (fun N : ℕ+ ↦ adjoint (fourierEmbedding (n := 2) (s := s) (N : ℕ) ∘L
        toEuclideanCLM (𝕜 := ℂ)
        ((((R / (N : ℕ) : ℝ) : ℂ) ^ 1)⁻¹ • probeVertex (p N) γ w ρ M
          (constantLink fun _ ↦ Real.pi / (N : ℕ)) (fun b ↦ R / (N : ℕ) * A N b) 1) ∘L
        adjoint (fourierEmbedding (N : ℕ))) u)
      atTop (𝓝 (adjoint (diracTorusVertex hR 0 (vertexField (fun ν ↦ toEuclideanCLM (𝕜 := ℂ)
        (directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν (-1) -
          directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν 1))
        a).toBoundedContinuousFunction) u)) := by
  have hS : ∀ (f : ∀ N : ℕ+, (Fin (2 + 1) → ZMod (N : ℕ)) → ℝ), (∀ N x, |f N x| ≤ C) → ∀ ν,
      (∀ N x, |f N x - a ν (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ))| ≤ ε N) →
      ∀ σ : ℤˣ, Tendsto (fun N : ℕ+ ↦ (adjoint (fourierEmbedding (n := 2) (s := s) (N : ℕ) ∘L
          toEuclideanCLM (𝕜 := ℂ) (directedExternalHop (p N) γ w ρ
            (constantLink fun _ ↦ Real.pi / (N : ℕ)) ν σ) ∘L
            adjoint (fourierEmbedding (N : ℕ))) ∘L
          adjoint (fourierEmbedding (N : ℕ) ∘L
          toEuclideanCLM (𝕜 := ℂ) (diagonal fun c : ((Fin (2 + 1) → ZMod (N : ℕ)) ×
            SignedPerm (Fin (2 + 1))) × s ↦ (f N c.1.1 : ℂ)) ∘L
            adjoint (fourierEmbedding (N : ℕ)))) u) atTop
        (𝓝 ((adjoint (lp.diagonal (fun _ ↦ toEuclideanCLM (𝕜 := ℂ)
            (directedExternalHop (s := s) (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν σ))
            (fun _ ↦ le_rfl)) ∘L
          adjoint (diracTorusVertex hR 0 ((ofRealCLM (a ν)).toBoundedContinuousFunction •
            (1 : EuclideanSpace ℝ (Fin 3) →ᵇ
              (EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s) →L[ℂ]
                EuclideanSpace ℂ ((Unit × SignedPerm (Fin (2 + 1))) × s)))))) u)) := by
    intro f hf ν hfa σ
    refine tendsto_comp_apply (C := ‖toEuclideanCLM (𝕜 := ℂ)
        (directedExternalHop (s := s) (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν σ)‖) ?_ ?_ ?_ u
    · refine Eventually.of_forall fun N ↦ ?_
      rw [LinearIsometryEquiv.norm_map]
      exact norm_fourierEmbedding_comp_directedExternalHop_comp_adjoint_le γ w ρ (hp N) ν σ
    · exact tendsto_adjoint_fourierEmbedding_comp_directedExternalHop_comp_adjoint_apply (p := p)
        γ w ρ hp ν σ
    · refine tendsto_adjoint_fourierEmbedding_comp_diagonal_comp_adjoint_apply hR _
        (φ := fun N x ↦ (f N x : ℂ)) (C := C) (fun N x ↦ ?_) hε (fun N x ↦ ?_)
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact hf N x
      · rw [toBoundedContinuousFunction_apply, ofRealCLM_apply, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        exact hfa N x
  have hP := fun ν ↦ hS (fun N x ↦ A N (linkEquiv (x, ν))) (fun N x ↦ hC N _) ν
    (fun N x ↦ hA N x ν) 1
  have hM := fun ν ↦ hS (fun N x ↦ A N (linkEquiv (x - p N (Pi.single ν 1), ν)))
    (fun N x ↦ hC N _) ν (fun N x ↦ hA' N x ν) (-1)
  have hL := (tendsto_finsetSum Finset.univ fun ν _ ↦
    ((hP ν).const_smul (starRingEnd ℂ I)).add ((hM ν).const_smul (starRingEnd ℂ (-I)))).neg
  refine (hL.congr fun N ↦ ?_).mono_right (le_of_eq (congrArg 𝓝 ?_))
  · have hη : (R / (N : ℕ) : ℝ) ≠ 0 := div_ne_zero hR.ne' (Nat.cast_ne_zero.2 N.ne_zero)
    refine Eq.trans ?_ (congrArg (fun L ↦ adjoint L u)
      (fourierEmbedding_comp_inv_smul_probeVertex_comp_adjoint γ w ρ M (p N)
        (constantLink fun _ ↦ Real.pi / (N : ℕ)) hη (A N))).symm
    simp only [map_neg, map_sum, map_add, map_smulₛₗ, adjoint_comp, _root_.neg_apply,
      _root_.sum_apply, _root_.add_apply, _root_.smul_apply]
  · rw [diracTorusVertex_vertexField_directedExternalHop γ w ρ hR a]
    simp only [map_neg, map_sum, map_add, map_smulₛₗ, adjoint_comp, _root_.neg_apply,
      _root_.sum_apply, _root_.add_apply, _root_.smul_apply]

end Limit

end AffineSignedPerm
