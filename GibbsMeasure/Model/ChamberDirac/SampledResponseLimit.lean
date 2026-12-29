/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.SampledVertexLimit
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.StrongIdeal

/-!
# The first sampled response converges in `𝔖₄`

In the antiperiodic chamber at spacing `η = R/N`, with `R_η = η (D^ch[0] + m̄η)⁻¹` and the first
sampled vertex `V_{1,η} = η⁻¹ D_1`:

* `AffineSignedPerm.probeVertex_mass_eq`: the vertices `D_j`, `j ≥ 1`, do not depend on the
  mass;
* `AffineSignedPerm.norm_fourierEmbedding_le_one`, `norm_fourierEmbedding_comp_comp_adjoint_le`
  and `fourierEmbedding_comp_toEuclideanCLM_mul_comp_adjoint`: `‖ι‖ ≤ 1`, `‖ι Z ι*‖ ≤ ‖Z‖` and
  `ι (P Q) ι* = (ι P ι*)(ι Q ι*)`;
* `AffineSignedPerm.tendsto_eSchattenNorm_four_fourierEmbedding_mul_probeVertex_sub`: reduction of
  [QED3], proof of `prop:response-fourth`, L16035–16039 (`R_η V_{1,η} → R_0 V_0` in `𝔖₄`) to the
  uniform approximation of L16010–16012: `‖ι R_η V_{1,η} ι* - R_0 V_0‖_{𝔖₄} → 0`, with
  `R_0 = κ⁻¹ J S^R_{m̄/κ} J*` (`κ = lightCoeff w`) and `V_0 = -i ∑_ν a_ν (T^+_ν - T^-_ν)`. It is
  applied to the sampled periodic probe inside the proof of
  `AffineSignedPerm.tendsto_quarticChamberResponse_sampledProbe`.

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), proof of `prop:response-fourth`, L15946–16042.
-/

@[expose] public section

open Filter Finset Matrix ContinuousLinearMap MeasureTheory MeasureTheory.Lp SchwartzMap
open CubicalCell (linkEquiv)
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace AffineSignedPerm

/-- **The vertices do not depend on the mass**: `D_j = ∂_t^j 𝒟[τ e^{itB}]|_{t=0}` is the same
for every mass `M`, `j ≥ 1`. -/
theorem probeVertex_mass_eq {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Finite X]
    {s : Type*} [DecidableEq s] [Finite s] (p : (Fin (n + 1) → ℤ) →+ X)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M M' : ℝ)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (B : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    {j : ℕ} (hj : j ≠ 0) :
    probeVertex p γ w ρ M τ B j = probeVertex p γ w ρ M' τ B j := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite s
  exact (probeVertex_eq p γ w ρ M τ B hj).trans (probeVertex_eq p γ w ρ M' τ B hj).symm

section Embedding

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

/-- **`‖ι‖ ≤ 1`**: `ι` is an isometry. -/
theorem norm_fourierEmbedding_le_one (N : ℕ) [NeZero N] :
    ‖fourierEmbedding (n := n) (s := s) N‖ ≤ 1 := by
  have h := (norm_map_iff_adjoint_comp_self (fourierEmbedding (n := n) (s := s) N)).2
    adjoint_fourierEmbedding_comp_fourierEmbedding
  exact opNorm_le_bound _ zero_le_one fun v ↦ by rw [h v, one_mul]

/-- **`‖ι Z ι*‖ ≤ ‖Z‖`**. -/
theorem norm_fourierEmbedding_comp_comp_adjoint_le (N : ℕ) [NeZero N]
    (Z : EuclideanSpace ℂ (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) →L[ℂ]
      EuclideanSpace ℂ (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)) :
    ‖fourierEmbedding (n := n) (s := s) N ∘L Z ∘L adjoint (fourierEmbedding N)‖ ≤ ‖Z‖ := by
  have h1 := norm_fourierEmbedding_le_one (n := n) (s := s) N
  have h2 : ‖adjoint (fourierEmbedding (n := n) (s := s) N)‖ ≤ 1 :=
    (adjoint.norm_map _).trans_le h1
  calc _ ≤ ‖fourierEmbedding (n := n) (s := s) N‖ *
        (‖Z‖ * ‖adjoint (fourierEmbedding (n := n) (s := s) N)‖) :=
        (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖Z‖ * 1) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (by positivity) zero_le_one
    _ = ‖Z‖ := by ring

/-- **`ι (P Q) ι* = (ι P ι*)(ι Q ι*)`**, since `ι* ι = 1`. -/
theorem fourierEmbedding_comp_toEuclideanCLM_mul_comp_adjoint (N : ℕ) [NeZero N]
    (P Q : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) :
    fourierEmbedding (n := n) (s := s) N ∘L toEuclideanCLM (𝕜 := ℂ) (P * Q) ∘L
        adjoint (fourierEmbedding N) =
      (fourierEmbedding N ∘L toEuclideanCLM (𝕜 := ℂ) P ∘L adjoint (fourierEmbedding N)) ∘L
        (fourierEmbedding N ∘L toEuclideanCLM (𝕜 := ℂ) Q ∘L adjoint (fourierEmbedding N)) := by
  have hι : ∀ v, adjoint (fourierEmbedding (n := n) (s := s) N) (fourierEmbedding N v) = v :=
    fun v ↦ congrArg (· v) (adjoint_fourierEmbedding_comp_fourierEmbedding (n := n) (s := s))
  refine ContinuousLinearMap.ext fun u ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, map_mul, mul_apply_eq_comp, hι]

end Embedding

section Limit

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The first sampled response converges in `𝔖₄`**: reduction of [QED3], proof of
`prop:response-fourth`, L16035–16039 ("`R_η V_{1,η} → R_0 V_0` in `𝔖₄`: the term
`(R_η - R_0) V_{1,η}` tends to zero by the ideal bound; for `R_0 (V_{1,η} - V_0)` first approximate
`R_0` in `𝔖₄` by finite-rank operators and then use adjoint-strong convergence") to the uniform
approximation of L16010–16012: in the antiperiodic background at `η = R/N`, for vertex masses
`M_N` (the vertices do not depend on them, `probeVertex_mass_eq`; the source's are those of `R_η`)
and a link field with `|A| ≤ C` whose values `A_ν(x)`, `A_ν(x - e_ν)` are uniformly within
`ε_N → 0` of `a_ν((R/N) x)`, `‖ι R_η V_{1,η} ι* - R_0 V_0‖_{𝔖₄} → 0`, `R_0 = κ⁻¹ J S^R_{m̄/κ} J*`
(`κ = lightCoeff w`; at the standard weights the printed `J S^R J*`). It is applied to the sampled
periodic probe inside the proof of
`AffineSignedPerm.tendsto_quarticChamberResponse_sampledProbe`. -/
theorem tendsto_eSchattenNorm_four_fourierEmbedding_mul_probeVertex_sub
    {p : ∀ N : ℕ+, (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (N : ℕ))}
    (hp : ∀ N μ, p N (Pi.single μ 1) = Pi.single μ 1) {γ : Fin (2 + 1) → Matrix s s ℂ}
    {w : Fin (2 + 2) → ℝ} {ρ : ℝ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {mbar : ℝ} (hmbar : 0 < mbar) {R : ℝ} (hR : 0 < R) (M : ℕ+ → ℝ)
    (a : Fin 3 → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ))
    {A : ∀ N : ℕ+, CubicalCell (Fin (2 + 1) → ZMod (N : ℕ)) (Fin (2 + 1)) 1 → ℝ} {C : ℝ}
    (hC : ∀ N b, |A N b| ≤ C) {ε : ℕ+ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hA : ∀ N x ν, |A N (linkEquiv (x, ν)) -
      a ν (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ))| ≤ ε N)
    (hA' : ∀ N x ν, |A N (linkEquiv (x - p N (Pi.single ν 1), ν)) -
      a ν (WithLp.toLp 2 fun μ ↦ R / (N : ℕ) * ((x μ).val : ℝ))| ≤ ε N) :
    Tendsto (fun N : ℕ+ ↦ (fourierEmbedding (n := 2) (s := s) (N : ℕ) ∘L
        toEuclideanCLM (𝕜 := ℂ) ((Complex.ofReal (R / (N : ℕ)) • Ring.inverse
            (chamberDirac (p N) γ w ρ (mbar * (R / (N : ℕ)) + ρ / 2 * ∑ i, w i)
              (constantLink fun _ ↦ Real.pi / (N : ℕ)))) *
          ((((R / (N : ℕ) : ℝ) : ℂ) ^ 1)⁻¹ • probeVertex (p N) γ w ρ (M N)
            (constantLink fun _ ↦ Real.pi / (N : ℕ)) (fun b ↦ R / (N : ℕ) * A N b) 1)) ∘L
          adjoint (fourierEmbedding (N : ℕ)) -
        ((((lightCoeff w)⁻¹ : ℝ) : ℂ) •
          (lp.diagonal (fun _ ↦ clusterInjection (n := 2) (s := s) Unit) (fun _ ↦ le_rfl) ∘L
            diracTorusResolvent (isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ)
              (div_pos hmbar (lightCoeff_pos hw0)) R ∘L
            lp.diagonal (fun _ ↦ adjoint (clusterInjection (n := 2) (s := s) Unit))
              (fun _ ↦ le_rfl))) ∘L
          diracTorusVertex hR 0 (vertexField (fun ν ↦ toEuclideanCLM (𝕜 := ℂ)
            (directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν (-1) -
              directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν 1))
            a).toBoundedContinuousFunction).eSchattenNorm 4) atTop (𝓝 0) := by
  have hX := tendsto_eSchattenNorm_four_fourierEmbedding_sub hp hγ hγγ hw hρ hw0 hmbar hR
  have hR₀ := IsSchatten.of_tendsto_eSchattenNorm_sub (by norm_num) hX
    (Eventually.of_forall fun N : ℕ+ ↦ IsSchatten.comp_right four_pos
      (eSchattenNorm_ne_top four_pos (fourierEmbedding (n := 2) (s := s) (N : ℕ))) _)
  have hY := tendsto_adjoint_fourierEmbedding_comp_inv_smul_probeVertex_comp_adjoint_apply
    γ w ρ 0 hp hR a hC hε hA hA'
  refine (tendsto_eSchattenNorm_comp_sub_comp_of_tendsto_adjoint_apply (by norm_num) hR₀ hX
    (C := C ^ 1 * externalHopBound γ w ρ) ?_ hY).congr fun N ↦ ?_
  · refine Eventually.of_forall fun N ↦ ((norm_fourierEmbedding_comp_comp_adjoint_le _ _).trans_eq
      (Matrix.l2_opNorm_toEuclideanCLM _)).trans ?_
    exact l2_opNorm_inv_pow_smul_probeVertex_le (p N) γ w ρ 0 _
      (div_pos hR (Nat.cast_pos.2 N.pos)) (hC N) one_ne_zero
  · congr 2
    refine Eq.trans ?_
      (fourierEmbedding_comp_toEuclideanCLM_mul_comp_adjoint (n := 2) (s := s) (N : ℕ) _ _).symm
    rw [probeVertex_mass_eq (p N) γ w ρ (M N) 0 _ _ one_ne_zero]

end Limit

end AffineSignedPerm
