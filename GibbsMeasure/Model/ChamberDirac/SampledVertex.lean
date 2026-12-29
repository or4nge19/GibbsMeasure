/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.FreeContact
public import GibbsMeasure.Model.ChamberDirac.LightResolvent
public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracTorusFibre
public import GibbsMeasure.Model.ChamberDirac.FourierEmbedding
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.LpDiagonalTendsto

/-!
# The sampled vertices of the free chamber response

[QED3], proof of `prop:response-fourth`, *The sampled vertices*. The external bond of the chamber
site `(x, g)` with `g e₀ = σ e_ν` hops to `(x + σ e_ν, g r)`, `r` the reflection in the external
wall, with block `(w_{n+1}/2)(ρ - σγ_ν)` (`bondHopping_last_eq`); at the standard weights
`w_{n+1}/2 = 3` and this is the printed `3(ρ ∓ γ_ν)`.

* `directedExternalHop`: `T^σ_ν U^σ_ν`, the external hops of the sites with `g e₀ = σ e_ν` in the
  background `τ` (`directedExternalHop_mulVec_apply`); over the one-site quotient `Unit` with
  `τ = 1` it is the label matrix `T^σ_ν`. The external hop is
  `K = -∑_{ν,σ} T^σ_ν U^σ_ν` (`externalHop_eq_neg_sum_directedExternalHop`).
* `probeVertex_eq_neg_smul_sum_directedExternalHop` ([QED3] eq:response-connection-derivatives):
  along `B = ηA`, `D_j = -η^j ∑_ν [i^j A_ν^j T^+_ν U^+_ν + (-i)^j (A_ν^-)^j T^-_ν U^-_ν]` for
  `j ≥ 1`, `A_ν(x) = A(x, ν)`, `A_ν^-(x) = A(x - e_ν, ν)`.
* `l2_opNorm_inv_pow_smul_probeVertex_le`: the sampled vertices `V_{j,η} = η^{-j} D_j`, `j ≥ 1`,
  satisfy `‖V_{j,η}‖ ≤ C^j κ_K` for `|A| ≤ C`, uniformly in `η`, the torus and the background.
* `adjoint_clusterInjection_comp_directedExternalHop_comp_clusterInjection`:
  `J* T^σ_ν J = (κ/2)(ρ - σγ_ν)`, `κ = lightCoeff w`, from the `|O|/(2(n+1))` labels in each
  signed direction; at the standard weights `κ = 1` (`lightCoeff_standard`) this is the printed
  `J* T^±_ν J = (ρ ∓ γ_ν)/2` (`…_standard`).
* `adjoint_clusterInjection_comp_freeVertex_comp_clusterInjection`: `J* V_0 J = iκ γ · a` for the
  label matrix `V_0 = -i ∑_ν a_ν (T^+_ν - T^-_ν)` at a point `a`, the fibre of the printed
  `J* V_0 J = iγ · a^R` (`κ = 1` at the standard weights).
* `diagonal_adjoint_clusterInjection_comp_diracTorusVertex_comp_diagonal`: the boxed form of the
  printed `J* V_0 J = iγ·a^R` on the common Fourier space `ℋ_R`: for a Schwartz potential `a`,
  the torus vertex of the label field `V_0 = -i ∑_ν a_ν (T^+_ν - T^-_ν)`
  (`MeasureTheory.Lp.diracTorusVertex` in the box `c + [0, R)³`, which sees `a` on the box only;
  `SchwartzMap.vertexField` of the label matrices `T^-_ν - T^+_ν`), conjugated by `J` on every
  momentum, is the torus vertex of `iκγ·a` in the same box (`κ = 1` at the standard weights,
  `…_standard`). It is the vertex `iγ·a^R` of `b_R(f)` when `a` vanishes off the box (then `a` is
  `a^R` there); for an arbitrary probe position the source identification is
  `AffineSignedPerm.tendsto_quarticChamberResponse_sampledProbe` (the probe is translated into
  the box, `AbelianGauge.probeTorusFourthResponse_translateForm`).

* `fourierEmbedding_comp_directedExternalHop_comp_adjoint` ("the shifts have multipliers
  `e^{±iηP_ν}P_η`"): in the antiperiodic background, at `η = R/N`,
  `ι T^σ_ν U^σ_ν ι* = diag_k (1_{𝓑_η}(P_k) e^{iσηP_{k,ν}}) T^σ_ν`, from the Bloch fibres
  `T^σ_ν U^σ_ν(φ) = e^{iσφ_ν} T^σ_ν` (`directedExternalHop_constantLink`,
  `cellBlochMatrix_mul_directedExternalHop`).
* `tendsto_fourierEmbedding_comp_directedExternalHop_comp_adjoint_apply` and
  `tendsto_adjoint_…` (the shifts "converge strongly with their adjoints to the identity", and
  bounded products preserve both): `ι T^σ_ν U^σ_ν ι* → T^σ_ν` strongly and adjoint-strongly.

The sampled multiplications by `A_{η,ν}`, `A^-_{η,ν}` on `ℋ_R` and `V_{1,η} → V_0` (strongly and
adjoint-strongly) are, in `SampledVertexLimit`,
`AffineSignedPerm.tendsto_fourierEmbedding_comp_inv_smul_probeVertex_comp_adjoint_apply` and
`AffineSignedPerm.tendsto_adjoint_fourierEmbedding_comp_inv_smul_probeVertex_comp_adjoint_apply`;
their instance at the sampled periodic probe enters
`AffineSignedPerm.tendsto_quarticChamberResponse_sampledProbe`.

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), proof of `prop:response-fourth`, L15995–16033.
-/

@[expose] public section

open Finset Matrix ContinuousLinearMap
open Complex (I)
open CubicalCell (linkEquiv)
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace AffineSignedPerm

section Directed

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] {s : Type*} [DecidableEq s]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The external hopping block in a signed direction**: if `g e₀ = σ e_ν`, the block of the
external bond is `(w_{n+1}/2)(ρ - σγ_ν)`. -/
theorem bondHopping_last_eq {r : SignedPerm (Fin (n + 1))} {ν : Fin (n + 1)} {σ : ℤˣ}
    (hν : r.right 0 = ν) (hσ : r.left (r.right 0) = σ) :
    bondHopping γ w ρ r (Fin.last (n + 1)) =
      ((w (Fin.last (n + 1)) / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 - ((σ : ℤ) : ℂ) • γ ν) := by
  subst hν hσ
  rw [bondHopping, bondDirection_last, Finset.sum_eq_single (r.right 0)
    (fun μ _ hμ ↦ by simp [Pi.single_eq_of_ne hμ]) (by simp)]
  simp

/-- **The directed external hop** `T^σ_ν U^σ_ν` ([QED3], proof of `prop:response-fourth`): the
external hops, in the background `τ`, of the chamber sites with `g e₀ = σ e_ν`. -/
def directedExternalHop (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (ν : Fin (n + 1))
    (σ : ℤˣ) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  hoppingMatrix (chamberNeighbor p · (Fin.last (n + 1))) fun x ↦
    if x.2.right 0 = ν ∧ x.2.left (x.2.right 0) = σ then
      (bondPhase p τ x (Fin.last (n + 1)) : ℂ) • bondHopping γ w ρ x.2 (Fin.last (n + 1))
    else 0

/-- `(T^σ_ν U^σ_ν ψ)(x, g) = 1_{g e₀ = σ e_ν} U(x, x') (w_{n+1}/2)(ρ - σγ_ν) ψ(x + σ e_ν, g r)`,
the printed `T^±_ν` (with `w_{n+1}/2 = 3`) and `U^±_ν` in the background `τ`. -/
theorem directedExternalHop_mulVec_apply [Fintype X] [Fintype s]
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (ν : Fin (n + 1)) (σ : ℤˣ)
    (ψ : (X × SignedPerm (Fin (n + 1))) × s → ℂ) (x : X × SignedPerm (Fin (n + 1))) (α : s) :
    (directedExternalHop p γ w ρ τ ν σ *ᵥ ψ) (x, α) =
      if x.2.right 0 = ν ∧ x.2.left (x.2.right 0) = σ then
        (bondPhase p τ x (Fin.last (n + 1)) : ℂ) *
          ((((w (Fin.last (n + 1)) / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 - ((σ : ℤ) : ℂ) • γ ν)) *ᵥ
            fun β ↦ ψ ((x.1 + (σ : ℤ) • p (Pi.single ν 1),
              x.2 * (wallReflection (Fin.last (n + 1))).right), β)) α
      else 0 := by
  rw [directedExternalHop, hoppingMatrix_mulVec_apply]
  split_ifs with h
  · obtain ⟨hν, hσ⟩ := h
    have hx : chamberNeighbor p x (Fin.last (n + 1)) =
        (x.1 + (σ : ℤ) • p (Pi.single ν 1), x.2 * (wallReflection (Fin.last (n + 1))).right) := by
      refine Prod.ext ?_ (chamberNeighbor_snd p x _)
      rw [chamberNeighbor_last_fst, hσ, hν]
    rw [hx, smul_mulVec, Pi.smul_apply, smul_eq_mul, bondHopping_last_eq γ w ρ hν hσ]
  · simp

/-- **The external hop is the sum of the directed hops**: `K = -∑_{ν,σ} T^σ_ν U^σ_ν`, each site
having exactly one signed external direction. -/
theorem externalHop_eq_neg_sum_directedExternalHop
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    externalHop p γ w ρ τ = -∑ ν, ∑ σ, directedExternalHop (s := s) p γ w ρ τ ν σ := by
  simp only [externalHop, directedExternalHop, sum_hoppingMatrix]
  refine congrArg Neg.neg (congrArg (hoppingMatrix _) (funext fun x ↦ ?_))
  rw [Fintype.sum_eq_single (x.2.right 0) (fun ν hν ↦ Finset.sum_eq_zero fun σ _ ↦ ?_),
    Fintype.sum_eq_single (x.2.left (x.2.right 0)) (fun σ hσ ↦ ?_)]
  · simp
  · simp [Ne.symm hσ]
  · simp [Ne.symm hν]

end Directed

section ProbeVertex

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)

/-- **The probe vertices** ([QED3] eq:response-connection-derivatives): along the probe link
field `B = ηA`, for `j ≥ 1`,
`D_j = -η^j ∑_ν [i^j A_ν^j T^+_ν U^+_ν + (-i)^j (A_ν^-)^j T^-_ν U^-_ν]`, with `A_ν = A(·, ν)` and
`A_ν^- = A(· - e_ν, ν)` read on the photon site of the chamber site. -/
theorem probeVertex_eq_neg_smul_sum_directedExternalHop (η : ℝ)
    (A : CubicalCell X (Fin (n + 1)) 1 → ℝ) {j : ℕ} (hj : j ≠ 0) :
    probeVertex p γ w ρ M τ (fun b ↦ η * A b) j = -((η : ℂ) ^ j • ∑ ν,
      (I ^ j • diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
          (A (linkEquiv (a.1.1, ν)) : ℂ) ^ j) * directedExternalHop p γ w ρ τ ν 1 +
        (-I) ^ j • diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
          (A (linkEquiv (a.1.1 - p (Pi.single ν 1), ν)) : ℂ) ^ j) *
            directedExternalHop p γ w ρ τ ν (-1))) := by
  rw [probeVertex_eq p γ w ρ M τ _ hj, externalHop_eq_neg_sum_directedExternalHop, mul_neg,
    Finset.mul_sum, Finset.smul_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun ν _ ↦ ?_)
  rw [Finset.mul_sum, sum_units_int, smul_add]
  congr 1
  · ext a b
    rw [diagonal_mul, Matrix.smul_apply, Matrix.smul_mul, Matrix.smul_apply, diagonal_mul,
      smul_eq_mul, smul_eq_mul]
    by_cases h : a.1.2.right 0 = ν ∧ a.1.2.left (a.1.2.right 0) = 1
    · rw [bondChargeC, ite_eq_left rfl, ite_eq_left h.2, h.1]
      push_cast
      ring
    · simp [directedExternalHop, hoppingMatrix_apply, h]
  · ext a b
    rw [diagonal_mul, Matrix.smul_apply, Matrix.smul_mul, Matrix.smul_apply, diagonal_mul,
      smul_eq_mul, smul_eq_mul]
    by_cases h : a.1.2.right 0 = ν ∧ a.1.2.left (a.1.2.right 0) = -1
    · rw [bondChargeC, ite_eq_left rfl, ite_eq_right (h.2.trans_ne (by decide)), h.1]
      push_cast
      ring
    · simp [directedExternalHop, hoppingMatrix_apply, h]

/-- **The sampled vertices are uniformly bounded** ([QED3], proof of `prop:response-fourth`): for
a real link field with `|A| ≤ C`, `V_{j,η} = η^{-j} D_j` along `B = ηA` satisfies
`‖V_{j,η}‖ ≤ C^j κ_K` (`κ_K = externalHopBound`) for every `j ≥ 1`, `η > 0`, torus and
background. -/
theorem l2_opNorm_inv_pow_smul_probeVertex_le {η : ℝ} (hη : 0 < η)
    {A : CubicalCell X (Fin (n + 1)) 1 → ℝ} {C : ℝ} (hA : ∀ b, |A b| ≤ C) {j : ℕ} (hj : j ≠ 0) :
    ‖((η : ℂ) ^ j)⁻¹ • probeVertex p γ w ρ M τ (fun b ↦ η * A b) j‖ ≤
      C ^ j * externalHopBound γ w ρ := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hA (linkEquiv (0, 0)))
  have hq : ∀ a : (X × SignedPerm (Fin (n + 1))) × s,
      ‖bondChargeC p (fun b ↦ ((η * A b : ℝ) : ℂ) * I) a.1 (Fin.last (n + 1)) ^ j‖ ≤
        (η * C) ^ j := fun a ↦ by
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ j
    rw [bondChargeC, ite_eq_left rfl]
    split_ifs <;>
      simp only [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hη] <;>
      exact mul_le_mul_of_nonneg_left (hA _) hη.le
  rw [probeVertex_eq p γ w ρ M τ _ hj, norm_smul, norm_inv, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hη.le]
  calc _ ≤ (η ^ j)⁻¹ * ((η * C) ^ j * externalHopBound γ w ρ) := by
        refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul ?_
          (l2_opNorm_externalHop_le γ w ρ p τ) (norm_nonneg _) (by positivity))) (by positivity)
        rw [l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg (by positivity)).2 hq
    _ = C ^ j * externalHopBound γ w ρ := by
        rw [mul_pow, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero j hη.ne')]

end ProbeVertex

section Label

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- `J* T J` is the cluster mean of `T` on the constant labels. -/
theorem adjoint_clusterInjection_comp_toEuclideanCLM_comp_clusterInjection (X : Type*)
    [Fintype X] [DecidableEq X]
    (T : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) :
    adjoint (clusterInjection (n := n) (s := s) X) ∘L toEuclideanCLM (𝕜 := ℂ) T ∘L
        clusterInjection X =
      toEuclideanCLM (𝕜 := ℂ) (clusterMeanMatrix * T * clusterLiftMatrix) := by
  refine ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, adjoint_clusterInjection,
    clusterInjection]
  simp only [LinearMap.coe_toContinuousLinearMap', ofLp_toLpLin, toLin'_apply,
    ofLp_toEuclideanCLM, mulVec_mulVec]
  congr 1
  rw [clusterMeanMatrix]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, coe_mul_coe_inv_sqrt_card,
    Matrix.mul_assoc]

/-- **The labels of a signed direction** ([QED3], proof of `prop:response-fourth`): the cluster
mean of `T^σ_ν` on the constant labels is `(κ/2)(ρ - σγ_ν)`, `κ = lightCoeff w`, a fraction
`1/(2(n+1))` of the labels having `g e₀ = σ e_ν`. -/
theorem clusterMeanMatrix_mul_directedExternalHop_mul_clusterLiftMatrix (ν : Fin (n + 1))
    (σ : ℤˣ) :
    clusterMeanMatrix * directedExternalHop (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ 1 ν σ *
        clusterLiftMatrix =
      ((lightCoeff w / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 - ((σ : ℤ) : ℂ) • spinLift (γ ν)) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun ξ ↦ ?_)
  simp only [toLin'_apply, ← mulVec_mulVec, clusterLiftMatrix_mulVec, clusterMeanMatrix_mulVec]
  funext ⟨u, α⟩
  obtain rfl : u = () := rfl
  obtain ⟨F, hF⟩ : ∃ F : Fin (n + 1) → ℤˣ → ℂ, F = fun μ t ↦ if μ = ν ∧ t = σ then
      ((((w (Fin.last (n + 1)) / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 - ((σ : ℤ) : ℂ) • γ ν)) *ᵥ
        fun β ↦ ξ ((), β)) α else 0 := ⟨_, rfl⟩
  have hg : ∀ g : SignedPerm (Fin (n + 1)),
      (directedExternalHop (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ 1 ν σ *ᵥ clusterLift ξ)
          (((), g), α) = F (g.right 0) (g.left (g.right 0)) := by
    intro g
    rw [directedExternalHop_mulVec_apply, hF]
    dsimp only
    split_ifs <;> simp [bondPhase, clusterLift]
  rw [clusterMean, Fintype.sum_congr _ _ hg, sum_apply_right_zero_left F,
    Fintype.sum_eq_single ν fun μ hμ ↦ Fintype.sum_eq_zero _ fun t ↦ by simp [hF, hμ],
    Fintype.sum_eq_single σ fun t ht ↦ by simp [hF, ht], hF]
  dsimp only
  rw [ite_eq_left ⟨rfl, rfl⟩]
  simp only [smul_mulVec, sub_mulVec, one_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    nsmul_eq_mul, spinLift_mulVec]
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [lightCoeff, card_signedPerm_eq]
  push_cast
  field_simp
  ring

/-- **`J* T^σ_ν J = (κ/2)(ρ - σγ_ν)`** ([QED3], proof of `prop:response-fourth`),
`κ = lightCoeff w`; `…_standard` is the printed `(ρ ∓ γ_ν)/2`. -/
theorem adjoint_clusterInjection_comp_directedExternalHop_comp_clusterInjection (ν : Fin (n + 1))
    (σ : ℤˣ) :
    adjoint (clusterInjection (n := n) (s := s) Unit) ∘L toEuclideanCLM (𝕜 := ℂ)
        (directedExternalHop (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ 1 ν σ) ∘L
        clusterInjection Unit =
      toEuclideanCLM (𝕜 := ℂ)
        (((lightCoeff w / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 - ((σ : ℤ) : ℂ) • spinLift (γ ν))) := by
  rw [adjoint_clusterInjection_comp_toEuclideanCLM_comp_clusterInjection,
    clusterMeanMatrix_mul_directedExternalHop_mul_clusterLiftMatrix]

/-- **`J* V_0 J = iκ γ · a`** ([QED3], proof of `prop:response-fourth`): the label matrix
`V_0 = -i ∑_ν a_ν (T^+_ν - T^-_ν)` at a point `a` has cluster mean `iκ γ · a`, the light Dirac
symbol at mass `0`. -/
theorem adjoint_clusterInjection_comp_freeVertex_comp_clusterInjection (a : Fin (n + 1) → ℝ) :
    adjoint (clusterInjection (n := n) (s := s) Unit) ∘L
        toEuclideanCLM (𝕜 := ℂ) (-I • ∑ ν, (a ν : ℂ) •
          (directedExternalHop (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ 1 ν 1 -
            directedExternalHop (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ 1 ν (-1))) ∘L
        clusterInjection Unit =
      toEuclideanCLM (𝕜 := ℂ) (lightDiracSymbol γ (lightCoeff w) 0 a) := by
  rw [adjoint_clusterInjection_comp_toEuclideanCLM_comp_clusterInjection]
  congr 1
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sub,
    Matrix.sub_mul, clusterMeanMatrix_mul_directedExternalHop_mul_clusterLiftMatrix]
  rw [lightDiracSymbol, Complex.ofReal_zero, zero_smul, zero_add, Finset.smul_sum,
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  module

/-- At the standard weights `κ = 6/6 = 1`. -/
theorem lightCoeff_standard :
    lightCoeff (n := 2) (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) = 1 := by
  rw [lightCoeff]
  norm_num [Fin.last]

/-- **`J* T^±_ν J = (ρ ∓ γ_ν)/2`** ([QED3], proof of `prop:response-fourth`) at the standard
weights. -/
theorem adjoint_clusterInjection_comp_directedExternalHop_comp_clusterInjection_standard
    (γ : Fin (2 + 1) → Matrix s s ℂ) (ρ : ℝ) (ν : Fin (2 + 1)) (σ : ℤˣ) :
    adjoint (clusterInjection (n := 2) (s := s) Unit) ∘L toEuclideanCLM (𝕜 := ℂ)
        (directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ ![6, 6 * √2, 6 * √2, 6] ρ 1 ν
          σ) ∘L clusterInjection Unit =
      toEuclideanCLM (𝕜 := ℂ) ((2 : ℂ)⁻¹ • ((ρ : ℂ) • 1 - ((σ : ℤ) : ℂ) • spinLift (γ ν))) := by
  rw [adjoint_clusterInjection_comp_directedExternalHop_comp_clusterInjection, lightCoeff_standard]
  norm_num

/-- **`J* V_0 J = iγ · a`** ([QED3], proof of `prop:response-fourth`) at the standard weights, at
a point `a`. -/
theorem adjoint_clusterInjection_comp_freeVertex_comp_clusterInjection_standard
    (γ : Fin (2 + 1) → Matrix s s ℂ) (ρ : ℝ) (a : Fin (2 + 1) → ℝ) :
    adjoint (clusterInjection (n := 2) (s := s) Unit) ∘L
        toEuclideanCLM (𝕜 := ℂ) (-I • ∑ ν, (a ν : ℂ) •
          (directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ ![6, 6 * √2, 6 * √2, 6] ρ 1 ν
              1 -
            directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ ![6, 6 * √2, 6 * √2, 6] ρ 1 ν
              (-1))) ∘L
        clusterInjection Unit =
      toEuclideanCLM (𝕜 := ℂ) (I • ∑ μ, (a μ : ℂ) • spinLift (γ μ)) := by
  rw [adjoint_clusterInjection_comp_freeVertex_comp_clusterInjection, lightDiracSymbol,
    lightCoeff_standard, Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, one_smul]

end Label

section Fourier

open MeasureTheory.Lp SchwartzMap

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (2 + 1) → Matrix s s ℂ)
  (w : Fin (2 + 2) → ℝ) (ρ : ℝ)

/-- The conjugated label matrices: `J* (T^-_ν - T^+_ν) J = κ γ_ν`. -/
theorem adjoint_clusterInjection_comp_directedExternalHop_sub_comp_clusterInjection
    (ν : Fin (2 + 1)) :
    adjoint (clusterInjection (n := 2) (s := s) Unit) ∘L toEuclideanCLM (𝕜 := ℂ)
        (directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν (-1) -
          directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν 1) ∘L
        clusterInjection Unit =
      ((lightCoeff w : ℝ) : ℂ) • toEuclideanCLM (𝕜 := ℂ) (spinLift (γ ν)) := by
  rw [map_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    adjoint_clusterInjection_comp_directedExternalHop_comp_clusterInjection,
    adjoint_clusterInjection_comp_directedExternalHop_comp_clusterInjection, ← map_sub,
    ← map_smul]
  congr 1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  module

/-- **The boxed `J* V_0 J = iκγ·a` on `ℋ_R`** (host form of [QED3], proof of
`prop:response-fourth`, `QED3/QED3.tex` 31a47c5 L16031–16033, for a Schwartz potential `a` seen
on the box `c + [0, R)³`): on the common Fourier space, the torus vertex in the box of the label
field `V_0 = -i ∑_ν a_ν (T^+_ν - T^-_ν)`, conjugated by the constant-label injection `J` on every
momentum, is the torus vertex of `iκγ·a` in the same box, `κ = lightCoeff w`. The box sees `a`
on the box only: this is the source's `J* V_0 J = iγ·a^R` (at `κ = 1`) only when `a` vanishes off
the box, where `a` and the periodization `a^R` agree; the identification for every probe position
is `AffineSignedPerm.tendsto_quarticChamberResponse_sampledProbe`. -/
theorem diagonal_adjoint_clusterInjection_comp_diracTorusVertex_comp_diagonal {R : ℝ}
    (hR : 0 < R) (c : Fin 3 → ℝ) (a : Fin 3 → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) {C C' : ℝ}
    (hC : ∀ _ : Fin 3 → ℤ, ‖adjoint (clusterInjection (n := 2) (s := s) Unit)‖ ≤ C)
    (hC' : ∀ _ : Fin 3 → ℤ, ‖clusterInjection (n := 2) (s := s) Unit‖ ≤ C') :
    lp.diagonal (fun _ ↦ adjoint (clusterInjection (n := 2) (s := s) Unit)) hC ∘L
        diracTorusVertex hR c (vertexField (fun ν ↦ toEuclideanCLM (𝕜 := ℂ)
          (directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν (-1) -
            directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν 1))
          a).toBoundedContinuousFunction ∘L
        lp.diagonal (fun _ ↦ clusterInjection (n := 2) (s := s) Unit) hC' =
      diracTorusVertex hR c (vertexField (fun ν ↦ ((lightCoeff w : ℝ) : ℂ) •
        toEuclideanCLM (𝕜 := ℂ) (spinLift (γ ν))) a).toBoundedContinuousFunction := by
  refine diagonal_comp_diracTorusVertex_comp_diagonal hR c _ _ _ (fun x ↦ ?_) hC hC'
  have hγ : (fun ν ↦ ((lightCoeff w : ℝ) : ℂ) • toEuclideanCLM (𝕜 := ℂ) (spinLift (γ ν))) =
      fun ν ↦ adjoint (clusterInjection (n := 2) (s := s) Unit) ∘L toEuclideanCLM (𝕜 := ℂ)
        (directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν (-1) -
          directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ w ρ 1 ν 1) ∘L
        clusterInjection Unit :=
    funext fun ν ↦
      (adjoint_clusterInjection_comp_directedExternalHop_sub_comp_clusterInjection γ w ρ ν).symm
  rw [toBoundedContinuousFunction_apply, toBoundedContinuousFunction_apply, hγ, vertexField_conj]

/-- **The boxed `J* V_0 J = iγ·a` on `ℋ_R`** at the standard weights ([QED3], proof of
`prop:response-fourth`, L16027–16033, for a potential seen on the box `c + [0, R)³`): the
conjugated torus vertex of the label field of `a` is the torus vertex of `iγ·a` in the same box.
For `a` vanishing off the box this is `iγ·a^R`, the vertex of `b_R(f)`; the identification for
every probe position is `AffineSignedPerm.tendsto_quarticChamberResponse_sampledProbe`. -/
theorem diagonal_adjoint_clusterInjection_comp_diracTorusVertex_comp_diagonal_standard {R : ℝ}
    (hR : 0 < R) (c : Fin 3 → ℝ) (a : Fin 3 → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) {C C' : ℝ}
    (hC : ∀ _ : Fin 3 → ℤ, ‖adjoint (clusterInjection (n := 2) (s := s) Unit)‖ ≤ C)
    (hC' : ∀ _ : Fin 3 → ℤ, ‖clusterInjection (n := 2) (s := s) Unit‖ ≤ C') :
    lp.diagonal (fun _ ↦ adjoint (clusterInjection (n := 2) (s := s) Unit)) hC ∘L
        diracTorusVertex hR c (vertexField (fun ν ↦ toEuclideanCLM (𝕜 := ℂ)
          (directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ ![6, 6 * √2, 6 * √2, 6] ρ 1 ν
              (-1) -
            directedExternalHop (0 : (Fin (2 + 1) → ℤ) →+ Unit) γ ![6, 6 * √2, 6 * √2, 6] ρ 1 ν
              1))
          a).toBoundedContinuousFunction ∘L
        lp.diagonal (fun _ ↦ clusterInjection (n := 2) (s := s) Unit) hC' =
      diracTorusVertex hR c (vertexField (fun ν ↦ toEuclideanCLM (𝕜 := ℂ) (spinLift (γ ν)))
        a).toBoundedContinuousFunction := by
  rw [diagonal_adjoint_clusterInjection_comp_diracTorusVertex_comp_diagonal, lightCoeff_standard,
    Complex.ofReal_one]
  simp only [one_smul]

end Fourier

section Shift

open Filter
open scoped Topology

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ)

omit [Fintype s] in
/-- The directed hop is the external hop with the bond phase times the block
`1_{g e₀ = σ e_ν} (w_{n+1}/2)(ρ - σγ_ν)`, which depends only on the linear part. -/
theorem directedExternalHop_eq_hoppingMatrix {X : Type*} [AddCommGroup X] [DecidableEq X]
    (p : (Fin (n + 1) → ℤ) →+ X) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (ν : Fin (n + 1))
    (σ : ℤˣ) :
    directedExternalHop p γ w ρ τ ν σ =
      hoppingMatrix (chamberNeighbor p · (Fin.last (n + 1))) fun x ↦
        (bondPhase p τ x (Fin.last (n + 1)) : ℂ) •
          if x.2.right 0 = ν ∧ x.2.left (x.2.right 0) = σ then
            bondHopping γ w ρ x.2 (Fin.last (n + 1))
          else 0 := by
  rw [directedExternalHop]
  refine congrArg (hoppingMatrix _) (funext fun x ↦ ?_)
  split_ifs <;> simp

omit [Fintype s] in
/-- **A directed hop on the one-site quotient** in the constant link field `e^{iφ}`:
`T^σ_ν U^σ_ν = e^{iσφ_ν} T^σ_ν`, `T^σ_ν` the label matrix (background `1`). -/
theorem directedExternalHop_constantLink (φ : Fin (n + 1) → ℝ) (ν : Fin (n + 1)) (σ : ℤˣ) :
    directedExternalHop (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ (constantLink φ) ν σ =
      Complex.exp ((((σ : ℤ) : ℝ) * φ ν : ℝ) * I) •
        directedExternalHop (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ 1 ν σ := by
  rw [directedExternalHop, directedExternalHop, smul_hoppingMatrix]
  refine congrArg (hoppingMatrix _) (funext fun x ↦ ?_)
  split_ifs with h
  · obtain ⟨hν, hσ⟩ := h
    have h1 : (bondPhase (0 : (Fin (n + 1) → ℤ) →+ Unit) 1 x (Fin.last (n + 1)) : ℂ) = 1 := by
      simp [bondPhase]
    rw [coe_bondPhase_constantLink, hσ, hν, h1, one_smul]
  · rw [smul_zero]

/-- **The Bloch coefficients of a directed hop**: in the constant link field `e^{iφ}`, the
fibre `P` of `T^σ_ν U^σ_ν` is the directed hop of the momentum `φ + 2πP/M`. -/
theorem blochCoeff_directedExternalHop_mulVec {M : ℕ} [NeZero M]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod M)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (φ : Fin (n + 1) → ℝ) (ν : Fin (n + 1)) (σ : ℤˣ) (P : Fin (n + 1) → ZMod M)
    (f : ((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s → ℂ) :
    blochCoeff P (directedExternalHop p γ w ρ (constantLink φ) ν σ *ᵥ f) =
      directedExternalHop (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ
        (constantLink (blochMomentum φ P)) ν σ *ᵥ blochCoeff P f := by
  rw [directedExternalHop_eq_hoppingMatrix, directedExternalHop_eq_hoppingMatrix]
  exact blochCoeff_hoppingMatrix_mulVec hp φ (fun g ↦ if g.right 0 = ν ∧ g.left (g.right 0) = σ
    then bondHopping γ w ρ g (Fin.last (n + 1)) else 0) _ P f

/-- **The fine Bloch decomposition of a directed hop**: the normalized Bloch matrix conjugates
`T^σ_ν U^σ_ν` in the constant link field `e^{iφ}` to the block diagonal of its fibres at the
fine momenta `φ + 2πP/N`. -/
theorem cellBlochMatrix_mul_directedExternalHop {N : ℕ} [NeZero N]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (φ : Fin (n + 1) → ℝ) (ν : Fin (n + 1)) (σ : ℤˣ) :
    cellBlochMatrix (n := n) (s := s) N * directedExternalHop p γ w ρ (constantLink φ) ν σ =
      blockDiagonal (fun P ↦ directedExternalHop (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ
        (constantLink (blochMomentum φ P)) ν σ) * cellBlochMatrix N := by
  refine (toLin' : Matrix _ _ ℂ ≃ₗ[ℂ] _).injective (LinearMap.ext fun f ↦ ?_)
  simp only [toLin'_apply, ← mulVec_mulVec]
  funext ⟨a, P⟩
  rw [cellBlochMatrix_mulVec, blochCoeff_directedExternalHop_mulVec γ w ρ hp,
    blockDiagonal_mulVec_apply]
  simp only [mulVec, dotProduct]
  rw [mul_sum]
  refine sum_congr rfl fun a' _ ↦ ?_
  have h := cellBlochMatrix_mulVec (n := n) (s := s) (N := N) f a' P
  simp only [mulVec, dotProduct] at h
  rw [h]
  ring

/-- **The directed hops in the common Fourier space** ([QED3], proof of `prop:response-fourth`,
L16023: "the shifts have multipliers `e^{±iηP_ν}P_η`"): in the antiperiodic background
(constant link `e^{iπ/N}`), at spacing `η = R/N`,
`ι T^σ_ν U^σ_ν ι* = diag_k (1_{𝓑_η}(P_k) e^{iσηP_{k,ν}}) T^σ_ν`, `P_k = (2π/R)(k + ½)`, with
the label matrix `T^σ_ν` on every momentum. -/
theorem fourierEmbedding_comp_directedExternalHop_comp_adjoint {N : ℕ} [NeZero N]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {R : ℝ} (hR : 0 < R) (ν : Fin (n + 1)) (σ : ℤˣ) {C : ℝ}
    (hC : ∀ k : Fin (n + 1) → ℤ,
      ‖(if ∀ μ, -Real.pi < R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ∧
          R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ≤ Real.pi then
        Complex.exp ((((σ : ℤ) : ℝ) *
          (R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k ν) : ℝ) * I) else 0) •
        toEuclideanCLM (𝕜 := ℂ)
          (directedExternalHop (s := s) (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ 1 ν σ)‖ ≤ C) :
    fourierEmbedding N ∘L toEuclideanCLM (𝕜 := ℂ)
        (directedExternalHop p γ w ρ (constantLink fun _ ↦ Real.pi / N) ν σ) ∘L
        adjoint (fourierEmbedding N) =
      lp.diagonal (fun k ↦
        (if ∀ μ, -Real.pi < R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ∧
            R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ ≤ Real.pi then
          Complex.exp ((((σ : ℤ) : ℝ) *
            (R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R) k ν) : ℝ) * I) else 0) •
          toEuclideanCLM (𝕜 := ℂ)
            (directedExternalHop (s := s) (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ 1 ν σ)) hC := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hfib : ∀ P : Fin (n + 1) → ZMod N,
      directedExternalHop (s := s) (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ
          (constantLink (blochMomentum (fun _ ↦ Real.pi / N) P)) ν σ =
        Complex.exp ((((σ : ℤ) : ℝ) * (R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R)
          (fun μ ↦ antiperiodicRep N (P μ)) ν) : ℝ) * I) •
          directedExternalHop (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ 1 ν σ := fun P ↦ by
    have e : R / N * EuclideanSpace.shiftedLatticePoint (Real.pi / R)
        (fun μ ↦ antiperiodicRep N (P μ)) ν = antiperiodicMomentum N P ν := by
      simp only [antiperiodicMomentum, EuclideanSpace.shiftedLatticePoint, PiLp.toLp_apply]
      field_simp
    rw [constantLink_blochMomentum_antiperiodic, directedExternalHop_constantLink, e]
  have hVV : cellBlochMatrix (n := n) (s := s) N * (cellBlochMatrix (n := n) (s := s) N)ᴴ = 1 := by
    refine (mul_eq_one_comm_of_card_eq (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Unit × SignedPerm (Fin (n + 1))) × s) × (Fin (n + 1) → ZMod N)) ℂ ?_).1
      conjTranspose_cellBlochMatrix_mul_self
    simp only [Fintype.card_prod, Fintype.card_unit]
    ring
  have hM : cellBlochMatrix (n := n) (s := s) N *
        directedExternalHop p γ w ρ (constantLink fun _ ↦ Real.pi / N) ν σ *
        (cellBlochMatrix (n := n) (s := s) N)ᴴ =
      blockDiagonal fun P ↦ directedExternalHop (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ
        (constantLink (blochMomentum (fun _ ↦ Real.pi / N) P)) ν σ := by
    rw [cellBlochMatrix_mul_directedExternalHop γ w ρ hp, Matrix.mul_assoc, hVV, Matrix.mul_one]
  refine ContinuousLinearMap.ext fun a ↦ lp.ext (funext fun k ↦ ?_)
  rw [lp.diagonal_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  by_cases hk : ∃ P : Fin (n + 1) → ZMod N, (fun μ ↦ antiperiodicRep N (P μ)) = k
  · obtain ⟨P, rfl⟩ := hk
    rw [fourierEmbedding_apply_antiperiodicRep,
      ite_eq_left ((forall_neg_pi_lt_and_le_pi_iff_exists hR.ne' _).2 ⟨P, rfl⟩), ← map_smul,
      ← hfib P]
    refine WithLp.ofLp_injective 2 (funext fun o ↦ ?_)
    rw [WithLp.ofLp_toLp, ofLp_toEuclideanCLM, ofLp_toEuclideanCLM,
      ofLp_adjoint_fourierEmbedding_apply, mulVec_mulVec, mulVec_mulVec, hM,
      blockDiagonal_mulVec_apply]
  · rw [fourierEmbedding_apply_eq_zero _ fun P h ↦ hk ⟨P, h⟩,
      ite_eq_right fun h ↦ hk ((forall_neg_pi_lt_and_le_pi_iff_exists hR.ne' _).1 h)]
    exact ((congrArg (fun L : EuclideanSpace ℂ ((Unit × SignedPerm (Fin (n + 1))) × s) →L[ℂ]
      EuclideanSpace ℂ ((Unit × SignedPerm (Fin (n + 1))) × s) ↦ L (a k))
        (zero_smul ℂ _)).trans (_root_.zero_apply _)).symm

/-- The fibre multipliers `1_{𝓑_η} e^{iθ}` have modulus at most `1`. -/
theorem norm_ite_exp_smul_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (q : Prop) [Decidable q] (θ : ℝ) (L : E →L[ℂ] F) :
    ‖(if q then Complex.exp ((θ : ℂ) * I) else 0) • L‖ ≤ ‖L‖ := by
  rw [norm_smul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  split_ifs
  · exact (Complex.norm_exp_ofReal_mul_I θ).le
  · rw [_root_.norm_zero]
    exact zero_le_one

/-- The multipliers of the shifts tend to `1` on every momentum: along `N → ∞`, eventually
`P_k ∈ 𝓑_{1/N}` and `e^{iσP_{k,ν}/N} → 1`. -/
theorem tendsto_ite_exp_shiftedLatticePoint (k : Fin (n + 1) → ℤ) (ν : Fin (n + 1))
    (σ : ℤˣ) :
    Tendsto (fun N : ℕ+ ↦
      if ∀ μ, -Real.pi < 1 / ((N : ℕ) : ℝ) *
            EuclideanSpace.shiftedLatticePoint (Real.pi / 1) k μ ∧
          1 / ((N : ℕ) : ℝ) * EuclideanSpace.shiftedLatticePoint (Real.pi / 1) k μ ≤ Real.pi then
        Complex.exp ((((σ : ℤ) : ℝ) * (1 / ((N : ℕ) : ℝ) *
          EuclideanSpace.shiftedLatticePoint (Real.pi / 1) k ν) : ℝ) * I) else 0)
      atTop (𝓝 1) := by
  have hθ : ∀ μ, Tendsto (fun N : ℕ+ ↦ 1 / ((N : ℕ) : ℝ) *
      EuclideanSpace.shiftedLatticePoint (Real.pi / 1) k μ) atTop (𝓝 0) := fun μ ↦ by
    have h := ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      tendsto_PNat_val_atTop_atTop).mul_const
        (EuclideanSpace.shiftedLatticePoint (Real.pi / 1) k μ)
    rw [zero_mul] at h
    exact h
  have hev : ∀ᶠ N : ℕ+ in atTop, ∀ μ, -Real.pi < 1 / ((N : ℕ) : ℝ) *
        EuclideanSpace.shiftedLatticePoint (Real.pi / 1) k μ ∧
      1 / ((N : ℕ) : ℝ) * EuclideanSpace.shiftedLatticePoint (Real.pi / 1) k μ ≤ Real.pi :=
    eventually_all.2 fun μ ↦ ((hθ μ).eventually
      (Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos)).mono fun _ h ↦ ⟨h.1, h.2.le⟩
  have hexp := (Complex.continuous_exp.tendsto _).comp
    (((Complex.continuous_ofReal.tendsto _).comp ((hθ ν).const_mul ((σ : ℤ) : ℝ))).mul_const I)
  rw [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hexp
  exact hexp.congr' (hev.mono fun N h ↦ (ite_eq_left h).symm)

/-- **The shifts converge strongly** ([QED3], proof of `prop:response-fourth`, L16023–16025:
"the shifts have multipliers `e^{±iηP_ν}P_η` and converge strongly with their adjoints to the
identity. Bounded products preserve both convergences"): along `N → ∞` (`η = R/N`), in the
antiperiodic background, `ι T^σ_ν U^σ_ν ι* → T^σ_ν` strongly on `ℋ_R`, the label matrix acting on
every momentum. -/
theorem tendsto_fourierEmbedding_comp_directedExternalHop_comp_adjoint_apply
    {p : ∀ N : ℕ+, (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (N : ℕ))}
    (hp : ∀ N μ, p N (Pi.single μ 1) = Pi.single μ 1) (ν : Fin (n + 1)) (σ : ℤˣ)
    (a : lp (fun _ : Fin (n + 1) → ℤ ↦ EuclideanSpace ℂ ((Unit × SignedPerm (Fin (n + 1))) × s))
      2) :
    Tendsto (fun N : ℕ+ ↦ (fourierEmbedding (n := n) (s := s) (N : ℕ) ∘L
        toEuclideanCLM (𝕜 := ℂ) (directedExternalHop (p N) γ w ρ
          (constantLink fun _ ↦ Real.pi / (N : ℕ)) ν σ) ∘L adjoint (fourierEmbedding (N : ℕ))) a)
      atTop (𝓝 (lp.diagonal (fun _ ↦ toEuclideanCLM (𝕜 := ℂ)
        (directedExternalHop (s := s) (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ 1 ν σ))
        (fun _ ↦ le_rfl) a)) := by
  refine Tendsto.congr (fun N ↦ congrArg (· a)
    (fourierEmbedding_comp_directedExternalHop_comp_adjoint γ w ρ (hp N) one_pos ν σ
      fun _ ↦ norm_ite_exp_smul_le _ _ _).symm) ?_
  refine lp.tendsto_diagonal_apply _ (fun _ ↦ le_rfl) (fun k v ↦ ?_) a
  have h := (tendsto_ite_exp_shiftedLatticePoint k ν σ).smul_const
    (toEuclideanCLM (𝕜 := ℂ)
      (directedExternalHop (s := s) (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ 1 ν σ) v)
  rw [one_smul] at h
  exact h

/-- **The shifts converge adjoint-strongly** ([QED3], proof of `prop:response-fourth`,
L16023–16025): along `N → ∞`, in the antiperiodic background,
`(ι T^σ_ν U^σ_ν ι*)* → (T^σ_ν)*` strongly on `ℋ_R`. -/
theorem tendsto_adjoint_fourierEmbedding_comp_directedExternalHop_comp_adjoint_apply
    {p : ∀ N : ℕ+, (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (N : ℕ))}
    (hp : ∀ N μ, p N (Pi.single μ 1) = Pi.single μ 1) (ν : Fin (n + 1)) (σ : ℤˣ)
    (a : lp (fun _ : Fin (n + 1) → ℤ ↦ EuclideanSpace ℂ ((Unit × SignedPerm (Fin (n + 1))) × s))
      2) :
    Tendsto (fun N : ℕ+ ↦ adjoint (fourierEmbedding (n := n) (s := s) (N : ℕ) ∘L
        toEuclideanCLM (𝕜 := ℂ) (directedExternalHop (p N) γ w ρ
          (constantLink fun _ ↦ Real.pi / (N : ℕ)) ν σ) ∘L adjoint (fourierEmbedding (N : ℕ))) a)
      atTop (𝓝 (adjoint (lp.diagonal (fun _ ↦ toEuclideanCLM (𝕜 := ℂ)
        (directedExternalHop (s := s) (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ 1 ν σ))
        (fun _ ↦ le_rfl)) a)) := by
  refine Tendsto.congr (fun N ↦ congrArg (fun L ↦ adjoint L a)
    (fourierEmbedding_comp_directedExternalHop_comp_adjoint γ w ρ (hp N) one_pos ν σ
      fun _ ↦ norm_ite_exp_smul_le _ _ _).symm) ?_
  refine lp.tendsto_adjoint_diagonal_apply _ (fun _ ↦ le_rfl) (fun k v ↦ ?_) a
  have h := ((Complex.continuous_conj.tendsto 1).comp
    (tendsto_ite_exp_shiftedLatticePoint k ν σ)).smul_const
      (adjoint (toEuclideanCLM (𝕜 := ℂ)
        (directedExternalHop (s := s) (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ 1 ν σ)) v)
  rw [map_one, one_smul] at h
  refine h.congr fun N ↦ ?_
  rw [map_smulₛₗ]
  rfl

end Shift

end AffineSignedPerm
