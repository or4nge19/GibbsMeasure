/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.GaussianLogarithm
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.TorusFreeLogarithm

/-!
# The connected logarithm of the fluctuation integral

[NL1, prop:rgnl-cluster-logarithm] (Proposition 6.1): for even local terms `V(X)` in the old and
fluctuation generators, continuous on the photon box, with fluctuation indices and photon
coordinates only in `X`, put

* `K(Y) = ∑_{{Xᵢ} distinct, ⋃ Xᵢ = Y} ∏ᵢ (exp V(Xᵢ) - 1)` (eq:rgnl-Mayer-activity): the Mayer
  activity `SimpleGraph.mayerActivity`. It keeps only the families that are connected through
  contact, so it is `K(Y)` on connected `Y` (`SimpleGraph.mayerActivity_eq_sum_biUnion_eq`) and
  vanishes on the other `Y`, where the paper's `K(Y)` factorizes. `H` is read only on polymers.
* `H(Y) = ∫ dμ_I(W) dμ̂(ζ) K(Y)` (eq:rgnl-integrated-activity), with the field Gaussian integral
  `ExteriorAlgebra.WeightedEven.fieldGaussianIntegral`: the Gaussian Berezin integral of the
  fluctuation generators and the integral over the product of the compact probability laws `μ l`.
  The paper's laws are the normalized box laws `ProbabilityTheory.boxGaussian`.
* `E^#(Y) = ∑ₙ (n!)⁻¹ ∑_{⋃ Yᵢ = Y} uᵀ(Y₁, …, Yₙ) ∏ᵢ H(Yᵢ)` (eq:rgnl-log-activity): the local cluster
  sum `SimpleGraph.localClusterSum` of the gas of `H` on the overlap graph of the wall-connected
  sets of cubes of the torus `(ℤ/n)³`.

The torus has `n` cubes per side, the paper's `ℓ / M`: the cubes are the paper's `M`-cubes, in
units of `M`.

`fluctuationLogarithm` is the generic `E^#`, for any local terms `V`, weights and laws `μ`.
NLM1's `E_k^#(m, 𝓔)` (§7) is its value at:
* `V = F`, the localized fluctuation activity of eq:rgnl-finite-activity;
* the weight `h/4` and `μ` the box laws.

`AbelianGauge.finiteActivity` is the generic `F = Loc (G_{≤3}^W + G₄ + G₅)`. `F` is not yet
instantiated with the complex primitives in `G₁`–`G₃` and with the box variables.

`fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm` gives eq:rgnl-log-identity,
eq:rgnl-log-bound and the last assertion of Proposition 6.1 under the three smallness conditions
of its proof (Proposition 6.1 at the small-charge choice is
`fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_of_smallCharge`,
`Renormalization/ScaledCorrection`), at the polymer constants
`c_X = 54`, `κ₀ = 54 log 72`, `K₀ = e^{κ₀}/36` of RNM1 Appendix B. The size `d(X)` is the net
length `d_M` of the paper (`EuclideanSpace.torusFreeTreeLength`, nets meeting the cubes,
anywhere). The conclusions are:
* `∫ dμ_I dμ̂ exp ∑_X V(X) = exp ∑_Y E^#(Y)`;
* every series of norms defining `E^#(Y)` converges;
* on every polymer `Y`, `‖E^#(Y)‖ ≤ 14 c_X² K₀² e^{3κ} H_cl e^{-(κ - 5κ₀ - 4) d(Y)}`, and the
  terms of order `> N` sum in norm to at most `2^{-N}` times that bound.

On polymers the size is finite (`EuclideanSpace.torusFreeTreeLength_ne_top`).
`SimpleGraph.exists_pos_smallness` gives the hypotheses on `κ` and `H_cl` a witness for every
`κ ≥ 7κ₀ + 7`, as in NLM1.

The proof is `SimpleGraph.map_exp_sum_eq_exp_sum_localClusterSum_torusFree`, applied to the field
Gaussian integral. That integral is norm nonincreasing (`norm_fieldGaussianIntegral_le`), has the
closed monotone local subalgebras `fieldLocal`, and factorizes over non-touching block sets
(`fieldGaussianIntegral_prod`).

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §6, Proposition 6.1
  `prop:rgnl-cluster-logarithm`; §7, the definition of `E_k^#(m, 𝓔)`.
* [RN1] *Relevant extraction and normalized contraction* (`RNM1.tex`), App. B: `d_M`, `c_X`, `κ₀`,
  `K₀`.
-/
@[expose] public section

noncomputable section

open Finset MeasureTheory SimpleGraph ExteriorAlgebra ExteriorAlgebra.WeightedEven EuclideanSpace

namespace AbelianGauge

variable {κ N J L T : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N]
  [Fintype J] [LinearOrder J] (b₂ : Module.Basis J ℂ N) (w : J → ℝ) (wW : ℝ)
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ J))]
  {Ω : L → Type*} [∀ l, TopologicalSpace (Ω l)] (ν : κ → ℂˣ) [Fact (∀ j, 0 < w j)] [Fintype L]
  [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)] {n : ℕ} [NeZero n] [Fintype T]

/-- **The connected logarithm of the fluctuation integral** `E^#(X)` ([NL1, eq:rgnl-log-activity]):
the local cluster sum, over the gas of wall-connected sets of cubes of the torus `(ℤ/n)³` (polymers
`Λ`), of the fluctuation integrals `H(Y) = ∫ dμ_I dμ̂ K(Y)` of the Mayer activities `K(Y)` of
`exp V(t) - 1`, for local terms `V t` supported on the cube sets `sup t`. -/
def fluctuationLogarithm (sup : T → Finset (Fin 3 → ZMod n))
    (V : T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (Λ : Finset (Finset (Fin 3 → ZMod n))) (X : Finset (Fin 3 → ZMod n)) : WeightedEven b₂ w :=
  localClusterSum (cubeWallGraph (Fin 3) (ZMod n)).overlapGraph id
    (fun Y ↦ fieldGaussianIntegral b₂ w wW ν μ
      (mayerActivity (cubeWallGraph (Fin 3) (ZMod n)) sup
        (fun t ↦ NormedSpace.exp (V t) - 1) Y)) Λ X

/-- **The logarithm identity, bound and tail** (reduction of [NL1, prop:rgnl-cluster-logarithm],
eq:rgnl-log-identity, eq:rgnl-log-bound and the last assertion, to the three conditions
eq:rgnl-cluster-smallness, at the polymer constants `c_X = 54`, `κ₀ = 54 log 72`,
`K₀ = e^{κ₀}/36` and the net length `d = d_M` of [RN1, App. B]; Proposition 6.1 at its own
hypotheses, `H_cl = 36 c_X² K₀² e^{1/4-5ε}` and `c_S e^{1/4-5ε} ≤ 1`, is
`fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_of_smallCharge`).
The hypotheses:
* the local terms `V t ∈ fieldLocal (sup t)` have wall-connected supports;
* `‖V t‖ ≤ H_cl e^{-(κ - 2κ₀ - 2) d(sup t)}`;
* `κ - 5κ₀ - 4 ≥ 0`, together with the smallness conditions.

Then `∫ dμ_I dμ̂ exp ∑_t V t = exp ∑_Y E^#(Y)`, and the series defining every `E^#(Y)` converges
absolutely. Every polymer `Y` has `‖E^#(Y)‖ ≤ 14 c_X² K₀² e^{3κ} H_cl e^{-(κ - 5κ₀ - 4) d(Y)}`, and
the terms of order `> N` of `E^#(Y)` sum in norm to at most `2^{-N}` times that bound. -/
theorem fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm (hwW : 0 ≤ wW)
    (hν : ∀ t, ‖(((ν t)⁻¹ : ℂˣ) : ℂ)‖ ≤ wW ^ 2) (blk : κ → Fin 3 → ZMod n)
    (lblk : L → Fin 3 → ZMod n) {sup : T → Finset (Fin 3 → ZMod n)}
    (hsupc : ∀ t, ((cubeWallGraph (Fin 3) (ZMod n)).induce
      (sup t : Set (Fin 3 → ZMod n))).Connected) (hsupi : Function.Injective sup)
    {V : T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))}
    (hV : ∀ t, V t ∈ fieldLocal b₂ w wW blk lblk (sup t)) {κ' κ₀ K₀ c_X H_cl : ℝ}
    (hcX : c_X = 54) (hκ₀ : κ₀ = 54 * Real.log 72) (hK₀ : K₀ = Real.exp κ₀ / 36)
    (hH : 0 ≤ H_cl)
    (hVb : ∀ t, ‖V t‖ ≤
      H_cl * Real.exp (-(κ' - 2 * κ₀ - 2) * (torusFreeTreeLength n (sup t)).toReal))
    (ha₃ : 0 ≤ κ' - 5 * κ₀ - 4) (hsmall₁ : H_cl ≤ 1)
    (hsmall₂ : 4 * H_cl * K₀ * c_X * Real.exp (3 * (κ' - 3 * κ₀ - 2)) ≤ 1)
    (hsmall₃ : 28 * (7 * c_X * K₀ * Real.exp (3 * (κ' - 3 * κ₀ - 2)) * H_cl) * Real.exp κ₀ *
      K₀ * Real.exp (3 * (κ' - 5 * κ₀ - 3)) ≤ 1 / 2) {Λ : Finset (Finset (Fin 3 → ZMod n))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod n)).induce
      (Y : Set (Fin 3 → ZMod n))).Connected) :
    fieldGaussianIntegral b₂ w wW ν μ (NormedSpace.exp (∑ t, V t)) =
        NormedSpace.exp (∑ X ∈ (Λ.biUnion id).powerset,
          fluctuationLogarithm b₂ w wW ν μ sup V Λ X) ∧
      (∀ X, Summable fun k ↦ ‖localClusterTerm (cubeWallGraph (Fin 3) (ZMod n)).overlapGraph id
        (fun Y ↦ fieldGaussianIntegral b₂ w wW ν μ (mayerActivity (cubeWallGraph (Fin 3) (ZMod n))
          sup (fun t ↦ NormedSpace.exp (V t) - 1) Y)) Λ X k‖) ∧
      ∀ X : Finset (Fin 3 → ZMod n),
        ((cubeWallGraph (Fin 3) (ZMod n)).induce (X : Set (Fin 3 → ZMod n))).Connected →
        ‖fluctuationLogarithm b₂ w wW ν μ sup V Λ X‖ ≤
            14 * c_X ^ 2 * K₀ ^ 2 * Real.exp (3 * κ') * H_cl *
              Real.exp (-(κ' - 5 * κ₀ - 4) * (torusFreeTreeLength n X).toReal) ∧
          ∀ N : ℕ, ∑' k, ‖localClusterTerm (cubeWallGraph (Fin 3) (ZMod n)).overlapGraph id
            (fun Y ↦ fieldGaussianIntegral b₂ w wW ν μ
              (mayerActivity (cubeWallGraph (Fin 3) (ZMod n)) sup
                (fun t ↦ NormedSpace.exp (V t) - 1) Y)) Λ X (k + (N + 1))‖ ≤
            (2 : ℝ)⁻¹ ^ N * (14 * c_X ^ 2 * K₀ ^ 2 * Real.exp (3 * κ') * H_cl *
              Real.exp (-(κ' - 5 * κ₀ - 4) * (torusFreeTreeLength n X).toReal)) := by
  classical
  have : ∀ l, Nonempty (Ω l) := fun l ↦ nonempty_of_isProbabilityMeasure (μ l)
  exact map_exp_sum_eq_exp_sum_localClusterSum_torusFree
    (fieldGaussianIntegral b₂ w wW ν μ).toAddMonoidHom
    (norm_fieldGaussianIntegral_le b₂ w wW ν μ hwW hν) (fieldLocal_mono b₂ w wW blk lblk)
    (isClosed_fieldLocal b₂ w wW blk lblk)
    (fun Γ hΓ g hg ↦ fieldGaussianIntegral_prod b₂ w wW ν μ blk lblk Γ
      (disjoint_of_isIndepSet_overlapGraph _ hΓ) g hg)
    hsupc hsupi hV hcX hκ₀ hK₀ hH hVb ha₃ hsmall₁ hsmall₂ hsmall₃ hΛ

end AbelianGauge
