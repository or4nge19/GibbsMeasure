/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Logarithm
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianFieldIntegral

/-!
# The cluster logarithm of a Gaussian Berezin integral

The fermion fluctuation integral of NLM1 §6.1 is the weighted Gaussian partial integral
`ℐ = ExteriorAlgebra.WeightedEven.gaussianIntegral b₂ w w_W ν` between the even Grassmann Banach
algebras: the integration modes `κ` are attached to blocks by `blk : κ → B`, and an element is
local to a block set `Y` when it lies in `WeightedEven.localEven b₂ w w_W blk Y`. It meets every
hypothesis on `ℐ` of `SimpleGraph.map_exp_sum_eq_exp_sum_localClusterSum`:

* norm nonincreasing for `‖νₜ⁻¹‖ ≤ w_W²` (`WeightedEven.norm_gaussianIntegral_le`);
* the local subalgebras are closed and monotone (`WeightedEven.isClosed_localEven`,
  `WeightedEven.localEven_mono`);
* `SimpleGraph.gaussianIntegral_prod_of_isIndepSet`: it factorizes over independent families of the
  overlap graph, whose block sets are pairwise disjoint.

`SimpleGraph.map_exp_sum_eq_exp_sum_localClusterSum_gaussianIntegral` is the logarithm of the
Gaussian Berezin integral of `exp ∑ₜ V t`. With the photon integral `dμ̂` over a product of field
measures, `ℐ = WeightedEven.fieldGaussianIntegral` on `C(∏ₗ Ω l, 𝔸₁)` meets the same hypotheses
(`WeightedEven.norm_fieldGaussianIntegral_le`, `WeightedEven.fieldLocal_mono`,
`WeightedEven.isClosed_fieldLocal`, `WeightedEven.fieldGaussianIntegral_prod`), and
`SimpleGraph.map_exp_sum_eq_exp_sum_localClusterSum_fieldGaussianIntegral` is its logarithm.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra ExteriorAlgebra.WeightedEven

namespace SimpleGraph

variable {B T κ N J : Type*} [DecidableEq B] {H : SimpleGraph B} {sup : T → Finset B}
  [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N] [Fintype J] [LinearOrder J]

omit [Fintype J] [LinearOrder J] in
/-- **The Gaussian integral factorizes over independent families of the overlap graph.** -/
theorem gaussianIntegral_prod_of_isIndepSet (b₂ : Module.Basis J ℂ N) (w : J → ℝ) (wW : ℝ)
    (ν : κ → ℂˣ) (blk : κ → B) (Γ : Finset (Finset B))
    (hΓ : H.overlapGraph.IsIndepSet (Γ : Set (Finset B)))
    (g : Finset B → WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))
    (hg : ∀ Y ∈ Γ, g Y ∈ localEven b₂ w wW blk Y) :
    gaussianIntegral b₂ w wW ν (∏ Y ∈ Γ, g Y) = ∏ Y ∈ Γ, gaussianIntegral b₂ w wW ν (g Y) :=
  gaussianIntegral_prod b₂ w wW ν blk Γ (disjoint_of_isIndepSet_overlapGraph H hΓ) g hg

/-- **The logarithm of a Gaussian Berezin integral of an exponential** (NLM1 Proposition 6.1 for
the fermion fluctuations): under the hypotheses of `map_exp_sum_eq_exp_sum_localClusterSum` on the
local terms `V t ∈ localEven (sup t)` and the gas, with `‖νₜ⁻¹‖ ≤ w_W²` and positive weights,
`ℐ (exp ∑ₜ V t) = exp ∑_X 𝐄(X)`, the series defining each `𝐄(X)` converges absolutely, and
`‖𝐄(X)‖ ≤ ε (2 K₀) e^θ e^{-κ' d X}`, `ε = 2 e^{1/2} (2 H₀ K₀ e^{κ₁ c₃}) c₁`. -/
theorem map_exp_sum_eq_exp_sum_localClusterSum_gaussianIntegral [Fintype B] [Fintype T]
    [DecidableRel H.Adj] (b₂ : Module.Basis J ℂ N) (w : J → ℝ) (wW : ℝ) (ν : κ → ℂˣ)
    [Fact (∀ j, 0 < w j)] [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ J))]
    (hwW : 0 ≤ wW) (hν : ∀ t, ‖(((ν t)⁻¹ : ℂˣ) : ℂ)‖ ≤ wW ^ 2) (blk : κ → B)
    {Δ : ℕ} (hΔ : ∀ v, H.degree v ≤ Δ) (hne : ∀ t, (sup t).Nonempty) (d : Finset B → ℝ)
    (hd : ∀ Y, 0 ≤ d Y) {κ₀ K₀ c₁ c₃ : ℝ}
    (hcount : ∀ b, ∑ t with b ∈ sup t, Real.exp (-κ₀ * d (sup t)) ≤ K₀)
    (hG3 : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + c₃ * (#C - 1))
    {Λ : Finset (Finset B)}
    (hΛ : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      C.biUnion sup ∈ Λ)
    (hΛc : ∀ Y ∈ Λ, (H.induce (Y : Set B)).Connected) (hvol : ∀ Y ∈ Λ, (#Y : ℝ) ≤ c₁ * (d Y + 1))
    (hcountΛ : ∀ v, ∑ Y ∈ Λ with v ∈ Y, Real.exp (-κ₀ * d Y) ≤ K₀)
    (hcomp : ∀ D ⊆ Λ, (H.induce ((D.biUnion id : Finset B) : Set B)).Connected →
      d (D.biUnion id) + c₃ ≤ ∑ Y ∈ D, (d Y + c₃))
    {V : T → WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))}
    (hV : ∀ t, V t ∈ localEven b₂ w wW blk (sup t)) {H₀ κ₁ : ℝ} (hH₀ : 0 ≤ H₀)
    (hH₀1 : H₀ ≤ 1) (hVb : ∀ t, ‖V t‖ ≤ H₀ * Real.exp (-(κ₁ + κ₀) * d (sup t)))
    (hκ₀ : 0 ≤ κ₀) (hK₀ : 0 ≤ K₀) (hκ₁ : 0 ≤ κ₁) (hc₁ : 0 ≤ c₁) (hc₃ : 0 ≤ c₃)
    (hq : 2 * H₀ * K₀ * Real.exp (κ₁ * c₃) * c₁ ≤ 1 / 2) {θ κ' : ℝ} (hκ' : 0 ≤ κ')
    (hκ : κ' + κ₀ + θ ≤ κ₁ - 1)
    (hθ : 2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ * (2 * K₀) *
      Real.exp (θ + κ' * c₃) * ((Δ + 1) * c₁) ≤ θ) :
    gaussianIntegral b₂ w wW ν (NormedSpace.exp (∑ t, V t)) =
        NormedSpace.exp (∑ X ∈ (Λ.biUnion id).powerset, H.overlapGraph.localClusterSum id
          (fun Y => gaussianIntegral b₂ w wW ν
            (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X) ∧
      (∀ X : Finset B, Summable fun n => ‖H.overlapGraph.localClusterTerm id
        (fun Y => gaussianIntegral b₂ w wW ν
          (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X n‖) ∧
      ∀ X : Finset B, X.Nonempty →
        ‖H.overlapGraph.localClusterSum id (fun Y => gaussianIntegral b₂ w wW ν
            (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X‖ ≤
          2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ * (2 * K₀) *
            Real.exp θ * Real.exp (-κ' * d X) :=
  map_exp_sum_eq_exp_sum_localClusterSum (gaussianIntegral b₂ w wW ν).toAddMonoidHom
    (norm_gaussianIntegral_le b₂ w wW ν hwW hν) (localEven_mono b₂ w wW blk)
    (isClosed_localEven b₂ w wW blk)
    (fun Γ hΓ g hg => gaussianIntegral_prod_of_isIndepSet b₂ w wW ν blk Γ hΓ g hg)
    hΔ hne d hd hcount hG3 hΛ hΛc hvol hcountΛ hcomp hV hH₀ hH₀1 hVb hκ₀ hK₀ hκ₁ hc₁ hc₃ hq hκ'
    hκ hθ

/-- **The logarithm of the field Gaussian integral of an exponential** (NLM1 Proposition 6.1 with
the fermion and photon fluctuations, `ℐ = ∫ dμ_I dμ̂`): under the hypotheses of
`map_exp_sum_eq_exp_sum_localClusterSum` on the local terms `V t ∈ fieldLocal (sup t)` (Grassmann
values local to the modes over `sup t`, dependence only on the field coordinates over `sup t`) and
the gas, with `‖νₜ⁻¹‖ ≤ w_W²` and positive weights, `ℐ (exp ∑ₜ V t) = exp ∑_X 𝐄(X)`, the series
defining each `𝐄(X)` converges absolutely, and
`‖𝐄(X)‖ ≤ ε (2 K₀) e^θ e^{-κ' d X}`, `ε = 2 e^{1/2} (2 H₀ K₀ e^{κ₁ c₃}) c₁`. -/
theorem map_exp_sum_eq_exp_sum_localClusterSum_fieldGaussianIntegral [Fintype B] [Fintype T]
    [DecidableRel H.Adj] (b₂ : Module.Basis J ℂ N) (w : J → ℝ) (wW : ℝ) (ν : κ → ℂˣ)
    [Fact (∀ j, 0 < w j)] [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ J))]
    (hwW : 0 ≤ wW) (hν : ∀ t, ‖(((ν t)⁻¹ : ℂˣ) : ℂ)‖ ≤ wW ^ 2) (blk : κ → B)
    {L : Type*} [Fintype L] {Ω : L → Type*} [∀ l, TopologicalSpace (Ω l)]
    [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
    [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, MeasureTheory.Measure (Ω l))
    [∀ l, MeasureTheory.IsProbabilityMeasure (μ l)] (lblk : L → B)
    {Δ : ℕ} (hΔ : ∀ v, H.degree v ≤ Δ) (hne : ∀ t, (sup t).Nonempty) (d : Finset B → ℝ)
    (hd : ∀ Y, 0 ≤ d Y) {κ₀ K₀ c₁ c₃ : ℝ}
    (hcount : ∀ b, ∑ t with b ∈ sup t, Real.exp (-κ₀ * d (sup t)) ≤ K₀)
    (hG3 : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      d (C.biUnion sup) ≤ ∑ t ∈ C, d (sup t) + c₃ * (#C - 1))
    {Λ : Finset (Finset B)}
    (hΛ : ∀ C : Finset T, ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected →
      C.biUnion sup ∈ Λ)
    (hΛc : ∀ Y ∈ Λ, (H.induce (Y : Set B)).Connected) (hvol : ∀ Y ∈ Λ, (#Y : ℝ) ≤ c₁ * (d Y + 1))
    (hcountΛ : ∀ v, ∑ Y ∈ Λ with v ∈ Y, Real.exp (-κ₀ * d Y) ≤ K₀)
    (hcomp : ∀ D ⊆ Λ, (H.induce ((D.biUnion id : Finset B) : Set B)).Connected →
      d (D.biUnion id) + c₃ ≤ ∑ Y ∈ D, (d Y + c₃))
    {V : T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))}
    (hV : ∀ t, V t ∈ fieldLocal b₂ w wW blk lblk (sup t)) {H₀ κ₁ : ℝ} (hH₀ : 0 ≤ H₀)
    (hH₀1 : H₀ ≤ 1) (hVb : ∀ t, ‖V t‖ ≤ H₀ * Real.exp (-(κ₁ + κ₀) * d (sup t)))
    (hκ₀ : 0 ≤ κ₀) (hK₀ : 0 ≤ K₀) (hκ₁ : 0 ≤ κ₁) (hc₁ : 0 ≤ c₁) (hc₃ : 0 ≤ c₃)
    (hq : 2 * H₀ * K₀ * Real.exp (κ₁ * c₃) * c₁ ≤ 1 / 2) {θ κ' : ℝ} (hκ' : 0 ≤ κ')
    (hκ : κ' + κ₀ + θ ≤ κ₁ - 1)
    (hθ : 2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ * (2 * K₀) *
      Real.exp (θ + κ' * c₃) * ((Δ + 1) * c₁) ≤ θ) :
    fieldGaussianIntegral b₂ w wW ν μ (NormedSpace.exp (∑ t, V t)) =
        NormedSpace.exp (∑ X ∈ (Λ.biUnion id).powerset, H.overlapGraph.localClusterSum id
          (fun Y => fieldGaussianIntegral b₂ w wW ν μ
            (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X) ∧
      (∀ X : Finset B, Summable fun n => ‖H.overlapGraph.localClusterTerm id
        (fun Y => fieldGaussianIntegral b₂ w wW ν μ
          (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X n‖) ∧
      ∀ X : Finset B, X.Nonempty →
        ‖H.overlapGraph.localClusterSum id (fun Y => fieldGaussianIntegral b₂ w wW ν μ
            (H.mayerActivity sup (fun t => NormedSpace.exp (V t) - 1) Y)) Λ X‖ ≤
          2 * Real.exp (1 / 2) * (2 * H₀ * K₀ * Real.exp (κ₁ * c₃)) * c₁ * (2 * K₀) *
            Real.exp θ * Real.exp (-κ' * d X) := by
  have : ∀ l, Nonempty (Ω l) := fun l ↦ MeasureTheory.nonempty_of_isProbabilityMeasure (μ l)
  exact map_exp_sum_eq_exp_sum_localClusterSum (fieldGaussianIntegral b₂ w wW ν μ).toAddMonoidHom
    (norm_fieldGaussianIntegral_le b₂ w wW ν μ hwW hν) (fieldLocal_mono b₂ w wW blk lblk)
    (isClosed_fieldLocal b₂ w wW blk lblk)
    (fun Γ hΓ g hg ↦ fieldGaussianIntegral_prod b₂ w wW ν μ blk lblk Γ
      (disjoint_of_isIndepSet_overlapGraph H hΓ) g hg)
    hΔ hne d hd hcount hG3 hΛ hΛc hvol hcountΛ hcomp hV hH₀ hH₀1 hVb hκ₀ hK₀ hκ₁ hc₁ hc₃ hq hκ'
    hκ hθ

end SimpleGraph
