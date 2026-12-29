/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationLogarithm
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Map

/-!
# The symmetries of the connected logarithm

[NL1, prop:rgnl-symmetries] (Proposition 7.1): the connected logarithm `E^#` of the fluctuation
integral (`fluctuationLogarithm`, C9's `E_k^#` at `V = F`) inherits every symmetry of the local
terms which the field Gaussian integral intertwines: the internal ones (gauge, charge
conjugation), the antilinear reality map, and the lattice motions, which also permute the
polymers.

* `fluctuationLogarithm_mapₛₗ`: let `Φ` be a continuous multiplicative isomorphism of the old
  Grassmann algebra, semilinear over a ring automorphism `σ` of `ℂ` (complex-linear, or
  antilinear for `σ = conj`, the reality map `𝐊`), and `Ψ` a continuous ring endomorphism of the
  field algebra (old and fluctuation generators, continuous on the photon box) with
  `∫ dμ_I dμ̂ Ψ G = Φ ∫ dμ_I dμ̂ G`. Then `E^#(Ψ ∘ V) = Φ E^#(V)`. `Ψ` commutes with `exp`
  (`NormedSpace.map_exp`), hence with the Mayer activities (`SimpleGraph.map_mayerActivity`);
  `Φ` commutes with the local cluster series (`SimpleGraph.map_localClusterSum`).
* `fluctuationLogarithm_map`: the complex-linear case, for algebra maps.
* `fluctuationLogarithm_map_eq`: if the local terms are symmetric, `Ψ (V t) = V t`, the
  connected logarithm is too, `Φ E^#(V)(X) = E^#(V)(X)`. This holds for charge conjugation
  (`Ψ`: `ψ ↦ 𝖢 ψ̄`, `ψ̄ ↦ -𝖢 ψ` on both generator families with the photon field reversed) and
  for the real gauge transformations (`Ψ = G_λ`), given the covariance of the Gaussian integral
  under them.
* `fluctuationLogarithm_map_iso` (eq:rgnl-lattice-symmetry): a lattice motion is an automorphism
  `g` of the cube wall graph of the torus. It carries polymers `Y ↦ g Y`
  (`SimpleGraph.overlapGraphIso`), and the local terms by a bijection `τ` with
  `sup (τ t) = g (sup t)` and `V' (τ t) = Ψ (V t)`. Then `E^#(V')(g X)`, over the moved gas
  `g Λ`, is `Φ E^#(V)(X)`: the cluster series is invariant under the polymer isomorphism
  (`SimpleGraph.localClusterSum_map_iso`), and the Mayer activities under the term bijection
  (`SimpleGraph.mayerActivity_map_iso`). Any automorphism is admitted: translations,
  coordinate permutations and reflections of the cubes.
* `fluctuationLogarithm_map_translate`: the translations `x ↦ a + x`
  (`SimpleGraph.addCayleyAddLeftIso`).

## References

* [NL1] *The exact nonlinear renormalization step for lattice QED in three dimensions*
  (`NLM1.tex` of the paper host), §7, Proposition 7.1 `prop:rgnl-symmetries`.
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
  [∀ l, IsProbabilityMeasure (μ l)] {M : ℕ} [NeZero M] [Fintype T]

omit [NeZero M] in
/-- **The connected logarithm commutes with the semilinear symmetries intertwined by the Gaussian
integral** ([NL1, prop:rgnl-symmetries], eq:rgnl-reality-symmetry for `σ = conj`):
`E^#(Ψ ∘ V) = Φ E^#(V)` when `∫ dμ_I dμ̂ ∘ Ψ = Φ ∘ ∫ dμ_I dμ̂`, for a continuous multiplicative
`σ`-semilinear isomorphism `Φ` and a continuous ring endomorphism `Ψ`. -/
theorem fluctuationLogarithm_mapₛₗ {σ σ' : ℂ →+* ℂ} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (Φ : WeightedEven b₂ w ≃SL[σ] WeightedEven b₂ w) (hmul : ∀ x y, Φ (x * y) = Φ x * Φ y)
    (hone : Φ 1 = 1)
    (Ψ : C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) →+*
      C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))) (hΨ : Continuous Ψ)
    (hint : ∀ G, fieldGaussianIntegral b₂ w wW ν μ (Ψ G) = Φ (fieldGaussianIntegral b₂ w wW ν μ G))
    (sup : T → Finset (Fin 3 → ZMod M))
    (V : T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (Λ : Finset (Finset (Fin 3 → ZMod M))) (X : Finset (Fin 3 → ZMod M)) :
    fluctuationLogarithm b₂ w wW ν μ sup (fun t ↦ Ψ (V t)) Λ X =
      Φ (fluctuationLogarithm b₂ w wW ν μ sup V Λ X) := by
  let _ : NormedAlgebra ℚ C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod
      b₂).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  rw [fluctuationLogarithm, fluctuationLogarithm, map_localClusterSum _ _ Φ hmul hone]
  congr 1
  funext Y
  rw [← hint, map_mayerActivity _ _ Ψ]
  simp only [map_sub, map_one, NormedSpace.map_exp Ψ hΨ]

omit [NeZero M] in
/-- **The connected logarithm commutes with the symmetries intertwined by the Gaussian integral**
([NL1, prop:rgnl-symmetries]): `E^#(Ψ ∘ V) = Φ E^#(V)` when `∫ dμ_I dμ̂ ∘ Ψ = Φ ∘ ∫ dμ_I dμ̂`. -/
theorem fluctuationLogarithm_map (Φ : WeightedEven b₂ w ≃A[ℂ] WeightedEven b₂ w)
    (Ψ : C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) →ₐ[ℂ]
      C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (hΨ : Continuous Ψ)
    (hint : ∀ G, fieldGaussianIntegral b₂ w wW ν μ (Ψ G) = Φ (fieldGaussianIntegral b₂ w wW ν μ G))
    (sup : T → Finset (Fin 3 → ZMod M))
    (V : T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (Λ : Finset (Finset (Fin 3 → ZMod M))) (X : Finset (Fin 3 → ZMod M)) :
    fluctuationLogarithm b₂ w wW ν μ sup (fun t ↦ Ψ (V t)) Λ X =
      Φ (fluctuationLogarithm b₂ w wW ν μ sup V Λ X) := by
  let _ : NormedAlgebra ℚ C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod
      b₂).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  rw [fluctuationLogarithm, fluctuationLogarithm, map_localClusterSum_algEquiv]
  congr 1
  funext Y
  rw [← hint, map_mayerActivity _ _ Ψ]
  simp only [map_sub, map_one, NormedSpace.map_exp Ψ hΨ]

omit [NeZero M] in
/-- **Symmetric local terms have a symmetric connected logarithm** ([NL1, prop:rgnl-symmetries]):
if `Ψ (V t) = V t` for every local term, then `Φ E^#(V)(X) = E^#(V)(X)`. -/
theorem fluctuationLogarithm_map_eq (Φ : WeightedEven b₂ w ≃A[ℂ] WeightedEven b₂ w)
    (Ψ : C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) →ₐ[ℂ]
      C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (hΨ : Continuous Ψ)
    (hint : ∀ G, fieldGaussianIntegral b₂ w wW ν μ (Ψ G) = Φ (fieldGaussianIntegral b₂ w wW ν μ G))
    (sup : T → Finset (Fin 3 → ZMod M))
    (V : T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (hV : ∀ t, Ψ (V t) = V t) (Λ : Finset (Finset (Fin 3 → ZMod M)))
    (X : Finset (Fin 3 → ZMod M)) :
    Φ (fluctuationLogarithm b₂ w wW ν μ sup V Λ X) =
      fluctuationLogarithm b₂ w wW ν μ sup V Λ X := by
  rw [← fluctuationLogarithm_map b₂ w wW ν μ Φ Ψ hΨ hint sup V Λ X]
  simp only [hV]

omit [NeZero M] in
/-- **The connected logarithm is covariant under the lattice motions**
([NL1, eq:rgnl-lattice-symmetry]): for an automorphism `g` of the cube wall graph of the torus, a
bijection `τ` of the local terms with `sup' (τ t) = g (sup t)` and `V' (τ t) = Ψ (V t)`, the
connected logarithm of `V'` at `g X` over the moved gas `g Λ` is `Φ E^#(V)(X)`. -/
theorem fluctuationLogarithm_map_iso {σ σ' : ℂ →+* ℂ} [RingHomInvPair σ σ']
    [RingHomInvPair σ' σ] (Φ : WeightedEven b₂ w ≃SL[σ] WeightedEven b₂ w)
    (hmul : ∀ x y, Φ (x * y) = Φ x * Φ y) (hone : Φ 1 = 1)
    (Ψ : C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) →+*
      C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))) (hΨ : Continuous Ψ)
    (hint : ∀ G, fieldGaussianIntegral b₂ w wW ν μ (Ψ G) = Φ (fieldGaussianIntegral b₂ w wW ν μ G))
    (g : cubeWallGraph (Fin 3) (ZMod M) ≃g cubeWallGraph (Fin 3) (ZMod M)) {T' : Type*}
    [Fintype T'] (τ : T ≃ T') (sup : T → Finset (Fin 3 → ZMod M))
    (sup' : T' → Finset (Fin 3 → ZMod M))
    (hs : ∀ t, sup' (τ t) = (sup t).map g.toEquiv.toEmbedding)
    (V : T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (V' : T' → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (hV : ∀ t, V' (τ t) = Ψ (V t)) (Λ : Finset (Finset (Fin 3 → ZMod M)))
    (X : Finset (Fin 3 → ZMod M)) :
    fluctuationLogarithm b₂ w wW ν μ sup' V' (Λ.map (overlapGraphIso g).toEquiv.toEmbedding)
        (X.map g.toEquiv.toEmbedding) =
      Φ (fluctuationLogarithm b₂ w wW ν μ sup V Λ X) := by
  rw [← fluctuationLogarithm_mapₛₗ b₂ w wW ν μ Φ hmul hone Ψ hΨ hint sup V Λ X,
    fluctuationLogarithm, fluctuationLogarithm,
    localClusterSum_map_iso (overlapGraphIso g) g.toEquiv (supp := id) (supp' := id)
      (fun _ ↦ rfl)]
  congr 1
  funext Y
  simp only [overlapGraphIso_apply, mayerActivity_map_iso g τ hs, hV]

omit [NeZero M] in
/-- **The connected logarithm is covariant under the translations** `x ↦ a + x` of the torus
([NL1, eq:rgnl-lattice-symmetry]). -/
theorem fluctuationLogarithm_map_translate {σ σ' : ℂ →+* ℂ} [RingHomInvPair σ σ']
    [RingHomInvPair σ' σ] (Φ : WeightedEven b₂ w ≃SL[σ] WeightedEven b₂ w)
    (hmul : ∀ x y, Φ (x * y) = Φ x * Φ y) (hone : Φ 1 = 1)
    (Ψ : C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) →+*
      C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))) (hΨ : Continuous Ψ)
    (hint : ∀ G, fieldGaussianIntegral b₂ w wW ν μ (Ψ G) = Φ (fieldGaussianIntegral b₂ w wW ν μ G))
    (a : Fin 3 → ZMod M) {T' : Type*} [Fintype T'] (τ : T ≃ T')
    (sup : T → Finset (Fin 3 → ZMod M)) (sup' : T' → Finset (Fin 3 → ZMod M))
    (hs : ∀ t, sup' (τ t) = (sup t).map (Equiv.addLeft a).toEmbedding)
    (V : T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (V' : T' → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (hV : ∀ t, V' (τ t) = Ψ (V t)) (Λ : Finset (Finset (Fin 3 → ZMod M)))
    (X : Finset (Fin 3 → ZMod M)) :
    fluctuationLogarithm b₂ w wW ν μ sup' V'
        (Λ.map (Equiv.addLeft a).finsetCongr.toEmbedding) (X.map (Equiv.addLeft a).toEmbedding) =
      Φ (fluctuationLogarithm b₂ w wW ν μ sup V Λ X) :=
  fluctuationLogarithm_map_iso b₂ w wW ν μ Φ hmul hone Ψ hΨ hint (addCayleyAddLeftIso _ a) τ sup
    sup' hs V V' hV Λ X

end AbelianGauge
