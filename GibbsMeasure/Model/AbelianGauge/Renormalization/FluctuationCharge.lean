/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationActivity
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.MayerInversion
public import GibbsMeasure.Mathlib.Analysis.Complex.LocalizeSubvolume
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FiniteActivity
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WickComparison

/-!
# The charge symmetry of the connected logarithm from the subvolume integrals

The source proves the charge symmetry of `E_k^#` ([NL1, prop:rgnl-symmetries],
eq:rgnl-charge-symmetry, QED3.tex:12405–12494 at 31a47c5) without a substitution of the
integration generators, which is not available for the fluctuation field (QED3.tex:12405–12408):
it shows that every subvolume integral
`Ξ_U = ∫ dμ_I(W) dμ̂(ζ) exp ∑_{Y ⊆ U} F(Y)` has the symmetry (by comparing Wick covariances,
`ExteriorAlgebra.map_gaussianPartialIntegral_map_prodMap_eq_of_gaussianMoment_eq`), then inverts
the finite Mayer expansion `Ξ_U = ∑_{Z ⊆ U} H(Z)` (QED3.tex:12489–12494).

* `sum_finiteActivity_filter_subset` (eq:rgnl-subvolume-substitution, QED3.tex:12425–12435): when
  the disconnected terms of the second localization vanish, the localized fluctuation activities
  on the polymers inside a union `U` add up to one shift at the indicator of `U`,
  `∑_{Y ⊆ U} F(Y) = shift_{1_U} (∑_{X ⊆ U} (E_{≤3}(X) + I(X))) - ∑_{X ⊆ U} I(X)`. At the chamber
  activities the vanishing is `interpolate_secondFamily_weakened_eq_zero` (SecondLocalization)
  for a family `𝒴` containing every connected polymer.
  `sum_finiteActivity_fluctuationShift_filter_subset`: the same in the source's form
  `∑_{Y ⊆ U} F(Y) = I_{1_U} 𝒱`, `𝒱 = ad ∑_{X ⊆ U} (E_{≤3}(X) + i(X)) - ∑_{X ⊆ U} i(X)`, when the
  first activity and the local terms come from the old generators by `map inr` and the shift is
  `fluctuationShift` (the shape of `chamberFiniteActivity`).
* `isChargeConjugate_fluctuationActivity_of_integral_exp_sum`: reduction of the charge symmetry of
  `E^#` to that of the subvolume integrals `Ξ_U`, for local terms with nonempty supports and a gas
  `Λ` of connected polymers. On a connected `Y` the Mayer activity is the inclusion–exclusion sum
  of the `exp ∑_{sup t ⊆ U} V t`, `U ⊆ Y`
  (`SimpleGraph.mayerActivity_eq_sum_powerset_neg_one_pow_mul_prod_one_add`), so its integral is
  the signed sum of the `Ξ_U`, and `Cg` commutes with the cluster series
  (`SimpleGraph.map_localClusterSum_algEquiv`).
* `mapAlgEquiv_fieldGaussianIntegral_exp_eq_of_gaussianMoment_eq` (QED3.tex:12437–12488): the
  symmetry of one `Ξ_U` from its three inputs, the substitution form `∑_{Y ⊆ U} F(Y) =
  I_{1_U} 𝒱` with `𝒱 = ad a - i`, equal pair expectations of the fluctuation fields at `-B` and
  at `B` after `Cg`, and `Cg 𝒱(-ζ) = 𝒱(ζ)` up to a measure-preserving map of the box;
  `isChargeConjugate_fluctuationActivity_of_gaussianMoment_eq`: hence the charge symmetry of
  `E^#`; `isChargeConjugate_fluctuationActivity_of_val_eq`: the same with the inputs given in the
  exterior algebra. All are reductions; the instance at the chamber local terms `F` (the covariance
  identity QED3.tex:12461–12470, the first-localization symmetry QED3.tex:12388–12403, the box
  reflection) is owed (Divergences NLM1-8.1-M′).

## References

* [NL1] *Nonlinear renormalization step*; QED3.tex 31a47c5, prop:rgnl-symmetries and its proof.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory SimpleGraph ExteriorAlgebra ExteriorAlgebra.WeightedEven

namespace AbelianGauge

section Subvolume

open Localization

variable {B ι T E : Type*} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype T]
  [AddCommGroup E] [Module ℂ E]

/-- **The localized fluctuation activity restricted to a subvolume** ([NL1,
eq:rgnl-subvolume-substitution], QED3.tex:12425–12435 at 31a47c5; reduction to the vanishing of
the disconnected terms `h𝒴`, which at the chamber activities is
`interpolate_secondFamily_weakened_eq_zero`): for the second localization `P₀ X = X`,
`Y'(X, P) = X ∪ P`, `∑_{Y ∈ 𝒴, Y ⊆ U} F(Y) = shift_{1_U} (∑_{X ∈ 𝒴, X ⊆ U} (E_{≤3}(X) + I(X)))
- ∑_{X ∈ 𝒴, X ⊆ U} I(X)`. -/
theorem sum_finiteActivity_filter_subset (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (sub : Finset B → E →ₗ[ℂ] E)
    (G : T → Finset B → (ι → ℂ) → E) (𝒴 : Finset (Finset B)) (shift : (B → ℂ) → E →ₗ[ℂ] E)
    (I : Finset B → E) (U : Finset B)
    (h𝒴 : ∀ X ∈ 𝒴, ∀ P ⊆ univ \ X, X ∪ P ∉ 𝒴 →
      interpolate X P (secondFamily shift (firstActivity 𝒳 P₀ Y' sub G) I X) = 0) :
    ∑ Y ∈ 𝒴 with Y ⊆ U, finiteActivity 𝒳 P₀ Y' sub G 𝒴 (fun X ↦ X) (fun X P ↦ X ∪ P) shift I Y =
      shift (vertex U) (∑ X ∈ 𝒴 with X ⊆ U, (firstActivity 𝒳 P₀ Y' sub G X + I X)) -
        ∑ X ∈ 𝒴 with X ⊆ U, I X := by
  simp only [finiteActivity]
  rw [sum_localize_union_filter_subset 𝒴 𝒴 _ U h𝒴, map_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun X _ ↦ ?_
  rw [secondFamily, map_add]
  abel

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- **The subvolume substitution in the source's form** ([NL1, eq:rgnl-subvolume-substitution],
QED3.tex:12410–12435 at 31a47c5; reduction to the vanishing `h𝒴` of the disconnected terms, as in
`sum_finiteActivity_filter_subset`, stated for `inr_* E_{≤3}` as in
`interpolate_secondFamily_weakened_eq_zero`; the chamber instance is
`sum_chamberFiniteActivity_filter_subset`). Let the first activity be built on the old generators
`M` with the substitutions `map (g Y)` and carried to `N × M` by `map inr`, the local terms be
`I(X) = inr_* i(X)` and the second shift be `ψ ↦ ψ + f(s) ψ` (`fluctuationShift`, the shape of
`chamberFiniteActivity`). Then the localized fluctuation activities on the polymers inside `U`
are the substitution `I_{1_U}` of `𝒱 = ad ∑_{X ⊆ U} (E_{≤3}(X) + i(X)) - ∑_{X ⊆ U} i(X)`:
`∑_{Y ⊆ U} F(Y) = (inl ∘ f(1_U) + inr)_* ∑_{X ⊆ U} (E_{≤3}(X) + i(X)) - inr_* ∑_{X ⊆ U} i(X)`. -/
theorem sum_finiteActivity_fluctuationShift_filter_subset (𝒳 : Finset (Finset B))
    (P₀ : Finset B → Finset ι) (Y' : Finset B → Finset ι → Finset B) (g : Finset B → M →ₗ[ℂ] M)
    (G : T → Finset B → (ι → ℂ) → ExteriorAlgebra ℂ M) (𝒴 : Finset (Finset B))
    (f : (B → ℂ) → M →ₗ[ℂ] N) (i : Finset B → ExteriorAlgebra ℂ M) (U : Finset B)
    (h𝒴 : ∀ X ∈ 𝒴, ∀ P ⊆ univ \ X, X ∪ P ∉ 𝒴 → interpolate X P (secondFamily
      (fun s ↦ (fluctuationShift (f s)).toLinearMap)
      (fun X ↦ ExteriorAlgebra.map (LinearMap.inr ℂ N M)
        (firstActivity 𝒳 P₀ Y' (fun Y ↦ (ExteriorAlgebra.map (g Y)).toLinearMap) G X))
      (fun X ↦ ExteriorAlgebra.map (LinearMap.inr ℂ N M) (i X)) X) = 0) :
    ∑ Y ∈ 𝒴 with Y ⊆ U, finiteActivity 𝒳 P₀ Y'
        (fun Y ↦ (ExteriorAlgebra.map (LinearMap.prodMap LinearMap.id (g Y))).toLinearMap)
        (fun j X t ↦ ExteriorAlgebra.map (LinearMap.inr ℂ N M) (G j X t)) 𝒴 (fun X ↦ X)
        (fun X P ↦ X ∪ P) (fun s ↦ (fluctuationShift (f s)).toLinearMap)
        (fun X ↦ ExteriorAlgebra.map (LinearMap.inr ℂ N M) (i X)) Y =
      ExteriorAlgebra.map (LinearMap.inl ℂ N M ∘ₗ f (vertex U) + LinearMap.inr ℂ N M)
          (∑ X ∈ 𝒴 with X ⊆ U, (firstActivity 𝒳 P₀ Y'
            (fun Y ↦ (ExteriorAlgebra.map (g Y)).toLinearMap) G X + i X)) -
        ExteriorAlgebra.map (LinearMap.inr ℂ N M) (∑ X ∈ 𝒴 with X ⊆ U, i X) := by
  have hE : ∀ X, firstActivity 𝒳 P₀ Y'
      (fun Y ↦ (ExteriorAlgebra.map (LinearMap.prodMap LinearMap.id (g Y))).toLinearMap)
      (fun j X t ↦ ExteriorAlgebra.map (LinearMap.inr ℂ N M) (G j X t)) X =
      ExteriorAlgebra.map (LinearMap.inr ℂ N M)
        (firstActivity 𝒳 P₀ Y' (fun Y ↦ (ExteriorAlgebra.map (g Y)).toLinearMap) G X) :=
    fun X ↦ (map_firstActivity (ExteriorAlgebra.map (LinearMap.inr ℂ N M)).toLinearMap 𝒳 P₀ Y'
      _ _ (fun Y x ↦ (map_prodMap_id_map_inr (g Y) x).symm) G X).symm
  rw [sum_finiteActivity_filter_subset 𝒳 P₀ Y' _ _ 𝒴 _ _ U fun X hX P hP hXP ↦ by
    rw [show firstActivity 𝒳 P₀ Y' _ _ = _ from funext hE]; exact h𝒴 X hX P hP hXP]
  simp only [hE, ← map_add, ← map_sum]
  rw [AlgHom.toLinearMap_apply, fluctuationShift_map_inr, add_comm (LinearMap.inr ℂ N M)]

end Subvolume

variable {κ G L T : Type*} [Fintype κ] [LinearOrder κ] [Fintype G] [LinearOrder G] (w : G → ℝ)
  (wW : ℝ) [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ G))]
  {Ω : L → Type*} [∀ l, TopologicalSpace (Ω l)] (ν : κ → ℂˣ) [Fact (∀ j, 0 < w j)] [Fintype L]
  [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)] {n : ℕ} [Fintype T]

/-- **Reduction of the charge conjugation of `E^#` to the subvolume integrals** ([NL1,
prop:rgnl-symmetries], eq:rgnl-charge-symmetry; the source's route, QED3.tex:12405–12494 at
31a47c5): for local terms with nonempty supports and a gas `Λ` of connected polymers, if every
subvolume integral is charge symmetric,
`Cg ∫ dμ_I dμ̂ exp ∑_{sup t ⊆ U} V(-ζ) t = ∫ dμ_I dμ̂ exp ∑_{sup t ⊆ U} V(ζ) t` for `ζ ∈ dom`, then
`Cg E^#(X; -ζ) = E^#(X; ζ)` on `dom`. The symmetry of `Ξ_U` (QED3.tex:12481–12488) is reduced
to its Wick inputs by `mapAlgEquiv_fieldGaussianIntegral_exp_eq_of_gaussianMoment_eq`; at the
chamber local terms `F` the instance is owed (Divergences NLM1-8.1-M′). -/
theorem isChargeConjugate_fluctuationActivity_of_integral_exp_sum {D : Type*} [AddCommGroup D]
    (cg : (G → ℂ) ≃ₗ[ℂ] (G → ℂ)) (sup : T → Finset (Fin 3 → ZMod n))
    (hne : ∀ t, (sup t).Nonempty)
    (V : D → T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod
      (Pi.basisFun ℂ G)).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (Λ : Finset (Finset (Fin 3 → ZMod n)))
    (hΛ : ∀ Y ∈ Λ, ((cubeWallGraph (Fin 3) (ZMod n)).induce (Y : Set (Fin 3 → ZMod n))).Connected)
    {dom : Set D}
    (hΞ : ∀ ζ ∈ dom, ∀ U : Finset (Fin 3 → ZMod n),
      mapAlgEquiv (Pi.basisFun ℂ G) w cg (fieldGaussianIntegral (Pi.basisFun ℂ G) w wW ν μ
        (NormedSpace.exp (∑ t with sup t ⊆ U, V (-ζ) t))) =
      fieldGaussianIntegral (Pi.basisFun ℂ G) w wW ν μ
        (NormedSpace.exp (∑ t with sup t ⊆ U, V ζ t))) :
    Extraction.IsChargeConjugate (cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)) dom
      (fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup V Λ) := by
  intro X ζ hζ
  let _ : NormedAlgebra ℚ C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod
      (Pi.basisFun ℂ G)).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hc : ∀ (k : ℕ) (x : C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod
      (Pi.basisFun ℂ G)).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))),
      (-1) ^ k * x = ((-1 : ℂ) ^ k) • x := fun k x ↦ by
    rw [Algebra.smul_def, map_pow, map_neg, map_one]
  have hH : ∀ (ζ' : D) (Y : Finset (Fin 3 → ZMod n)), Y ∈ Λ →
      fieldGaussianIntegral (Pi.basisFun ℂ G) w wW ν μ
        (mayerActivity (cubeWallGraph (Fin 3) (ZMod n)) sup
          (fun t ↦ NormedSpace.exp (V ζ' t) - 1) Y) =
      ∑ U ∈ Y.powerset, ((-1 : ℂ) ^ #(Y \ U)) • fieldGaussianIntegral (Pi.basisFun ℂ G) w wW ν μ
        (NormedSpace.exp (∑ t with sup t ⊆ U, V ζ' t)) := fun ζ' Y hY ↦ by
    rw [mayerActivity_eq_sum_powerset_neg_one_pow_mul_prod_one_add hne _ (hΛ Y hY), map_sum]
    refine sum_congr rfl fun U _ ↦ ?_
    rw [NormedSpace.exp_sum]
    simp only [add_sub_cancel, hc, map_smul]
  rw [fluctuationActivity, fluctuationActivity, ← val_mapAlgEquiv (Pi.basisFun ℂ G) w cg,
    fluctuationLogarithm, fluctuationLogarithm, map_localClusterSum_algEquiv]
  congr 1
  refine localClusterSum_congr _ _ X fun Y hY _ ↦ ?_
  rw [hH _ Y hY, hH _ Y hY, map_sum]
  refine sum_congr rfl fun U _ ↦ ?_
  rw [map_smul, hΞ ζ hζ U]

/-- **The charge symmetry of one subvolume integral from the comparison of Wick covariances**
(reduction of the symmetry of `Ξ_U = ∫ dμ_I(W) dμ̂ exp ∑_{Y ⊆ U} F(Y)`, QED3.tex:12437–12488 at
31a47c5, to its three inputs). Suppose that the integrands are substitutions of `𝒱 = ad a - i`
(QED3.tex:12410–12422 and eq:rgnl-subvolume-substitution, 12425–12435:
`a = ∑_{X ⊆ U} (E_{≤3}(X) + I(X))`, `i = ∑_{X ⊆ U} I(X)`, `ad = map (inl + inr)` adding the
generators `φ^#`, and `I_{1_U}` replacing `φ^#` by the fluctuation field `fⱼ`):
`val (Sⱼ Φ) = (inl ∘ fⱼ + inr)_* aⱼ(Φ) - inr_* iⱼ`; that `f₁` and `f₂ ∘ cg` have the same pair
expectations (QED3.tex:12450–12474); and that `Cg a₁(Φ) = a₂(σ Φ)`, `Cg i₁ = i₂` for a
measure-preserving homeomorphism `σ` of the box variables (the symmetry of `𝒱`,
QED3.tex:12423–12424; `σ` the box reflection, 12481–12483). Then
`Cg ∫ dμ_I dμ̂ exp S₁ = ∫ dμ_I dμ̂ exp S₂`: the substitution carries `exp 𝒱` to `exp Sⱼ`
(`WeightedEven.val_exp_eq_map_val_exp`), and Wick's theorem compares the two substitutions on it
(`map_gaussianPartialIntegral_map_prodMap_eq_of_gaussianMoment_eq`, QED3.tex:12475–12479). -/
theorem mapAlgEquiv_fieldGaussianIntegral_exp_eq_of_gaussianMoment_eq
    (cg : (G → ℂ) ≃ₗ[ℂ] (G → ℂ))
    (S₁ S₂ : C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod
      (Pi.basisFun ℂ G)).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (f₁ f₂ : (G → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (a₁ a₂ : (∀ l, Ω l) → WeightedEven (Pi.basisFun ℂ G) w)
    (i₁ i₂ : WeightedEven (Pi.basisFun ℂ G) w)
    (σ : (∀ l, Ω l) ≃ₜ (∀ l, Ω l)) (hσ : MeasurePreserving σ (Measure.pi μ) (Measure.pi μ))
    (h₁ : ∀ Φ, val _ _ (S₁ Φ) = map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ) ∘ₗ f₁ +
      LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ)) (val _ _ (a₁ Φ)) -
        map (LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ)) (val _ _ i₁))
    (h₂ : ∀ Φ, val _ _ (S₂ Φ) = map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ) ∘ₗ f₂ +
      LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ)) (val _ _ (a₂ Φ)) -
        map (LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ)) (val _ _ i₂))
    (hcov : ∀ u v, gaussianMoment (Matrix.diagonal fun t ↦ (ν t : ℂ)) [f₁ u, f₁ v] =
      gaussianMoment (Matrix.diagonal fun t ↦ (ν t : ℂ)) [f₂ (cg u), f₂ (cg v)])
    (ha : ∀ Φ, mapAlgEquiv (Pi.basisFun ℂ G) w cg (a₁ Φ) = a₂ (σ Φ))
    (hi : mapAlgEquiv (Pi.basisFun ℂ G) w cg i₁ = i₂) :
    mapAlgEquiv (Pi.basisFun ℂ G) w cg (fieldGaussianIntegral (Pi.basisFun ℂ G) w wW ν μ
      (NormedSpace.exp S₁)) =
      fieldGaussianIntegral (Pi.basisFun ℂ G) w wW ν μ (NormedSpace.exp S₂) := by
  let _ : NormedAlgebra ℚ C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod
      (Pi.basisFun ℂ G)).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod
      (Pi.basisFun ℂ G)).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (WeightedEven (Pi.basisFun ℂ G) w) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hexp : ∀ (S : C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod
      (Pi.basisFun ℂ G)).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
      (f : (G → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)) (a : (∀ l, Ω l) → WeightedEven (Pi.basisFun ℂ G) w)
      (i : WeightedEven (Pi.basisFun ℂ G) w),
      (∀ Φ, val _ _ (S Φ) = map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ) ∘ₗ f +
        LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ)) (val _ _ (a Φ)) -
          map (LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ)) (val _ _ i)) → ∀ Φ,
      val _ _ ((NormedSpace.exp S) Φ) = map (f.prodMap LinearMap.id)
        (map (LinearMap.inl ℂ (G → ℂ) (G → ℂ) + LinearMap.inr ℂ (G → ℂ) (G → ℂ))
          (val _ _ (NormedSpace.exp (a Φ))) *
          map (LinearMap.inr ℂ (G → ℂ) (G → ℂ)) (val _ _ (NormedSpace.exp (-i)))) := by
    intro S f a i h Φ
    let x₁ : WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ G)).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)) :=
      ⟨map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ) ∘ₗ f +
        LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ)) (val _ _ (a Φ)), map_mem_even _ (a Φ).2⟩
    let x₂ : WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ G)).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)) :=
      ⟨map (LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ)) (val _ _ (-i)), map_mem_even _ (-i).2⟩
    have hx : S Φ = x₁ + x₂ := val_injective _ _ (by
      rw [map_add, h Φ]
      change _ = map _ (val _ _ (a Φ)) + map _ (val _ _ (-i))
      rw [map_neg, map_neg, ← sub_eq_add_neg])
    have e0 : (NormedSpace.exp S) Φ = NormedSpace.exp (S Φ) :=
      NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ _ Φ) (continuous_eval_const Φ) S
    have hl : f.prodMap LinearMap.id ∘ₗ
        (LinearMap.inl ℂ (G → ℂ) (G → ℂ) + LinearMap.inr ℂ (G → ℂ) (G → ℂ)) =
        LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ) ∘ₗ f +
          LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ) :=
      LinearMap.ext fun u ↦ by simp
    have hr : f.prodMap LinearMap.id ∘ₗ LinearMap.inr ℂ (G → ℂ) (G → ℂ) =
        LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ) :=
      LinearMap.ext fun u ↦ by simp
    rw [e0, hx, NormedSpace.exp_add, map_mul, map_mul,
      WeightedEven.val_exp_eq_map_val_exp _ _ _ _ _ (x := x₁) (y := a Φ) rfl,
      WeightedEven.val_exp_eq_map_val_exp _ _ _ _ _ (x := x₂) (y := -i) rfl,
      ← AlgHom.comp_apply (map _) (map _), map_comp_map, hl,
      ← AlgHom.comp_apply (map _) (map _), map_comp_map, hr]
  have hc : ∀ x : WeightedEven (Pi.basisFun ℂ G) w,
      map (cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (val _ _ (NormedSpace.exp x)) =
        val _ _ (NormedSpace.exp (mapAlgEquiv (Pi.basisFun ℂ G) w cg x)) := fun x ↦
    (WeightedEven.val_exp_eq_map_val_exp _ _ _ _ _ (val_mapAlgEquiv _ _ cg x)).symm
  have hcl : (cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)).prodMap (cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)) ∘ₗ
      (LinearMap.inl ℂ (G → ℂ) (G → ℂ) + LinearMap.inr ℂ (G → ℂ) (G → ℂ)) =
      (LinearMap.inl ℂ (G → ℂ) (G → ℂ) + LinearMap.inr ℂ (G → ℂ) (G → ℂ)) ∘ₗ
        (cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)) :=
    LinearMap.ext fun u ↦ by simp
  have hcr : (cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)).prodMap (cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)) ∘ₗ
      LinearMap.inr ℂ (G → ℂ) (G → ℂ) =
      LinearMap.inr ℂ (G → ℂ) (G → ℂ) ∘ₗ (cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)) :=
    LinearMap.ext fun u ↦ by simp
  rw [fieldGaussianIntegral_apply, fieldGaussianIntegral_apply,
    ← ContinuousAlgEquiv.toContinuousLinearEquiv_apply,
    ← ContinuousLinearEquiv.integral_comp_comm]
  refine Eq.trans ?_ (hσ.integral_comp σ.measurableEmbedding _)
  congr 1
  funext Φ
  refine val_injective (Pi.basisFun ℂ G) w ?_
  rw [ContinuousAlgEquiv.toContinuousLinearEquiv_apply, val_mapAlgEquiv, val_gaussianIntegral,
    val_gaussianIntegral, hexp S₁ f₁ a₁ i₁ h₁ Φ, hexp S₂ f₂ a₂ i₂ h₂ (σ Φ),
    map_gaussianPartialIntegral_map_prodMap_eq_of_gaussianMoment_eq ν _ hcov, map_mul,
    ← AlgHom.comp_apply (map _) (map _), map_comp_map, hcl, ← map_comp_map, AlgHom.comp_apply,
    ← AlgHom.comp_apply (map _) (map (LinearMap.inr ℂ (G → ℂ) (G → ℂ))), map_comp_map, hcr,
    ← map_comp_map, AlgHom.comp_apply, hc, hc, ha Φ, map_neg, hi]

/-- **Reduction of the charge conjugation of `E^#` to the comparison of Wick covariances**
([NL1, prop:rgnl-symmetries], eq:rgnl-charge-symmetry; the source's route, QED3.tex:12405–12494 at
31a47c5). For local terms with nonempty supports and a gas `Λ` of connected polymers, suppose that
for every union `U` and every `ζ` with `ζ ∈ dom` or `-ζ ∈ dom` the local terms in `U` are the
substitution `I_{1_U}` (the fluctuation field `f ζ U`) of `𝒱 = ad (a ζ U) - i ζ U`
(eq:rgnl-subvolume-substitution, QED3.tex:12425–12435), and that on `dom` the fluctuation fields at
`-ζ` and at `ζ` after `cg` have the same pair expectations (QED3.tex:12450–12474) and
`Cg a(-ζ, U, Φ) = a(ζ, U, σ Φ)`, `Cg i(-ζ, U) = i(ζ, U)` (QED3.tex:12423–12424). Then
`Cg E^#(X; -ζ) = E^#(X; ζ)` on `dom`: every subvolume integral is charge symmetric
(`mapAlgEquiv_fieldGaussianIntegral_exp_eq_of_gaussianMoment_eq`) and the Mayer inversion
(`isChargeConjugate_fluctuationActivity_of_integral_exp_sum`). The instance at the chamber terms
(the identity `𝒢_U(-B)ᵀ = -𝖢⁻¹ 𝒢_U(B) 𝖢⁻¹` of QED3.tex:12461–12470, the first-localization
symmetry of QED3.tex:12388–12403 and the box reflection) is owed (Divergences NLM1-8.1-M′). -/
theorem isChargeConjugate_fluctuationActivity_of_gaussianMoment_eq {D : Type*} [AddCommGroup D]
    (cg : (G → ℂ) ≃ₗ[ℂ] (G → ℂ)) (sup : T → Finset (Fin 3 → ZMod n))
    (hne : ∀ t, (sup t).Nonempty)
    (V : D → T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod
      (Pi.basisFun ℂ G)).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (Λ : Finset (Finset (Fin 3 → ZMod n)))
    (hΛ : ∀ Y ∈ Λ, ((cubeWallGraph (Fin 3) (ZMod n)).induce (Y : Set (Fin 3 → ZMod n))).Connected)
    {dom : Set D} (f : D → Finset (Fin 3 → ZMod n) → (G → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (a : D → Finset (Fin 3 → ZMod n) → (∀ l, Ω l) → WeightedEven (Pi.basisFun ℂ G) w)
    (i : D → Finset (Fin 3 → ZMod n) → WeightedEven (Pi.basisFun ℂ G) w)
    (σ : (∀ l, Ω l) ≃ₜ (∀ l, Ω l)) (hσ : MeasurePreserving σ (Measure.pi μ) (Measure.pi μ))
    (hsub : ∀ ζ, ζ ∈ dom ∨ -ζ ∈ dom → ∀ U Φ, val _ _ ((∑ t with sup t ⊆ U, V ζ t) Φ) =
      map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ) ∘ₗ f ζ U +
        LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ)) (val _ _ (a ζ U Φ)) -
        map (LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ)) (val _ _ (i ζ U)))
    (hcov : ∀ ζ ∈ dom, ∀ U u v,
      gaussianMoment (Matrix.diagonal fun t ↦ (ν t : ℂ)) [f (-ζ) U u, f (-ζ) U v] =
        gaussianMoment (Matrix.diagonal fun t ↦ (ν t : ℂ)) [f ζ U (cg u), f ζ U (cg v)])
    (ha : ∀ ζ ∈ dom, ∀ U Φ, mapAlgEquiv (Pi.basisFun ℂ G) w cg (a (-ζ) U Φ) = a ζ U (σ Φ))
    (hi : ∀ ζ ∈ dom, ∀ U, mapAlgEquiv (Pi.basisFun ℂ G) w cg (i (-ζ) U) = i ζ U) :
    Extraction.IsChargeConjugate (cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)) dom
      (fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup V Λ) :=
  isChargeConjugate_fluctuationActivity_of_integral_exp_sum w wW ν μ cg sup hne V Λ hΛ
    fun ζ hζ U ↦ mapAlgEquiv_fieldGaussianIntegral_exp_eq_of_gaussianMoment_eq w wW ν μ cg _ _
      (f (-ζ) U) (f ζ U) (a (-ζ) U) (a ζ U) (i (-ζ) U) (i ζ U) σ hσ
      (hsub (-ζ) (Or.inr (by rwa [neg_neg])) U) (hsub ζ (Or.inl hζ) U) (hcov ζ hζ U) (ha ζ hζ U)
      (hi ζ hζ U)

/-- **The charge symmetry of `E^#` from local terms given by their values** (reduction of [NL1,
prop:rgnl-symmetries, eq:rgnl-charge-symmetry], QED3.tex:12405–12494 at 31a47c5, as
`isChargeConjugate_fluctuationActivity_of_gaussianMoment_eq`, with the inputs in the exterior
algebra): let the local terms `V ζ t` have the values `F ζ Φ t` on `dom ∪ -dom` (for the chamber
`F`, `val_liftContinuous_chamberFiniteActivity_weakenedBasisFluctuation`), let their subvolume
sums be the substitution `I_{1_U}` of `ad A - I` with even `A`, `I` on the old generators (for the
chamber, `sum_chamberFiniteActivity_filter_subset`), and let the pair expectations, `A` up to the
box map `σ`, and `I` be charge symmetric. Then `Cg E^#(X; -ζ) = E^#(X; ζ)` on `dom`. -/
theorem isChargeConjugate_fluctuationActivity_of_val_eq {D : Type*} [AddCommGroup D]
    (cg : (G → ℂ) ≃ₗ[ℂ] (G → ℂ)) (sup : T → Finset (Fin 3 → ZMod n))
    (hne : ∀ t, (sup t).Nonempty)
    (V : D → T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod
      (Pi.basisFun ℂ G)).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (Λ : Finset (Finset (Fin 3 → ZMod n)))
    (hΛ : ∀ Y ∈ Λ, ((cubeWallGraph (Fin 3) (ZMod n)).induce (Y : Set (Fin 3 → ZMod n))).Connected)
    {dom : Set D} (F : D → (∀ l, Ω l) → T → ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)))
    (hV : ∀ ζ, ζ ∈ dom ∨ -ζ ∈ dom → ∀ t Φ, val _ _ (V ζ t Φ) = F ζ Φ t)
    (f : D → Finset (Fin 3 → ZMod n) → (G → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (A : D → Finset (Fin 3 → ZMod n) → (∀ l, Ω l) → ExteriorAlgebra ℂ (G → ℂ))
    (I : D → Finset (Fin 3 → ZMod n) → ExteriorAlgebra ℂ (G → ℂ))
    (hAe : ∀ ζ U Φ, A ζ U Φ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (G → ℂ)))
    (hIe : ∀ ζ U, I ζ U ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (G → ℂ)))
    (σ : (∀ l, Ω l) ≃ₜ (∀ l, Ω l)) (hσ : MeasurePreserving σ (Measure.pi μ) (Measure.pi μ))
    (hsub : ∀ ζ, ζ ∈ dom ∨ -ζ ∈ dom → ∀ U Φ, ∑ t with sup t ⊆ U, F ζ Φ t =
      map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ) ∘ₗ f ζ U +
        LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ)) (A ζ U Φ) -
        map (LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) (G → ℂ)) (I ζ U))
    (hcov : ∀ ζ ∈ dom, ∀ U u v,
      gaussianMoment (Matrix.diagonal fun t ↦ (ν t : ℂ)) [f (-ζ) U u, f (-ζ) U v] =
        gaussianMoment (Matrix.diagonal fun t ↦ (ν t : ℂ)) [f ζ U (cg u), f ζ U (cg v)])
    (ha : ∀ ζ ∈ dom, ∀ U Φ, map (cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (A (-ζ) U Φ) = A ζ U (σ Φ))
    (hi : ∀ ζ ∈ dom, ∀ U, map (cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (I (-ζ) U) = I ζ U) :
    Extraction.IsChargeConjugate (cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)) dom
      (fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup V Λ) :=
  isChargeConjugate_fluctuationActivity_of_gaussianMoment_eq w wW ν μ cg sup hne V Λ hΛ f
    (fun ζ U Φ ↦ ⟨A ζ U Φ, hAe ζ U Φ⟩) (fun ζ U ↦ ⟨I ζ U, hIe ζ U⟩) σ hσ
    (fun ζ hζ U Φ ↦ by
      rw [ContinuousMap.coe_sum, Finset.sum_apply, map_sum]
      simp only [hV ζ hζ]
      exact hsub ζ hζ U Φ)
    hcov
    (fun ζ hζ U Φ ↦ val_injective _ _ ((val_mapAlgEquiv _ _ _ _).trans (ha ζ hζ U Φ)))
    (fun ζ hζ U ↦ val_injective _ _ ((val_mapAlgEquiv _ _ _ _).trans (hi ζ hζ U)))

end AbelianGauge
